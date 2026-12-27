import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s30635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 8781713150650979549278) (lf 57349)) (node (lf 88255274414894044026257412) (lf 6420241642551826022428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472891) (lf 738671710735466516) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835899561) (lf 990888684440387596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593105864873598986) (lf 3277151) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128654538801314) (lf 7822203205952626606120) (lf 128654538801314) (lf 128654538801314)) (node (lf 7121298999747529801888) (lf 135804451323940) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1144045712696983726) (lf 999920073085534222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 828750302635278472) (lf 98966515908636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 62125695672361) (lf 9371900858127027437632) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120885333) (lf 1153051258992459884) (lf 8120885333) (lf 8120885333)) (node (lf 991351) (lf 8781370839695903424538) (lf 991351) (lf 991351))) (node (node (lf 52228882915343) (lf 123159530176596) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023615) (lf 98418102960176) (lf 2023615) (lf 2023615)) (node (lf 122610245099679) (lf 846773496096194608) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358756543) (lf 8707655926492527198244) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 106501) (lf 3277089) (lf 106501) (lf 106501)) (node (lf 8412526040113757855876) (lf 7822257242551085383708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7084401006900703232156) (lf 720660606197432346) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1958123) (lf 1153042460282191884) (lf 1958123) (lf 1958123))) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 9297969755648862617644) (lf 12685025453) (lf 12685025453)) (node (lf 876635) (lf 127555160399920) (lf 876635) (lf 876635)) (node (lf 16175177961) (lf 6936669407425293664276) (lf 16175177961) (lf 16175177961))) (node (node (lf 981871590655615122) (lf 105563719991326) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 132504104607913) (lf 9150611997831264501844) (lf 132504104607913) (lf 132504104607913)) (node (lf 991257) (lf 693632417067646990) (lf 991257) (lf 991257)) (node (lf 1153058410315186360) (lf 8781496940485470027802) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218043535) (lf 136355548954736) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622837) (lf 130851011412019) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490593) (lf 130856648769646) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023743041) (lf 1071984265669754916) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 9371909845535072895004) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575583) (lf 1071941381091909658) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639725) (lf 8707529813608332689422) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136316053) (lf 3473785) (lf 117110136316053) (lf 117110136316053)) (node (lf 130303739076749) (lf 9372026947921477763116) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107962572) (lf 1071960072789655603) (lf 16107962572) (lf 16107962572)) (node (lf 2007219) (lf 1044925283435839508) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397525) (lf 116559775957036) (lf 88521223397525) (lf 88521223397525)) (node (lf 1482805) (lf 9298276037806919712880) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 120956212281364) (lf 14698569883) (lf 14698569883)) (node (lf 70926889607277) (lf 1044925284241145888) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10625756950164884652056) (lf 7084324427007554584600) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325083) (lf 1062947927746248716) (lf 12819325083) (lf 12819325083)) (node (lf 7315693667) (lf 8190993956846249820172) (lf 7315693667) (lf 7315693667)) (node (lf 141304358904033) (lf 9445732861622180626480) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 221195) (lf 3547567) (lf 221195) (lf 221195)) (node (lf 101716705222793) (lf 9150341752166807830558) (lf 101716705222793) (lf 101716705222793)) (node (lf 70922862469153) (lf 127555362619424) (lf 70922862469153) (lf 70922862469153)) (node (lf 110621361578709332567834702) (lf 9445453619753585475598) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429642887) (lf 3309953) (lf 14429642887) (lf 14429642887)) (node (lf 131403519221927) (lf 9150539925943575281722) (lf 131403519221927) (lf 131403519221927)) (node (lf 696341) (lf 135805659742318) (lf 696341) (lf 696341)) (node (lf 8121131061) (lf 1062970468271489044) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386137229) (lf 105565599039546) (lf 103914386137229) (lf 103914386137229)) (node (lf 9002857884217955877012) (lf 81372987678740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 738678308946083872) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 1062970469076795424) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1008911880453079196) (lf 9150593950447406153752) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738221977629) (lf 135804451143694) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 8781343810401557757964) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 1153049060573184060) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 1153051262549229676) (lf 286739)) (node (lf 125906229436579) (lf 7822194192156302082076) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399599773) (lf 846775146168942612) (lf 103916399599773) (lf 103916399599773)) (node (lf 1080992019110461608) (lf 8781442889593360089100) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11678236815) (lf 3228003) (lf 11678236815) (lf 11678236815)) (node (lf 1417261) (lf 8486457129393218813992) (lf 1417261) (lf 1417261)) (node (lf 9445602264933327044768) (lf 1062947929356861476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084202545) (lf 1153042460416409614) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 85231410240267290920763402) (lf 117658213859356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11216124826914795126824) (lf 9371954901322555981888) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 991319) (lf 693631317556019212) (lf 991319) (lf 991319)) (node (lf 2089207) (lf 1044925283838492698) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615247) (lf 138552693194836) (lf 88521357615247) (lf 88521357615247)) (node (lf 9076653869361316282518) (lf 14765416584) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621479582) (lf 1062946278210371632) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099734106302) (lf 1044938478649311268) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 11342766243) (lf 9150422815860589019164) (lf 11342766243) (lf 11342766243)) (node (lf 9298010295745849426076) (lf 792718200235491354) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930661) (lf 1062977064804384780) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371656237074) (lf 3342703) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11611185293) (lf 8855301941074556616748) (lf 11611185293) (lf 11611185293)) (node (lf 1925339) (lf 1071955129416925232) (lf 1925339) (lf 1925339)) (node (lf 17248952553) (lf 8707556838504631844884) (lf 17248952553) (lf 17248952553))) (node (node (lf 1286173) (lf 125354929586206) (lf 1286173) (lf 1286173)) (node (lf 1080969475564880044) (lf 9298276022413756923988) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8255168603) (lf 846754804398522382) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 1071977667928899610) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 139654620758136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 140754065358976) (lf 12416524441) (lf 12416524441)) (node (lf 17248821409) (lf 1071978766232567902) (lf 17248821409) (lf 17248821409)) (node (lf 70926889590849) (lf 1044938479454617648) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1237127) (lf 3522871) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 9150611967044938924060) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325179) (lf 1112479278651703328) (lf 17114325179) (lf 17114325179)) (node (lf 139104127590573) (lf 990876589946519566) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189316623) (lf 9297996778346138517550) (lf 26941189316623) (lf 26941189316623)) (node (lf 1966304) (lf 122060556099678) (lf 1966304) (lf 1966304)) (node (lf 2023603) (lf 8191147083631627206676) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 131952938975276) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916265447589) (lf 135799215906830) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218715) (lf 1071938084302340116) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227553852) (lf 990888685782564896) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10625756967207516209176) (lf 9150395792063801491480) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1548349) (lf 666610813599121422) (lf 1548349) (lf 1548349)) (node (lf 128108474425509) (lf 9445372553860781031436) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224751841) (lf 8781713125362212110384) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1206988891270258698) (lf 3260741) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6789194545579406164104) (lf 9150359766565317345310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421857) (lf 1071944679626792992) (lf 106115691421857) (lf 106115691421857)) (node (lf 110621361578709332299202606) (lf 8707601871202370748430) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3825475609) (lf 95667712540696) (lf 3825475609) (lf 3825475609)) (node (lf 12819226767) (lf 9150620990736868098106) (lf 12819226767) (lf 12819226767)) (node (lf 120960574963860) (lf 1062971569863491678) (lf 120960574963860) (lf 120960574963860)) (node (lf 7852564533) (lf 8781650059574266019860) (lf 7852564533) (lf 7852564533))) (node (node (lf 6936696433977169445004) (lf 131953878499386) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 417815) (lf 84671522562074) (lf 417815) (lf 417815)) (node (lf 69825364451359) (lf 999887087334047776) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345000124) (lf 8707863089876363362336) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11208532131) (lf 9372080980121890029592) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311901) (lf 135805256450062) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 990879888347234316) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 1062971572614955102) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 9150359765465805717532) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138589) (lf 127553281351700) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449976939) (lf 1044938477038698508) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (node (lf 33538393350157) (lf 9371900844932887904296) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503908999) (lf 846773490995847216) (lf 15503908999) (lf 15503908999)) (node (lf 16175194349) (lf 9445732842930482954254) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590957989897410068490) (lf 136349911810076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97318524526761) (lf 9372026958916594040896) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967253) (lf 846753704886894604) (lf 8120967253) (lf 8120967253)) (node (lf 13872528070710259515448) (lf 8191147086930162090010) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014166282383) (lf 139652339056726) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639541) (lf 122057804283998) (lf 8120639541) (lf 8120639541)) (node (lf 6510338081) (lf 999902480496836668) (lf 6510338081) (lf 6510338081)) (node (lf 2105473) (lf 127558114115620) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 8855301932278463594524) (lf 11745419427) (lf 11745419427)) (node (lf 8523358271) (lf 846775146571595802) (lf 8523358271) (lf 8523358271)) (node (lf 13429788193594314408036) (lf 9445795892225754628108) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321931657363) (lf 3424627) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218125) (lf 8412670155297269645356) (lf 15906218125) (lf 15906218125)) (node (lf 1679501) (lf 1153057306105086000) (lf 1679501) (lf 1679501)) (node (lf 1007733) (lf 990879888884105236) (lf 1007733) (lf 1007733))) (node (node (lf 15944730714125) (lf 139648580960286) (lf 15944730714125) (lf 15944730714125)) (node (lf 434227) (lf 8855464093750886432854) (lf 434227) (lf 434227)) (node (lf 12765696389844703002650) (lf 1062927586512699406) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980598971) (lf 1062977065743908890) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 6641530511643681980440) (lf 1318945) (lf 1318945)) (node (lf 11584834534455804051482) (lf 1112477078286237708) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 13060772241828668530722) (lf 140753058726016) (lf 13060772241828668530722) (lf 13060772241828668530722)) (node (lf 70926620958785) (lf 999920075367235632) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 756688309476966532) (lf 3522875) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104984289447) (lf 9150666010240467468316) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 846775146974248992) (lf 1581121) (lf 1581121)) (node (lf 9298240007368015970476) (lf 6051252710184853962766) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893331) (lf 3539325) (lf 10268893331) (lf 10268893331)) (node (lf 61027123585039) (lf 7822257255745224917044) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916691) (lf 15571058807) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 9445525680646158417940) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230797) (lf 102266258800686) (lf 121506572230797) (lf 121506572230797)) (node (lf 103915996881045) (lf 135801497608240) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218701) (lf 792718205939744794) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067049149) (lf 8781442900588476366880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863954585) (lf 8265006119719660945432) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311931) (lf 1112477078420455438) (lf 68723839311931) (lf 68723839311931)) (node (lf 134705812644005) (lf 1044916486805815308) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224555201) (lf 127558114312252) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 112160656171140) (lf 3195211) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550791341) (lf 9298113863140357341214) (lf 12550791341) (lf 12550791341)) (node (lf 141300197744801) (lf 1153019921635999776) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203907735727) (lf 1044931880103051278) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954912905) (lf 123155503644696) (lf 88520954912905) (lf 88520954912905)) (node (lf 131404458745999) (lf 9372026955618059157562) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283796) (lf 129757942800492) (lf 134155184283796) (lf 134155184283796)) (node (lf 16712114389) (lf 8781713109969049321492) (lf 16712114389) (lf 16712114389))) (node (node (lf 8117414155484147122316) (lf 116561118134336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515687) (lf 87970057445408) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 1153009474664923168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 1153049058694135840) (lf 2089087) (lf 2089087))) (node (node (lf 15235080355) (lf 9371657643955939688476) (lf 15235080355) (lf 15235080355)) (node (lf 95509714830349899919687724) (lf 1152999578522771470) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9076870068535266394278) (lf 8781370831999322030092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260685) (lf 130857454764142) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 89070240841860) (lf 3408159) (lf 89070240841860) (lf 89070240841860)) (node (lf 8412526040113757855906) (lf 9297942725255005323292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472861) (lf 1071938082557026324) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846266603) (lf 999920072951316492) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 3260781) (lf 10403111059) (lf 10403111059)) (node (lf 59927477723173) (lf 6862999537914772619308) (lf 59927477723173) (lf 59927477723173)) (node (lf 15436791942) (lf 120958292983856) (lf 15436791942) (lf 15436791942)) (node (lf 17248952559) (lf 8781713106670514438158) (lf 17248952559) (lf 17248952559))) (node (node (lf 120409073885339) (lf 94568603549726) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030849705) (lf 8265105231896812109908) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120868889) (lf 1062926487001071628) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315284712) (lf 9445525683944693301274) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606218076311) (lf 139653010145376) (lf 122606218076311) (lf 122606218076311)) (node (lf 8120639529) (lf 15570722952) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490653) (lf 1153024867827712060) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841345) (lf 1044957170347261988) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 2617368583) (lf 2617368583)) (node (lf 15503515783) (lf 8855392004271011168284) (lf 15503515783) (lf 15503515783)) (node (lf 8523341871) (lf 1112511164086730778) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314358828) (lf 6493920524759159963662) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915728511117) (lf 8486529189186280128556) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 999902483382517820) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8781370836397368541204) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477269) (lf 95669054717996) (lf 33537319477269) (lf 33537319477269)) (node (lf 1482931) (lf 9372081019704308629600) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 720657313366802452) (lf 14832853147) (lf 14832853147)) (node (lf 16846250171) (lf 9445804907121590779930) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528777241) (lf 8264843990133075312664) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 120958292688908) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772475619) (lf 5903597691702104670220) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002361) (lf 1153042462698111024) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92369178402950) (lf 3350935) (lf 92369178402950) (lf 92369178402950)) (node (lf 128104984289445) (lf 9372062967922403770396) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738221944865) (lf 120957017448480) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129856929839) (lf 8191075022739054264334) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 12819243183) (lf 9298185932829023305780) (lf 12819243183) (lf 12819243183)) (node (lf 981902380739747986) (lf 129757137002604) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007157) (lf 8781496937186935144468) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682645) (lf 136351119769646) (lf 121506840682645) (lf 121506840682645)) (node (lf 6936804533563976614036) (lf 135799082385420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9298167940976811344028) (lf 127553684701210) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653501) (lf 1044938478380875808) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123708011454621) (lf 8855392002071987912728) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064438813) (lf 1112485874513608718) (lf 33539064438813) (lf 33539064438813)) (node (lf 1062977070778040484) (lf 6493947545257412608012) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9482770506747171700960) (lf 1044957171957874748) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1171471) (lf 3277145) (lf 1171471) (lf 1171471)) (node (lf 12550791331) (lf 9298194927933650157598) (lf 12550791331) (lf 12550791331)) (node (lf 141300197728433) (lf 846775147242684452) (lf 141300197728433) (lf 141300197728433)) (node (lf 1144046262788374758) (lf 990895281644470286) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 6789122479188201341064) (lf 86871887822876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695688749) (lf 8265096213702441074752) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967038103) (lf 140753059078272) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 6493974574551758274586) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165851) (lf 136352327729216) (lf 52229017165851) (lf 52229017165851)) (node (lf 1466535) (lf 90169080700964) (lf 1466535) (lf 1466535)) (node (lf 123710025195679) (lf 999889286357303332) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711704186634747966) (lf 6936768495413189017636) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 8855193845887406506012) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714830349899516968988) (lf 720657307662549012) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132506789404841) (lf 990882087370522636) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211535) (lf 1153052361255551086) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 9445795937305731367006) (lf 155653)) (node (lf 95119098552483) (lf 6641602571436743295004) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665325) (lf 792714901700608020) (lf 103916399665325) (lf 103916399665325)) (node (lf 136905372803241) (lf 8191147079233580695564) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723245044522893318) (lf 3318163) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128655344124076) (lf 7084360464600666636328) (lf 128655344124076) (lf 128655344124076)) (node (lf 9445602264933595545776) (lf 999889283538378788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1974385) (lf 127558113935374) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635262088) (lf 102265050841116) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 62126769446957) (lf 9371909865326282195008) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167513) (lf 1153052358504087662) (lf 5839167513) (lf 5839167513)) (node (lf 1040503) (lf 6493992588950267789338) (lf 1040503) (lf 1040503))) (node (node (lf 52228882882575) (lf 125358553464916) (lf 52228882882575) (lf 52228882882575)) (node (lf 1368215) (lf 135801498304560) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 120958091329584) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824415) (lf 8781442902787499622436) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 8264979100320919928860) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697964) (lf 806232304564568090) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1925347) (lf 1044957168736649228) (lf 1925347) (lf 1925347))) (node (node (lf 46732801155093) (lf 3260783) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686285) (lf 7084387488397454164012) (lf 11879686285) (lf 11879686285)) (node (lf 1486246157188972554) (lf 127555362750512) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 132507057856689) (lf 990876590349172756) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 981886983952629915) (lf 116558836432926) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864788446912544936) (lf 9150666041026793046100) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12691900407449786155032) (lf 720654014831919118) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8523849851) (lf 999920073890840602) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 138554572243056) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526441) (lf 130853897306222) (lf 12953526441) (lf 12953526441)) (node (lf 17248821469) (lf 140752253419648) (lf 17248821469) (lf 17248821469)) (node (lf 70927023611969) (lf 1153049058962571300) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 10134610055) (lf 10134610055)) (node (lf 10920724719606218145828) (lf 9150593952646429409308) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17114341567) (lf 738678303241830432) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091621) (lf 8781316789903305113614) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 130304812884109) (lf 9298276000423524368428) (lf 130304812884109) (lf 130304812884109)) (node (lf 1835212) (lf 1071960077420576828) (lf 1835212) (lf 1835212)) (node (lf 2056439) (lf 8707601874500905631764) (lf 2056439) (lf 2056439))) (node (node (lf 88521223397517) (lf 117659287601196) (lf 88521223397517) (lf 88521223397517)) (node (lf 33538661720085) (lf 9372063014101892137072) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846119067) (lf 999880490264281108) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 8707601881097975398432) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 87046201075363972919820312) (lf 7822194189957278826520) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 16845889723) (lf 1071933684510515212) (lf 16845889723) (lf 16845889723)) (node (lf 7852630117) (lf 1044913188270882828) (lf 7852630117) (lf 7852630117)) (node (lf 141304358904001) (lf 1062977067220303920) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 128105521225897) (lf 7084324430306089467934) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228421268288241712) (lf 127554087215136) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 110621361578709332567834670) (lf 6493992582353198022670) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7895918115861830975622) (lf 85772107743256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131404458762415) (lf 9298113878533520130106) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785941) (lf 140752253771904) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566565) (lf 1071977667526246420) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572181645) (lf 116560715481146) (lf 121506572181645) (lf 121506572181645)) (node (lf 466995) (lf 98416223911956) (lf 466995) (lf 466995)) (node (lf 69825498701911) (lf 792721504474628128) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 1071977668331552800) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008911880453079192) (lf 8855464059666025971736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723839311925) (lf 999877188910473230) (lf 68723839311925) (lf 68723839311925)) (node (lf 1612353544697692198) (lf 6051252709085342334988) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3162371) (lf 9445795918614033694780) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 9518673074317735018500) (lf 3293461) (lf 1153052362060857454) (lf 9518673074317735018500)) (node (lf 99517413531813) (lf 8264916049926136627228) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 120956211585044) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117024664621465768) (lf 9445525676248111906828) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 95668115988614) (lf 3359079) (lf 95668115988614) (lf 95668115988614)) (node (lf 33538393350181) (lf 8855392010868080934952) (lf 33538393350181) (lf 33538393350181)) (node (lf 9445602263833815416992) (lf 1071946878650048548) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084186161) (lf 1044957168870866958) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85232590831888008332066826) (lf 123155772080156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11216124835161333678124) (lf 9298185939426093072448) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 712729) (lf 720652915320291340) (lf 712729) (lf 712729)) (node (lf 2023655) (lf 8707601877799440515098) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282395) (lf 139652204838996) (lf 105014166282395) (lf 105014166282395)) (node (lf 1515577) (lf 14765064311) (lf 1515577) (lf 1515577)) (node (lf 1144037465621446814) (lf 1071953477465129008) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099733975230) (lf 8707709969688055742500) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 10000343173) (lf 10000343173)) (node (lf 11745435815) (lf 9297996768450533867548) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808193998979228) (lf 806241100657721370) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129722662957) (lf 1071984264059142156) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 83418980840614172431630340) (lf 3457393) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 15906218149) (lf 9150449846254446313516) (lf 15906218149) (lf 15906218149)) (node (lf 15705260236) (lf 1112519961656279088) (lf 15705260236) (lf 15705260236)) (node (lf 16175145137) (lf 8781343814799604269076) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143888236565) (lf 131951999451166) (lf 18143888236565) (lf 18143888236565)) (node (lf 1080969475564880040) (lf 9372062998708729348180) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376087579) (lf 120955809628174) (lf 6376087579) (lf 6376087579)) (node (lf 17114833147) (lf 1153042461221715994) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104910) (lf 139654889193596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711622825) (lf 806222408020246540) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 1153043559525384286) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889525313) (lf 8707709976285125509168) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1368199) (lf 3359035) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 9298185919634883772444) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819226783) (lf 792721498770374688) (lf 12819226783) (lf 12819226783)) (node (lf 9298240007368016167116) (lf 1044919785474965518) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61026184060967) (lf 9298023799943902789678) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 135804586000478) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 1044931880505704468) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186389) (lf 136350985551916) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916265447573) (lf 135799618560020) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890977949) (lf 1153002877595156500) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824900668) (lf 8191147090228696973344) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 88521357631641) (lf 9150422813661565763608) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026805) (lf 693632411363393550) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497681061) (lf 5903624713299868942348) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751809) (lf 9445795912016963928112) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9887652997285959254020) (lf 3293509) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8560118009301034123428) (lf 9297942726354516951070) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197744829) (lf 1071955128343183392) (lf 141300197744829) (lf 141300197744829)) (node (lf 132507192090855) (lf 9445471634152094990350) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88520954929301) (lf 105563317338136) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 9298194943326812946490) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 1071978764487606323) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 9445732846229017837588) (lf 7852433461) (lf 7852433461))) (node (node (lf 8117288054694580748428) (lf 136351925076026) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 93696104730989123072213014) (lf 98416626565146) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 127554087354400) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 8781650066171335786528) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351843) (lf 6346391615862070296604) (lf 1351843) (lf 1351843)) (node (lf 33538661785629) (lf 1062947927880466446) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 8191075021639542636556) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 1071978771869712478) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 9297933718055750565916) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 1062930883168067604) (lf 139101174472885) (lf 139101174472885)) (node (lf 8255299691) (lf 8707709956493916209164) (lf 8255299691) (lf 8255299691))) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (node (lf 59927477755949) (lf 9298275998224501112872) (lf 59927477755949) (lf 59927477755949)) (node (lf 1884374) (lf 846775148047990832) (lf 1884374) (lf 1884374)) (node (lf 141303419363561) (lf 1062977064938602510) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87421711769747) (lf 138548935098396) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751783085) (lf 9298276011418640646208) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510256153) (lf 120955675410444) (lf 6510256153) (lf 6510256153)) (node (lf 141303956283625) (lf 1044931880908357658) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606352326799) (lf 125359358771296) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362543145) (lf 122054918463582) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 127555966402620) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841401) (lf 1062970469345230884) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 9298023790048298139676) (lf 15503515811) (lf 15503515811)) (node (lf 4228341807) (lf 120956614238234) (lf 4228341807) (lf 4228341807)) (node (lf 13429734148749317144620) (lf 9445804899425009385484) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516071190675) (lf 3506547) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915728511141) (lf 9150539918246993887276) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906611405) (lf 120958896013363) (lf 15906611405) (lf 15906611405)) (node (lf 958515) (lf 8191075026037589147668) (lf 958515) (lf 958515))) (node (node (lf 33537051025429) (lf 102265856147496) (lf 33537051025429) (lf 33537051025429)) (node (lf 483379) (lf 9150612004428334268512) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 1071934785767456782) (lf 14967087323) (lf 14967087323)) (node (lf 17114816747) (lf 1071984264998666266) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749213) (lf 7084252369413516525592) (lf 35736342749213) (lf 35736342749213)) (node (lf 11585104751533025091634) (lf 806234502648332300) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15504023779) (lf 1071986462813962348) (lf 15504023779) (lf 15504023779)) (node (lf 116061638510497148122693696) (lf 127558114213936) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 83572078723204) (lf 3277117) (lf 83572078723204) (lf 83572078723204)) (node (lf 128104447402121) (lf 9298239962830412316700) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356162593) (lf 1112492472791433248) (lf 35738356162593) (lf 35738356162593)) (node (lf 9298226494919463764140) (lf 6493974567954688507918) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 3359103) (lf 10671562903) (lf 10671562903)) (node (lf 11142112670088899641358) (lf 8412553066105004310580) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14698602707) (lf 16577790172) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 990895282047123476) (lf 1859763) (lf 1859763))) (node (node (lf 121508719730843) (lf 105564793733166) (lf 121508719730843) (lf 121508719730843)) (node (lf 134702859460773) (lf 16577691699) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218653) (lf 846761401468289050) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 9445525687243228184608) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454623) (lf 9150449835259330035736) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504365) (lf 738668407637180430) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081079461) (lf 8781316788803793485836) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956250817) (lf 1062970470955843644) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 112161729912964) (lf 3260747) (lf 112161729912964) (lf 112161729912964)) (node (lf 15772016813) (lf 8412724190796216795166) (lf 15772016813) (lf 15772016813)) (node (lf 106115557171377) (lf 792723697793630244) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203773485287) (lf 8707655914397899292686) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 101715631349909) (lf 125354526933016) (lf 101715631349909) (lf 101715631349909)) (node (lf 8781505959783715618958) (lf 9298276008120105762874) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 130857453862963) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 9445795896623801139220) (lf 16712114357) (lf 16712114357))) (node (node (lf 8117414157133615890572) (lf 117660629778496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515671) (lf 98417029218336) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424395685918) (lf 792723703497883684) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023824991) (lf 8781713116566119088160) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 1859747) (lf 6862945485923151052828) (lf 1859747) (lf 1859747)) (node (lf 95509714830349899919687708) (lf 1153019920428040206) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 132506789404901) (lf 9445453618654073847820) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293453) (lf 140753059414144) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 6862999529118679597084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103915996946589) (lf 1071955127537877012) (lf 103915996946589) (lf 103915996946589)) (node (lf 1941739) (lf 127558113918988) (lf 1941739) (lf 1941739))) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 59926403915789) (lf 7084360466799689891884) (lf 59926403915789) (lf 59926403915789)) (node (lf 15436791942) (lf 135804451422256) (lf 15436791942) (lf 15436791942)) (node (lf 141303419363505) (lf 9445795893325266255886) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 102815008776339) (lf 95668115193886) (lf 102815008776339) (lf 102815008776339)) (node (lf 132504104607919) (lf 9150548947436481200212) (lf 132504104607919) (lf 132504104607919)) (node (lf 991329) (lf 1071933686255829004) (lf 991329) (lf 991329)) (node (lf 9445854497302812360888) (lf 990895282449776666) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014032031887) (lf 136354743648356) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526453) (lf 16577790088) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212065) (lf 122060555747422) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808625) (lf 8781650068370359042084) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 9597689991) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 9150539909450900865052) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341855) (lf 127553684004890) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091627) (lf 990873291411587086) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 1112511166368432188) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 9445453623052120358932) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 98967589650476) (lf 33537319477261) (lf 33537319477261)) (node (lf 1532083) (lf 9150666049822886068324) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 738671711876317204) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 6493992592248802672672) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293661) (lf 9150287705672744402968) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685107355) (lf 135804451127308) (lf 12685107355) (lf 12685107355)) (node (lf 15504007331) (lf 6051171644292049518604) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002353) (lf 1044957171152568368) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 92369178402948) (lf 3375425) (lf 92369178402948) (lf 92369178402948)) (node (lf 101716168319113) (lf 9372080982320913285148) (lf 101716168319113) (lf 101716168319113)) (node (lf 70922862567473) (lf 135804451291168) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826572574823) (lf 1044923084009897998) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 11879702671) (lf 9150449853951027707962) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 135805525524588) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 9445579723841686962196) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638221) (lf 138550143057966) (lf 103914654638221) (lf 103914654638221)) (node (lf 9002857885867424759972) (lf 78074452795406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9298167940976811278492) (lf 1062934183582466074) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224522429) (lf 8707709967489032486944) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123708011454617) (lf 9150539907251877609496) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860077) (lf 846754799298174990) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099005867797004452) (lf 990876589812301836) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 9482770506747171700928) (lf 8781650081564498575420) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 9961448981879698046982) (lf 3490139) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15772115119) (lf 9150666011339979096094) (lf 15772115119) (lf 15772115119)) (node (lf 141300197728417) (lf 120957285326884) (lf 141300197728417) (lf 141300197728417)) (node (lf 1080995317913796782) (lf 8191201123528620867598) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 720660063086346376) (lf 92369446043676) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737416622121) (lf 8855392024062220468288) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 1071986461069115443) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 990879889286758426) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022421519) (lf 138551351017536) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466519) (lf 98417297653796) (lf 1466519) (lf 1466519)) (node (lf 140202833862871) (lf 127554355789860) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634616894) (lf 990888686051000356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528894341157) (lf 9150341751067296202780) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187765) (lf 806232304161914900) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835915945) (lf 1044925282898968588) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244303) (lf 1062977070307311710) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 9445804944504986124382) (lf 155655)) (node (lf 99517145063587) (lf 6862963500321660567580) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665309) (lf 806241100255068180) (lf 103916399665309) (lf 103916399665309)) (node (lf 1117024664621465828) (lf 1044931879968833548) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10604372102) (lf 3342687) (lf 10604372102) (lf 10604372102)) (node (lf 128655344107682) (lf 7822257249148155150376) (lf 128655344107682) (lf 128655344107682)) (node (lf 9445602264933595545760) (lf 127554355093540) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084202605) (lf 1062970467868835854) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 62126769446953) (lf 9150593972437638709312) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 639588122027474956) (lf 8120967255) (lf 8120967255)) (node (lf 974951) (lf 6936714446720102334490) (lf 974951) (lf 974951))) (node (node (lf 86441664369572614550765582) (lf 131955623329876) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023591) (lf 103366106611772) (lf 2023591) (lf 2023591)) (node (lf 1144037465621479638) (lf 999895883427070000) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140203773386943) (lf 9445525689442251440164) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 8412553052910864777244) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401697948) (lf 738675004706947098) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 2056427) (lf 8707863078881247084556) (lf 2056427) (lf 2056427))) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 9297996777246626889772) (lf 15906250925) (lf 15906250925)) (node (lf 1794253) (lf 1062947930162167856) (lf 1794253) (lf 1794253)) (node (lf 17248952557) (lf 8191048004439824875540) (lf 17248952557) (lf 17248952557))) (node (node (lf 981886983818403986) (lf 117658348077086) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8855301943827497320616) (lf 9298239993616737894484) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1794139) (lf 738668413341433870) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 127558114033690) (lf 8389615707) (lf 8389615707))) (node (node (lf 7010483411371519295630) (lf 139654083887216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526425) (lf 135805659054190) (lf 12953526425) (lf 12953526425)) (node (lf 15101304993) (lf 127558248104030) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590897) (lf 990895283926171696) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 1333096278779019300) (lf 9298167905236374257692) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 12819325103) (lf 806234503990509600) (lf 12819325103) (lf 12819325103)) (node (lf 139104396091565) (lf 9445399576558056931342) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488437388) (lf 9372062976718496792620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1966284) (lf 1153024870713393212) (lf 1966284) (lf 1966284)) (node (lf 2023651) (lf 6936768486617095995412) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638235) (lf 123156845821996) (lf 103914654638235) (lf 103914654638235)) (node (lf 93091568025198314593337380) (lf 9372081028500401651824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 127553282048020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619436) (lf 8781388857392947822624) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10625756967207516225564) (lf 8264916047727113371672) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845856923) (lf 1071955127001006092) (lf 16845856923) (lf 16845856923)) (node (lf 7315693605) (lf 8707502790911056789516) (lf 7315693605) (lf 7315693605)) (node (lf 141304358772929) (lf 1071984266475061296) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1206980094170578948) (lf 3195205) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128104984289417) (lf 7822194193255813709854) (lf 128104984289417) (lf 128104984289417)) (node (lf 96718788228421268288241696) (lf 1062947929088426016) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110620845065368920025317422) (lf 990882087504740366) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 11745419407) (lf 9371900854828492554298) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206549) (lf 140754066047104) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 1153042460819062804) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730837) (lf 123157785346106) (lf 121508719730837) (lf 121508719730837)) (node (lf 516147) (lf 81372988235796) (lf 516147) (lf 516147)) (node (lf 53332690001951) (lf 846764700003172384) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 1153042461624369184) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453062808) (lf 9150666008041444212760) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221912093) (lf 127552878698510) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777123) (lf 6493974566855176880140) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227907) (lf 9445804925813288452156) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 9445804952201567518828) (lf 1106053)) (node (lf 95119098552453) (lf 8412490002516081475612) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100906021021) (lf 120958292754452) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117024664621449384) (lf 990895281510252556) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 9150539916047970631720) (lf 26941055082509) (lf 26941055082509)) (node (lf 827477) (lf 1071955128611618852) (lf 827477) (lf 827477)) (node (lf 1657395039200723052) (lf 8707863079980758712334) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 85232590957989897477251082) (lf 125354795368476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11216124835161333678120) (lf 9150666030031676768320) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120885273) (lf 738667313829806092) (lf 8120885273) (lf 8120885273)) (node (lf 2023639) (lf 6936768489915630878746) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326811) (lf 123159664394326) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543157) (lf 16577691784) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 1153018270757945392) (lf 1843297) (lf 1843297)) (node (lf 9445881518900173848766) (lf 9445579732637779984420) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 11074084997) (lf 11074084997)) (node (lf 11342766215) (lf 7822284264148849655836) (lf 11342766215) (lf 11342766215)) (node (lf 1564735) (lf 1112485875318915098) (lf 1564735) (lf 1564735)) (node (lf 68727060930605) (lf 1153049057351958540) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992653) (lf 9298023798844391161900) (lf 12684992653) (lf 12684992653)) (node (lf 1810637) (lf 1153018270220443696) (lf 1810637) (lf 1810637)) (node (lf 17248952497) (lf 6051252713483388846100) (lf 17248952497) (lf 17248952497))) (node (node (lf 18143888236557) (lf 136350046027806) (lf 18143888236557) (lf 18143888236557)) (node (lf 1080969475564863656) (lf 9372081013107238862932) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6107586587) (lf 999877191729397774) (lf 6107586587) (lf 6107586587)) (node (lf 16980599019) (lf 1044957169676173338) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843072142) (lf 5829873772398985314328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622809) (lf 1112467182681440268) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 129757942448236) (lf 6913040483) (lf 6913040483)) (node (lf 70926889394241) (lf 8781496952580097933360) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 92919001325703) (lf 3391803) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 9150620974244193681436) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325167) (lf 1112485875721568288) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007368016167084) (lf 8707556835206096961550) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34637904994319) (lf 9372080992216517935150) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 15571058739) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 8707655917696434176020) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230805) (lf 138550008840236) (lf 121506572230805) (lf 121506572230805)) (node (lf 101716973625493) (lf 135800021213210) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218709) (lf 720660611901685786) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768237) (lf 1044931881311010848) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123705863954589) (lf 9371783742546483036184) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738222026797) (lf 720654009127665678) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081112293) (lf 6493920523659648335884) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224686305) (lf 9445804919216218685488) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 95118293049477) (lf 3342661) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560118009301034123400) (lf 8412670147600688250910) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691323553) (lf 1112519960582537248) (lf 106115691323553) (lf 106115691323553)) (node (lf 140203907735787) (lf 990888684574605326) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452239) (lf 9150666026733141884986) (lf 16040452239) (lf 16040452239)) (node (lf 134154714497172) (lf 1153043562411065438) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980582645) (lf 1062977065341255700) (lf 16980582645) (lf 16980582645))) (node (node (lf 8117414157133615939732) (lf 138550948364346) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515699) (lf 84671523119130) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 1062937482117349408) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9335178535360133824700) (lf 1062977066146562080) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15235063971) (lf 7895918118056491204636) (lf 15235063971) (lf 15235063971)) (node (lf 68723570810925) (lf 1112518859862933518) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911075) (lf 1044923083875680268) (lf 16040911075) (lf 16040911075)) (node (lf 3195149) (lf 1153043565162528862) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 9371720694350722990108) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557073053) (lf 1062947928283119636) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040960235) (lf 8781496932788888633356) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3195245) (lf 10403094675) (lf 10403094675)) (node (lf 59926672416781) (lf 9372062974519473537064) (lf 59926672416781) (lf 59926672416781)) (node (lf 1753222) (lf 1112492473865175088) (lf 1753222) (lf 1753222)) (node (lf 16175194345) (lf 1071984264193359886) (lf 16175194345) (lf 16175194345))) (node (node (lf 102815008792731) (lf 139648446742556) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030849709) (lf 9372062987713613070400) (lf 132503030849709) (lf 132503030849709)) (node (lf 991317) (lf 999876092217769996) (lf 991317) (lf 991317)) (node (lf 136905641238713) (lf 8707655920994969059354) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122608365609119) (lf 136354475212896) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543129) (lf 135804585312350) (lf 4362543129) (lf 4362543129)) (node (lf 8657838113) (lf 1062952875280138300) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841393) (lf 1071977668599988260) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 11745419399) (lf 9371810766343270563868) (lf 11745419399) (lf 11745419399)) (node (lf 4228341791) (lf 120958292803610) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314407980) (lf 5682263785514463297550) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 117108257235091) (lf 3539315) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390243469) (lf 9298113870836938735660) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 120958896988220) (lf 14832738445) (lf 14832738445)) (node (lf 1007667) (lf 1044923084412551188) (lf 1007667) (lf 1007667))) (node (node (lf 33537051025421) (lf 116559507521576) (lf 33537051025421) (lf 33537051025421)) (node (lf 417827) (lf 9298276029010826690656) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 1152999579060273166) (lf 14832853203) (lf 14832853203)) (node (lf 17114816731) (lf 8781713113267584204826) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749209) (lf 7822122132363240767512) (lf 35736342749209) (lf 35736342749209)) (node (lf 94905178124558541550665754) (lf 806241099718197260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772459235) (lf 1153051256106778732) (lf 15772459235) (lf 15772459235)) (node (lf 116061638510494949099438144) (lf 1062970470150537264) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 92368171745412) (lf 3309885) (lf 92368171745412) (lf 92368171745412)) (node (lf 101716705222821) (lf 9372026939125384740892) (lf 101716705222821) (lf 101716705222821)) (node (lf 70922862583857) (lf 120957016891424) (lf 70922862583857) (lf 70922862583857)) (node (lf 9298240007367613317292) (lf 6936696425724523053070) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893319) (lf 3383707) (lf 10268893319) (lf 10268893319)) (node (lf 11142328850567662002214) (lf 9297996781644673400884) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 129757136912435) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8191201126827155750932) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 116559910174766) (lf 88521223348365) (lf 88521223348365)) (node (lf 134702859460757) (lf 135805658841139) (lf 134702859460757) (lf 134702859460757)) (node (lf 9298167940976811344076) (lf 120956614934554) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719069) (lf 990895282852429856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 106113677893785) (lf 7896161310237346398232) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504349) (lf 806234502782550030) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008067021611234) (lf 5903651734897633214476) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141303956119745) (lf 1071977670210601020) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 112161730035853) (lf 3293515) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550774947) (lf 9371954882630858309662) (lf 12550774947) (lf 12550774947)) (node (lf 106115557171361) (lf 806241101328810020) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411994799) (lf 8781442890692871716878) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715094446217) (lf 136349643374616) (lf 101715094446217) (lf 101715094446217)) (node (lf 1450033) (lf 9372062984415078187066) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 130857454428270) (lf 14967038163) (lf 14967038163)) (node (lf 16980549861) (lf 9445804903823055896596) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 2023609) (lf 87970058002464) (lf 2023609) (lf 2023609)) (node (lf 123710025195735) (lf 846766899026427940) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023726687) (lf 9445795903220870905888) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1351717) (lf 7822176177757792567324) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899919622172) (lf 1152999578523328526) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108608659625) (lf 6493992581253686394892) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326221) (lf 1071986468451106924) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1409392645) (lf 3211553) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 7084360458003596869660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971885) (lf 1112519959777230868) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040943843) (lf 1062970467734618124) (lf 16040943843) (lf 16040943843))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59927477723149) (lf 7822230229749414133804) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 999895880608145456) (lf 745551) (lf 745551)) (node (lf 16175194289) (lf 9445804900524521013262) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073901723) (lf 98966650126366) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751766697) (lf 9150593983432754987092) (lf 106114751766697) (lf 106114751766697)) (node (lf 794649) (lf 1152998479548645388) (lf 794649) (lf 794649)) (node (lf 1153058410315284664) (lf 8191201130125690634266) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 138553766936676) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416622761) (lf 129754385678444) (lf 12416622761) (lf 12416622761)) (node (lf 17248821471) (lf 15571058824) (lf 17248821471) (lf 17248821471)) (node (lf 70927023808609) (lf 9445732855025110859812) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 9298113862040845713436) (lf 1384489) (lf 1384489)) (node (lf 12953575611) (lf 1062947928685772826) (lf 12953575611) (lf 12953575611)) (node (lf 132507057873069) (lf 8191020979543525720078) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190661) (lf 3424633) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915460010125) (lf 9371972904725949218860) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731087) (lf 127555965780019) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 6493992585651732906004) (lf 2007267) (lf 2007267))) (node (node (lf 33537050976269) (lf 102266124582956) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466531) (lf 9372063007504822370404) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 792714907404861460) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 6936714450018637217824) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293657) (lf 9371648634557661675544) (lf 53330676293657) (lf 53330676293657)) (node (lf 16845873339) (lf 999897532962947084) (lf 16845873339) (lf 16845873339)) (node (lf 1053968771944571042) (lf 6493893502061884063756) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304358969569) (lf 8707863098672456384560) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 106507) (lf 3408193) (lf 106507) (lf 106507)) (node (lf 128105521160357) (lf 7822176178857304195102) (lf 128105521160357) (lf 128105521160357)) (node (lf 70922862567457) (lf 999887084515123232) (lf 70922862567457) (lf 70922862567457)) (node (lf 69826572574767) (lf 8707583856803861233678) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 3539327) (lf 10671546503) (lf 10671546503)) (node (lf 16040468655) (lf 9298023806540972556346) (lf 16040468655) (lf 16040468655)) (node (lf 696403) (lf 130856648556595) (lf 696403) (lf 696403)) (node (lf 8121131109) (lf 999920073488187412) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506840682637) (lf 105565196386356) (lf 121506840682637) (lf 121506840682637)) (node (lf 9002857885867424759956) (lf 98415821258766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9298154428528259072156) (lf 1071941382837223450) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527069) (lf 999920074293493792) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 864779649745649816) (lf 8265105198911463276568) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723570860061) (lf 846775145766289422) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008066820260004) (lf 1044919785340747788) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506746634698944) (lf 1062977068025610300) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9961593097067773902854) (lf 3162463) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15772115107) (lf 9298239963929923944478) (lf 15772115107) (lf 15772115107)) (node (lf 141300197695649) (lf 120958292885540) (lf 141300197695649) (lf 141300197695649)) (node (lf 1144046262788374702) (lf 1044938477172916238) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 828750302635278484) (lf 94568469331996) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 62125695688745) (lf 9150539929242110165056) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272597) (lf 1071986465699643500) (lf 6510272597) (lf 6510272597)) (node (lf 16443547829) (lf 1044923084815204378) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121423) (lf 139650862661696) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564839) (lf 90169081258020) (lf 1564839) (lf 1564839)) (node (lf 123710025162911) (lf 1062939681140604964) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457101795695841518534718) (lf 8191147092427720228900) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88253503491431971867082756) (lf 9297915703657241051164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187757) (lf 720657312225951764) (lf 106115557187757) (lf 106115557187757)) (node (lf 136905372803301) (lf 8707601870102859120652) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260687) (lf 1071984269562069086) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286727) (lf 3227925) (lf 1071986469256413292) (lf 286727)) (node (lf 99517413499043) (lf 7084324429206577840156) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021045) (lf 846758097833058324) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150666052579048063144) (lf 8707655913298387664908) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11678113926) (lf 3514795) (lf 11678113926) (lf 11678113926)) (node (lf 128655344124066) (lf 9150422822457658785832) (lf 128655344124066) (lf 128655344124066)) (node (lf 9445602264933595480224) (lf 135805256630308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856946225) (lf 1071977667123593230) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 32437673631771) (lf 116558702215196) (lf 32437673631771) (lf 32437673631771)) (node (lf 11215908654132681343016) (lf 9298167925027583557696) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272537) (lf 666609719791747084) (lf 6510272537) (lf 6510272537)) (node (lf 2040055) (lf 990882088310046746) (lf 2040055) (lf 2040055))) (node (node (lf 88521357615255) (lf 136353669906516) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023575) (lf 14765064243) (lf 2023575) (lf 2023575)) (node (lf 1008928926708973726) (lf 127555161096240) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099734106334) (lf 990895283120865316) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 303109) (lf 3260709) (lf 303109) (lf 303109)) (node (lf 6912548903) (lf 8855274910680699322396) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808194401632412) (lf 806234503587856410) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1941613) (lf 8781650055176219508748) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 3309935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 8412580083304722071596) (lf 12684992677) (lf 12684992677)) (node (lf 1925325) (lf 1071953475719815216) (lf 1925325) (lf 1925325)) (node (lf 16175177905) (lf 1044919785877618708) (lf 16175177905) (lf 16175177905))) (node (node (lf 981886983952621714) (lf 123155906297886) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1080961229026328744) (lf 9372026969911710318676) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6376087635) (lf 792711608869978126) (lf 6376087635) (lf 6376087635)) (node (lf 8389615675) (lf 1062970468674142234) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191075032088930599054) (lf 138555109113976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711688377) (lf 140749501956224) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474209) (lf 1062971566977810526) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590881) (lf 8191201142220318539824) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1171591) (lf 3473719) (lf 1171591) (lf 1171591)) (node (lf 1333096279248805926) (lf 9371954881531346681884) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 12819325087) (lf 738678307805233184) (lf 12819325087) (lf 12819325087)) (node (lf 139104127590605) (lf 6493947546356924235790) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 16107962572) (lf 1153057306910392380) (lf 16107962572) (lf 16107962572)) (node (lf 2023635) (lf 990888684977258516) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682651) (lf 125355869110316) (lf 121506840682651) (lf 121506840682651)) (node (lf 93091568025198314593337364) (lf 9372081032898448162936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890978005) (lf 1062930885047582740) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227619388) (lf 6936768493214165762080) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10625756967207516225560) (lf 8412490000317058220056) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9224227824150620029082) (lf 1153019920293822476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132963) (lf 8781289767206029213708) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224751857) (lf 1153049059767877680) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1206988890263601156) (lf 3227973) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128105521160329) (lf 8412490003615593103390) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115691421873) (lf 1112518861070893088) (lf 106115691421873) (lf 106115691421873)) (node (lf 110621361578709332567638062) (lf 1044925283033186318) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214797333) (lf 94568200896536) (lf 2214797333) (lf 2214797333)) (node (lf 16040452263) (lf 9298185936127558189114) (lf 16040452263) (lf 16040452263)) (node (lf 134155184283858) (lf 135805257105502) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566517) (lf 1044957169273520148) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730829) (lf 125356808634426) (lf 121508719730829) (lf 121508719730829)) (node (lf 417831) (lf 135799619256340) (lf 417831) (lf 417831)) (node (lf 69825498701855) (lf 120957017587744) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 1044957170078826528) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6644080675) (lf 9372026936926361485336) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311917) (lf 127555362471950) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257891) (lf 6936696424625011425292) (lf 15638257891) (lf 15638257891)) (node (lf 3416479) (lf 127558248792158) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 8855211860285916020764) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 999880487445356564) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925227) (lf 8191201122429109239820) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (node (lf 59926672416805) (lf 9298113868637915480104) (lf 59926672416805) (lf 59926672416805)) (node (lf 178127595274244) (lf 1153019921904435236) (lf 178127595274244) (lf 178127595274244)) (node (lf 13577380161132323242032) (lf 8781650056275731136526) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 85232590957988797898440714) (lf 131951865233436) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11216124835161333661736) (lf 9298239982621621616704) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 794709) (lf 792710509358350348) (lf 794709) (lf 794709)) (node (lf 2039929) (lf 990888685379911706) (lf 2039929) (lf 2039929))) (node (node (lf 88521357582479) (lf 136353804124246) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825639465) (lf 122054918258739) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 120958896635964) (lf 8657838175) (lf 8657838175)) (node (lf 9408965512754617893054) (lf 999920074561929252) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3457321) (lf 10000375941) (lf 10000375941)) (node (lf 15503532199) (lf 8412580074508629049372) (lf 15503532199) (lf 15503532199)) (node (lf 4362592315) (lf 846761396367941658) (lf 4362592315) (lf 4362592315)) (node (lf 68726792429613) (lf 8781713105571002810380) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371656237060) (lf 3359091) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 15906349229) (lf 9371810775139363586092) (lf 15906349229) (lf 15906349229)) (node (lf 1941709) (lf 1153019922709741616) (lf 1941709) (lf 1941709)) (node (lf 9445818464107210014896) (lf 6493974571253223391252) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 33537319477275) (lf 138549069316126) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466419) (lf 9150593984532266614870) (lf 1466419) (lf 1466419)) (node (lf 8255135771) (lf 127552879394830) (lf 8255135771) (lf 8255135771)) (node (lf 16980599003) (lf 8781650062872800903194) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140077751713934) (lf 6420169582758764707864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 806232303625043980) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 130857454076014) (lf 7181492323) (lf 7181492323)) (node (lf 70926621089857) (lf 9445579739234849751088) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 92919001325701) (lf 3440955) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 9298194926834138529820) (lf 97318121824393) (lf 97318121824393)) (node (lf 17114325151) (lf 846764694902824992) (lf 17114325151) (lf 17114325151)) (node (lf 8855504637150434525356) (lf 9445426598155821203470) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957885309060) (lf 3473789) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61026184060943) (lf 7084387492795500675124) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698586323) (lf 15571058867) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 8781442893991406600212) (lf 2056371) (lf 2056371))) (node (node (lf 103914386186381) (lf 139649520484396) (lf 103914386186381) (lf 103914386186381)) (node (lf 134702591025317) (lf 135800423866400) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890928797) (lf 738675010411200538) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180221) (lf 8707655924293503942688) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677910169) (lf 7822284261949826400280) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026781) (lf 806232303759261710) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307766132901) (lf 990873291277369356) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224686273) (lf 999920076172542012) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 94568470126724) (lf 3162443) (lf 94568470126724) (lf 94568470126724)) (node (lf 11745468579) (lf 9150539910550412492830) (lf 11745468579) (lf 11745468579)) (node (lf 141300197744817) (lf 1153009474127421472) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507192058031) (lf 8191147080333092323342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520954929289) (lf 117657945423896) (lf 88520954929289) (lf 88520954929289)) (node (lf 131403384938639) (lf 9298239979323086733370) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 1153057309192093790) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 1071984264596013076) (lf 16712114405) (lf 16712114405))) (node (node (lf 8117414157133615939724) (lf 139650460008506) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 135800021909530) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 1071944681372106784) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872510601273245884) (lf 1071984265401319456) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368227) (lf 8264852999531353325596) (lf 1368227) (lf 1368227)) (node (lf 95507501207548606221221916) (lf 1071955127135223822) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040911015) (lf 8707583855704349605900) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 129757943136364) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 6862972507520915324956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 1112518860265586708) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906726115) (lf 9445579719443640451084) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 33538124849165) (lf 8412499018511429255212) (lf 33538124849165) (lf 33538124849165)) (node (lf 1884294) (lf 120958090633264) (lf 1884294) (lf 1884294)) (node (lf 132507192074417) (lf 1153049057486176270) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194837147) (lf 92369580261406) (lf 120407194837147) (lf 120407194837147)) (node (lf 106114751783081) (lf 9372081002112122585152) (lf 106114751783081) (lf 106114751783081)) (node (lf 696345) (lf 127552745177100) (lf 696345) (lf 696345)) (node (lf 141303956185273) (lf 8781442897289941483546) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87421577519247) (lf 138553498501216) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120705081) (lf 15570370611) (lf 8120705081) (lf 8120705081)) (node (lf 15101321437) (lf 1071960074534895676) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841377) (lf 1153042461892804644) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1543626759) (lf 3309873) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 8412670146501176623132) (lf 15503581351) (lf 15503581351)) (node (lf 8523341883) (lf 135804451242010) (lf 8523341883) (lf 8523341883)) (node (lf 13429788191944845590572) (lf 5903624714399380570126) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (node (lf 130304007577765) (lf 9371900847131911159852) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 135804451520572) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 8707583860102396117012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 138549740404776) (lf 18143888187405) (lf 18143888187405)) (node (lf 417811) (lf 9372063005305799114848) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 693635715602530324) (lf 16846135515) (lf 16846135515)) (node (lf 17114816699) (lf 9445795899922336022554) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 7895909108658213191704) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819341499) (lf 846775145632071692) (lf 12819341499) (lf 12819341499)) (node (lf 15369789603) (lf 1153052355618406510) (lf 15369789603) (lf 15369789603)) (node (lf 116061638501487749844697152) (lf 1071977669405294640) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 756688309476966532) (lf 3326269) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121808009) (lf 9298275991627431346204) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738222010401) (lf 120958292852768) (lf 35738222010401) (lf 35738222010401)) (node (lf 1957999) (lf 990879888481452046) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3408255) (lf 14429659287) (lf 14429659287)) (node (lf 11879702695) (lf 9298023803242437673012) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 129757137494124) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 8707709960891962720276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914654638229) (lf 123156980039726) (lf 103914654638229) (lf 103914654638229)) (node (lf 134702322458773) (lf 98415687041036) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265136760400524181660) (lf 999883788799164442) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224653533) (lf 8191201133424225517600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863938201) (lf 8265096191712208519192) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860085) (lf 792711603165724686) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 6051225687487578062860) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141303419248833) (lf 1153042463503417404) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15772115117) (lf 9150611968144450551838) (lf 15772115117) (lf 15772115117)) (node (lf 106115557105825) (lf 846766893926080548) (lf 106115557105825) (lf 106115557105825)) (node (lf 140203773452463) (lf 9445525677347623534606) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349897) (lf 139648178307096) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416622125) (lf 9372080998813587701818) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134423) (lf 140753058660403) (lf 14430134423) (lf 14430134423)) (node (lf 16980549845) (lf 6051252716781923729434) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454287) (lf 131954281152576) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564851) (lf 135800424562720) (lf 1564851) (lf 1564851)) (node (lf 140202833862875) (lf 120957286023204) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023595583) (lf 9445804910420125663264) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 55528357437477) (lf 8486258964412544385052) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714816837451367415836) (lf 1153057303823384590) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136905372803303) (lf 6936714439023520940044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162383) (lf 1153051261743923308) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 2483134469) (lf 3244321) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 7084387479601361141788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905906333) (lf 1153002877057654804) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846282987) (lf 1071977666989375500) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 8412526040109193527340) (lf 11879686309) (lf 11879686309)) (node (lf 876623) (lf 1112511165563125808) (lf 876623) (lf 876623)) (node (lf 141303419347177) (lf 6493947549655459119124) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 837756402579759250) (lf 102265185058846) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132504104607917) (lf 8855464092651374805076) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967193) (lf 666610819303374862) (lf 8120967193) (lf 8120967193)) (node (lf 1121531563521933496) (lf 1044938477978222618) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365592731) (lf 139653278580836) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622745) (lf 135805524836460) (lf 12416622745) (lf 12416622745)) (node (lf 15101321377) (lf 129757137141868) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808577) (lf 1062977066414997540) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 8265105201110486532124) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575599) (lf 1112518860668239898) (lf 12953575599) (lf 12953575599)) (node (lf 139104127639781) (lf 1044916486940033038) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117108257235077) (lf 3449251) (lf 117108257235077) (lf 117108257235077)) (node (lf 130304812884133) (lf 9298239971626505338924) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079629) (lf 127555966754876) (lf 16175079629) (lf 16175079629)) (node (lf 2007251) (lf 990882087907393556) (lf 2007251) (lf 2007251))) (node (node (lf 10478020867438799962132) (lf 105564659515436) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1466515) (lf 9372081023002843512934) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 846758102933405716) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 990882088712699936) (lf 2072701) (lf 2072701))) (node (node (lf 10625612834976808796184) (lf 7822131139562495524888) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 138001394393243) (lf 127555362455564) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 990869992742436876) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 8781650074967428808752) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 122891) (lf 3440961) (lf 122891) (lf 122891)) (node (lf 128104447385737) (lf 8264898036627138740254) (lf 128104447385737) (lf 128104447385737)) (node (lf 35737953509409) (lf 127554086658080) (lf 35737953509409) (lf 35737953509409)) (node (lf 69826438291503) (lf 8781370833098833657870) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3277185) (lf 14429708439) (lf 14429708439)) (node (lf 97318524477583) (lf 8855392020763685584954) (lf 97318524477583) (lf 97318524477583)) (node (lf 958549) (lf 130856649121902) (lf 958549) (lf 958549)) (node (lf 8121131093) (lf 127558113984532) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719763613) (lf 116560312827956) (lf 121508719763613) (lf 121508719763613)) (node (lf 9002839869819446395028) (lf 135799216603150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298167940976408625308) (lf 1153006176130039834) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664527037) (lf 127558114082848) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008894837821505688) (lf 9150548914451132366872) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221977645) (lf 120955808931854) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008067021611172) (lf 8707556834106585333772) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9482770504547611443392) (lf 1071984267280367676) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9961593105863866925062) (lf 3211615) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 102266259734690) (lf 9372080983420424912926) (lf 102266259734690) (lf 102266259734690)) (node (lf 141300197630113) (lf 120957285883940) (lf 141300197630113) (lf 141300197630113)) (node (lf 1144046262788341934) (lf 9445579720543152078862) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 828746454143238280) (lf 95667980976156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 62126769446959) (lf 9298113881832055013440) (lf 62126769446959) (lf 62126769446959)) (node (lf 712789) (lf 1112519965682810988) (lf 712789) (lf 712789)) (node (lf 16443416757) (lf 8707583863400931000346) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165839) (lf 117661971955796) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564823) (lf 96766150467632) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 1153011673688178724) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 1044931881579446308) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274378863047984037892) (lf 9371702679952213475356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187741) (lf 738671706172063764) (lf 106115557187741) (lf 106115557187741)) (node (lf 132506789388457) (lf 6936768482219049484300) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293455) (lf 1153049062854885470) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p30635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466e1748388a333167c2645197807600ac02851758ab6155c39886f722e946262209189035946562438904878f0cec22383c6a327464c09d812f1bb5464e6f481351df546462ce90c4a31f25f44ba879d12f1463619d83c6a3170bb43108280a3130dcc24051878e863a2230fc61f095546161a080caa30720840df518188b20c2a8bfc6250dad45f613b84aaa2f70aa48bcc1eb050920e642c8838a2ef1afc3b350dd84b643728a8c01504354486176862122a1225644a88c5224145d62719173a2b61b5a8b8c1bf0a3a07128b7c595038945b606990d6a21706748854805918a20128b5c37f090141c60699070a2d31fc48b3c8210391459607380a6a2c71a54260515f8fda231440e915ea2c302b4403c8b7100d457e0df851d22a545760f5821ca2b7188c25551598c4a455e31186d6a2ab1aa4260461f8c3e187436b515388b207128a8c287002a022a8a7c47d07121c5c3f0514d8616071416381750115452e0f98286a2931e142c45147805a03dc12d805aa28b1a642645143895a45062d284c2a27f1a643bf867ca27b1bb43b651238062448a89dc533223944e60f5827ea26f07ac10b51358b3a1302899c59f098544c60078124a25f16440e2512d89520a1a895c2a920e9446e01881eb223544a629f8126a24f00ec0434853914a214a3fac8590fe9449600a8086a2470aa403b4821914a2082890c835061543e614390f90505447e310867c911f223c45f88d8a23b1884255511b8552085a88cc5330b11445e17691158c4241fa889c6f70ecd444604a876ea21f00ec042510d8c420a1a885c095221314fc0905107894a441638687090b09440e0f58018a2030de436985f0a1ff096c02b47158e2a1b5a87ec3bb024543ee09690d9011e42b2409c8a5102543e60f582c4a1ef07ac14350f58082125a879c4a70d2617a433c50f1854e43be0f5821aa1db43a4033447d88e211f41c450eb867e0cf400c50e9a03e18d2873c0e5037a015c11e830ea1cb1cfc31a50e385da021a41bc883106d438680a8496a1bf099c86ec0f500ad436e2599052a1b3017400e813700c9435e02a8053075203f286ac18f03220e22869c01d00d6434680f86329137220c44d50cf87520402866c4a90b0d19b633684aaa197036c27d508f8e121124847478b8e121e2a864c7230e061e5432e8778a18f0ce405c839f06b9431634c84c6a1870dcc1b781ae90ef21dc25150c18886120a390c7070e4142fe26d8554a17b1fe485dc8c5112940fe383903ea12342441a350b9875a40fa1dac333020e0ed285bc333076942d61b9836f0349234e46a88d2a16714ac0c0810aa1630dfc24450afa152019a432c8c510c942b608590ab901a1faa854c7f510b221b2853c383034920fe45f883e9097235442550a5825a3aaa851c5c70dad180638386010e35190e37a86430ec9180e38383ab0dda180c38d50a1889a19ea84fc6f906bd0d1e1988346a13b1c243958786915b0ce4209839b0df20d723f3c7e7109a0eca417c8ad105d1916322876aa137217c45ec8bf11790d867bf8f89052237ea0d5c33906c1069e0d3837f035542660e090978fda231440e50958df21da2849cf251c3604b47af4891915a2242457c7070de60e8438d47e98fd222bc35b509190ba20f6465883ca11f1cdc3c5482d917e20b2455c8ad115542363678388a1171bf41af50898e1211343c5878d0d9e0b841c45087825a3ac22d6c7050b5a178a1adc33906b50d7e19c835ea10b10cc39383b386660eca445c88b11aa20aa841c72b0f11420630d907f83d60a0283ec1e90475202643488a51011419626684ec8edf14e4090435986720d623b5c76f0d761daa541c39707222a0a2efc70d01ae133427d45d98e0e41922ddc70b046616ec2f8448b8bb21af42ef410389c238ea07dc10306e603ea243c48b06de121a83dcb0d16821e645a15079831a41de04a8120a0eb00c480e415582aa41ce0178070a0e30e940e78100a0df0b0425b803100e541b644b8867916e219a835c4b5005e058c03850698e0e0eac39049db93b60dfc3c644f187460ea40f144e989d21afc27849e18d761b3427349df856a01ca4eec0d70201276e38484fb0d9a1e1a27ec9dd13b6277c27e89e0a0cf0eb43905065875a1c7a4eec9d513ba14044eb49d58a0a14444ea5063846e16cc2f850618dde1c6282fc01f051a019c82ec30920b71fb44628834a0b30214043805500a6037c22583a92029415e16e867aa0ab0e6c24250538c3612aa828c2b10c9d413e35384c6a09b08044358829910620a21dcc3b90316047a825c2cf00fd41260e684c2a08f14fc25541ff803e07fc033504584fa12aa821c6950989019e02e8066a0831a84327503f8dda1c7203fc05f00fd40f6151901ca0770b6c043503984ca015281bc3ab04d140d602a805320670ea41355031874a1222817c6870c6540b612b8054a05717a424b502984be0152813c4af0d221312812c7eb0fef230c3fb502381de0e22406c8c31019408640788c50ff1407e44d88830fe54076258807283ff07fc80dc7ef104b22dc4125019894e130a80bc6e50e8d02de05880b700314056385822f0711404e2248737078d40461d281d501f9403e11785f083f70e3419881fb07be0d12131c0d709f509461318251071127261c683cb08c5080e101820d00310e561c683951391) (ReplayFast.packedGroup 6 0x111c09252c3857601ca960c17503814afe31284aaa57b05dc25e80810cca4aee45387fea2db45b402952b9854601ca95bc5c5205d4ad6259864ea5670e2407a9196a05f1844817503b807640ea133c25304cd4ac62f08660a55f1fb486c52ad8fe24aae0108064a55314cc86d52a7811e4a9600e929fa53e436216fc08505be021a951c39f06b94a8600b808d043a0d04052529f8fde201c8b2529d89c6185a918c1eb2461466e172919aa53706840d1838885bf112c16f5299829a4a5e04a8124a52b186c91452938a661552948c08d001203341a082008413082400c528f86de06a2946c179251714ac08551b7808601141c4419b833646da944c0f523894a1e29c90daa50b143c28b81c0a50705d403e528182fe164493fd277038249f641087fca2cb13848b2527b80960e2293bc4bb24ed49e604780a6a4ef05fc03e52758d46193a939c07d204a01928eac1eb23a949c6259875d09ca1572937c39f020149b63109046a4d70a04142822b24d311141795265896e4992933c4b7058200c403b5265856201da931c4b7057601d2930c28d00cd497e30782868b7b07cc2de52358de648d292ec1811149496e1d1826aa4b312ec0c08080a4af02540629255840a0062929c0c50dfe031a928c193221d493e1ce835aa49b1fe43f680668c2f186430b86d6a497031406392498dfe0d6a923c6fd035549160478131110d490e0f985daa483085c10d85d306b948fe3ab8650a47b1fd443b523b8c3212aa91cc2ed050d21be437887ea46f0a94327523587421c72919c09709b1472630a84aa819f47241ae40c9819e003c06452318556086a917c5370a724632916c28900cd48ae2a086d6a45312cc325875d236a12aa913c18923c5489609891f2a4470aac3275221856201ca90fc1f9015948763f6806aa4371d4c36b521989661d5c32552178f1e1f7290ac7eb00d5484e3f087df24231cac3c7520f88921cdc3c750a38b9a428a448c5b30be10dae448836aa41b02140218388a417133427d44a39026128a904c2db2101408e07b9022a40f21b43fa8064a40b1fac03252038d46173c3275201888a46328ffc6f70ed143ce3bf90f2a3fb00c415a806ea3f7010402951f98e760f1a8fbc38923eb036406e8018a3e7023c08551f18e7e18da8f7c6d10bb947b62f48492a3d7010400c51e78062479a8f4d1c500a1479e154806ea3cb0a8c03746098bd21822843c1ed210d478e0a09076a3c309940788058a3bf0994195485d8bc2125a426c84d10b947760f48018a3af1df41d988dd90a223728bac03323ad44864538664a1f7010402a50df811e043a33dc6210bd219ea869c52b114942ce14a89d4a15b03ac0798388a10f17242f285bca0b3011c87149db808e022a4eac02100cd27260c0888711c3001403e48df8c220b3c33348d585120cb2465c0472055093e127826107112326270848e918b011c04248c38082474a446c88d11121d1a45fc3af224122de19d9174916b00ec82c48b380c243ea458c05d21a5229600e90ac913f00ac86f488780c242ca438c131210d1c4638489da8a3f147c4ea45e38e0a178a1d8c33307611c0638087108ef71c0c3bd477d8e061df23bcc7030ef10446030811082130184084410f80c2043a086c0610219042e030810a8103017c040434586620d1203dc05f00f5020e02f808280fb017c03e4861885e2722032c05d00c901a602e806880d70174035485190c2214240bc861102d216645f8870908722fc421485790b2215a40ac8591029200642c880090df23144374531910e14c2444c8cb11912136465884c9063235441848839106238242ac88310a921f645288de90f3229443c45b1916e16c2005c8b70015211646188448fc7230c3f1487b9186227a43ac8c310f91ade45a86b690e722cc35b487191621ada2d8c8890b6114c643d8530894721cc251486f90e2128a423c8750945211643784a286d7211c1b54843908a0daa3f2c84306d5002e3f2800a8fc71f8c00550b98e0e42e2864c4392191432e26a90caa1071c24841460187561802541c3991505419e3839066a0c31c1c83050638e16418a3c3c7090f0d0e561cb83948f1f1c243c747898e121e2238fc7070e3d1c6e383871a8e331c1c38c478d8e121e3204ec33f01391c76383871c86bb0ce41ae41fb8dd207ea807c70b201d17c638585f084c71c3413144fb8e1a13ea880c6c92201180e3e38602a1030aac84051db808e40ea451c8a31103229444050ad80ba04c404790ad00d509d600b8275024940b6016902ca3b30a7c83f51d7871203cc1a680c4a3ab0a7c10d51b58a6e46d2854d0a9091d474e0169102a3a303c48e7c02b00a50b7e16f8388914f220c45351cd853e08628e5c7750ccd4726019821aa38f1cc414251c5807a00fc1c451c3896a05748e0c02900e146fe0a3876e80b7099402cc059001a016a8dec4ad2377168c263422184ba0e2210cc22100220862177c04505de021a8dcc4cf0a8946de0cb8388a36b14d436b426784ce0e22424c36b10c2212289ec7dd227a1f7a407c8c5101d452e311914aa35314fc0ce91a8a36738347aa812d1e351fb646287eca36332d465b8388a35f12c426251ad8b2e130a809c33b202546ae2998556a35304848d3c0130109469670c81351e45468e39a878aa34316a4264519fa0b60c2a8cec5bf0439)) (q (ReplayFast.packedGroup 6 0x348a853f1802a16ec24b53ef805a47529f6c02920794fae13f801702494fa68478680a7cf00a480e53e5a0ba01a29f1c177038a207440d880f0fee020403d849d0217001408553e18132061c09053df86a2085a9eec24b03d2085a9edc2bf0c364efa9ecc5d30b961b5a9ebc39f018203fa9eac2270b594f4e1dd8282a7a31a849e7c4af09894f3625787630b4a057c329855b0ba6172c8da53cb855645e29e4d3c906de0b64222826b05560a129e4c24f05e54f1e10d821903da0d4c36b53c5896e0b0c03a53c3807645b488749df8962277a9e0c029055a40729dfc1eb07760a1231dc4b3095218ec2ae48b59dc6450c45a53bd852a019a9cdc46127354eee8da85549837127c14d8632916b352475c8ee3095a306c60e8041092e12549dd910f098622d404384c50896037c2cb85a3005208dc1c481a909f63bd46e985390da212ac2f886a10d5617e47788ecf00b20a541398461074a24fa9ddcee3095a390c25d91ad1dd14ee606f84faa76f173c32653b58be6418a9d9c4b109854ec60208053092a035c86b53af853642bc96853ad895e167435284c08327064c46253aba1560192239c47304aa0cb29ccc4b1238149ee024927a9f574e647d552f982a24be29d4c7750cc14e9e57c85150a1e2c12501c3430516280a57ccaf90a362bf29d2c6ab0c194e8e09e81371eb54e8609a89c8a73f20743f692aaa73b07ac10f539988ba4e629cdc59503914e6622d8f4e9f573d6c2308faa93630d0c4d85397825a4aaa517c047092928b6516848d145d12161d28484a72b0dfc1b78100a7272444483850112114e464888511121526d627089b4a71f005c10e538d89c202b29c0c13d00c94dd614b806aa6e7241c246890c932726042468992954713142fc849682bb12d40ae807495370594064457f8a9a1bdc3b244fd8afe0fae227878c817f12d40b38076816b02fc05a801887cb13ec27e43d987ca0fac1ec8ace87c30f841e78a030796281a1e7c3e1079e0f5454d4a99811e00749ba810e87c3281454c83e115452ad69c0937295433e047034a9d95422ad43738a9c95431bac3728aa0a717057c2134aa5a7162ab455083cb15494e2e9c58aa307ae2a6a9c5c3d107c62a62810c0c120414e2606a80d100314e1e8e28018a70b19bc24b42e785ce0bac1c453838eb615629c0c2951f014dfe25290c4a6fb250447385191295272640687f7097627229bdc5c723694de606d8018a6ef0cf40f991b4a6eb204c3f8806aa0431bfc1af4f8ba04237fa7bcc29d05363de27c0cf8b1f560a5c7c04f8b85220a347c55373a6d6384c9b8c28b1bf94dbe6fd85c51c511d563aa86fb0ab14db622584472219235e39193130e8e222446b420d841a09aa9b5c295051e0a4c6fb43918dc20e429b4c84b118d4d9e38587090cf14d9625484a500ee4d8e0088284a6c304d40345021853237d2597c049092d2c7601980c4963714e46ac4b1989f6038424b451f811e04cc289d2592042221a27ec4fd0a3e144c28385031639144e58d8513165d147e28c851f0a1a2c62890c0330192031c19c9120a6bf49646ac535d828a4caa9adc4ad1f214d660ce910ea6af0a54343863491c323840855355808212522afc687059e19922acc559094a157a9a9c2ed1f414d462588070a69f0c2c41a88330fda1fdc033800100f54af616792bca69b04b414a8068a697112c2268588a69312a408e8286a68f0f041e28788a68b03740698052a09312c48248070a067014c02a822b20654d0e78493331e814d0641081c0a67f00a432a533d8eea15c215cc167057201d2874d0e900d54cee8e28054a6730ac499bc61b05094cd60c48084a6670624887533181ea4cbe1a580c4a65b1fcc3ff8067000201f2995c4a7094a0eec994c125264f005c1425325812a4b0e1dd81248cab12dc961464d8c9a129c32a53238cde4c8611b85f08e5f0064875823107111cb6396872f09554c7e1d6810085e3003400a821e83230bc40c88088a63b010481551d98c42476298dc4ad0b4a131a98cc729216d4c5e21e918ca62b011c04353138e461de23ddc7bb089a19c484153118df21cc48c6836f088a42041ad466d8cda1e22987c115078d426e84d8464a61b1a84985c4af09814b7602f81810a564b7403e53098a6612aa983c01f0536019a982c29f03d612a429c853720fe0a1416c918c856b0ad403b482d905a2332981c44f0f1d4c060a88074a5ff155c2af85250e7e4bf642288930c69277e01889dea19b43342c2844f0f1121064178840a58b4b1483b52fb828e4be629c8556a5ef12a42ab52f5805e058c03b52f38a7e052483b52f18e7e156a83cc14120f14bbe254864aa5db05dc03e52eba17618ca974d01f00cd4b9e00e8066836706cc18552e58fee20ca971c5eb07114b863fb8080a5bf14fc0d652cb812a4b2a33ec6150cf94b764008876a59f1bf496752398c4248e2890c0930711211e8908846a5b716fc39f8652a5b31cc48c652d3851e4b4a910c4b724414b4e30892d3256d4b5e0d08084a5ab005414052bf8a7a4afa969c89b108d4b4601385c5091d4a4624784db25214b3e109835aa59b0b3c04052cb84ea006245ac041092e22d424a52b980524ae2825c4bd20954b2625a815100e10e461c88700905b20b412352c78ab6155c37b872d0dad1cde047928c88931cdc2248788a58b) (ReplayFast.packedGroup 6 0x307c1f850a18d061a7c1858c1f88b6307a83cc61b181612cc0108763055e194432985bf0d4e300c7f1d261051a33ee3f98829286933ae30d865099bb097c02c4cc180824742645c4af20a50ee61dd9327023d061e0159079028203c49fa818b030e47440d6434b812a0ee423b8141264a0eec15084a928e60a142108283030e0054008834b0e5d31a6601902d17fd310614d943489ef035c27b93f298330a447f14bc38dfa17525d0c2dd06512d564618c429047428433c47fb805a5152055c05b0d560994a2884c8801744445e183370666002c95587eb101a02ac620810902ee51da055d1111786008402f8337066a002c95587eb0fc600d45d087ef100e337419b80ab028e05346349165183102ae87a8b55066e0cbc1988c8b271a3062005d11117860084411805f066e0cd409480ab183233ec3f1800b0fd61fec033949d1882527c0ba807d097633ac0c68c690276337466084ad0b2e5262a4fc0ab18325274620809502521dbc66e549da2222f0c096947699f704a48888bc316aa0cbc01a8ba121ea33746458c41025a450c6344c8b892a00ac04a85390ede049400c80df088e4fc4119889f071102ae094911117860084411805f066e0cd41988137027a04c466e8c691982310425685a50a72155c2ad84db0ec633eca4c80670fd61fbc3f1880710ce00d405592d117420394645802d00a5526629c855b0ec633ec2ab8b55065e0a6c64593bf0c460eec96384d10249524e2d985f5201d505e04a94168b3714cc2cd8556a7bf00cc9ef5435866a0cc400f8200a2c345843f752cb8d4a1942916c807103d444641193e71741329e0a6911090a71aac26248239046329c429829f1915214e4118ca710a6208c65382a31786007c14483350662524c4118ca705462f0c00f922c90a70a9467d4823a86a0aa464580271045209e2508636904750d41588cfb0552322c14482ad19822e842e2802900be0cdc19983350662080441188270fc6214c01a8cdd238631a422c83ef025204e40978c19188214e49655435a86a2f0aa49c7f3105217141005481866a0cc400f81fca86b0a24a1a8c8b054e0aac6608cfb00424ef43f988551fc651de634914319b93f8e199833102763f8aa1ac01f066a0cc403387f3105208042e28cf327a233ea95bc7c921713f8e22c83ee9fc30a3c95b4faf8a72054c2ae43b9828a0ee27c6c2a1076e0b6413f4edb8c360edc1414e7f800a207440280a6916f12b42cb88b6998b33147f04e17895e366635384c4998b36640208d991cfe01546cc825f1f1a51dc70b94931f5e331476d801d27a23f8c9de87ef1fcb219c7ebc4e125a139fea3b8e17198a3b6ca4c8d99005a3e3427092e70fde219c9e892d11fc5331e2569042998b36646638cc500563f5c73f803b221e449c22594349faf5264a498faf1b3251dc70b8fd70042019c3f988a700824c7424b8fe50bc212f4167949b0d061a84a408664a93712b42625499a9263ebca3b8e171b320a2414a828d1fc63e34a4bc02d04be07ac2e7821aa92b0b3c82f54938d5613142568fd6a9230eb438e486590ca2282289c2cf0a2551dea3b8d98a76300a49d8548f85624f9a827c4af209d52360598018a917152425552b58c364ad29a8c4af056e186c90147478fd2231c3a3517d82a214e4258935100ea003c8be81248e6f04ac39b5279825649e2a44c6f10e31415e310869720ad521e34e84c4a0f314fc83c54858c360a0297cc4b525f147e608e91f8a90712c41518074a90318447f1547f805e01daa3ec597098151ee35584c883a3074402954798a4a447293fc17f24fd51de7f08aa3a8ee12c40208aa2a8ef00a487d5475886e1ca41d988dd0ef151ce04a811ea3bb012c8ee54718b52131aa37c0d701f9476616e91d8a8db1c9c3a351b3826238728c9d193236551ae37f80c1254551a636e946787321c020d7c0df035d519641487f300cd518e425883aa8c31b6c380545f8dce0d1aa2ec6f906b5516e3e583a7207d516605c8168a8af034c0d2545584ae086aa29c6ed0e3151460ed832ca89f11343c6477b8e461deaa26c7472897222445d53af80424eba80dd01b040151263ad855aa88f1ca43bd54458dfe4192a21c39d0dfa083c1af471f8de61c7a421c0370072210aa20c3a106b91c7e1d0871ea87f0e84379835aa87b214c3f8543b8d3a4c6a195c2c7065550e63ac8650a1831d8c32847bf874e1efc86053458896014c02a934522da03d41158388a86f0c2c82d806aa86b01549a28266a86700ac07e5431894a130a2ecc6f10bb150be11b82f2a85b1e040ca8588a0d3419c8348058a85720044425429882a121a972c08125ca0c2aa13c02d0692096c10b439386120e4c18540bf855a02faa12c28b2301508e0b382bca843054403b541f803e4982961c539258550763b086d6a8371dc4a07c533281d43f629c815321f950661c4919b076e09faa0bc3bb023d4c960a59324a82b4eac0875413808e0062a08c34904ba085aa07c5970b114fa69f4910ca81b4b94184540b855a01d215ec031057950260b384b5005e0ab403b41558962055215ec2bd00ed501e115826ca80b13cc2b75403873e0d62340c6210d01500607381c0a7ff00b486e53fd878209fa9fdc0e503914fe62538284a7ef111c1c4417b806e05ec03e53f5812a478c2a0876f27e7494c27380c6a2a3))) (q (q (ReplayFast.packedGroup 6 0xccc1988627004232cc14880670fe61fac42a880d270230cc09a8109021e0fdc1f7852b08b606143a2888910314e060c4910f170d4dfe0a281890773186c1dc4c038c36194a409cc03189604dc4095361894a4cc62548652a44f30a49138c02a63f00846598c9718aa4c661488c19287a019a8bac03306a24e720c5c18b23ba45d2988c3370666008409693ab02114bd604a8126a5bb1bf41ad520d8d761b2c2ed50d5a1aa483296dc70d01be0e22956c423022a10aa1f9c45d07e5490e30d8285105a490a94fc1310211472e25c91caa52b1dd4560526181da465a92ecc7b0b9e333292bc0d301f913de06d84f6a40712ec96e43d98066495a1e7c3d9079d4596295925c953304c454c5161804a459246fc68711bd16862d0942ca1971e94a3050c1853a4d827bcc2951ef142ae0159330a10f169c9bf50798d5a46f2810c2b724053f8e15594969db70abc76d4cf7805a4f72642c437288d308615393be857312d415c4c07880e4c425cbc0d7263d2d4e21b931896a312d497a4891896a508a416c61b279516f631185bc8c3b0e7c81046018c3a421a0fec70d219506d63778600830f061c0da8b96830f06d40c382af0c3607f45aa84b30ec6194c2df85cf16fe0d8c5bc41fd830e0abc30d86a306ce2d520dac187055e186c03c832f03fa06d441684b30ec6194432985bf19420d8c020889116a200b484093cb1186174c2e583bd076e0bcc1c293dd27b246d420284d10ab92d460da882d030e0abc30d87630966194c2df81fd19420d8c64248918966186c19784ab0a6a14dc642908127b219bc386849a905b33340dac187055e186c0da84b30ec61a84328436380423f8a0dac1b506c620b462a41b583fa061c157861b00f230cc1dd93d3050a08c498e82f3036a112c0a5947283fb061c157861b03fa12cc3b186a70ca120b602091d103691f8e4d4897d0f5226aa0fec1fd19990f1616b82d9204507f60c382af0c361a8c0fe8367896643020fec187055e1a8c132836718aa0d8c0fe436788ee0cb21b1c337066604b467b41fd80822d4c1328187055e186c61981b507764f4c015889f012a052ca3982d900ae034c3974187830e0d8c5cb418786c6224483c862706ce0a241558041030e008403387f310aa20a40fe436786c642ac4489079180e008403c83670fc60a4403387f310aa30648a188c303d6420430d84b3065e2d3c1e28c208fc7230c0f590810c3612cc1978c2916a20f1629c83c50132472412593c886cf0d8c30d90ab0966224483c802100be0cdc19a916124c2019c3f587e3006a061e6038c3b030e317a1b1d0ab180e0d8c9438b68819f033c10c4363a156224483c8c070c4e008402f8337066a0cc494f82890556019c3f987eb105221543f18035252a07f61b186b506ce1acc1998335066204ec60c83f707de31cc22e81fd105a1d1294fd4970c3642ac259889120f2301c010805f066e0cd4198916124c2019c3f987eb10521f8c01a9295836a00ac44f927502b203c402b924b047a02540fe8c24a4eb4a1c610526185220a5c639516186660cc409d92ab0fe620a442a8c1918e60a5ca1a92db07ed42ae4489079180e008402f8337066a30cc64b829100ce1fcc3f588550fc6306401a8c55170e061e03c8187036922469e88b97054a4f4444890aaa2230104816489184ae00b484081eb23b20b5c10d889121e942ae5aa8c072156186c259907919f616fc353864e878b00b430d88c303d64f2c04d821b078a4f62855d287184933ee010829719f6019a850c0d3035941e66598c07250e30ba603cc0720f204d48a18cb2a0fb167c8275079866e0ccc95587eb101a043c2928c8a980f0cdc1998c4f180e33de0bb92ab21560422603cc5525561fac4e48c06989f04b409a8c4e99e713844094c5d8a72051c2ad4c118e7e1572409c021066e0cc48b092aa8abf204c95641b58abe06d45aad3d1199906d62579143036a131401083370d4e304462541b5a28643d40108335066206d4930828d0fe61fbc41b8829100e08042df8b550d061a8434886a518be33cc67b82cf183f11841854b558e160cbc5aa8c5f0bce4a525aac021066e04dc8b241b5a28643d438585e1008212542578021066e06d4260859721962d54608c137253d2d568a18b54836b12bc01086830d221a9400581b5188631bc60887f325564e040988c4f27b63082608c2cf097a229c3348775180f4aa462e41b5859e12f40108337066204dc86c87f30fd61fbc41b88a70fee201c3328081014a183c0bb80e5036a0c3411e8057005a12ac29c8c248abf302c5b08c1f17fe157c0208495180e3042634c43f05e5304e1cd8488980f00b412f85cf0d424c3402b860d0b2e168c13183ad0d7e1c725a5c7631f5d157e5b08c1f17fe304c2af8289052a0a746018c0703d6509c7c68b4b065e304446191c504ae00b402b80d1071217ac16b907c8abf2d8460f8c0b0042017c19b833500ce1fcc3f588a70fc600d45ff88c3095a31a487a84950bc2036c26a809d0a724474255800b0c1e12f42af4c418d0e199260fc021183e304c2e2829b28ca310260fcc0b0966008430d9079180e0a5c60f8c03054a519414b8021066a0cc410085bf24ea304260fd079180e0a5c30d8c0b09662d840108333066a0cc493087f3106e20a442a82010b7e304498e800b059e4284325873f0eae) (ReplayFast.packedGroup 6 0x50d629c8126a0bb41749de542da22e35caa11c15f0ab150863128280a82b0e6c1c45029805a40a29fac12d02623ada9f9c4b90661088636b85d104414f7625c92d2a79712e464b53c998420eec0a284a902451c560428013018a0e6c0ee4607869a03222c5c70d0e12162a110c38904421c5430353bf875e43da9ddc42b04e210929dbd46b06ba1be42ac50ff805a03dc87f539d845609aa9c0c43f09054dfe39f85588fcf1a2c3a187b28fcb1f9c3f24b1d802e2c729b2c4e124f122fe0ba88bea63f1f5c2434c2981ce30a298cc977134a4c46221878ca5fb05e42958570a5eb02540d449dd83fa0334063839f13b94b8e0ba810ca5af184431a50ef80620aa4877529782924a5a1a4c1eb054e0d2410f46818e121c2c1768680a533018494c518181ea460294cc52b10de303a946c86b113618e293ac5c51e81497604c8018a46f0ce419e821ca44f00ac0768093018d47ce1be81a8a34f024c58e4cfb84b6092c1c44cb3829604920d0c1a119f632ca8cbc0d3071146061a68b1ca2eb0a4c8c050dd83d64372898c0190126466a071c0ed0126038a5e6c0d91799437615393dea17f05e4656504d82ca155a7aac19b194d32ce93081a8913f227c9718496834300b401d81a1196533ee016803b21ba066a60cc02d04b63062679c2a722e932f61a88a9a996743741c44cad825e454a650c19d234e049a64ec12b23e5325e308868725f9215e42b889c992312d4641c163224531de25a8c6f82a2448a627c0d301321dba625c4b5284130962308593038909360f58c24844309341104c3b8132049a619c151185f14e42ae4c2982720722612c3bb054e09fa60cc34d042d303e0bc852b0add3036030852b09461cda605c2ad0776053c9959365226201da588c7751621300e04a814b16390cc6030833097e314fc97a4be58ba21b5a5f1c5c5051e18ca5efd2c709552f6e0fe88c297af054c0914bd3888212025e6c447023606a25e5c13b03892f2629c929896b711740e24b55807600b4875487190e22d5409b8efa96ab21c47514209842a08225a7c04325ad2d361a8815708ee10aa5a4c4a50952194216fc04505bd21b6385870d008e126a31dc4b30c9a18ec32948139eaa04f4758474584c61b5481146b389c230321fbc0f1232d0d9630d923686c71c2c24d43318a562112197c6a3276d061e19f833b024906160c3832f030a0cc41558bd286630614144802100ce1fcc414832f030e186c257833106c652042df8be516b608f4350860d0c96132495b805886630cbc0c28187054a2f5a197cb552286061419782af06610cbe1b28185065e0fda1b2c18516aa0abc1b283f18b4a413a197c185055e0fc409d832e87ef0a9462543f1854a324219ac61b0c950cc661d874527a232f2197c1850512008403387f310aa12bc19983310c360a9464883f70e7e1acc65086a10c9506164098185030e2f7c2d284af1c2e2f5c19a8bdb05222d2419780210c36019c3f987ef10aa219c1f886530b7e0d8c2478bd309b6174c2e593ba87e30ccc198873f0eae0fc422d8bf0866b204c70b8187030a2f5c5a4832f066a0cc40108bdf09661d8c0af85a50ab6156425484db279a194c5e985bf051a413424748139c2e061c0c28bd7066e0cc40108bcd0e8a2f6c5ef84b30ec6204c5e5812d262201940bc87eb0fde2f8c40688070b2e14cc60780ad0ab605945e44813830e06145e68e1717ae1d145ed8bdf0ec621b4601474580424c6235ac53926490fce0f58368830b0fcc8a18e1707e61ad40c28c968d6b0fcc8a18e17192e1ad42df8cb28d6b385c64b84af066e0ccc01086b50e8a31ec30d84ab0a4a45d46199415186604c46054745a6fe0fca35ac33306620a34601893b080e24f21f9c4af065e0ccc19880210d6a2d341f98c290b7e0d8c61280650fe61fbc42a88671026123c2e985cb09b61d141488c1907de0fdc5a7845b0e7e46d463785a30aa91d162df83630e8930962df8363189e309462185cf18bd30a61f98b4d0d6a12bc199833100424ad43528c2900ca1fcc42a8c2f052230641f7845b18dd30be01080650fd6203419b83330c3612ac2928539021e30ba614c6b5169a313c93a86b5189e2d34612c4af027630bc30d8b7f8a7212aa1f9c6b51c2e00846488c4b02760fcc0324b4d8d6a385c98f481398ee306462143f38fe6215430d86b3095e0ccc198864f0ca61a9439f83f319591ad62578e17004232742df8cf30ec6204c1b1886d16fe173c5a680650fd61fbc4068867091e1ad462f8c0f89b60cdc199928d021e14942ae855502ca165c2708c0e969b12bc2df876306c621b45bf85cb0ba60cbc5a6812d169e30925a6c5cb0ba60cbc5a68c25a36a436a5bfc02118863094096931100ca05e43f78c8310ce165c29990bf091d21b62df83630ec612bc01085391f5e136c247886d0fea4f6c62190d9264a2ffa409c763095e312c4098c29262205d48878b7e902714e47d784db264a204a679cc9d0b7e385c64b8cb386c6497264ecb550ec6300a639c095029600cc1a880cc98774f4462f4c03895e300a40cc54324551d1663b85cf19791ad661285cf18751ace2df8c91194233ec2e78c7286d30a14900828086cb0cdc199802119220d94614813500ca1fac406810f0a564aa464e4365820a14e4913813d19e506160d8818706d20cdc35a83650d66)) (q (ReplayFast.packedGroup 6 0x54268458422aa0f1384758550581a606a294fc08f253d540e3988c07231a1034062541d8eb6527a3a8c75128390cb6093812107fe1024196550182a6313a846c6c3211953fe1d280fca9fb0ea486181dca9f7395c09d8e78a9f3138c04b80c6a9ef359c0968d54a9eb11748b7418b82b2062aa79d2df024953c62708ee0a7474e8c75b813b1dad53be2708982a9db09541248388a7fb0b649fe54eb9fa604ec7b054e988960782a73c3ff024d53963ba8914a9c70e0c1b880fca9c3026c0924e8fa63a3a3aa6fc72f046a0e22970c7eb02ee4b829f5c3bb27d54e2e0ba90fca2af14e40af83bb271604943a88761002e026c8ab8284a9a7186ca6951c7a38e0da2a6ec2a50ca1536e0159227019a0cfc1c443658d4e12bc1b254d98b2e413aa6bc4a90ab953560f78286a9a70eec328875f248546ae2cb91aaa9a304b479354cf8a7e4c928f4c0ed23d153363a686d6a9831d8c2598652a9771b1c273533d897a14ac0c0933c8c771d8c31d5387853e095c01692c327de07ac10b8c190dfa175436286cb0b6a0da4140809505b24e1a944c02b00aa4a2402c54b3875a03f2a3ed2350e3a1bbc10e5415853e0b641935295888e06b2170c2e125294ba62ce84c8a5af1c2c383860aa5870ce419e8216a5470674042529585c60e22784c6b51e11491609b813b1a7d480e16d94c0a3c3054c961511f826e350284fc13b1b1d422681f871d0de21572805c1371d7d3e26256947c9dcb0ce4a0a4ce38a7222da664c2dd223d321e3e4923487f31d0c22e83f88f1b1dc48c7879f0f462652194c3290f1a4c52590c33b067a0a1a3c6c2db06510d2e3a192d6865352c4194878d069650ec7f9434b8f1a0ca4a58834b0d0613242d28ff2869752c4194878d1b62402c1a5911119922c7e2e28fa28f1b52c435584c90b3e1e3435584c90b3e1694a618329069652c40108ff919ca338c7f686111b46016c8f0826521ea076c0eb8ee521f617ac8ef9215001e408c22281251e55209e2e286328653321c8ec8329190e521c844862709161a74264859f0b1a50ec1a594b11f223674020906923a2125427484f3163e3a0c7f38edf09763f5c270886325d22c8443a879b0f4a209c2b64b1f9676145458f4c878652321c8a191111b39321e194834b1f1213242d28f911fe217143088685190d42262e2935a9f131a0c1a5832922863e442e28ff119931844643d2e90c650ca635584c90b3e52c4194878da90e129c1e2c5e923da2cbc33c882309f61b343c5432986521aac264859f0b4a530c1a594b100421e3402d81db07891e366d08611190d0f1635584c90b4a1e343088ce119be368402d83c523bd1e3635584c90b3e1694a61834b29620084643805b23c2477c07780f709d20b1c16c82d7211233243c68ce119be408a664cccb1992408a643c6270ed636846cd8d8f0d0a1dd43a194bd297643a45a28d411aaa04a427e90768f1b1a143ba91cb164e228424692ea865311dc35584c90b3e16941a594b1054202ac19482d90f1a321a73ec427213e1082643cda11b361a1494a46978af619e21a9c015190d0d2e14e829b05120d2c1a98696990f00440294697a90e47649ad435386a602ac8ec8d7486a711dc34b434b853a0a6c144834b06a63e240f58d93005a095c9f78059042e03c437e92a286a70a7414486ab015613242d28d8e869711dc1a58c8724060a2423b862703d639f47c6835322863672901c29b0512399c760935b1f4244cc30884bd1f32128c7848f91028a14e41dd85a50aae108430e81e4990f0a6c14486ab01565332251c05d0a56128c9224499808212625f3c2c704992d362e494b486970a7414d82892962189c5f394cf06962d340ab847706a21084398833b21ba33cc73e83b704aa1bd42ea87650d8a1694a59838886974d6c6438fa1226618441a58f991e12480c01a91d11af5533e23b829b0512478435594cd89920cb42d282591aed532e37a8764880f101c14254b58bce16f25f3c47717ce1aac055832d04b234925f3cbe71ccd52b612c90dca7df095c9f74353805a095c3fd821706720d4ca5a802d04ae52b2a64cb9b17320e228d3d27b09f2126a73ec24905ae0c8a318c6110d0a18c25f4c5a5095a156a5f3cbe717d239f40f590dd02ae0d447c68255049242b48d38388a98f4aec8e554c586720cec21054c3894a1312a60c29f064d2c7658e93dea97f0a7c1424ba18d0a1844a5e46978d2e2e82a5ec743027a43a21a6c34d24f54b5e34292d6a3c704f4035418b8a724f840ac80330a72478c04a818aa9771d0c09a90e8a97348d48e654b78e0e1c243ef54b58d8a1752a56d42729594ba601092e8a967079406981e0a9631ab48d054af9032049aa56d02323d152aea5486f50c1952a6306860b0b66177282bc5e920ad529e2e2863680f70b1c0ba807aa94b12b42d190c4a94704b40bc8c24a9431c0c3828660a93f14e40a9855aa93b00ac9a24c0386a2300a9a2c03b224e4d148875155895a168c8aa4c2f829a30ba8bfc287229645fa949c4ad0b2e4a4a90ac13127e64852a4cc4b9181d525e12f802d118602cc02b5481825a0702a3bc03b205151962df8cf2a2170534885538382ca4e0a97ac09325e951860ac8558a8ab22743fa93bca8a3066c4ed5447913a1fd4a0f543d83da006260fc59308c2071a309c68b183d14a630985291089) (ReplayFast.packedGroup 6 0x132427885f91bf5078687a82370e16010424a8cc1095a12c425280ef03ae404481187450992162419c833b2a9e1eec2118170835f099c87a82370e16010424a8cc1094e07940d7817503c20b8c811833b067a0a12171c04100b2077418b83a305e640ac13541e1895a13a4257836f087e113422283c306b207840ee83cf0b52167c25f8263198a1dac35f871d04c20b7455b851515890b763cd87a1155509865548abf0f322b020f2c4a503ca112c222812283cb12940c393e104ce12b466084e921ea08dc38584af0712408c02c83a3075609841ce81e505e616a425f86570cee4d743b58a9d05c60b745548a0f157e2b041f484310f32235a171c9c30a422aca16ec51515562b145088ac307d21eac21888d6835f099c2568cc109d243d40208495095e129c16e82e306a640ac337848b0992167c1e181af14ca123453343c386de11a42228e7c86a743d411b82f306ee0edc1a9828485c743d411b870b008212540558477298a0b8c9f88f8d20460164a8f81dc85c71a7417184c92046167c0d781dc85bb099c2568cc109d243d425383c3015608dc25382dd27e217c43658368878743d411b870b008225741e1843f05e6408c815925b00b10f0e87a895d046e1c2c020835306d20a141e182f3204640ac02c81dd03ca09ac2cf90c286a743d411b870b008200441a9903300aa408c2fd844b14d214545324267a1ea08dc3858041092a49448879567031e13ec36886d52046016413382ed0be13c2601090a900d53b060109207091d399ea06807e9bf70c649ce48a38b2250021b0c8a31d823e441b0906b1bf535ee39b812b011e204440391609147027c45183611bf64ec46bd48a386c237ec9ad84c31af64e64014804103ae014a1b0cf910042450c8c08f992686399c7a0817f06c235ec9ad94871f4246047cc91310b2243d402084951c2e41e426285e109e63e7c7d186830c221dd42b988a30cc10d868c08f992686399c7a0817f00c63dfc6bd85910082125427994790fda436495580671d8204b47848360a8f346047cc913126b61fe443f92cd0ade51e47d04715810a02240068235215a1c5486a55778a7205342ab5343a68635ea33ac675046e54b29a1cf9126864aac3f888212aee3b04887817526b6130c8a1858d28023d029a1d5771d8204dc0989342aaef40ec01d9127005640ca1dfc543077d55d622c92e4a383050c8e055738d224c2aab8c02f24c955be3fb904aa09b165c82654bb8c36188c2eb540b82ce502aa37c15b281541ce0b09072a37f09c4044418d831a46fa9a9c69b199146069ad84c30b2e3e42898cf912262399c25e8fa1097646047cc5131a262449c6bd5131a2623e6425c9352a70b4e142625181a6b644ea898d35b22072314261857d145d42fe243893ea0c3164485f414f829e0af250fc1eb2261210611980188e43076c1d2946e868b0d1442082448e3317dc38c87210d7a0dc42f845fd8bfa418250ec4e9012a460450d83e1005a471427480952205286e35c94ba87c31b5436084e6879f0f841e78a1f14360f3450e4a1f87be0f4c50f556d80660d4410f40d581a60354042556b8f2625eaab4c78d1331559e043844b010955967af95639c3604dc76f55618e520eca2bbc5770955557e016821b073a33ec8e2925caabb04d4148806aaab712c426340db89aa036c04e42b580620ad2aacc7650845555e0238496aaab0cec19f81890282047aaa7c53f06760cfcaa75553856e09642e78218a78b056c9e25413867a0cfca095551828e54d230ac61509664c2267ec37906ee33f246cc2c7059e2362aa7c18d024d33f630d82f31641236619e833b221a33f241fc83f11b132d6027804d003130c6a9a8c2698130cec09b812d196a30245e48c3094670cec19c8a331439553608b816eaa970a2499b5549855e4cde19e833b266d45ee03984a722f525761bc8377067a0cec13f82850c420bca1ebc33b067225744b083d712f54ce619e833b2671551e81292aaa2530cec19f8c3d225233a295cc4b52571551601491eaa5bf0ddc1bd833b067e047c96f8186953f189c36986c1067207d41a182990b8a177454f5543867a0cec1529336aa830a7ca8c553f858e4432a8cc2572a31308e094813118ae54d461151eb867a0cfc8f5553d82a254d2a9dc33d067e00ac8f54ca18a7e3282848c38d079642444304a3394660f5c50f553982a654d2a9bc101018954d629c81869967031c1cf80cc8fc3206c0e043bf812a0efc65947dd81be276a3c0c7e10fba1c5c3c08388aa671cfc8765531853a0d2aa97d20b0ab954b62dc85f0a7d70a849f5434f869e174410c552b9eaa34229bdc5cd26f51ece3a1834b0f6621f444c53b7873e4edaa94c19d0115545e0bc87370a56545a1fcc13906860a643a183f8aa4f0eec892827eaa4b05e48695523833a2fc242bc09519650fe61fc88570c7154861dd817284870e6412153eb8a72054c9f553758df206aa40ac8150e6d221600f9374902b303c40a8884aa3f037c127551d8d9a1d9aa8dc02302720d0c052501b827a0d0c80d806a982f305c60a8388aa3300b49615517901e21fc2b84c0d89723032196c32d02e60482a8ace11025e37b2a89c1311e3554460968f28a497034c925550fa55a05aa67fccfd19fe0e22a86c47f0b4e0792959ced3026a3a8a930d2612565542e6328c670711)))) (q (q (q (ReplayFast.packedGroup 6 0x17dc9914ad586720e741c44acf8882074c0d643ed889a48421efc3ed07b62b3a1e6c3cd07ce0f7c56a4aff86e20e0c0804afd939a4dac0ee8dfe95f7010402b4af98b8a0d824e9c1371da5182625889d289e31e7c27844738d2a18221dcc2af07710ace159847291bf12f446f4adb8962521a569c09525892b4609d8c08958304dc6114abf886e5582559c4ad23590d3e12e834e865f07aca5f40e3807a038a15bc2b7065d2aa61cc90ca85d7037c17548b78a6622da54ec2bf27992a0e91b93c694d3003c9504a6789524b1a532c733095513f627e944f011127963f592aa93a74c54aab8431098927364e984c513ca3d6c4e68d951fba2a8c70986a9198a3eac2ca8a65005600b476b93a31f02039c8b492e694cb3f746ca8a1da1ea17e487d49e593a627924f4c095258a28724f2c4c30b4a3f4a4e6c9cd13a712b47e949cd898a1aac7ee42ef8976017c422419185de064486a489f8082227a4e5c6110972310242fc19f07822fc242dc04120511d168e386528e7319e441191a28cef0aa49f3466f88c233122f8c61126ad0f0e1e18fce8b73438c31082ed002a12ac04491f922190f0e1e191431ead0f0e1e1906b0b710f0e7ec8e0f0be239ec1e18f1d02ee04b42dc92ab0fd61fdc6c8802b00824c7481c8fdb1f4e17ee25e92cc8be316e40d88cbb197252746c845b987863c7476a812b011e06c49528e0f27623642232d1830ff910c633793b4879f04ac95343c3a2860f0c0a68ed5095a14e41e784aa87d3037c09343cf89c240647ab84ad0a9e168c6628fd9098a1aac7d3848708c225c21e1ccb91976450c1acc4ad0a7212ac1e181250e720d621e1c3950026026c27d849486b30e54256853909560f3c1e184970b720d642ab84cd258d0d6625685a306b10f0e009804707850f3e1ca8a2f092a004c1e1d2950edd0d6629c90db06b10e560248099092a037c3b74359a41613ec8bb855c862b124c597920a8623081492742eb8afa482a171c6a923410b7616e82e316021eac59642e38f2a1e8457f42dd964a2bec3cc8b2684cf0a9c8bc4261962a142458141d1a21e00ec0e8420d891a2502101c01f00cd07961c7834483c7003c009805483bb3de47c041d9802a004402a4171851a0a547c940ef89c2373a055c04121ea125411b826703b2132433780ab063217e417981dd087e05c2055d0f503b2132433780ef0512099c11b8041092a129c02a80590022077405582f303c3111414241dd8cde08dc38584a52646440436890232696098a0ecc0ef04ce43d411b870b0082125466084af095a16a42cf84bf03c2014c01681dd03b210fc0f141dda1ea010424a85a90b3e0fa425884ad095e3304385823701de12fc0f08053005a01641338171078641a40ee848b09d20794101820d0f4219da106c9e50a2e2c8a101c4e9167a123459541e583ca1e7c3d78515164d0796218879b0a2a2bea0eec3611c5a0a6c80441718082014c01680ef05120dfc1b7844b088a05c40ee41e1851203dc0eb87210e8a098c22684450d7e1b3438e8765084e0d741e78cc5035f1f8c0d7907b139627320d7c79b0f421e5458940efa1ea010424a84af095a06bc814802d228e014c02a90eb01de438421f844b089a11140f085a903ae167c25f906903fa098c10180190d7e1b34102876508560f3c4a78cc505ba09820f0c4a50992162499181cb8da2098a0d7c26721ea08dc0d781cb00b20c440f084c903ca19bc22582f283c306bc25884af0396016418882c504ce43d411b8041092a330425684a50b52167c25f81e108d207640f1c1d305c507861a9805906220b141e482710082014c00784e9046e06c40f0841f08360c541b7842d089a0bac10694930bf6274c1ca85f103c6119442d884b06b255841d98727168d0d6627483588be3272c2f8846510be216c45e884b07221c04ab086dd15a5272e3d7879f1395274e4e984e90a2a14844e749d389d219de57e851713a50c5602c84e9046e0bcc1e186570cee41a4135838b062a27a45868b1515b62c4c3ca947493d310c47f989cd8f361e4c58744318a2a2c0218ac4e9062a10c42f887af13971ea45a245f18be210bc232885b10960ecc39389e90a322cb22f8c521139910c6218879f08ca51d442d88d3262625b218ad06906290d66570851713950c567f981e393521e8483d41e183ba0494a7e844b25b5072e0d7826721ea08dc3858041092a330425784ad096203bc07b81cb03c216a42cf87210e8a098c22286bf0d9a0d7c3b2842505b20b120f0c237099219bc18a82f3087e53a20e5c4ad046e12bc25884a50362072c0eb901109920794337831505e60b14216844d088a0f2420d858904c61b4499185f703c213a40f18af9130e2a0c3cf846510be216c45e884b0722558456841e386b2078c287899489e31e4c3ce8b0686b313a49d341e395061b7c3cf909b0e010786274898b0a1e26620d7c04121ea129c0d781e106fe0dbc21f844b088a05c40eb81e526c601520b8c041092a330425784ad0962129402981e3001e16a42cf812709f605c435f86cd06be55620f0c1af04ce43d411b81e1039a072c2648059063219bc17941e1835e099c2568cc109d243d425781e100b207942d483c3091641a41ac43e98cee1c421e1c23704ca17a4179435986b22acc2468aba86b3145429089c286a70dec36a84fa83cb) (ReplayFast.packedGroup 6 0x4b72197c1e904350c765dd8cb705bf04d461b4213947e084ca8992b2842728fc70640f9873e03e40678213063e0c6c89c835a84a3076413f40f981f209447e886ab0425094610986b90df21bf407c831d017a0c7c05c806f28d602cc067839f067209447c08ee5065e51cc0e782df0e790cbe10986f90dfa03e418e80cf017251ac05e831f063601bc128919303b64064141431d86360c7c0679139280503e637e821306420c7c1cf831d280640449db915103b640b407c431da8d61be4109831b063e033c05c82830627129ca6b42518b3212341934213819e51ac1cf82130df21bcc37e8313280602e41288bc920d60c749b94327941228841ed8a3c863b15640ed8f1f0c1a099408042518992084c37e946b0626500c05e80b90de61ae40678339064e183418e825100de3e049b943278626500c05c80bd23ca0c4c0ed82130dfa51aca0180b90166033c1cf810120761cf4a398f1f26e50c5e12792888627084c37e839f06ae13240ed85bc84270e7c1ad80cf105a0e7c1ad848506ba11fc91a821308da02cc05e8327065e0c4c18b898d19a63b924c6c1e9046a086ca1e85d4865f0e7c1ad80cf1f450c9e1cf835b090a033c86381db28d60cba109c2590c1a182c1098f91064d15ae4cc898d0ad6249a7d1c29f22710cbe76b832e9e3f3c7ca8a8ddc9e3f3e8c78f813b1df93e8e09a812d1eb13e8638387090fb13e7e2e7860c8933294c52b879b14b5121624c839f1f3e1214a0a835a9f3f121421f80cf073e0d6c18e913889330e7c1ad849904ae040224cc39f1f3e1c34385849902013e7e1cf833908de0d74944926e8e7b11047c244d989b21cf436b4f998e12110c7724f91887e1c2c11b8ee49f0b1fec0d24f81888211b4a3991929997075405c80f894970e7c07e4a4182e650d40b44a3f947e373c0998dda947f04f49594a2586ba1afc04e4a0d8f2633123fdd4f3023d16665258a2507b6283215ac2330569033e21e80cf28060e7c1ad86b91dca07bc1cf833924f637fa15ac2391bfd08460228086819f0e7c21e8211090207ac14f87fb06ae28fc15a8485019e083c6658a410fae166490181ac8b3310f41088485199629041cf946b090228fc2cc91fd0d763dfe383870d2725332e1cf843d042212040f5829f0ff628fc15a83391bfe47148384a41887a08441cf8481147e0ad48fc8101207644140d640cf89020a7c06793ef219d28fe1cf90c701721bf42ded3ef01f10ad615a839f087a084424081eb053e0b5c3fd94210b7a4c5a15ac39f087a084424081eb01ca3b9484686b9262e0d748638ca720ee0a7c25284a90a7e41fc6ff82b506360b6c01a86bb098e16346658c5b24fe2f8235dcbbb196e04ec62d45bd870a0d5c19c90770e76150435d8dff0dae084c11c85bc8d7712a46ff823520fd0846a3581db039e084435d80f1087a3de45c68ee493df27bc5208a3f0ad6291a520c5670aca29024f7c9ef13da158c4f846bb994e5184398931684230e7c1ae86b9067210f435d821104164cec07f46bb887a0e7c1ae86bb0d724c5c37e81eb0672557c07f4f79817a02cc8ee47fb873e0d7407c86fd0ff5082610492dc9bff02f4a464909845a24226c0d32109350d666c0835915663e921accfa91ef237fc1ac93d113993de65518fa88fc305dc4e487e09eb71a0c2624f578082125427c885f113d39fe0bf92811cfe228a7a3d53325253c36023938526293b16010924d24ed325630d82ab105a07ac32786510ba6172c8e387310dae150425543599f4a3ea48a18f470786010424a84f321ea178464a8c93263a45547d68cc509721a1430887750b264a643308f0d11420d643f690d91d891b7601480728a1305fc2fd439192220e4436e890c8723244428483909ea7244428a8906921308a400c45098dfa244438086db0dbe244c4838f530a12146c484890b099a153427543918722240236ec6dd0e013d4e060852111c53d06154917a949316748a24a37946e145452447338e661e1a587c5c5161d185e34f86169e3b12bc9654f1984560bca76bc4a725ed10662a984190ed53b5630d82828c2f3b5430b87530b9a193276ac64f0ca217342e394cc86d31cec1b44ed1805e40f273ec6d10d96151273dd2751ed929ae53e8a6b0cba29fa73bc17f02ee3cb2709c7290ef112460fe84910031383e45588da858705841614e0b86fa0dbc1344d8d8d2a1ce62f486210e72447203ecfb900fa2acc7e0407d80fa3ee2657ccc1293901f603e8ed1195e3d4c6608d8c9b2b329c5e4814d072a4a5265dc12d197536469ca9504996321d4a024caf80fa3b44657906b1c1532be6588caf00fa3b442b081b106b23c640968d8d293a39dc65dc9c90fd64e5a1acc14d0d6a0d6265cc179025a42649cb4abf90962afa611c17f114501f603e8d8c98131bdc8324b3d811e04cc053407d9f72027c8a193b100f92c7e2589132961f0a6c784407d9f72382c7a9813700fa4a9c78c407d9c16363429c8f53161e39dc012813700ca1fac3fb8539254a3f1c0468005263a49dc7e68fc1097a01f40ba8127268e503a587c4ad013e449c88793c30986131401684e109563e147e393d121ea28bc7e585f304e60bac14d85c515612c36073927887e7186c1f94b07802e049a581c4d1099e0492161c4b7058651fa3a5d369216d1d2658f90088d631d24358874a9603)) (q (ReplayFast.packedGroup 6 0x48c07c8ee5045b1c1c386835b187233bc116822885fb122421f8eda842702e4209840f042619341fd831b1da908160228204845b08b417e810712161e9c48942fd92da1e9c4b2422d924e1e9c4974229922225ac083892c83ef23ec48681f711f9084e05c8413081e19341cf837d019e0752103c339251203f2102c37d070a04fa0eac4af098504fe397808681f324949988588819f076c3eb84888173033c05c80f9045604fc1029402827f08a41168dfe81f30e7c05c80f928ba3de445640f9840e0e7c07c80b906fa12040ea81cf03b6120c067946b0ab204fc379943f0f7e1f4c1ae947304260c9c17e81e9046a37fa17ec35707ba3c6c083891b122e0bf44954357926625a417e8950864f0e7c07c80b906fa12040f481d503b651ac2ac8385019e0d641ee8dff144208e433f896f12d2254432e8fb684270e7c07c80b906fa120406781cf03aa076ca358559040e25b4193839f01f202e41be813f0de60d74a1f81e909061f4c1098936864f0c9c083892e842702cc05e80b9070a268c00c82fd1442256a09fc213027e033c4b5839f01f202e41be848103b6033c2888964827f084c1cf80f901720df424081db040e120c3c881cf06ae1b941ee8727063a233446388d1117a212c40b813f06ba1bf41da84350a22297ca348a72886b03e41cf80b906fa12040e7892c876b10d41da413f8362027c09f81070ac6249a1abc39f01f202e41be848103b6265c6658212864f3c3ca39811f024615ac00784a500e1084ea358989073e03e405c837d090207540ed946b0ab2081c1cf80f901720df42418791090207540e780cf28d6084c5378ae1086a041c1ee8727216e3c6c428947311a20d7436c831c8427081c1cf80f901720df424187910902073c067946b0db6084c3c886db28ce22ec4448963063b0f74a36421394ba2a1421a810707ba1c9c3a5946c840f081c07c80b9073e0df424081d503b651ac18e890a840f0e7c07c80b906fa120c24087d3234102e61cf82070df202e43e5871c8417249426340b981f2081c1ab83270aca02e4105821328d6242c288890686af076c3e88486864f084c2b280b90416290c10985650172082ca35831d9446241a103c6291f3202e4193835701f21a3418e820701e20b1424386a50fb10c762b280b9041651ac1ab8213063a0e7c23880fc840f081c0208dfe8d1b159405c820b28d6084c18e839f020211c62388a448c530d5c1cf86f30e3a1f4c2644357864e159405c820b042628fc7cc80f903b6283424387910faa23fc1cf946b259e28dc487946b06ae2454314865d2192236c455868c86af28f428a8a56864f159405c820b042628fc7cc80f9019e0d5c2df8a051402282419381db141a121c3268791131a284c529862b141d26364c6862f141f44e4550498d942a283c32e90c90c52383c3474327a8d60c9c2ac898d148e2afc2888a1714212afe3178ed51f69291e2888a1714ad28260678a3f0426159405c820b01f23e645028a0128d62824149829105f2291c50685591daa3872523ca5307b6289a504c2130aca02e410588fc940b51ac50b8a471426282450a8a0514221c9c3c98abf118e405a523ced522722bf250cc913122a1e4c48843578aca02e41058213147e033c1ab4a17a27250fa1abc39f06ae2432500ca1714320f6c500446d8dbe1b9452b420b83aa516205cc20b096a3d0486380b908da1bf4a01802d148d3d061058f4103b641ac9db4f41841641ac5254cb784c627ba03bc4b100ed082e10980f928d6082c24381db03aa291648392352721288e288891088fb1e9c3cb8a588417159419c831d070211f465b939914450816102820b04fd288e19c831d070211f4937498d944626345224cb7817205b22b2c31d0882033c1cf85650952048c0ea80b901f9291e52390ee8acf005c1434565947e033c2b380b90ac9291e1058072941b076c98f4567947e033c18e844128e6159687b940284270c742208a3f019e04a410994730246500c25490f684270e7ca3580cf01f228fc10981db090e1f5c3e891af0252464c18990f924324b3c2598650842704a418e8441147e033ca35839f0426159ca398a0d2326156476b8564941b04a4109839f273204022b3ca4b042704a418e8441147e033c2b38213023e048c00b912c842704a49db9403042600c47a0456b86b23b1c09e8e008acf033c7cc8a3f063a11042388a47246a04a4a39946b0ace2494506856b196e3dfc39690949eff2624665c511134d32de65b83dd12c614444b54cb7998a3c6c3d3810712d5283691a8965132a26642c4853d212a265c1ee8a0c924b12942c44567825251cc2b38155196d159e1ad82630d7e1b343b4856712ca249c4cb810707ba3c6a2b3c56b0ace26a4288898a8ad7248c2b1c51112590d6e2b5835b1262158c4924cb7a34a0f0a523c12928d63b5c1cf85590acb43dca2e435b8aca159c4c8431d947e03e4067946b073e120477281db039e075435c835b06ba02f4a3981eb1e820a1c7bf8ed7063928fe07c80cf28d60e7c21f84811dca076c0e781d50d720d7405e843f1dca1ae41ae947306b612049c08f411efe0c742ac87cf263528960e784410351288621f82351dc9282e1cf80b314491cf60e7873c931b0f6c50545bd8f3a296a2ccca43148a1e4c523448589321e943c98a5488db0e7c6654357a272) (ReplayFast.packedGroup 6 0x7c42368a3b0a2228f20f8c1f128ce22e445d88d3111251b45278a5b0cb610dc70941f1949a295c2c48a58820f081c05c846b08f21e4420783fb07920c7411181070dca07c4393946d119a231c45e884b11a60ed411683010ac60892116c7c50fae1e4412980b9079208b453d824b168508b63c89466844b076c52541f18446041c18e82070f8a1f5c05c846b0f22076c12983fb07920e7c0f8832701f907c637281f115ea2bc4a33862d041907c63728723202e233446788bd1156519c5748aed0cb60c04316868e820f088c18e82070f8a1f5c05c879104a60fec209810715de2bcc57b8301073208b445c88c1106220bc0f88ac91f222bac113824683e30c0432e822508720b52083c223063a081c3e287d7017211ac3c881db04a6104c1e485651096234c418856b168e2d141168301118220bc0f88acd044a10cc16983b100f2041408381a514fd07c612980b908261f145a387d7168a081c180847900de0e7c7c88b3f044e090c0fa908b017a02cc0f88c9b024515ae05c8413079210dc39483b516a632143bc81050ac228945358a7d1f22196c53c456584460c7410387d701721e440ed825308260e7c45c822d16820c0407e80b9081e11ac23c83fb0ac702f405981f1193615aa116c6df28cd088e18e82070f8a1f5c05c846b08f21e440ed835b04a60fec20983c9073e158c5928ae3165a2ca41808399045a20ac07e81f11936091c1118ee4845b1ca442588d3076a2d4c642822d14e1158e18e87c50fae1e440ed835b04a602e41fd83c90ac62b8456f8ae50db62aa4391944c8ac70c7410387c50fae1e440ed835b04a602e41e487270a222c8c595862d0d62231c42588d3076a2d4c642822d14dd144605c879107921b6c275d46d119a22f4a33431d886a1f143eb879103b60d6c12980b907f6104c1e4831d151a2a445458a85151e10dc36d88d70cb619745448f91150110d610380b908d611e4037840f08220fec1cf820f288602f405981f10ac614442518ee51902326c1468bba863b02e41e4841307f6094c21a831d0a2a2a1a21ac51515250c763e287910dca1c9ca3688c71096234c1da8515152a2984125cb53190a08b6082856114490836a2586b0840f076c1cf820701f907c605c83510fae11ac0ed835b00de1bf4207841108260e7c189810106ce07c436285dc83e302e41a880b3017a01bc37e839f03e2092c2eb4207817202cc05e87c50fae076c1ad8253081e0fec20983c9073e081c4a58941024614043868942840b0b0c2ee41f788861e2a091c43f14421cba060c8711bb6373c0958de880df01bc9eb80b9081e01bc30e80c10dfe07dc1cf8339024603f423490230d8e13aa091c02d045903e63fb880280df083405e80b90166048c0fb80f9081e10441fd839f06720c740378bbb086a37a41028ddb04a604049a2873d1b7e05dc536851514ed0816a39873d040a066a21ac0bd081e1044037835103b611dc23d8e01246a05c421a431d841a02f405c8351024607dc07c840f082201dc70e85c51bf108361cf80fd017211dc0ed812303ee03e4207841107f6083418e8e0102e24064133420d8172103c106431d80de0c7403a4511805201ba127c70b1f223b94119827e845353447b0412384a6048c4cd85151305048e1298123091a261a091c0b90826103c1298511024618bc1274123817210441298f530246076c0fb80f90aca08a42358ff68acb048c0ed80b9082610449b9824f091a08a43c98443131514464a585151281048e12980b9081e048c21a431d80224fe2091c25303ee03e405c84110826264c9b9824f0246073c22082290c5e14444cd422983ee03e405c840f07f6336c7b08ee5026e3b8405e85648247103c20883fb07920c7431782290246047c25493268453018c20883fb1e4e18a4096822906a23d843d3817108ee11ec7e5431d9336259c49487a70db61c9c1da9369063918a677091b31e4d0836106894684a71bcc38380b9073e0ce438f871d08f611ac07e81011dca094c9444589886e196c46b456b89463b922b2c0b30945144628889828947128c0f7823504fd158e484826889b33e641098ee482e305c470e828f1bf10efe42b83bf2455128e0f78018886b25144a5851112810c9e38582b51dc9093e4c4848d1339092e19c889e840f081c49c8433127907de05c840f0496076c1ad841308220c4c1fd9327049602e4208841303ee165c256826309a654ba103c939129225344a5894f0cba1b6c3ca88d683ef10d40fb870b21e907de12581db03ee110c21a839f0f8a122419c824f073e081a0fbc0b90496076c1cf81f706aa03f20fbc0b90826104412581db06b610d4189840f07f60e7c19c832703ee0d7c05e81f108e310fc14141f186723b948e281f1003107de36586d1005a07dc541443584960cbe0ed926e864f46d426c424b8172104420985590c3a104420983fb0496156c2538266849712a4133422d84960cba109c58b045907de016804d24a903e605c840f08220fec209833904263e6419380f903ee0d6c31d43dd93de339a0fbc339073e02e420983fb0822103c1098f99064e03e49b0864d01fa0b0c1a888570d4e1a841358361212607da1adc39f018203f21abc4bb094503e69b081db039e11a4811847b024603e4116432784263e6405c8413081e4d8420883fb24de076c0e7846908f6))) (q (q (ReplayFast.packedGroup 6 0x2fea125c61106da0ddc244833b0672226c2f895310e7e314421182a717c63112101d34d040601a40948ad1298a0a9c6188c7c844742cc80f8be2842b449c05584c281ff02f407f859f06a628ba07fc0ff0986450c0558b8883e301b40f89143177107c603683770d9e084c3c48bc7178a041c360836d09122ebc2308bb915661c745de83530eea0982036c0bd03e212c436986c1225601b4156907300ea17740b38c7d173a1b0436a84ef0b8a1acc558406d817a07c4895806d203a00bc5c28b9d16f62a7c5b1406d817a07c40368b9d020e02f40f88b850d820db4367837706760ce408f86a90ece120c5d3845b042901b605e806d282507c601d802921d5041e10986d30d82088c0838bb509622e0436e933905520ab46528ca318ea177464986a90b8a07c403e4223995218441114107817a1a0c0838b81049618cc111424b80420de41bb836d0d920ce444b889d10ce1fd4247806b09b604a4a6d8c0502622b049998c2a820f041c111cca50d42328a083c0bd19462e04a3b8222817b02f45c080bd020e1aa46514107842602f408386830d5e32946548611048f0cfc55188c32a762ed463a8c050b8a326445891431581083e97588a0820f084c67e40bd85a602f410991010be61a840838bef17d62d74aa2824717562f54a23824e820f084c1bc91010d421aa42f985e1017a0ddc179868306da0cf41bd833b020e55140208247092a092c6808bc1041e542c14384a722660d4a125c2130d060cf419d824b178a323485985c50fe6226c92f863284970b3c25e86110cca22843f690bb2166092a083c21322021a8435485f30bc202f41bc837705e61a0c5d18ba7173a0b3c25e861104a6199415a88a116ae42ec0838fe116f50b4e1bc837706da0dec87a82d50d52532215ac61105a60ad216ac37721ea0de41b6837b2992084c5ae82d5059e2e8a16ac33b067a0de41bb821305e60a1c307895d0d421a0c5d18ba7173a094c15682a716ae0ad65bd801f21da080c3f98837114e0c2c3cc88de84a72e745d386cf0d820ddc1b68b8509061d9c15a42518d820db438e40ffa0322c8205ec213017a0db41bc826d04a243d205ec21304a21b3c360837706da1aa4350825301fe32a468182d309061d9c05e8cc285a70a9c4ae42b588b61d0c56540ff84260944129825f17021a0c10982510bfe1aa435082530672125c1788035047a09a41bb86cf0d820db415384830ece03fa134c2cf097a399a129c37906da43d413442518bf24402127cfe117a9092e7f08bb2848f00b491b42439fc23f9444b422d804a123a111c5c518e908563a18a3315ba0f5456b42138d2a047c34a82130d3a328a109c69504261a4434c93e7055a1b04367876705ea0db41bb848319f202f465f42138d2a1a7465186950d221a646788213067a0cec5df90b30fe620dc67c8c612a7e184a109d143199d083e46c8461269e05d40bb817f225107c636786c106ee0db419d833907921d0c241876702472c2c56c83cb15cd047e1bc837706da0deca644107806248da07fcbf317ba02f622d83d680df1fcc102889b09b64dfc31c405580aa0e7c0378100817326544cb8793133101be05c847b08d2073c02a8107081e10441fd8413073e03fc05e80b328e6128c26c4055817201bc083812308f603c41cf908b042a510c23481cf08220fec209833900aa078c01f91c5023e3e64109412381720e7c0f880b9024611ac23c810704a601bc37e840f07f6104c1cf8339041e005401f803b238a3e6436287d90bb61a4c179827e841f01bc1cf908b016602f400c85b70dfa176c037839f211602cc05e8019020e02e40918253081e0fec209820f0fb2128c7cc420f8bfe0762102c021215e123a091c39f0172048c0f8c35101f9048e09181d9073e02e41fd81f1081e081c13f41f1873e01bc84580b3017a048c08382530dfa02e420783fb067207c423382050c164b5c77291c51081081605c83fb08220e7c037908b0166103c37e8253020e048c30e81f120761cf4233908b067208141c28316840b1bf4207841107f6104c7cc8ee50e1a162c10283dc83e312240f894bb08e107c630585b326161772091c06f073e083c0f884c9020f041c0378123288602cc05e820f0dfa02e448485dd0d8a16dc7728cb508ce382a083c4af0172104c20781db073e01bc0838123041e33ac0f8c3210bfe12241be826a82470e7c0ed81070246081c05c840f07f609441974123873e076c07e80b906a207c408381db06b601bc37e840f08220fec209839f040a048c244843f044616cc2ee806f073e041c0ed80b908260fec208840f0dfa0d6c0f88351040a048c17e42058d8a4b5c102822d0bad048e05c80b3073e119c05e8ee502460ad4111c1f103b60d6c129806f0172103c20883fb08260e7c30580fd0dfa0d44111822d2296175a116cb4910ae424c112c31306cd088e161848a841b1e5452c4207887e0c6c24441f18172104412981db06b63d4a083c7d70f22094c05c841107f6104c1e48207086a041c0f88a27145628a44f9862d041a2aa20f8c107086a1f5c3c881db06b6094c05c841108260f240f88a511472294c4fc86df09d507c605c846b081e0fec1278107086a1f143c881db06b6094c05c841108260f240f889fb13ee27d44ff89fd0dbe16220f8c1070f8a1e440ed835b04a602e420884130792) (ReplayFast.packedGroup 6 0x32f48d580cd07523da4009808d13924a2c72e81750632022a1fdc5bf00420fea1eec0210b7e0a540fd828d1e860a444e686bf0da217541eb825f21ba3adc7b0853507ba0fee95587ef10ce23221eec12927ea0c741dd94e087af0a540fd8d6c812743740498cfa877b18941de8266812f025c019816506a2138c06643d58076474a190c53b095507ee14481fb05220a341908c491e7a358425793370c364d5487a84ab09a616cc18d85db0dea1944218869127e2521218dc4af0d42173418d86508643409c2e5882d0b9e186c83f84af266e4c841908d6516ee0ef4255849309a64f62190c5cf0b96186c83f932121e907ee144828d05220c8479f8289051a0a4419083d50c36018c17a907f03d633cc41693db10e205ac1eb8219043e08ac01683dd08020fec3dd86030d4209b41c5890d120a2444480891503f61e7c41e88bb07210fee14484af0c9d0f76115864d08560e8c103869f04d90f5e144828d05220c841ea93db105a186c60383d687ab186c79e83d507af12bc32943d5895e07ac1ea821f005a35921eac61b0c9e20b439890950d3e3d621e5c4a924e24a72190c4b30c364cdc32994c11e7a314c0f5882d238e0f046b2802d2abe087a18ec32105120c749f38d4c876b186c4169081096e499c2e7844505a6194a18ecefd06420c7477c8dd5051a0a5477b8eff1fc63532118c23105e50c861908efc874312ec16787750cd10e66ab381a886b7012c2f7849686430c8477b831d1df2353498e802d04be0104780805726aa2a8c6ea802100ce1fcc7f181eb1186226c77f80db01664674817433d8d3e48fa190c32127a23bfa197c5e906290c866a6832115463752193c4b120850c866a68321263a3c02190c01f063a3be4a2a8fe0863f4e2407e431d863a1aac77e431d898a12b477d431b8e9e1b5a18cc033143d0c5e2a8948a839f073c92b4301889647da17ec44b232d0bc6378949085b71bcca2042d58de60e841af40e181c24de202ad38900a90b4e20692d8856b003c0904261851216fc1024253825a30d2128c9d90c56270a125c1f1171201b4a4d42478c2212f443b41f183e2195c123910121e9091e12580bd2a86091a125d5410179091e36080bd00da0db41bd82652952084c264805904a216a4a19421384ca43ea0f8c1f1017a0de41bb836d06f6385c67f931d19e107c605e9111017a07c436986c10c4e1774109806d1f12333a109c06d0d820db413284c9274a167438e420380da46ba0f8c04106a61252091c17f11f1047e3bf913c820f04b40bb88f881ff1dd4a8b40bd81fe2e0487a9101017a4f4465240bd81fe2e0487a9101195202f41448611048e1a1403e9155193103fe5c0931d194502f619d833d050a129c262806d80da02f40838ca301fe329408f8c7505360a645da83590962048a08fc0bd020e328c03682890672047c10c825f1701047e05e8107194601b4144833d067217fc10b802d1701041e0368289266e047c083806d05120cf419d81f1051e0a4c5d9836118f20a142538123817a01b414486cf0d820ddc1b6833b06721aa409141f1823e041c05e806d05121b3c360837706da0cec19c8cf119122f0435484b105162734091c07502ce056c3b284890845047e083806d052a0a34aa58c88820f01b41449337020e01b408f82951739047e083811f00da0a2419e833903e217fc091821e83e3041c0368289067a0ce410b812380622d5a08fc0bd00da0a241bc836d04da080a083c06d051200b4961825f01fe33c414a8bbf00da0a249f3811e81ff552c03640bd80da1aac3538123017a2efc14d8cf0817b1aac353806d05120cf419d80bd03e2322205ec6ad0d4e1b3c36081070eca01b414486a70d5a041c07f80bd0d560db4360871b06ee1b3c34e8789067a0dec19d83392a7209fc18c831b05b6080c2108bd5034a323c6228c270aa605dc3c68930820f1a9c355806d05120cf419d810703e307c4101c6d30d820ce42ea8218820f048c0368289067a0cec19c810708460c6c13f41238d56277c1b081230d5a1a9c355806d05121b3c360833d06760ce414c8cbf04fe0ae418d955882471aac3538cf0820f041c14d829d18f1041e5d98299176d02f623b80bc81ff1b3c36086a70d5a1d9a05ec6cf0d820cec19c84230842057c3b2406d817a01b410986d30d9e1b041bb836d01fe1aac35386ad22021e2438d81072a32175c6788cf915f22ae455e8abb0cbe1e7c54b831b154d041e03686ab0d4e33c403686c10d5a1a9c367810705421d9a083c06d0d56041c1508cbe820f01b435386ab0d821b4c08385d7063e1ab419d833919f20d843a185c5024507c618c827e820f0a7c03640ff80da1aac08f40bd842601b43558cf480db084c03686a12202555c05e406d80da03fc5e080bd020e2e741bc837706da0dec887803b266649440ba8c3d19d2434c8e88c16820f041c03680ff17820ddc1bd837906da542c05e86832826006c0f886a91a02118403387f3106e0c2c1639127173907c605e821303e103fe05e821301fe1aa40f8d1012aad03fe08380bd04261a0c1bb836d0d5e07c407f84890496340c63882530fe6080a129c61111362e9ca3b8be3191d092e1b683770912092c10187f3106e184c127c2c72629092e1bb837906da1b2419c8c6b04961fcc4358b7328ee311401092d100d6136c0948ac129b6)) (q (ReplayFast.packedGroup 6 0xe3c0fc4795a5a241b45f140e38526038a3c0c1db20611de64e681dd26e22a82380c8bd0e011d2e1f1945e8e33111441643d18e4e10bc1e883b28de3008c38c46eb89524332336c29d0de1162e1bd86ea83a307449a2442b8c3619b21f3c61908550ed60af858a84a7094c5dc421585520ed2067c3a5019d0846172821083a3074410a43df87ce0f7a36dc5330db51b6600e86d88da7039c369473d896a502a0e7c3a5039d03460688a0a87b70f6c842472f895a46aa20cc7d10831119e269846687ef004491041a187ee0682395d4b70f011c7e15794d28e37007490a4719852e406a379d55122ad1bc600e94bc8dd70dcc8d346e5894e299a36fc13725491b6e256904c831755440c546d9853a2e82294c4b90a511b5602094968da700949b246cb83020c72364c57d03511b1e376872b0ec9107637b84ec8827104c82a4407883a101a362c44f2105175637a85d48d630dcc85846938d7e5472347c61b07760abc58382848d1b05140c483b88cdb0eec1579328845b13841164669903a20148b080052501030e2aa80c30ab5197e25786a528e1196e19f809b27b118ae1b8835d19ed18a63158629027604e46e746478c8e00b42e78d9c8c8f196c38585cb0c7e191c32486f509564cdc8da465b801a125a327ccc5052201f231dcfef1fc23fc22b3c567024909a6343829504d20b3c000905c87530b142578334844b0ea4112462f82623802316c1eb054e509a315c8131bd118a631489d31c1918a64098de6807b00f492e461f899e139a30ec441087e02222ffc86f0ae11776299855a8baf29943364345a36e022a0fcc6e903f20d12241c39b081e120a2d3c70b046e0e222b1d0b517a515469a985ba8a4f007c14b806688ef4afc8b9447589c6139430f44718b2204dc07392a5000a49fa21ec6a50c9d10ae34f874d0c95091e23b847083ff1574189858883db04a40988d3703fe07b46aa422584560bf20f6d31b0d0607b46a785a5044a3544146842b28c21cfc1238d5b0b8a511c31c442ba63607b421582471ab510ae26d8d4f044a354414683478b8a0812112c6a70652356a0f6c5a5068e1a0c2158d5b03da354c1128d510522008402e843d17d21cfc6ac86951aba1844876443d8a4a14cc6ab843d1aba1a546ac443d8972325c3a18d5f0d523562215c24726350d1e25684c0844b1694194904f1ab507b65b78b6b0ac6356c19482a716de2dac04b82250ea207b4ab685c91ab1089604b8351095a16945f49461085612a427284750aa233cc86e907f0b92501a0ffcb6f16d604c469b8129063a53dc09d8d5303fe0d441a38d5b0ec60afc2158429087a089435386a509120e8c1d28b1c844b1d8c1124347a8ca0c741a38d51295a35621a3c3510066008425693bd052a08143f987f109b6226c41b8821235632f4066902f1aae03940098d5d294a357c3098c1f058e05d40bf808b1a4107fe69b8d53095a0c745b78b6b1a9e07fc1a385c51ab2356c35087630c960f2e1e58312868f0d1c6ad829b0a4e136c1024527853612b48d585271ab245546af82050a2a13fc28b85a70d0a35742d8d02b23da00344ee45a79662278c5cb8b3a8a4f0a6c6ac86950d5635746a89447205d0d1e25687630a4e0c4c1a34527895a2dbc5b583cb068f192c123c6a11ab107fe6a78d5316de2dac69b85bf03fe169c26d83cb040a0a2414683670d4e35420ffcd531a9e16fc2eb8d21004212b45b68b6900ba356c245829b260e08143f987eb0fde1fd426d88292356355c25d8ec5000e00d40ff82012056125c1c786eb1aba17841a38611048e14a42d8883b0a4e1fa22ebc4ad0bae354470b84c50d56122a2ebc5bf1a9e0a34a0f82050fe6136c44d85a71ab6122c7f088cb1ab9169e2568b6f16d61d8c2ae937b1ab114de29b872d0ab908961b383cb0449162e2d394488263162c0988137063a35542eb85a90b3e3c8c795809f09d21384792931d1e521dd44c5871126a9175e264809f09d213844c08f250a360b8c34a89870e3243d22dbc611108916ce25684c28b1704dc0989143063916269bd864a8b030b1c2b5c2a72229159630d82af06cd158e3b18a9d09522fa22a8d1b517bd1446386870b092513be2e784d889d72cdc59c87a916111366257904088f70dcc1b781ac88ef11dc5568793155511de3cf8799158511c65638aaf0f522b1215ec161057911b6156807288d707bc172948488d31cb488944678b024ee221cc5f9201d10de22081ac886b116c145830a88670544a4144219eb618ca208c61118190fee14a902f112622743fb87f5209600049de43dd990e3e7a1ebc14d0a72329c56981ac84ff0a3c1ac426da38e19420fdc61b096e12aa071cd6d0512024c9f38dee81270a3414a829103f627347a1809307ae00b4878825f1ed9024e1ee829503f60a444e6828d1e860ef40f58c6518ce0bd414483fb01261bec36b85c90b6a099c610907f076e0c749fa803321ba038c60c8d6c81c708ac6328c670602542c13680e101c5024e144829503f60a444e6828d1e860f741fd8129077a31946338093063a308499586230dae3d8437a8fae81270fec09481eb020a4fd4114803306a232f40668093076e09fc21f8420812743740688c6518ce024c86743fb804216fc95587eb0fde219c24784db07f63adc7b08c73063a0d4486e8033101a319463384ad02ca) (q (ReplayFast.packedGroup 6 0x1d7e157861b11751a3eaa482af0c3624941dd8285002e07bc0f982f318d20e041b7844b0d1e52bc252875f2a12194a535cfe1217a17ea4f4c02725210d461a889e894cf487c1844a61806e28e252fc7431f6901be14d806e827b04f45874a5d85220a544e64901852a0812068c0d11201296e8c38e7894af0a5401b806694a740942fd40c7a4a6187c06349a7934e496201bc7f3006e1faa527c5bf1d811bce2e283fa8c47116c0c2456b8522007409e943683a70b9c2b54145854e057c29c93c90776051461086f30c46074c372406f8b8a01ba526d21b0c95292e38c942e81b712549f880da90bb21743324a4781ca33724d1c9a32461144e04781330a2529160a68a1494871dc497e4a3f9b1628f64658d8680df01bc4ea4a3ba63a381201bc837114e1fdc01b4a2382a614e45114a39852a4b9a51bc1eb117f22fc6534a33a7421fac8604a2b9a4605e46904a29909a0ec2513c59111c1288e5118ca6944b00840bf829108b204ec03387f1104244ba511cad32142300a45fc5390066053456988be91c312ec295812f11c1288612f8afa91c323846564a1f8c221e5250bc4e1161d285683b8ad3244e06b2509d28d25a1284626984d5024916de98e8e1a8ad315a42db4a0f9a8e039c6b6456991be15a42fd4a0d86e20bca505c8cd003a487440e4a0983fa282406649b1827226c2504c5df018917d623d9256887705dc656436b8bea2bea113d31d1f7d00de14a86870c220b3c25e83fb04d2412c46f85fb0726199411393d5006e10ec1b54a05a7e212424e9d0872239272600e8b0c8e6b3b8c0988e1e8e67152c86d4705a946425c9cb46678e661e1c39a84aa8b5f154c3264589939204ec9cf452781ca2bea22ad4b524510c5e18b8588886b149c82d8434830b0a4441e4183859e1a2425c8775030a0a34a0f94950fe61fac120823f106e229c3fb830b0742199c2fd84550e0a16bc2f1818306d520f68cf89d4854b0a9441e49a7a8564cf22dec5bd213a0f4a0a2c14529c1269630d82ab0ca1268e84089a18e323c6249cc86d28a11f5629987d48fc724e47b1473b86761cea3d4d3c513a50cf6259833c86d312a41b4443d895e10f218dc5c70635068622581a08e1f3e848a745b780be16da1d0c6890741121638784848f4b252c4a68793129d1cee39d84d70dad0e6e1cd82188187155406194448b7b16f43d287ab0f5e269a3d2c9790f4a25ea3cdc0250042341a3c6d18f0f1a55a43d889a88c5700b412d839f00a10f4e1e9862b0f5e1e844d4462b93421e7c4d245bd934626843d489768b331eeca7f40db81b60062054c7e3015255ac4bc44f1889e1f6223ec59908fa16f452b44eb89d613c459a879916090d8e386836287bf18ac90d87da87a725dc4bc879b12f90f361e68aa507be2b5c1e98adc879b11441e68aa493d3025401989e9019928067be8291078527260bf813b13910e661cc808491c3207440d880f0fee23824eec9dd071127fe015898893fb05fc8a949fb806a3b124fcc459179512061b8848093ef007c784820109b646124fac17f25c9245e163891693e7278c7bd82911f0d278e14b89e293df47144c449e3851a0d624eec02b23d1274e25b82b104da050c03a426d896e09b24e4c59316b5267624389208ebb12cc0d586ff0eba15724cac33f06720dec1b6953686cf12cc158926500220d9a365c17f0d95264e00e91e2832b06548a4498d88c245322edd20d1cfa151435f85da9313025400c483b8e5a20ec3b4409d89ae02724b7c4e901de241a4b6c621223a07ac1b446dd896e1b724b5ccf306b125a614e829506b1259ea6f834492b704dc770493d827624f24a8c1371dc5251e09e813121fa273249ec1371db124e609d8fd4926f12cc5a5493389ca4a72496c1eb23e92406007938e8c33186448049258c360abc9e940ad811e04cc05648d79cca40ec6bb48bfa3ea06b241ec8d7256918ae3a687da8ba314ac54c88bf21a50c1611e830527f6015a1aec1eb055200a412f821b223617441ae862b06de0bcca10918d22710d9e30d83671079047e95f811e922f0ebc76a490f89c235023a2c2b10c360fdc3a2426d8562186c1fb826c921b476469946078c0e4482480c53d095523fe12b90dd270d23ee1dd8ca091b743c4a35915c91b33f8c68948d7a6f6436a215c5390855234e30d82af298110ae0a9842a91a314e488e44758a66441425a930902c611d476b48cf896a44ea466c45918511176337807d08ba0d62464c37129bd0f2e32083ca918f07e405648c1896e186c828466f88b219ba45dc7590d3e194245cc01f003a3ab2458d1b5223922b60b9890e91570edc17482829113160c3ec48578a7e539c884453b8a76428a428c44b214e0bca1b4c369050908c6142844b0461212e34f921890830ab42dc483d8c3609b241dc6bf0a891a6e0a094728cff186c14345518d36154433f48318126275213ac16316a214e404a802f02422b4c0d6827523e902be2708ec681531e643cf89a6800702bc00180a88e571aa42ce872a905f13cc9aa481788f6492c0d64239846608e400c4813889a537a3ecd1a314ca1e2a3ebc01d026201aa3eac4ad0b2e12ac8ad91050dc91f4e7a4812d1e1d08ee01f823a8fa31fac98347cb850e100c140474b871a1d2a13fc29904fd1efe7f78fb30d0e3fc23ddc37322d50e3e85a925683f3) (ReplayFast.packedGroup 6 0xfe43dac1b10cae346468a8d1d0d0a1dd43da8d9510de34223dac1b101f6341c073866713cd0fe668b827f8d563e22121c0db04fe090c1fc8bab175a1ed4434c6a10c611ed61fc8dbb1b7a090c6e2868722aa37245608fe108c2165428a889910fa2acc3da87751b810fe612183f910031a847c4935521ea14443cac3530b5d1e4e3ba93188c6343d42d7c5e70a47186c86d937b24510fe61218523059e12f49aa90f522aa14442f085e707f216bc71886890c62389428492bb074118c625e8bc1059e12b42cb930909ea1b943078665257a22a46ef883902a650944e645af8c221a1c33288a121762f8a1fcc2cf097a37f430886870cca0fe44548839100245d42fd938b1bed148e25e82430362381c6fa935521ea455427985e100fa13546e68ab31c0636544378dd889ab1a142ca85c50c22039c2708fd710d621a444d88a710f218c433087930a45090e6e1865704861354015935521ea4fc455644d5897a374470282cf01f22a92121c65700824fc412189ff06c238147148ddd02ee29aa1fccdfd1bae184495e424386c2374470282431c5109fe256827f10a6370a1e5c539148909fe256827f10a6195c0e543238b2e17720e5c02b26aa43d402090fb239e2acc0e5900e862f4d5487a93f11566124216bc14d0ab509fe2568853095a036c6cc84bd095a09fc9aa84c309e62acc2c681fd23c2374471188151bb90a86353856484ff12b49b784c520f21a0c71483611ba238441fc8e2c83d307ac14f8c1903d20b6416b89dc83d307ac14f832281f305dc36980f901010556150815482b727fc6538bc903d24fda0aac3bb02a643f49f591e10852109c22082d701323b9206dc0db05820c5c0aa8aa31acd055606d82c1062e0f2c895815b1cda0554732810315821354742415ba2562a8c0aa8d411546056c258827f278a131434185131b0509fe0ad8aa302aa12c426a84c50d061aa413f851389c2287c6cf427f9f6a02bc52f827e89ab1a843d4415b9aee055425893992382056c58f8f7b1d7e3e3c7c385131e0d0f2e06d8abf062f0b0406d8de9062e330468943178796380418b93d11c390c5e689868710b60c5a1e5c6570d5652c49e891991c42387470c80ef09d21a143ba8b270e224d5468943178c2237e407787948583036c8a184d515460b040178163132a0c5c2d78d22862f144425a86a107964c3418b84aa8b5f0b045a882a90b5d1af62cb872f08d217722d7cabf15460b046b182cf02c645542d78275063a35c45558d688b5f3e24397868309b6269a160caa31a4614448aa8aa3157e2b146b186bd11222254350930d0582499c2e785ae912b2b1c44a46bd896a195c3338ac30d422dcc6b88d391ad213843448775164e186c35e4ac395862b1e34486871ee92b168aa85971f124c343418d631586224444acd6d059e35c46b280e308b622541a54ac39a7213844d34ac18d0e287a55fc6ab235d11de23b872e957b1cbc2ee86f720ca1b124d3cd611ada287c6b144d59b7245546f98abb1bca0b3c26a8def0d424c347c4858d1bd6269c943831c89ab36e455d8de51a1618448aa8df30d120b3c25e8baf21ea4d542f08665114222a485d880510022f8c6f1825f005a2bec072904b0002230c0f5849109aa3e243ea85f3025202c45348dca957712b44294ab98d120c2a362c6c50b0d036e55c80db1ebd014e02993f1016d036e55c8d9d1572195c70d815501b52ae68a18ded1ad62ac683593b094f3456c53c4aada5521242555c58f134d21be25e858f10dd2aa60ac8aa78e5e138c3ea40db896200a402091c101b51b163628584954b436c29c8ddc954307ac6ff9136880b10144d08216953f4fc44ff446f88ba4e9a192c46f05b20c92056c80901591bc614691e11e1500261a180210006029424680090de12a4625a8a9094bf0d6452f807c952314e45484a9d837e48b4052486f8a5621ba54bc02d03d60b94316830086a3052c1a84a95a6d63e2a549c89106bb00a41548c4b06b92a460a8855a951f13d427c85eb0bce264a546c62d01f925964cc947512c92a2e0948ad323252a260bb9480845353ac114932512b52a1e5c98d2d171e29846a145698fee15a21a4cd29059e365a108c1eb04220a9c1a49418950b18849f44a8383fa4782506c67509551a7e50692408c2f134c30b464d8d3e1932540c5e9163247b2529d1751b1d0ad60a88539056a4b223dbc7430f6d1c560098035250644220c2c45903091a6e9cb817714a505060c4869b02820f0438a4a7f8562012a53ec12d03d9012e30d801500960a1493494848e8b12dc3a24a7b89c23ae2536c82d2102436c222922e94270674462486f80be1844437933c91830bac5174323a8423e8c98b8322826b04d40f648278532209a409cd130652367a13fc27f0b8a284a23bc4e309ca11da37dd46512d11af625984ab0a6a13b435e86fb24510f2e0b183cb16a1186638488128a7712dc30c88c10a7607ea4c9c1eb077a0a9c5369418910f0ef4679809717c9166e0af859a90230a744c94133811e008c1a18133110e2044403938c8d4747646bb42a58d460a9253cd1d5178644da53bc38323e50fa60fe83e909f529ce8058f3e81b343f48f082d901b206b2090c1fd09f615040904a2b8d9628aa538c61b29b919363a9864c915b18a44564a6f83e60a02536c34f0dad22ee61084a92649)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ef43f987eb114e0d1a1a8c5a5095a13841a88d890d424aa430d85651b0a278c8b28b7f1aa10d46308829b161e4b442e2813110d6317444d91f0869312b46b9813d059e1a84954861b0aca35e46ba851f16fe353a1a3c7f7097a237c2b485fb0ee2162c543418d82660b04150818d228622e47568eaf17fa2fe452b8eb70d423e24759818322aa3aea19ecebd1d8630045ff8a56831b0b0409982a122860cf4400801d031a0b3c04986f309c220c410287f30fd61fbc41b87f7100e455482585fb1eea00140ba8689128e299a0c6c18d1e9d0cf600e8f3b1892311c6218c450126295c27082051e8616fc350861b08a90a8655d8132831b0a6c2708346828f1694a3d413d9ae635f45be8b7914ad04ce160813322863d3475a80931062138410287eb1cf61fdc95490db0bf63d9c29c86ca82670d84099813d08560b0400f91431cf63ad47b684ad09c2123c308829b10d6226c210413d82660d8409e84b31b3104f616081471d6a3db47ac84e10279051e32b81470a7216942568be925f61bdc27684d116061a4c0c6920f08fe1ab4a8685d90fbd04ce1b0813305420b048a18eb51eda13840988b0e82670d841609143063a0cf4a6c8eb51eb204cc7b3433d9d6a3db478f8a16862f0a7403541fb9fc22b0444c80e18a2e143c8b340bf899a1b12011c0db04860a8c0d889530046054429c80bf04ea4a5c2cb9105116d02fe21981b101f602fc0708c0b036203ec0a884b513d207ec69f845905160c5c0ba817f0ede350c04d85970e5e10742ee4317859e12f453592e51a8e1a2419e41fb82a2269c2708ac1139a14e40fd40e19a7a302c0a889e9134e0d6205fc9b102a2195c6b98d3b059e302c6b981b11aea116409c89b3135e31a421f848080470a8c4a98023036200bc0b18995062e0d2405f81b1005e058c4ca84b501c22dbc1a8817f1aae14cc23b435194d655c46ad40e1859e2d440d8802f02c62654768865702ee29ac2fd87fd10420d4444080e101ca53e21a8d571139903860bb81b108b204bc65688270a0e214413789ed0faa038427d434996a20a247688163005e12f425a8d51055a0ac41ac8d890c22171440486830d0a46ec03e43179da2058c01780bf1ae6353c0bb85fb0ffa20846ba8a05195a03942c894f90faa35e2011cabf00460d240b381b101f60c5c1a88d3702ee29ac1b38d4686a30b3c0b3865701ce0d442708ac11ab60d9e350836686a306c40bb812b135a21444d74317836203ec6a88d3d02ee0c5c09580e7135a362495481a6869312f46b98d3b1a9e0b3c07c4023957e287c25e865700460d6469f8d53069203e2011c9c701ce04e4011888108b21194270817f1582355c9548d5a80470d0c09c802301ce354418b83510266362422e93ad1b09271e69e8d37059e0a2c22c812f138e4f8c2ca833d8c360ac419e8d4a943f26c4502cd751ae622046a749f582fe05dc6ab49e9896a06ac37c86ff1865271e22c82cf097a05dc44092e501ce1a1c6a349b181ce34ea4d3c0e71361254e55182a291b305dc788482588b20b3c4128880904f0f240d881771236158c4a948258a3a4f8a404c09f025e05dc01388271126225c44c87f7101a2094433882125da27a496894f5000e042428b84df040242440df43179fae202436942a38546236432b8d2f00620c5a46cc67713be12d463784bd1b0e0b3c6ac80f919223512440c45902ee04bc232c4650bf51f860bb957487f316443f042a385460fe4697484781ce347a151c2a307f20d846c38847059e12f425a82b10c362d446a284ab01f22c6a423cdad14d62b040bf817709b636946ac859725f10fe601483f886a305dc0478a9c857305fc284927d11450a8e70b92b9057206c476880fb06c2122c76882a31b5a35146c98af901ce0a644e34243848609541a888d911011ed69aa8a0521e90d4612a82431b7e036c70e87b51c0222046898687059e184425e805f036200b4510935521ea035c2f08665257a211c4548ddb0a4a20e48ba8e0d06a22a32440c2431c351ed612182552222344a12ac2431b7e12f406d82551c021ed425789a71c3205fc28485910ffa220430d8d1326aa12ac4eec4f30a4a15ba4d3c4af1c36344c46dd30d10f34d542ba90528f6b37e470e87b51c3205fc53547b59bf2387470d8d1317722eec5608a6b01de05dc7ab8dda84ab385c12a44d58a7e414a12ac2431bf236fc06d81b11c361aac12a8d13054b09949aa821300b2035c27d802b0d7e52cca5442559c3a12f468986ab09921674710935521ea084c27985e1005613546e7424381b6090c15293d104a917de35291bc88df0a8453642a5854a11bc68242a588de12b41528ab304aa13148aa86831a32343c68a8d1d0c220b3ca6385088b1705d4a0742a588de12b415282550d5645543da43c78a7222fc8228bc8854b09fc12ac46f1a2d09260198533220a0a7c0f592bf054a456c12a8249201e162c7c682d910be44e41e390132231162e2c5838882034e2408045f3835e0f361e68cc488df4d545ed887922aa444487a802d1442097c2cb8f890be617dc0d890f111b6121c23748958b46507243cc02d07f3195c18b42a5853e29e2121c0db04860a949e88d16854b0a9468284bd1a32343c686828f0d0e0b3c68b91551566347468a846113e90a961fc8b5716b20a9468b43f99a0a12b468b86ab22aa) (ReplayFast.packedGroup 6 0x35b45bb8d391ad6455427086ab1ae23e2426086d90d0a35a43338d6510de1dd41de831d164e15fc0aa420989c23a8a0f4c4e11d7d075601986a7095e186c1b2882d2102325453882d90956174c2e5871f0e76540a099c0790266277c121414380660a7c0f5913713124ff41a640ab8d564b5c055413382862afc09941838056084a041c80d0216020a0a1c13300f2008c9f68d9c826701e412a40ab84ae00cc14f81eb21ba07a49fe8c1913dd01d601984af0c360aac416908103d6268c22289a10b96174c17990dd042e0e141b8823504121cec255405ba78a12bc30d82b107ee1ea403a9485050a1a840a181e1231a48343a2404b826612bc0c181b100f2036c031805b0156195c30d82ab105a420402584ab088a292c24d82f309a60e0c27d4183830601e40d880db00c6016c099935107e236720c1c0790362036c0318182828f186c155882d210207ac93584450d3d04ce03c81b10266018c06d4133836201e402d813303aa036c0558da7028e0d5c28882cf1b3e455498d8db50d06188c55589cd028a356a1abc13303aa36b20a3cd891b5a051c6cf418b90b600b43da4133836201e402d81d5076a06c403c80db00420fcc1b3835707be0fcc03c81b101b600840998b83031645546a8886f00f90d5e1ef83f300f206c406d80210c2204cc69e8b830b4a12b41ab8d5118ba4bec8aa814508d10fce03c81b101b6008405583f317262e3c52b43f3815636121efc0790362036c01083df1b0e0d9e9de87f30fd6229c1b343df815636921dac1b100f20ca406d41d5836201e40c1c05b10b601e40d8805b005a02ac32b87b481e30ebc13340ab963e06c403c865703aa03c417a80ab095e060c4169081076e292c1798235092d0b762e7861b2445060e30d92bf208e0b7205fc611188102ae03c824301e202ac01082f5026612b429982f50b3e01e432b84ab0c1e060c1448a5d12ba057c2cd83b50faa02fc2ad4183859e12f44ea87f30fd6229c3fb904b098200d4341885c81e303c42cf8079048602ac986818281e301e412180210496167c0558657030651ec0998d89095a455403e8aa9257e4c2469e86eb0db213d407883588743221c2e48cf2815701e40d88b1f01550d9e25e856886a34f6c3474181aa8606021a3c03315410c865458628828355540a04145aaa2051218dc9e314010636833818c85bb0aac1f942c185ea2ad2152c5cd0c99076618d84d883432d540d041839b0e0ca483e8dac81e3057c3ea40ab80de00b407882cf0b3e060c12f82e3228e130c0ec947d0156256428d895683070bd432b859f005a010487d935521ea43fc2619199286213e425786af0b42440480a40f1849601bc42d8041005a195c2cf911126aa43d487d90ff22664664a1884f9202a12bc2d086ae80df090c037805b03aa03c425e8f3f18ae316c7ae82a5095e1a8470b8f49283e060c3f58f651ace186c3af87f710ea4d5487a84c1095617ec27984d30bce163429286cb0ada13ec40c87710f761c4c1ef42a59e7e007c0ed86ab054a359a0eac05b00de03c412181d5095e236c6b341d59e7e007c0ea81db98aa31647b08a571e9107563558d6704ca4d54264821300b213e42bd859d00563d9427495070e4252cca5582dc830312bc1b2861b257e0c84851413d895e21e2078c06f1ebe016e037805b01e204f40c0824303aa007c0ed8d9b0266060c98685a91b45076e14689d50fe6226c7f088a705c6076c9e890f51fee17841d041dba7a23fa20eacc7b18fe008452b93d11f250606037805b01e204f41218d8305c601f49e88fb50d0a060209ecd9d1f66090c1b0941f1fce333466887f3006e43d44538fef0bc2197c1d08ff281e3016c037859f027a0754078824300424c3409940f1859e167c26180ab12ae143c28e895511d203c427441d5827a016c0378d8323324f44341824303033dec7da861105361714319889710ce330405792d0827b01bc09e8d9d0302167c32b8361051a27543f9889b03aa18ea0c0ccc10b3e07540778361158238a209ec05b00de3eca099cd831b3e2e2c5c38a5680b701bc121813327a21aac264805b102504ce70b83291fdd016e02d81db23be02ac26240838fee20340418917021901be0998347157601bc160813d03021a841a888310fd61fdc82580350a22125c24a8f890f290d460c086a1049631343188d62830312b425e8181059e1bcc4188d6d0fe6229c87a91550bc23dd41d086891ed2199430793088303008425e8d631e9e184414d85c521ea45542f0807d0d0a18cc4498897113a21ec43387f50cc24b44035877509b604a43978f4a827b00846b08f3b1892311c6218c4514ae21a47a1406f8582051c2d2930d198216940ac84ad027a4554260868300da01bc6c48db5059e507c31187eb139a1fdc35a904b0bf6356c01a8181092a369c27a87d4868f04cc8a183468693318c62f8f6d14ae3d321a3c657039635aa150cd87059e0a344ea87eb2552436c3fb8da50a724d7a09ec021027906364579489019104ce1608133031a0a841a38021095a34e45b28b611a7a169452b841d1a8d0d1e1608021054206340998349068e358c37993d11ad90d1e0108349095a16941a8834706ce107635084c086cf0a3416784ad09c2275410287eb0fde1fdc40391550982412c2fd8db50d06001401c8175086a52544a388c6868f)) (q (ReplayFast.packedGroup 6 0x1c12b8533095a12ac30880d9005601e412192ab0fe61fac44d87f704fa017c26d86db252625a439f848d0c6d017e25e92ab0fd61fdc0bd87f11042184402f8845101a1fcc453889b00ca3b0458785c30b823e2434194a1026602c40bb92ed0a5a14bc040800500720b44084833310b21adc4278849076603a422b81be816302f40588f1284fb12f45e4814d012a09f438a8018826702f4099836084af01e400382430c22036401584ad00ca012c25e805f053e04a4096813b06b20adc12b85c505364c1c9d787f30fd6136c44d88450c6e149460842b780ca02f40258079144630b41d08f12853f01e400382430c22036401584ad00ca012c25e805f25561fcc3f587f1113621144108525053e095c15b84db148a0bbc2c8817f197607045238f1285df02f464f8fbb07420d64159953100f90ade0258065000e01e412180d9005612b4308829f04ae4aac3f9889b1d8216fc51b82b300fa54c44b542b3856632ec8aa8f12856745547dd429fa5561fc441087f31136171414d8b0f0c6e136c2878517250a1cfc6178a8902fe3c4212bc0bd00f23df465d81011e05001e03c824300ca001c05780d91f6a3b1c09b86df161e02344618f7a84ab039c53488c2800f01e412180d9005601940258fb5000e3ec412a813b0fa6533c1ac425580ca00ac0038fb1097a4aac7d987f30fd6226c3fb880d04aa097c86e83592a6201f42ce86a90982129c12b8f0f02ee4bb40408005058e4efc0844257812a230a12ad2ab0fe220847d98c9b017a3dec587850f0a2e2a247ab8f0e800f019430884bd0b2232ec787800702760d6499288bb0a4a3dec17787d0800f32ec787809502fe008495592730fe61fac3f88007006a20a41778821131214940e081eb264a03947bd89690b8a27da06cc065009601e46878d89170600846c182571aa2036469e84e1026e08a412a425780ca360c65d82559566361206cc6b5029a03641ac8969058a04ec47e425192aa08244764001800208a2124c2a31b0508a60738e7e8413538c179837f06de03f203bc2ad00ed08066cf9399025205240b08f27104a27320d9c8a11152229c3f68839265a06cc03441818a123fa20aac09502960eec96f83bf070e0e043fd4143896a320c01140b199ba230c0588aa682672a9c8aa816500fa54c41ac41018d6a329c5e48095029a0f04553881681b307ac5e4814d19c622fa055c6a925d1019603c804b026602ac0aa818105ea092c080820900ca195c0a18d450dbe41e4237808f1b6236b46ac86d901b2364a0a1c29f04b21aac7c481430b7e4e948e6820105b6168c19284790eb60ef490b4209825a491406c81ec82874aac76087f11042050a100c25929724e920a1c4e1250a05fc6a14101830212b417a81550496019409980ab0096195c1008b9b0202050c6ac8cbb1b4a165c124420183d60a7c01982f50496096435594ad226e475498286fd1f124b5c25684ab22aa456491a84e30c16124491941e9a9ee355497092aa830307a409980ab02aa06020f4c04b026602ac0aa8065053e0804104803303d108260aa8133009653dc03280ab1b3a355412c92ab02ee47543f885bf10424a14760420180ca0a7c0258133015605540a181e981f6447c2748d9d1a821aac07384e104a23b020a1c1eb0066262414f93fd0a2201240a18259173253b20a1c033053e4b0c0a140d982a6478406c81e781361f5206cc0d927d505568888064826b04ec14e874321d1019609a81330156055403281819b3a2e345c48d9f0c3612bc1b281810b9a171c6cd8cbb1aaa029640c84aa80cb04cc055804b03aa079c355826500b2078ca6181831c2e039400f84bd19aa33641148ee100ca02943f587f70411079e70b8fee82ab04d40f481330c2202ac25e805f1aee2e2c5c3801f260e0a6c3f987eb0fde1fc444d882910ce20842e28fd725a2211428b86371a82137426f850f0a4a1c9454481551aaa14c49928873213e363c0f381c907c608020f4c1330156012c25e865703d1085e270890683d3075498387eb0fe21fdc41081e90d56099426494c300b2078c2c680e51512082401590fa8413018c104832d02ea073c1958080841313a4031887102d6082448341e9a60e1fc441087ef10ce3f5c96885171dbe143c0208a8927e227fc79241d586c2099402c93550426035c01594b3201607a452793a4826b2aec09a4155815605fc09984bd0c224c1c14d85c50fe61fac102889b0fee21d427f80810c6619742b941359c2e04d409980ab009641e40aa8dad1b6218449838af905361a148684155a0f212b432b81cb21ea1314559866702aa14e4255915b2a5a10e4a71805882ab122c03c8e77034e24a449885c50e921dd47fd413595760d82052c137097a1fac3fb817b0fe220843f78807101a007c0bb808f25da327404081bf253e546c05280390a5e0b441c687e4815704cc031807900de012c32b80ab095e186c84083652042418c87a8d6a815704cc031807900de055417a824b009612f40558b771ada35ac010861104b21aaca5681431aca0c7414e813500d61fac1988d671f1235a2055c257015623fa080d1110d4e12bc01981eb192a0754159810082ab0554099806300f201bc02586a7222235ac98682592aa60f7415b41558266018c03c806f009605548888d6682ab01e4025813300c601bc32b84ad2222) (ReplayFast.packedGroup 6 0x1e430d82b106a2411c9f38d9b1a82363c09c82b88203031c02f800700ca195c03c82430d3604cc0808ea31a6e4aa4752859102fe14243fe882102f627e47504101818e01e4121813300be001c032804b0cae01e430d8351095e411c9438edd0c52551c28440e980f2090c003802302a2499a063c079018e090c00382b10c3601949f38d83049213bc01140c780ca017c0638101000e03a405784e125523a7c65d8ec8820304b409b8e9e81d3001c30d80c700be019425e92ab1d821fac3f885bf0fee2034410810b01d20424469884b06b2050c03e40c7800e019402f80c7250e02ba063c06500be001c03c865706a20d6409d92ab0fe22084257861b208e02f40258ec10b7e0424a5a86a1261a144464588192452192c3a985aa80bf001c02f802f2441017e02f807904861a6c167800700ca012c25e8657018e04041578075029e05ee15795490c3643d4020935506c6322c26981d90b7652140f0942e829f07a46a781ed02ca0a3447e4101818e017c03c82430d36001c032865700ea0404015814f0b2205fc28487f90ffa1fb4410941f13f23c120a7c69b059e195c87a804126aa0d8c8f5814f25524eb478d8f2b0d1206120a7cf23078612440c281f30b761a0c291410180f2090c34d82cf000e019402584bd03d2353c9e882a0818f001c032865700f202c4003861b00f2090c02f80650096195c2578075208e031c015814f0a121fe43f692ab13aa2b4408089f2829f00ac16783c30636116409d818513aa1a0c3f987eb0fe220dc3fb8821060e412c01a84c10b1a0c12063c007018e16440bf85090ff21ff43f68821283e27e46ba40c78c3612bc82392871b3502c60a5861b055e0eec49282310771020e3a983a880bf001c032807900be090c05880c700ca02f4003804b097a195c03c861b055e01d4041876302ca159455388d31e3a1a842fe920d00fa1e1c50c812d1e25020e30d84af1e1e1f4c0bb93970fd612ac2928082818f00ac04a814b2156052c04a80bd055e1ad41dd9325124a0ee464d84a305fa031a058c079048602c4032800706b204ec95587eb101a1fdc25e814f021712bc30d92a91e1e12ac0bb92ed0a4a042a0a7c06506b203a40a182b300f9050e09d92ab0fe220842c488d929e903a67878cbb1f6102c603c8065000e195c03a80790486017c00384af00ca0d6409d92ab0fd621d401580bd009612f403c861b0202411c7d8859102fe4d544ee8c8a80bf0194003803da7a2361a003c0650cae01e401e806301620a8c0118c911526012c003805f007a02c40318079004622444e68c91141e220463b8d5a8163017c00382cf00ca012c32b8079016213a40748ee0816300f402f8201000d00f602f8007009601e405882430d36050c0998d47182a3aa429c814f1d8600b40f5803d02f6478487e8153049a026c22587d5035905ee25682cf139a061434186890982168c779414f895a351c16784bd283e3bb43f988a721ea12ac8aa85e10c1e3bcc3448664826704cc86c4143800e01e405882430d36017c0a1814f187a30fc0bd83a11e6105ee34d84ad059e27340c286830d1213042d18f36829f329c0ba85fb0ff21fb44ea88bb14b9050e00380790162090c34d805f059e050c785828d283e3cc43f9883722aa3cdc2308ab88287329c04a81750bf61fe43f689d50de22972058c05f000e01e405882431dc2256c95581338dbe1fac002956e8163017c00380790162090c34d8f27012a230c02f800700f2090c34d8f2719b6335c058817113aa1fac7f787f71eae060206cc09510be0bcc1c188c88163367c02fc0650cae01e402f806301620a8c011889119220d74003805f00f202c406c80630046324444884b5059e12f469f80f918de354a06cc6870c220b3c25e8459052645d49728835106605fc0be90bb0fee21ec31a834b205e412c05f88df0b8200e43bd888f0bc502c602f804b01624ec406c40e981ce138412840d980be001c05884b109d21a1c167804b097a03ec6a080e709c203e42898d551aee053c1548d8f0526270a058c05f000e1a1c16784bd096202c49f39399051204a40a4816101d20aa406c40e994d607ec0bb84591e35036678387e11f0d02c634382cf016229ac2fd8d770ffe0af441b8a52816305d40bb817f1aaa4bcc6cd405f800e1a1c30882cf097a01e4121802121660fec14a8269030a43b40d987f30b8602fc46f883727aa1c8c309888c800f001c03180650cae01e4058805f0546008c54980070162017c032806300f2008c4488359054634f4073813918ee35440bb86d3100e207c8aa845d037d02c6003806300f2050c02fc00700ca360c5518fb2800f019425e807901b2001c25682430042017c0588ecd09c204dc86c86df04521fcc0028fbd114e43d498492731f12178430781750d06506c33040b1800e2acc03c80070486017c06c8065016204dc096813b1d3e0d648f081fd26a902c602f80790486019495587f1104202c42708ec902fe4a12058c06500f2090c02f92ab0fe2208408487ef100e008406c93af1d8202c42df80e882133eec6118eca81d3097c074859102fe291c0e040e984aa3b22058c05f00f2090c0108065067a08a47be405f800e2acc02f8079000e090c06c806500963ef465d8f150a72329c0a68ad3035a037c9aa405f800e019405e825700be04a4553405f80ca))) (q (q (ReplayFast.packedGroup 6 0x16dc98e8f2502ee42cc3f8909310424a1448085bf19e62be20c2c183000a533c0a58095215601e496f802b21ea4d5438585ef09ee13ec1c4854115a5060e0028165095a00ac87a93550e1617b40c184ad064613d47c4806d0ea1060e0b28a0906a60d544584181940e158c4f5415b883e106c497874b123904062d58699098901ee256872f18120c8a037d1630a8e4472002c10100f6350400284b100f60404a528d451a9647b434a9163030616542798f89078a01bc69b860f09764a620a7d3c102d90406270807b01f6040427480e711d9040603d80fb09c2039c002803900f212d4a5281010d2a458c7c4814f1b6a369c2f4832f08c205fc59789cf159e26fa0a7c6951f12529427080e700f2060c0d3832f13b226fc34581771abd0406a52807b01ce00e46d884610b2a04046ac81770da648b40e341018306001203dd3b1000b04040028d41263a3b7a002c10109d2039c270800501f623b2002d31d09c2039c01c815b026e436436f8ec108e21fac3f8808d000a1fdc41081812736053c8049191094e1a642ce877f227e01ec1054181829e3fea0adc1010b6d053e4618af88203050c08080fb029e331c6a2414f81ce1384476832f0f3636942708229026e345a080c04b263a04047738dd119763a9a080c14f105e04020a7cf2d011e1b7c711410189c200942c884bb0452205409b8ddc8073001c080815b0072053c5588d8a829f06040a78038830712d4468418182b600e40c081010306058c0be8d868307056c0c08d3d004a13840c18d851aa204ac1144183830200e4080807902a2060c54091ed072a284494a81208307056c6c3418182022ac401cc15b0072343c0ad8039000e28ec704415b8302056c00393ed157e36ba0c0c15b020200e40038abb1c5505f619785b082b7051c080414f919e04020a3c69d2935050e256913a812f025c3a8413381ce341a080c039000e04040998e091b16014c00393b11b1504ce080803902660c9c7d941339476343a080c039000e040409993ed1c3d04ce08093ed0b6e04066898adb01ad029e2538696807300e405381011f86001c98e8fc8820300e46c480a78072001c05384ad1576521c80340a780723fbc6cf8007263a3fd201cc0070072040409984ad014e4e5c65d87ef0fe2201c41086d302863eec7e28597261243d433584c0828712b400382270b2e3e248aa916300fa3b3c2ca90f500562a242f384390a4d029e01c8101014e04cc0038fc5095a234478940a780724c740a18101000e3c5c01c8101026614e40038cab095a092c01090f526aa12ac8aa85e70c1e01f40a385971f1213d434186e5026a029a0a3c039020204cc256800700f23efc1e384711d9d050e01c8101026601e4003931d049632ac78b8f83275e13847678f571b2904ce7d9931d000e3eda080c039000e04042568ab3290e2aec7fe81cb08e23bba080c039020204b40bb93970fe2208494293af22220752080c0390496040434e94870992129c9b3931d22222be41b0848b275e138428a85171dbe3c944cd88f301da03d402090670f7a0b842a889fe8203001c0808ff08217444457c8ec08203001c35584c90b1a099402c81e329863ca407282650d56018c0c1832d12a205d40e788d500c900e60038039197604046c58d831b0e3614084c6951f11040601c93970fe220840968cbb02ee001c9428ec1275e16fc08081090d3a3e246d28d7904b211ca084cda904fe36ba080c03902ee4e5c3f88821025a4a149d786a301ad00e601c8101095a042488e85391aa104268ec869d1f12012c6ac8d4f1aae40ac14d89fa8203360c01c90571b3900e600380d71b16001c03c8d5d1b5e1aac7c4803901f336a42388d4881af001c6d040b7893a22cc45a40a782a60d62037cd410b2e350a032d09900d1017e0738d48809712b446840399f12365201bc7f10a1e145c9a0400780f2195c0258065000e036c031806f006e00e402f80a7005a20c43f587f7209600d430d82ab210207ac935820900ad029e003804b00724f446b5405f8072001c03c80db00c601bc032804b1ac63f8c7a6403980f2001c06d8065009600841a48079000e036c05b804b00ca00dc03188310fd61fdc2fd8175209600e400280350fde201c3f988a7106e0b3c04980f900de017c01681f5097a097c02b80e5014e1a1c1fd8269017e0e4c122888b0b59029e0108eb709c2251c05340b780f2001c06d804b00ca00841a4804b00ca001c7a7803700f2036c03180f900be01bc3088eaf26aa33748aa80d700fa03f4342866d0c5a0d6201bc00700f2036c031806f00ca195c03a800700f2036c031806f00ca012c32b8037016e03e40e582cf097a144487a91550bc220c43f988a7017e31947ba86890c460e844e640f98042076a05bc04b000e01947a4807901b600dc32b81cb00960194003807901b6018c037803700824ffc7a484ad1e9e313405e915519ba01f4076815b063a21bc0f583a11e9602dc35e40379ac62dc45ba8d6d006e20c2074c82d210207ac2028146818f29fc64582b1096e1a84986853b092a185c2d5405f9ac6342c5b88b751ada298469c4053a73200bc551804100a5008e0208a9e800f03a408080c7059e017c00384bd0562008c9f38d4101f23552011c0e90202018c00380790546085401140e98202018c0748007096e031c02f80650cae) (ReplayFast.packedGroup 6 0x2cc0038005001605540c18079034e000404f8039000e06ec20a8409083e248448f892f02b6518c1e840b38002001c002800b02ce05540c18079034e00e417a88f9124e094c07085ab03ca02cc1db827104f23c6448c93df051e3e52059c79101ea03b401583c9123e51d449883ed0c321f14059842483cb01e40d381830f22038404f83c912360b340f28f95051e24640f9891f28ea24c4104c7c50f82248417f892a83e7483c201840b07fa24c448e892f12421d2c41f931283cb0a9c0ddc04d12310556000814b012a001401c82f500f206ec99283bb095251cc0f2914b050e0554008925283cb112c7c2838305e506ee00094cf00f206ec9ca800102964284a0b41bb800206eca6781e483cf3fd49d78e1e83cb177c9aa41bb8002533c000814b00f228542a0826326a900060058005000e3b8c00580e70376002c0008099278203ea0f1c12b1e51026600280071dc600140038098839f13a44da40998e6a05ac05340019816002c002800700023b8a026cff5052a387a000c00b01ce06ec0058005000e3b8c0038039000a002c000807905ea082404c8109014e14fc27484e10099013e2be9354809b03ec4b8895505ee0bec4a089350812013c026916d1876435a04cc1cf29fe026442b40a789d2085a000cc0b000a002c00080a701ce06ee27484e111d900060038005001600e4053810905ea01e410480e709c206ec00092808377001c27090011c4e4ebc1268f9a82cf16447f5410992a2387a053c0071dc5002e00594090016059c2568005014e14cc08440a7814e002c0b3939901f6001c002805f028701e405bc1a703062392053cc0b0017001401c8079014e02dc55981a7028606ec9888451000e060c0b283c9001623e449880e10e06078c08382951e5e3ce448c84bb0eee1a2c3b9840f082e0ff499692e5123a24bc48f883705921b9c1d9830f03ca213c12088431d89078e17a8e330d1624ac3578d1b005628720ddc079000a029c05b8ab3000e060c0d381650b46249c47c91550b223cb40968e26828702dc0538165000a00e40038079034e060c0a184610376078a0f0cf39197640120ddc8f9020e06ec0f08f3883c7389c719859103c3168c4934143834e2482070ce2f025a3cd205bc6b5014f001401c8007014e114405b80e103ce3bc2070c007000a02dc08f80e7014e11440f08038816f029c002803905ea050c05b814302a614e42568160816f1ac403c843721f9029e0028039000e02dc7178ef1014e0f3c79a40a79de238bc09b8143014e118480640b7800a00e400380e103c6118405b81d99dea455477740b780721184002800701ce07cc105829521b200743f587ef0fee201c0ec8177016e229493c80810942136c17f8f4683b3001c0ec420b800a001c100ce3303f7455471541f3800e00140f48471079e3cba0f4c007023e039c6f083f91c4d078e07080050072001c0f181e79d56374c0bb812d269a1fc4410917083c703840028039000e039c08f81e183aa43643f8882103b74e6c0df817703b33ce48aa8f3283ab001c08f80e71bc205dc0d6c1bf103a2014369418382ee05fc797411f826e04ac6f040e1895a001401c80070a72054c08f80e108c2050c7198471200a05862cb8abc828712b444a411f82a614e4a9c8079183a43f41dd91e1002e026404d87d5035a112c8a5856722fe1d4418986ff0849038607380e08213165c191875b00f61b12070c1532a7201e4475950101fa43f48f081e708f5029e0a98904800b0384084803905ea029c2588143014e05840708109000a00e408f8182830b15dc2bd86730925060e337906b1b3a1a544bb8da30d16367a08fc02f09621a642ce811f02c6265423a416181c212c49d990f526aa13142ba866b0955029e0708109000a029c01c4143a322121a053c2f5014e0b041628a490cde42fa053c14302c2060c0538d9c8307129417a90f526aa0104a9d870b0bde13e49ff83890642217c0b78a490cde46520b0c14305ea4644337848724da04060b791931209038600280e1020205846cd816302fa36920b0c17f0b2203840808005021200e40b08d8f11c235540a4817d1b3905860bf807902c609d40be8d9311c23562070c183021200e417a82c1058a05840c28d150786369c6bc813b00d211649d780e10fe1061617a807902fe24640d39189009624fc22c8d8e82c300e417a8109058a0b0498e81611fce4c742c8817f1fa207642db4183821200140ea8182820312c4002939902c604020c1c109030a273401c81831b4e289468c41d993f2425c4ea4185800a04240c281d589620aa40f59123223a05241b441c782ee289a0c2c0390212060c0c281c185ea25a41498d10830b00e417a807903060014019810903d607040d3818502de12b488e854b218a19bc24389f51241061603c81a7024606146894123820e048a0e0c04b1312344c4fd8d9a82c304240b0803883072f6c9aa4161809601e40d382f5294a19bc2438e7714c50426002810900ef05840178076814f1a54053412383da048c6ab41018202130a084c005030604240e08d131aaa367465d86951b36029e2f484c523da029c26441c19b3a1a54a6193248213001402581650212071c0e04109821205f20e3cd59173232ec5538da4838305940c2c14302fa345a0c1c185030606ce98e8fee830b06140c180050072)) (q (ReplayFast.packedGroup 6 0x8c0028039079218a40b98007014d00e60008005004612bc26a80071dc6001c03c810909c2009411483c31c2e0d42011c53921b6000200ec4bb0d221fdc43a80810ae20b1c3b8867c800b409c000c0050046035c002801d00a600e4011801d000200140b6939901ad00e6002802301ae00749cc81492761008e00e8023013200e40178163132a2a9a01cc039000a008c05d800100f61164003805f000e35746a48177025e06b204cc0bb0046001401c8099000e35740e38da88177008c00e84b10002001401c800702a202ec19186bd019e017c07d807b08b2037406589b281bb1f3c7c440cf82a254f455340bb80460074000800500720bd4003807904ea017c07d809908b202ec065c1391a9102ee0a889b3090e1eec8c485a302422a444dc89b728b614144dd4099800e008c00280011b2d008e558801d800a007406b802300720014000801d00f604ec52e80690fe22084559803908b2008c04c801d000a001c0c180bb17950266002801d01ae2acc0118039000a000400e807b0276116452e800700d21fc44108099017716446d4409982762f2c0e48175194e017a03dc0071b2d008e00e80050165007601c8007000a0004011801d009e29747ea8459013200ac0b7919305ea01e403487f30fe220dc410807b1e5205dc0208181037e439c16280e519ba1efa03dc00708763ca2027c0071c3d00760118001000a00e400384ad009e165c00e802b00f6297405d84590276032c79a8177272e1fcc3f8883710420104260843b01ba06fa065c13b08b2032c28e80ce81bb1a0c87340cf827601a43f888210fe6220c22c800708760714799817522aa503c79c87710fcd032e03487f11042001c0ed40bb800e3c844e68177025a4d343f88fdf10424554337916f198901ee01585970a6612b40038e2f1bc2385422c829300f6456c87a8041098210e402b407b825e05dc5e285970a6612b407281bf103a42ec55384ab0176130430792930d06439200ec079007200140008023009e032c52e8007127a05a439784db003a01ec03487f11042033c2ca8533095a05fc255407b82d2165c299838f00f6161a067c00708762334755401d9db23c844e680e7147200743f7880724f1032e0038e151ba611640ea404f804600040028039000e060c0278a5d0196116409d915f00d1032e7908cbb0785013e0038de11c2a071c713404d800e07a46e940238002001401c8007009a013c06e81071c3e1f8c0038e1f14ba14fc03487f30fe2215441080cf08b2032c0ba819f033207142c6910519be227c01140cb812a00ac0038bf1075e0fbc1a080cb09b601044ff81eb03ce3e52083c62902e6038677180e7039d0376027807901ba05340aa40dd807200040038005009a013c06e8a5d127a038477880e7003a01ac3f888212736041a070c0070002001401c804d009e037452e84ad208e14fc070859502ff076449e817f08b201a43f888210b2e039c0df81750b0e01ec49e80690fe2208407381bf02ea503c36f808d1f12290422487c304ee27020bfccc522aa3f7a070c007127a297403487f1104212b4823860f01c2116461480211dde455477a81278d1604d2070c93d0a7e165c25690471db2039c03289c502ea09dc093808d0dbd03765e280dd029a2a9a06ece1508b2374c073813901ba165410040dd9c5e3854149859705ea27144dc89d103f650a2027c001000a00e4003804f1c3e29743f180cf000e059c03487f1104203668a9817f1fd5033e0038fd4809f01340008079009e00ac04a814d194e0f5c1e580c508f6037492483d900ad013e002800701c200040028039000e013c52e893d019e01a407387f11db23ba441089fc809f00040028039000e374c70a8e2701ce04e422c8669185101360728001000a00e417a800700f2013c015809501da03d40c58cdf1c3e33840268fd50fc6116403487f1104207240df816702ea03645f883c1071207bc48482390475062e0a683d702ab4b7c553404f80020014003804f02e618a4053c0a71dc5041e8069155200d03862c88595200a45547fe40cf800e24f4032806902fe1fc477483c310422332027c001000a00e4003804f1566164417a85990786400422c8293127e062c162404f956600040028039000e01e42fa800b02fe3ba41e18e272002116461490971021002e17a89270b4619bc4ce4001800201dc002800b009e035a059c0071a35013e0278001005647ea04fd5111c3d013e04f81550002002c0028039000e01e4027939528ae02cc70f8f2902ee041c28780bb124502ce00380e101663572027c09f02aa000400580050072001c07680cf0176013c79481771246143c059c1770252158417a8927034a167422883ff082a10643c093e3123e2464497842d08861c9c1ed80b31261069649389210b3a056e2308ff8809f000404f80ed02aa002c1e480050072001c03c81a5085a113c2208447009e16547fc80ab1fe1033e0aa800b000a001c06780e19e52041c70f40cf82aa002c1e480050072001c03c81a5085a113c2208447009e165470f8f29025a2454a3a8902809f15840678461009e2592067c96112fa1ca48eb40b391ba1df204fc1550002027c00583c9000a00e417a800700f2069c0c1816701664e5457f892705e616ac48d8791059a08244989475123e07cc48c82f705f22484067892a8167) (q (ReplayFast.packedGroup 6 0x12bc88793d102120a3414482f5047a08ac186861b266e20d4255880f022227cc135925b019e0eac4448f9712fa1e343ba85791f1d0446257861b09561494893822b221e05d4016825b03d620b41ea8301075e04740468111186d042614486dd27a2386a083c28901fe367c083811f061a08f408781091a25043e07f8d9f095e0a441468d8f1aee4f6c86e861b105a35546a084ab075e023c09885250abe043a08fc00101fe367c2578d2b17122e3414488350fda04246898291051a363c6bb83bd27b611ac30d8d55095622ac9cb92ab012604a4098819321aa35048dc80f30c0d04266ce901d0d4200bc274890f1309041e00080ff1b3e34ac14482c7224a521207fc289052a0a3c68990751aed008e1a1802281c3038425540f98546036a074c7750b262c22070c6eb01b2161206ec14f2731036629e8a6480a703a4933400780a6001a067c4af0d4a033a06bc6891621033e30d82af287102de352861b095e420441682ab134a1c6421e87590e9a4634323865b016d02b630880ac8197456453786d6818f0a64a5340bb80d2407c2f840b7a10207ac38c8019046a0bca059c59301fd02c62568554815b1a148e540a787760d6204fc0011d2502662c892ab19721fac43a850b181d02062048ca102d501fe163893880f7011c0c99315118a39f42338d8080eb0c1c32c830e80b735040958d54803b1a5498d91990039013e29c91c880732a543bc403580960c72003c03527610016837805a80030004002800700ea4f447f8400180ea0004002800700723682000c07500020014003804f19823682027c075000a001c6d08075000a001c027885b1fe1017e2708ee2809f00140038ee31f2a13840f340498dee187a002d027000a12c403a90431b3a00e6000803580524e648fd81d72765009e258946e8047009c0568fd6803b2a0436686bf23da0d4c8158049001a004c288835b0bd21a540119163094e19ec1e288230cf2186438790ad003a1db2011c6950b520f1425384c4800b0014011804f1b3e013c01c8021000a008c000832900be1a54815803500f616fc0408a810b3e458c33d90f3058e360c9de87f30fd6226c3fb8d771b4601fc3458c1a81031afc8f7407b86b617a434a8473206e181202fc04f000a008c6ce404f800a008c00085a5095a458c6d68005000216942569163091600e401180010b4a12b48b18af9009e24044e984e10a1e14546a28b3302b20632027c5a5095a458ca1d8d868073001401180390001008e0118001228606ca011c023000233048a1931d06c2017c9d740238002450c2db4005804600146cf80010b4a12b48b18dac800b008c02780050c4201ec1ad85111b3a1a54300902b0bd247b402488230cf213d43c18b89044101ee2569308800b008403d93bd0fd61fdc310800101020d6c2888d9d0d2a40ac2f491ed15020f14006804910460d4c35f86cd0b521c3c002876c81031694256804b22c635646d28a3324b216046c9407b80020ca46c180010b4a12b48b18d8680f31a548cc4075a286000202fc4e11dbd013e00080230073345c34a931b1a25008e0f58001005a01041b191fb06b647ac04c90230b3e50c40ca401d82ae4cba002c1eb054e50440e94001800200140038f63003a00140008d66803b0014000931d1ebd00160038001003a00145588d6e803b001425a913b000a41ac0008005294a12d49d88d8d1ad500160038001000a35bc5598007000200146358c6d21ea3dbc2f3801d1ee61a84291401d800a00040038f6b003a3d446f888310fd63dbc8aa8f770b1e4d540fe84f310ea1fcc44d84bb00f21a2c4618f45275e2f8c26d8a7b09420f2c365856e803b001c000800515763dba002cab3000a1a5425691630b461ce2002c0011ad64c74011804b000a185470b8001063a55cc7b38f4d0b1a1b2c2958831003a1faa011d31d095a44ec00281470096000418e8021294a3db47b38f4d1ee24ef425d86cb0a564d542c78cb10fd500166f68001800a001c01180810001008e000948f007200140118001000e017c3508e17261a4eb47c4858d013e013c0038f2925561fc4410800702ee07140ad8fb680bf001402f80071fe1017e00092a9007300e402f8001000a3b4403c8075291e001cab881630a222e8c063407580720004011800500be3b44161807b095212bc03c957102c601d415885db0ca610f441d405f814e01ec0008023000a12bc003818300f2069c05880b301ae048c2a584c7124e1a942ca805e816300e4002802b0f69029e9e8800080f7322c000405f83c238ca026c54b095500e6002803901ae00049548023000a00e4003805f01f6050a01cc039005248840004039800a0134011803902d62acc03d404d800a0004011803902d201e470b817a807300140118007009a4e6407d803901c2078c6a44039800e0014000804d00464e6402f80fb00f200e405b404d80020014011804d007213a40608007042e3b8a01cc4af0a6600e40b0404d8046001403c81a7000e060c02688f9023e429201cc6a5095e1d5c2d1855b00724bba04cd355092243d201cc55b0ab21d5426784ec8047001401c802301ad00e6000948f007102069e88dae80f702cc00380f88073000425784d5004600140008039009e04ec00381671c2e4aac3f8882101b23eda01cc039004600040028e17000e01e40588fd48073) (ReplayFast.packedGroup 6 0x1a403587f30fde229c43380ad1fae3df2034c29b1efa478425c80b31e05014625684c30b464f440f88caf156601f48a191271d963d347dd84b901663c4c87a867516fd01260048041009201447da93d11f6501460008e6d193607c40e88caf005200b476380af1c023dec58781370c5e4ccc7a440498002010481d86571d064f4442d800704263a1446b8dbf00560a6c2e283291c76040c78481371cad01060008d2b0012476c6c1400981060024343807b00920104a3b86771c3601040248075005a443c0f591f5224e0b9401d956716aa014403490ff2666435416f91b080eb449c8878b5510da2a5a034c02d221e07ac8fa912705ca19dc01d956716aa1aec3148cfb03410146016803b03d6006489382c70d0e01a49f287f3047a226c028902f0b7e43c410e80d10c5637fc999831e80930004020802d0d0e184433b81eb1b7e019412f802113aa43b43f9889b205e16fc878821d14b61aa430686d505b5010634380411546012401d910f224e559c16382e500ea320463e8df90042019c3f9889b106e40bc184830b0b7e08f402c902305fa3cfc08484611f2d01d6343861115822f8c44e87f521662ee45dd8caf01dd012600086870c2239941118dbe8083000431386571d06334c66783610c7622743fa81d1216600a470d40098106002403d80411fde019432b948f0c3601d4aa482af115611ac8879127095e033c2558889009220b408f8a9708021c1c3d28ce48093386c25784ab221e0274928933308ce176c4a186530092514c4a08501129502767af910f013a14940ba8edf2aca22cc47e81171e49027601d82f5005640d203ac61b00ca01d4091882c80eb0194a47803b0012449cab382c705ca01d46698ccf1c363f4482f8435047a3fcc930865f0d4a22b203acdf91f0e27543f988370616116c22c8f970cbe3cfa032c0011d050106000804127a23a12020c083001201ec887912727a251dc1638cd719b632bc0e88f931dc200a470e941f20be1fcc3f7823d047e20dc403805901ca034c8cd80f71ec253c44ad9425040a07e400140098d0613240048683235d00262c6868905ea195c00480411c3a1efc66b8cdb1fee443ca3b82e302ea32bc0b88f611dc2256c073806480831a0c9e740098002163434482f50cae3a147448e831b7e0b8c2ce8e571d0212e4020802d0056399471d941f026e039c3f78099100e0024724404180023a043448e8917c20bd432b80b7000212e474186891d120b8c72b8dbf00ba3994146941f0fe61fc43fa88371042033c73c94fb08b2010464583050a4a01d443b400980120d4473c40839b3a02748d78001021a163404e8b89171a34ac17a8d1301fe1a243438da31b3e197c2ce84af020e359c6cd89d50fd621d4aab8a2f0bce13cca4c8d550c360b7406780a5054a1734041410d813a556c68980ff0d0e4c2c6cf41078522033c6c7409d80021a0c69580471b3a000404e8d9f01fe344c6958087000212c46958657098a182488186a92256366ca278da31aee1dd42e2899e81ff02746cf861101fe088c6bb40ff800202746cf807b21661fcc44d902f1b3a17042f886e30b7e229c41b87eb03ea18445c48b8d170e2e2c6958b4d2aae28bc2f580ff06160c3c16382cb047a276c06f81070716091441581091b460d2c3a08d8f0fd2132c4c941098d521c5c306410780022e245c68d2b03364a6c6aa93f31b3503fe0008d2b049e00042288d2b2aae17ac2f08a2f0e7e18445c489cb0cc6366c3cc84f90e56368a04ec07b020e12bc5c48b8d0c3612ac07f8d13013a359c4ea87f30fe220dc42a882106160b1c6ce81090d42033c6c7909f021a355483091351b3504362a0854321460cd439f875307ea20641d7914a8213000404e81091aee34ac07f8d13003e12bc30d84ab0a4a043c1578925290a3b546aa94f7002a0ebc035808b0fd605d4406810c821f000404e8d6705ea34ac07f8d13095e186c2558487213e36743508a3102de553408c81110115027600081091aee34ac07f8d13003e12bc30d84ab013a0abc6c7810f058e022404391f90223005433f410f800234ac5c6830b0ad620d46a087ed028255746aa4109a0de420468982c71079041e03d81071b1e0abc04e410788b611646d1865f1acd03fe158809d92921a846ce407b813a01ec07f8d9f020e35dc146828b1a26363c9e280cf1ace11846d14107800203fc6cf8d2b17122e3414490751a260a440878d8f08d6186c06788ab1b46118404990d504ba367203dc289020e04440848289020e0bd432b828d024227cc9e884af019e186c7cb84ab08c2024c346807a8243195c235861b105a0484091d10f095e47e4255412188a2047e31683bd27b600b401d81eb00324204416861b16aa443c25780cf09560c042248ce509ae15142bc87070f19041e000828905ea195c08f409d80020a2417a8657020e027408fd3e71b7e0a4414a8e7902f63a1204ec289013a04469f3910f224e05c45aa811114ba0a5466d8a9682230a249f3817116aa449c8878e1d17760a4c54b8e0c813b0424146803b05120bd488784af0222047c016805101aa186c0f5882d068e12ac00c811d0139047e88781750076559c25782892a9632044f9846b0c36033c93084ab11123e5c75f8525023e3c1c098855f2449047e951868d022e3e3c53994e48223449c163803b2ace))))) (q (q (q (ReplayFast.packedGroup 6 0x7b2102c4b1038e002417690e30c42210496a41d18a4a12a41408283002a0ebc971808a83270ca40fd4079956601e20b3c109069606fa03cc19300ca064c024807902cd062e0248166829b1bb43b2410f821205543ba81f881cb36ac072900327a23ffa072c14d19de449c88780e51dd633b49aa90f503a200b47ce85c51fda12b426284c308620baca7740e5829a33bc6768caf1b55034e03e861b09b6034c08782050ec6062a069c4db042e0afc06994c10315034e26d8005032a034c07285bf27b23b0409b81e909c6062a10bc74f040a0ef40874205800a0654257828d040a16fc32586a1024507b60f6917d016d07b625681ad098606c4082812e835b06b400381f88273189c09c86a10d2a07ec0d8812f098612b40044139828206c46d684af027106b600281fa816f02dc68481b103ae12c409cc12f098502de0eb81b1016e35446ac86ab099204be02388c5145e559c06f86c8816f35646aa81d716de2dac0978d5b0d4202da097d1551abe07b495587f110421fcc41b829503ae04ae023820e80b7068c02d8d370272355439e8d5280b7068c095812f00b61cf469f41a394fa34240958d06833f274c0fc4151852a1fb485d806b0be204a497840d79ace054425680f91ad2035c6b784c30b4635c433387751316145428b84ff135223dc5cb899082a312b40d684c31182231207ccab31acd035e06b81ac81b70bb48718089002a010c9b693490351035e023902b1ad500be3c481a3005d02de2d7955680ef118424480d680a711343ec4031a6061e3c017c44d011100260248da0800b00141938052800b0014a4781f8800b001435384b714e2498c32a80110576186c142840d05020b641698731261e0ad499f81c6800b0ac4002802f2039001615893e7001200140d6400981b6002403b82b10cae00c435080db05624f9c07c81bf028e04e40d980b702a209b207cc0db00a61a842b2800880a70ac49f38140806300c402940db85624f9c0f8407780c603e2003c077033e12c4003806301b6012415181b303e222440df8293190600040a3802509c2479c0a881d7167a202c44d834b22aa04220ccc5910b2a053203bc19f00c6036c0cc8049000e18440f8868715822f8c270850f0a2a22640a3807710fa455433781bf0f6e04220cfc04900c6036c55f82a2800f195c0034199832a03e40324195832a090c0cf931d0331085614a896903b64c940ec408d852a5492041c13701ce4aac36f87f1011a208404140b5aa6a45645bf4057816a015a109c4b52601083e2ca868b13190006000884684170004747420980022432100c00117d907fe0008e4e83f7000469841f9800234ca0fac0011ce507ce0008e5c83e3000469341ef80022f620f4c0011c89079e0008e4083cb000471e41e3800238d20f0c0011c6d076e0008e3883b3000472341d7800234820eac0011c95074e0008e70839f000473141c7800234aa0dfc0011a5106ee0008b5e8367000469241ad8002348a0d2c0011cc106860008e52833f00046e341998002370a0cac0011a0906360008e4c831700047444183800238fa0c0c0011c8505fe0008e7482f7000474e41778002397a0b3c0011d0d058e0008e5482c30004737415b800239620abc0011d1505560008d2c829f0004746414d80023a420a4c0011d31051e0008d1e8287000474a4141800234ba091c0011d2d04860008e5a823f0004734411180023942087c0011cd504360008e9a8213000469a410780022d72081c00117e903fe0008bd081cb00045fb40d380022fca068c001179d02ee1488591141502de0fa8a030eba4dd49239360816725c44bc850112e50296052897f131e146447740a5814a261c28688ec814b140c28088f4813b04ec4424083a5821dba009c013001a031203dc19d237e548a03ac015247101a65a1852113cd014614a80ba809b012400d8683099200043418f890d0e1a242d18e971d363a4425c804d291e090a026c0010b463e24748931b1cc21634256804d0252153c2a992ab01321fc47278821185e054c72288cd1989013600085a317ee2fcc98d8e61095a01340ff8763198a121c22e864f0276281c3248a2c809b00042d18bf717e64c6c7308f89095a136c2a6804d1c8a24cc32582610ca1013600085a31d2216340738cb91c9e4d541ca920a8037012400d804d00021a0c98d8e531ce200040d886831f1239bc5ec81f1095a195c02891af098245546de807d0cce1a143ba8e730e6607fc3b18359090e117409d8a3480a300043418f891cde2f640f884ad0cae46bc26091551b7a153c2a3854d00fa199c25586850eea39cc4998e39026e039c24289bd05e22962026cab30002013403e91551ce101360008e6f0eea1e4425c84ad0cae163c00390f526aa450c6de85e109e61c44729804d16fe36543078e390cc24abc450404d8002394c73781a71c8e04b40bc929913e229d4307804c803721b425684c30b4601f42628683224e0b1c8a18ab303e20744657800f003600a4016805100f601a47a58f3b00ea3d3a03dcecd1d92373475e8611015a0a6c2e2820e80d312b426185a300fa449c1638ab300d2380c6fa8e0700eb02b44328fd680d3195c25684c31566168c27e807d098a1a0c89382c7221e01a47de84e109721dd40598f1516fe065c9aa920b04e647840ee8ab680d304dc308866d06b2) (ReplayFast.packedGroup 6 0x1ad40b280d7016e04b403f8041007a011c0458d851b560a549a687f30fe220dc410820e8117035c05b812d0082022c38280991b6212e40be8db68117035c05b812d007a026425c8a3e80ff007c0d680ab1a3101be2d19382806714d49bb919b22fd007600e80d7228602f200ec06f008205540538033003e369c14a8a2f099a555c00e8da9172a2e4405e84db158242cc6bc87f31b4a226c41b91550bce17ac07295310c260f0c16387dd132501be037801d03f2011c01980a7003e36cc14a8ba3174a02f42569557145e133485987f30fe236bc41b882122aa179c6db85930d161c14309898d016e0b1c0948b7f13b60bac372406f8972029c01980bd003a010400f806f03f6184434390b30fe605044539155021e4ac418a406f806612e4053804100fe184434390b30fe61fac45393f32aae28bc05b85e106a6133427d806f0cc901fe00f8b9d10da011c01980a7008201fc517887f099a13ec3f6837301be4364a0f808b1a8e0c646be407f803e16445ce886d036202f42568041035a555c5178dad09e607f426684fb0bd652641b980df016e3d5449c876f21fa2dfc13d8a40806700cc43d81ad003a346c0208d150972007c68c861116ae065405393f31a12555c51785e1099a13ec05f806f86e60e0c03f4033817a01bc0d684db003e3464053801d1a362b0468680411a2a164425c8611032a02f406184e3145e00cc02081ad1a2a2d5c5ac819509e607f427d929923ba0dcca9540c3835a200c05e84ad032a2d5c26d80410f36341c09992791a12345c29c8b7f2aae28bc2f584cd09f60fa41b9827b127102f600e8008814f00740048041007a361400e8d8b0972007c6c48611035a343c26d80212286035c0538a7d016e2c3c60683311ae634f43f5886300d61bec24740a7807a02f469e81f10a7200746c5801f1b1206b468780411b0e4554517807d099a1b6405383e8817b00f40f88041194e065c061406fa286035a034c7371a890076063801d1196367200ec0c7294a01bc06780c7003a035c03480bd0082007c4ea8db10fe621b4517883706a6133427d837306fe037c1a282c70c2636b2037c4ad00dd031e0e384ad042d0076063801f02821a54a4d801d09d1033e01e8a3c818f01048a18a1b07c206441b980c3a41628ba05ec03d003e0a2405e81fb1b12445c1468d7c817b0a2401e8295053650b40f840ab808200f400f8d891b4e1c146da409d888e04740d44069835a345c1978041835a010468984ad0a66447403440418082027414a803d053635cc05e8b8303e225a46c39557151e28ba04ec0c70156027455981c6813b027425680ce813b031c09c86950d0600f4061809d1b1600244ea807901f2165c0208611007a1fcc3f7889b100e18d4a98873f06b24a4c2ee8165293e136c69e89c9016d0276063807901f21a5434180410012165c984860f013a1fcc3f8889b106e208431a873f0bba04a409540c38272010403c80f9007a01f409d80c3113a1fd49a68a39016e442c6a540c380f204e403685330b2e031c34a80e126122ea46db803d00fa01040d6902f0be216fc39f92930bba133402395570bf2030c7f08d7f04320a9c8ac827309ca54a40b4413b818e1a5400441399f12033e00488cb018f2acc6ce409da1660102034cab30011010600f8ab31b3d00f600f803d23b607ea01ed1db0282071c8aa86ab038e4c6c06b84ad035a065401e8109008204a453e81370a72051c02583d7179207e40878373189e423c342908900d1010635581c72636010401e905701ae0554084859303f2043c30884b90d0a01dc29c815314aa483c1f58bd680ef035c0d6819500ba02dc515852b0bfd01060e386ab00824c6c06b4041837e01040d981ad032a02743f588750fe6226c14e86ab007a05548aa810902ce1d0c2c981f9018e012c664849f148602da020c1ad032a06fc14e801f0042064c06b813b062e1fcc44d81c722aa059c104403da3b6071c8ed8f890d56050200fc01f043a48249e8801f095e0aac99b8207007a033c5cd8c94807b081c10e801f21020ba401e90270272074402080d7040a0dd45d48ba500ee2e52103c01f210200f4813813903a2010406b86a5040a0dd45d48ba5172a081c23082218eea25f2102c205003e0aac99b84af0c3612ac81385cb0ba646d40044205803e0aac30d9027095e194c004876314d904e600f81d1241e20b200fc01f0271074681392a9001101068a1804082734f441b04041a04e002200fd3d10272007c0204139a04e36ba00fc5f71c2e00f40a090272286035c2578221044e081409c861b051a007c5bf84ab14fa02dc03587f30fd620dc40681d108c236c20e8c30b058e074209cc0d7007a12bc31e822302722dfc53e4227844e15946c94227835a345c113822900f23692113c4af044e0bd48138297079208ac06b813b08b208c4352930b0b460022118d0271b5e15842578667090e36c409c8775155d08ae8a180088453035c09d82970792385c01e8459095e06b46d293ad090e04e430d92a9140e411c0b742279b3200f209cd3d1204e36bc9e89027027236c42578da50eea199c4be9429122904e69e7807901f212bc31e9047027108861108db084470abc33742218d1236ba10ed3d1028108160d68d1683db0f9c52641ad840a12d40f681ad042f410c0a041ed840a12d48a180d71e1a)) (q (ReplayFast.packedGroup 6 0x55a005cd7b00964c740ea40039566007400180e7000a065409b801b255617dc36f87f10332023c41081c9273611740ff80d3126d000e005800315460652001c01d1566002c00d915509c204dc95587ef100e039c0018867045a1ba436f8091066e1fc4410939b0fd60174086817b0332039408180510b8214a44668746801712b400f8195026e43d495587ef100e002c369952d16fe075200fc1b1156100760d8801d1562065200ecabb026e385c04f84e10215006e00d817e8017002c117837d070a0de4944400b803a538c00f800b06b6062a005d4312032002c11b837d095a4bec058855705a6535200fd4e30bd61694032400b807e002c8e8914309d1002e00e800b29c500761178058801708bc01f82330056015a004c1a110a60482000c04700b6168c004804102aa002c0a3801d01ae03ec2c8800111e10076023805b0b4612b4004801d25f6067c0d68009032a007c0fd803d03e20a54020815503ae184438d400b808e016c2d184ad001206b40ca801f03f600f40f8829500ba01040aa801d001605644e981f90c221a1c25c92fe8017011c02d85a3003a12b4abb806f007a00240f8804102aa035c51581a70b22002a02dc009038d011e00481c7035a00240ca8047037e00f40f881090082055408381bb003a12b402d8621223a012c29a81d70e0a035c2d2815f28461d843a89377080e01840a380c901e603ac17381410bca2a12030c009008e06fc00e801f007a07c40d68195021201040aa805b0096075c38280d70b4a508c39f84ad223a149431081fb0d160a543eb8a990fe60ebc44d82670c7217140d9405b895a002402381bf003e07ec01e81f102121a2c0d68195052a01740208155003a07e430884b900b64bfc094816502a6057c03f81d680b70104004815503f212e400f81fb0c22043c25681ad032a008402381bf007a07c4084868b052a00742c685a500ee54cc7d740478012007c0fd8109008e18440fc81410d2a01040e384ad0e71011e0048141001206b40ca801f03f61d0c01e81f1052a1a2c31a81c7095a22743fa805d003a011c0108317026a04a406b85a525fd011e020800902aa12e466381f88067559c09f400d812a02140449473001a010c19d84451966259a004c03320b20022019d143008e00cc020803d003e06b406b805b0b1a168c27e845d090e01840348d191a1e346c68e8d1103821a1c3ba87b280d3168c03084ad007a007c01080691b2e36cc6c58db70e0a1a2c09a80b70c1e2dfa034c03d003e01a46c4835900fa1844342813480d300f422e801d003e29744ea87f3113601a41108db480d340bc246897080c3010401e801f035a34546d38d85078636a407280210c221a1c09a405b808e00cc256801d008200f400f81ad286212ac2ab855502521cfc02d8d151b4e36140288da880b712b400e85550e7e155c09486250c1e035c020803d003e016c22e84870f0e018401080691b2e36cc6c581271b6d01a606b80e9007a007c6da805100f901860d68d1b01d2347202dc4ad003a155439f85570252035c02d80b72aee01840d68d0701ae007407d80e70b2213844eb4061807a018403491551b0d01a600f80511a8e02ec4e64061807a365c6c580bb1a91016e094860f01ae007c030852b00b6020c0108a5d00d61fac3f893f3104201a2041c01f035a346468d81c1279501a68308d9680b7018401e801f035a343c6c483591b1600840968611097248f418b4047806612b42dc4033895a010402385a50066036c88e4033808e169406b8033095a007402081ad00d23ebc02d80b7010601fc04640838082022c6d44069808e169406b858d006601040d6855300d236a40458d1b1a92020c6ae40698e7e011c2d280d70066010401e801f035a01a468a8da71b0a350c09b805080d31d8402385530b4a035c01984ad00d202dc8f0809b10da02d2034c0d7020a016c03f4047806612b400e81ad008e01a42ac8ed70aae1cfc3ad876116fe14949bb8097014e02648a180d7016e068c03f4099895a007476b8b7f007a007c0d68db31b1635246ae80991a35029e8c5840b24710266256801d1dae2dfc09885570a6a156402082952a4a434c2e880d702ea427465b81de812f06b43cd8041007a007c68a8da71b0a350c6ab8dab02620a543458a9921d20ebc30892391b5101a60198041035a057c0a980d7016e01a4046cd15079e350a034c15302be035c05b8129035a00cc256803d02f201fc04580691a1e341c39b880d10363094a528d1c80d34aac3f5880d22c601a2045c03d003e06b46d98d1b1b1602346a4407f81ae007c0d6807f1a321044683407f8a56035c0bc801f00fe18444598d4680ff4fcc4f24047806612b400e8041007a007c0d68b59173e1a045d28b9517062d9c02e86110d0e12e414a92ff0e36054c5b74033895a00740b28537008e169498d94231dae155c036886d0a6a1d849bb8407153603cc0758032808f007403781650d6a12b4020803d035a035c05b806100fe022c5ac8d151a1e14ac02380970aba0c4c29a8099197a2a6c686835526ee1f2c17693dd1a3502660208263145d025e0d6803d1a1e010468a8b5716b212b42a4911d22b6346c04b84b925a63432023c6b5003a022c02081ad16b2011c0b284ad0ab23b5c2ab876126ee101c54d8d91010900ce8cd80330816032a045c01d00de) (ReplayFast.packedGroup 6 0x8e01d808502ea035402480bd00f202647ca80ad1fd63ca414790d30046387c0138fd4810f012404c8ee280db02f4024809900bd007e036801f095a131c036801f26361b3c360837706da0dec19d83390b2e168c3c5871d012200ec10190eb01ba00b429c95352a72322c2a9808f01e5007e066808707c20db401d90eb010a00a4015801f06a625fc07b92570a1623b207bc03b010a021c03681cd09910336359803b005643aa043c08700f20d4c02040a192be0284476408786f60cfc19c83e1010e0ddc01d8085019a061c01081a8819b01b4a61409b895e1904255408780560332022c0450136021a07ac02d01ee01da03fc0f500ef03e407d4061807603d401940358a7212b4255803b010a01dc03f80d1017a13ec02786bf0d9a1b449e8800722aa131401a80430f1e002404781ab012e1d9c580827b00c104265598021020f00ac01d90eb0a220402081c03b005643ac05e92010d86040601d802b010a021c07fc0ff044a00068fd800081ff43ec00040fb95f6000202cc059000103de07b800081db03b400040f581ea000207cc25b000100a60148000805700ac000402d805a000201dc03b0001019e0d8806681e7108c2f94081810205ca06cc0d90ccd018e3838062801b18fc00640f18f721b1a075c44301d30e8c04840a7815604dc05340e581ca132206cc0d9005d020e041904681870faca2780888107020c061827b0111039e5418040801b16d42ea4003801a000a072c12f000500c60188002805f00bc00140e391f6000a03ac075000501ee03d800281c3084400140818102000a06ec3990005002e00586b081b7002c24140d78c3a000a06ad335000502be00580ae81a7035400140d1aace000a067c3190005032e5a78002818f549c00140c5a1c6000a061cca1000502fe0cd8002817b4c5400140bba832000a05bc00b285102d68d480028163002c3574045808a000a056c00b1f6d02ae0058e00814f002c763409f80163d2204dc2e5000502661768002812f002c243409180161222047c00b0589023617480028117002c135403b8076000a044c089000502160428002810f021c0014083833a000a03fc189000501f60c7800280ef065c001406f80163812035c289255a0022034d19b0005019e00584870cde0402032c0030026031497a80848013002c0044063875a0bf2019c0330005014e00184f100a60222030c247079901761c383810351016e8c5800280af13ac02b87a70f3a1ec458b405780ae1e8c3d68b4680af2c4c3cb8b1480a3002c2138c130851013e0018a2f2aae4c544628467141900fe485803f11c5013634080028097121424c820d14a1011e1b9928e8087555c0014041945e000a01fc1bd120900f60018043032e021201cc4af0a8648ea01bcaf91fdd007e03c801f02d50086000803700f2008406e403780f200840b580c112de000c031807909d20004887935902ea21c40b58039255600dc483403980f2009602480051ec500865098002803f000c03c8ca12a4246a200dc29529e1002e8ed80028013077401c4005a0b2000e001801d000a0024032930d0016000487a85e700124eb49aa8353000600ac28886a1095e186c64584d304c60dac0f6400b800a00242d5813d000100168a180091c2e002c9e88009000a06540e9928725520082005c5f70013002c0048001003612b4001801f03a5006e55d931d0035002e001800119820004004803d0016012c01294a5263a0086090815702461c140ea400b807a0004004949b004a002c010805d095a000c341803f0b461aa404f8157028642cc30884b90fd643b49f988450e7e075429282d6807f000c01582f50d5e43d42f3843921f500f6559800880170bd40018289052a2974005895d04020e8404f4025804a0652004c00100120192012d06b0005007ea4381ca803b3304000400b83ea0a3408f40038016000c0e3400b800601940018009a63a062a003c85b0001000e003800305ea12b48a18008800f001c00191430341001e001801d003e2acc00380250016450c0f0812102b605dc308871b063a05dc0ad803f0b4606942708ac1022200f445087ed106100fe0bb815b0a7200842568151114213845608111007a45540d2403d8db202b45f381628017000c0058035a63a0002012d14303e5001e001801d032a001c0f991c30001001e00184ad2282001c0f081770e7a009408884ad0552012c4b640258e7a058c003817709c2008c01a401f8512007c012819502ba07cc071828f02c622440884025803e2acc14a8a5d01260a340a7820103ce047c0a2818d026214ac012814925561fac40693f321be183c078402584020514098818d0042188413383af2756437a00fc289156607bc0d081db03ea05840ae8025032a25a414d81cf028a04c40ec92050a56203486f83af04ce183c31093f302fd00760008003003a1a8498d80d101fe18c200ec0030017450c09040038006000400581951566079400e81e7003e078c70b81db0e0a17dc0f4401f803a079c25681830d422aec2fb804f03b607a42308ab303ca06040268792803b060c00e81e30a72002c0ca80211576085403387f3114e2acc0f284ad21ea2dfc98e91550bc2183c0c081e9097201349d4401d8016065455981e503062aec8aa81db0e0a07a2005c1b115620002001c0011566000c32b800b0416))) (q (q (ReplayFast.packedGroup 6 0x15e01a8009002a06c422893bb00d605aa02ac03509d200540d8845112762504057845911ce03540db80a30f9223f4a878ed280a7538c0314019909a2182003c035000600540d88013000e014c082802d0076021405e801f09d207ac02280190226046c02a8907120602bc217845f08b20ec442788bd07221c1c0318077017d015601a95630029014e01d8085019a0372002c035000600140248ff8803b00d40244015806a007400a40518a322442025c0351e7d010601a80491ec500e6258802908d900be25786a509890096015803b00fe033a010c01f01fd005601a8024801b00d4258802900e205b4005c03b010a02f4258802900e601c413981170955000e005828900ae041c01a800d009e05ac0608003002700d4010400380160a2402d8003009e1e440618a19002600ba006c035001600e4020800907760a2402280c7011a1e4402d80e30186000c02780510296003414285ab2031003600580390006013c3c8801500220214025800d00fa0e9407d400d8016000c01c806b05aa0032025c03d00da01ac1ce8ad50d720d7a020c03b010a0344001800b051212bc30d86510d42194c041879101ce322c01e804f013a045c92180510dde025c0064039809e0104005828900061e440258053002200e4054807d00da0e6a029c04b0082002c14480030f2207ac01c821b00da02a2025c04100160a243c8802d03d648d410f4041805a002c144804b226e01043c881eb007248d4006404b80821e44005828903d600e400181b50151010601a8791005a010400e806c8083002c14481eb226e015407d403980b6039c22493f8801b02a4001c05300160a24025804f0f22000c01a81eb008a41d400f8bb1007602f4003802d010a00640668301001a01fc0108bcc80071e4400f800b0512011402581eb0072014c83a8003000e01ba01cc03506fe0e041b7808d017652143b5400d806a07ac41682850ed603a400680e0800700d4230800b0512012c83a804f0f2200e402080970ed620b4645800302322412020c035007a0114005828900b6012c027801f0f224f6c1de80e301d205343b283890dea1be41a782190162010201cc03500160a2402d8791210611840259075009e019c1de803902d60304482807500da104c41694cb043100e601a804b077a013c3c890dd19e601b432181b507a5000e01a8129105a322c01c93db23f247fc31486bb000501d620684011209014e005828900ea016c02940758016013c03a846100760214025802d000e02f400f879128a603fc01a870d0122286c0594075806a024c04f404b80160a24025805780524072025c035009602ac021803502e2002a025c00b0512016c0258053806a0124056404b806a0a340248f9480270e9c03e400b806a007401a80890f22002c00982ad0962014c040804b0c8a1cb43b486ed07a5012e01a805300421e442588081009600ec07580df0109012e15687910095014e01a84b1055a1e442d58053009701d405b4013806a002c04487910026012c2d58075006a1e442d580d9014203ac02b4075806a1914985876a809700d400f8791019601e40b7919301ae02f401580eb020601d403d808f0ed6001c03f80b100d21c24025407b80760214645857901b501e605a807b00f1004e00580890172004c00f809b0e12040204dc0eb0076021404d805701bf06bc2bc80de81d7007c383810081bf02f425f80de813700ec042879101b615e404d801f020203a601a86b90d861d9206dc01f0202032688384c2802702e406d80350f2216ac3c680b70dda42e491a903f083e102c1b980c90026037458184e681b71e4406d40d981b202f205cc0b90f2203a403c840900ea030a074c0b90f22035c06dc0c3211e01d206bc035016a030401a84e9120a241c05784612a0d02e601a87910142107c05c80210b5502e601a8791017202bca8384610f1a24144ba90b9037223aa05cc03509d2262c4b887a31301028601a8791014216ac05bc0b712fa25ec3cb8974816f02dc4d587ad133102de3cc87a3132d028601a8079016a0304017c915120a1e64489400b81121e4405b80d7012e01f403680db082e0e9c1d2800b005e021c01a84e90f2216ac23e80b90b2a541c0508eb0805f00d4010879100da01f41d28086801700d403e83a5012e0ff406b80db016e002c01080350192278403a802e801700d403e83a5074e002c2d581f70d9a27841f240d9806a1e442d580c30ce21322044c0d9129e022449f87a10f321e8c3cf8949129a25144a58603256e0162044c04f0f2201f4036808881b31e4406c80e78102014a06cc04f0f22039c06c893e81cf00d40738949097e251425787b10f5a03a2073c035095e039c49f87af0f5603a64a580f11299039e027879101b303ac03e8089874a0162040c0d9030a1e1426385d70ce2160c044405b80b60054062407580ea031203cc03500f20202048c3750702024206fc273095500d68a180350b6503564a288e7037a24fa066c02d1259010603685bc806b02f42cb84ad019a2dfc139827b04262f2402080e70069033601d808501ba037c0204087805603ea03ec0d7012101b606b80e8809f450c00ec01d008712bc9e8804e803b007401d8049018a3fd2013c03b005241240424023803e040200ec01d00da007401d808500fa034405e801f010e008c07a85a70085) (ReplayFast.packedGroup 4 0x70a003c01700ca494c1884003805603b40304001820e00540d8800100720032000c005005e00d4000800301de006c0574003806a000c000800700120f2401f84e90076021400280150362261c1cb800f130a0c0c053890702d604540828963085e28a4231400f806a1aa42458010800300d401f84e9000e004c01d80bd01a2001422880010132484c354848b001e004601b8982800300d400080d3002a06c407e839f002600ec06880852a0a041405e803f09d2001c04c800f130e257c4a080030dc209c404783c912c6004421780190761004600183c90716005422983b10e02213a007c0350092017a000c035007e13a400a81b1000205ac06088e300a2241a000c035007e13a405e800104e64df2000c0150022000447381b711f9000600880bd000e00142288271011e02f40008059001e0494a6186a90f9a37ec1ce93ba802300d405e8099007e13a4009803b010a001400a81b108a205cc08b8115095612fc0008011050a107c3ed80310d9a0fa4052403f806a001c01d8085017a001400f80150362114438382d500a6011402b8055011e00fc3e493bb00b605aa01fc035017a00ec04280150362007c029845100c605ac060803e80c70114383803b010a007c02dc0bf0756016202bc0050076021400380bd05aa015c3e487c70991)) (q (ReplayFast.packedGroup 3 0x145c2888009004600d2009c03d000b001400986a905c60392009c04f004a00dc00b8013008e29dca82808b00b1004e00f80230025007e01280050e1a1c24027805d0b3a50c42c240178a2202f401280cd003e00bc00980f5008d002e00580170056004a00bc00b000a02f4012859d01920082005c017017a009401d8029203a09bc013800b23ea037200bc03b003a031400b402d805a008201cc175004900de01d80d0804b00ec042401f803e009201ac0352a0d00c601a8950805f007c03440018002071200dc03519b5006601a8fe8802f00d470f4015806a3d82008c03519c1003e01a8f8e801b00d477040098002) (q (ReplayFast.packedGroup 2 0x13c0008129003a000c00280c50081001601d800b018a00c2001c01d000601340084003800a004c01d804f006e04240158989012a000c0198087265e001a000c0390086002c084804f25561fc441080010012006c00a80190046228c00640018212013c01c800f009616440004009801600e40278b0f0a1e) (ReplayFast.packedGroup 0 0x17a0094288802d0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30635 : (runProg 6 (evenMask 217) (s30635,get4 s30635 0) p30635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h72 h85 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s30635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,Z7846,(R u1 Z3 1)⟩,⟨Z908,Z5088,Z908,Z908⟩,⟨Z1530,Z6179,Z1530,Z1530⟩,⟨Z2688,(R Z6976 u46 46),Z2688,Z2688⟩⟩,⟨⟨(R Z324 u8 8),Z3754,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5331,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1653,(R Z6380 u46 46),Z1653,Z1653⟩,⟨(R Z2858 u103 103),(R Z7158 u46 46),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4755 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1214,Z5724,Z1214,Z1214⟩,⟨(R u44 Z2226 44),Z6706,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7305,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z739,(R (R Z4869 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1389 91),(R Z5982 u4 4),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2421,(R Z6818 u4 4),Z2421,Z2421⟩,⟨Z3247,Z7509,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3472,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z935,Z5129,Z935,Z935⟩,⟨Z1547,Z6233,Z1547,Z1547⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7026 u46 46),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,⟨(R u85 Z1123 85),Z5441,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1885 37),(R Z6477 u52 52),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u104 Z2897 104),Z7177,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4773 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1245,Z5804,Z1245,Z1245⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6732 u4 4),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R Z3103 u108 108),Z7351,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z768,(R (R Z4898 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1424 91),(R Z6021 u4 4),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2471,(R (R Z6872 u4 4) u46 46),Z2471,Z2471⟩,⟨Z3273,(R Z7562 u52 52),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3568,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1000,Z5171,Z1000,Z1000⟩,⟨(R u91 Z1585 91),Z6285,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2788,Z7050,Z2788,Z2788⟩⟩,⟨⟨Z501,Z3862,Z501,Z501⟩,⟨Z1140,Z5505,Z1140,Z1140⟩,⟨(R u104 (R (R Z2058 u100 100) u103 103) 104),Z6525,(R u104 (R (R Z2058 u100 100) u103 103) 104),(R u104 (R (R Z2058 u100 100) u103 103) 104)⟩,⟨(R u121 Z2934 121),(R Z7211 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z698,(R (R Z4804 u8 8) u72 72),Z698,Z698⟩,⟨Z1307,Z5869,Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R (R Z6758 u4 4) u46 46),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3160,(R Z7407 u52 52),Z3160,Z3160⟩⟩,⟨⟨(R Z799 u8 8),Z4955,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1487 85),Z6090,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u34 Z2547 34),Z6896,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3298,Z7681,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3620,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1032,Z5205,Z1032,Z1032⟩,⟨Z1626,(R Z6334 u52 52),Z1626,Z1626⟩,⟨Z2827,Z7081,Z2827,Z2827⟩⟩,⟨⟨(R u91 Z558 91),Z3891,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1181,Z5677,Z1181,Z1181⟩,⟨(R u44 (R u34 Z2132 34) 44),(R Z6668 u46 46),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u57 Z2950 57),(R Z7280 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z714,(R (R Z4838 u8 8) u72 72),Z714,Z714⟩,⟨Z1358,(R Z5961 u4 4),Z1358,Z1358⟩,⟨Z2382,(R Z6779 u4 4),Z2382,Z2382⟩,⟨Z3203,(R Z7476 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R Z827 u72 72),Z5039,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1512,(R Z6148 u46 46),Z1512,Z1512⟩,⟨Z2594,Z6930,Z2594,Z2594⟩,⟨Z3316,(R Z7729 u52 52),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R Z7850 u52 52),(R u1 Z15 1)⟩,⟨Z918,Z5093,Z918,Z918⟩,⟨Z1534,Z6190,Z1534,Z1534⟩,⟨(R Z2696 u100 100),Z6980,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3769,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1095,Z5385,Z1095,Z1095⟩,⟨Z1657,Z6390,Z1657,Z1657⟩,⟨Z2868,(R Z7162 u46 46),Z2868,Z2868⟩⟩,⟨⟨Z639,(R (R Z4760 u8 8) u72 72),Z639,Z639⟩,⟨(R Z1224 u8 8),Z5737,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6715 u4 4),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7316 u52 52),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z752,(R (R Z4874 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1393 91),(R (R Z6006 u4 4) u46 46),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2432 u103 103),(R Z6826 u4 4),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3259,(R Z7518 u52 52),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z964 91),Z5135,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1551,Z6245,Z1551,Z1551⟩,⟨Z2764,(R Z7031 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z482,Z3825,Z482,Z482⟩,⟨(R u85 Z1127 85),Z5460,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1901 101),Z6486,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2902 104),Z7185,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z671,(R (R Z4778 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1251 u72 72),Z5814,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2290 37),(R Z6737 u4 4),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),(R Z7386 u46 46),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z773,(R (R Z4902 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1428 91),(R Z6028 u4 4),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u104 Z2481 104),(R Z6876 u4 4),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3277,(R Z7639 u52 52),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3579,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1016,Z5180,Z1016,Z1016⟩,⟨(R u91 Z1592 91),Z6296,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2797,(R Z7062 u46 46),Z2797,Z2797⟩⟩,⟨⟨Z508,Z3874,Z508,Z508⟩,⟨Z1154,Z5530,Z1154,Z1154⟩,⟨(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R Z6654 u46 46),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2938 121),Z7233,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z702,(R (R Z4809 u8 8) u72 72),Z702,Z702⟩,⟨Z1344,Z5882,Z1344,Z1344⟩,⟨Z2358,(R Z6762 u4 4),Z2358,Z2358⟩,⟨(R Z3182 u46 46),(R Z7428 u46 46),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R Z803 u8 8),Z4988,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1500,Z6101,Z1500,Z1500⟩,⟨Z2571,Z6900,Z2571,Z2571⟩,⟨Z3302,Z7685,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3637,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1036,Z5219,Z1036,Z1036⟩,⟨Z1635,Z6341,Z1635,Z1635⟩,⟨Z2831,Z7092,Z2831,Z2831⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4737 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u85 Z1188 85),Z5699,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6678,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2955 57),Z7285,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z718,(R (R Z4845 u8 8) u72 72),Z718,Z718⟩,⟨(R u27 Z1369 27),(R Z5965 u4 4),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2398,(R Z6788 u4 4),Z2398,Z2398⟩,⟨Z3207,Z7480,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z859 65),Z5056,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1516,(R Z6156 u52 52),Z1516,Z1516⟩,⟨(R u99 Z2626 99),(R Z6940 u46 46),(R u99 Z2626 99),(R u99 Z2626 99)⟩,⟨Z3341,(R Z7834 u46 46),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z5099,Z926,Z926⟩,⟨Z1538,(R Z6217 u52 52),Z1538,Z1538⟩,⟨(R u37 Z2703 37),(R Z6988 u52 52),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3789,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1109,Z5389,Z1109,Z1109⟩,⟨(R u99 Z1811 99),Z6449,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u104 Z2888 104),Z7166,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z644,(R (R Z4765 u8 8) u72 72),Z644,Z644⟩,⟨Z1228,Z5749,Z1228,Z1228⟩,⟨(R u44 Z2235 44),(R Z6720 u4 4),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3074 u52 52),Z7338,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z758,(R (R Z4882 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1398 27),(R Z6010 u4 4),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2442 44),(R Z6834 u4 4),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3264,(R (R Z7553 u46 46) u52 52),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z973 91),Z5144,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1560 27),Z6250,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2774 u38 38),Z7035,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z486,Z3837,Z486,Z486⟩,⟨(R u85 Z1131 85),Z5475,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6492,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2915 57),(R Z7196 u46 46),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z676,(R (R Z4783 u8 8) u72 72),Z676,Z676⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5824,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2299 u46 46),(R Z6745 u4 4),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u121 Z3138 121),(R Z7392 u52 52),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,Z4908,Z777,Z777⟩,⟨(R Z1468 u21 21),Z6044,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2511 u33 33),(R (R Z6880 u4 4) u52 52),(R Z2511 u33 33),(R Z2511 u33 33)⟩,⟨Z3283,(R Z7673 u46 46),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3596,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1022,Z5187,Z1022,Z1022⟩,⟨Z1606,Z6306,Z1606,Z1606⟩,⟨Z2803,Z7068,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z541 91),Z3879,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1168,Z5589,Z1168,Z1168⟩,⟨(R u121 Z2100 121),(R (R Z6659 u46 46) u52 52),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),Z7237,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,(R (R Z4814 u8 8) u72 72),Z706,Z706⟩,⟨Z1350,Z5906,Z1350,Z1350⟩,⟨Z2369,(R Z6767 u4 4),Z2369,Z2369⟩,⟨Z3194,Z7432,Z3194,Z3194⟩⟩,⟨⟨Z810,Z5005,Z810,Z810⟩,⟨Z1504,Z6112,Z1504,Z1504⟩,⟨Z2582,(R Z6913 u52 52),Z2582,Z2582⟩,⟨Z3306,(R (R Z7719 u46 46) u52 52),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3663,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5283,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1642,Z6346,Z1642,Z1642⟩,⟨Z2841,(R Z7114 u52 52),Z2841,Z2841⟩⟩,⟨⟨Z602,(R (R Z4744 u8 8) u72 72),Z602,Z602⟩,⟨Z1194,Z5704,Z1194,Z1194⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6690 u52 52),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2975 121),Z7290,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z722,(R (R Z4850 u8 8) u72 72),Z722,Z722⟩,⟨(R u91 Z1380 91),(R Z5969 u4 4),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,(R Z6792 u4 4),Z2406,Z2406⟩,⟨Z3211,(R Z7485 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z872 65),Z5072,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1522,Z6165,Z1522,Z1522⟩,⟨Z2642,Z6944,Z2642,Z2642⟩,⟨Z3376,(R (R Z7838 u46 46) u52 52),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3462,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z931,Z5113,Z931,Z931⟩,⟨Z1542,Z6225,Z1542,Z1542⟩,⟨(R u101 Z2734 101),(R Z7022 u46 46),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3814,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1113,Z5431,Z1113,Z1113⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z6470 u46 46),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u104 Z2893 104),Z7170,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z654,(R (R Z4769 u8 8) u72 72),Z654,Z654⟩,⟨Z1234,Z5789,Z1234,Z1234⟩,⟨(R u44 Z2239 44),(R Z6728 u4 4),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z3099 u108 108),Z7342,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z763,(R (R Z4888 u8 8) u72 72),Z763,Z763⟩,⟨(R u27 Z1403 27),(R (R Z6014 u4 4) u52 52),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2464,(R Z6838 u4 4),Z2464,Z2464⟩,⟨Z3268,(R Z7557 u52 52),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z982 91),Z5161,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1571 27),Z6276,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2779 u38 38),Z7041,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,⟨Z1135,Z5494,Z1135,Z1135⟩,⟨(R u37 Z1972 37),Z6514,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),Z7200,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z683,(R (R Z4799 u8 8) u72 72),Z683,Z683⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5852,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6749 u4 4),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3149 121),Z7397,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z790,Z4914,Z790,Z790⟩,⟨Z1476,(R Z6078 u46 46),Z1476,Z1476⟩,⟨(R u121 Z2525 121),Z6886,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3291,(R Z7677 u46 46),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3613,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1028,Z5191,Z1028,Z1028⟩,⟨Z1620,(R Z6327 u46 46),Z1620,Z1620⟩,⟨Z2810,Z7077,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z550 91),Z3883,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1176 85),Z5641,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2112 u97 97),(R Z6663 u46 46),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2946,Z7246,Z2946,Z2946⟩⟩,⟨⟨Z710,(R (R Z4823 u8 8) u72 72),Z710,Z710⟩,⟨Z1354,(R Z5956 u4 4),Z1354,Z1354⟩,⟨Z2378,(R (R Z6775 u4 4) u52 52),Z2378,Z2378⟩,⟨Z3199,(R Z7440 u52 52),Z3199,Z3199⟩⟩,⟨⟨Z819,Z5025,Z819,Z819⟩,⟨Z1508,Z6124,Z1508,Z1508⟩,⟨(R Z2590 u98 98),Z6920,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3311,(R Z7723 u52 52),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z300,Z3729,Z300,Z300⟩,⟨(R u85 Z1079 85),Z5305,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1647,Z6358,Z1647,Z1647⟩,⟨(R Z2853 u103 103),(R Z7122 u46 46),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z612,(R (R Z4751 u8 8) u72 72),Z612,Z612⟩,⟨Z1205,Z5718,Z1205,Z1205⟩,⟨(R u99 Z2214 99),(R Z6698 u52 52),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2979 121),Z7295,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z728,(R (R Z4856 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1384 91),(R Z5973 u4 4),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2412,(R Z6801 u4 4),Z2412,Z2412⟩,⟨Z3233,Z7501,Z3233,Z3233⟩⟩,⟨⟨Z898,Z5084,Z898,Z898⟩,⟨Z1526,Z6173,Z1526,Z1526⟩,⟨Z2680,(R Z6953 u46 46),Z2680,Z2680⟩,⟨Z3384,(R Z7842 u46 46),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z7847,(R u1 Z5 1)⟩,⟨Z910,Z5089,Z910,Z910⟩,⟨Z1531,Z6185,Z1531,Z1531⟩,⟨Z2691,Z6977,Z2691,Z2691⟩⟩,⟨⟨Z326,Z3756,Z326,Z326⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5341,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1654,Z6381,Z1654,Z1654⟩,⟨Z2859,(R (R Z7159 u46 46) u52 52),Z2859,Z2859⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4756 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1216,Z5731,Z1216,Z1216⟩,⟨(R u44 Z2227 44),Z6710,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7308,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z742,(R (R Z4870 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1390 91),(R Z5984 u4 4),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,(R (R Z6823 u4 4) u46 46),Z2424,Z2424⟩,⟨Z3251,Z7510,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z5131,Z936,Z936⟩,⟨Z1548,Z6234,Z1548,Z1548⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7027 u52 52),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z475,Z3822,Z475,Z475⟩,⟨(R u85 Z1124 85),Z5443,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6478 u52 52),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2898,(R Z7182 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4775 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1248 u72 72),Z5811,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2246 44),(R Z6733 u4 4),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z3106 57),(R Z7383 u46 46),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,(R (R Z4899 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1425 91),(R Z6022 u4 4),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2475 104),(R (R Z6873 u4 4) u46 46),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3274,(R Z7563 u52 52),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1011 u52 52),Z5175,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1586 91),Z6293,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2790,Z7051,Z2790,Z2790⟩⟩,⟨⟨Z504,Z3866,Z504,Z504⟩,⟨Z1141,Z5506,Z1141,Z1141⟩,⟨(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),Z6526,(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2935 121),Z7212,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z699,(R (R Z4805 u8 8) u72 72),Z699,Z699⟩,⟨Z1324,Z5870,Z1324,Z1324⟩,⟨(R u101 Z2322 101),(R Z6759 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,Z7408,Z3173,Z3173⟩⟩,⟨⟨Z800,Z4957,Z800,Z800⟩,⟨(R u85 Z1488 85),Z6093,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u34 Z2558 34),(R Z6897 u52 52),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3299,(R Z7682 u52 52),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z247,Z3632,Z247,Z247⟩,⟨Z1033,Z5211,Z1033,Z1033⟩,⟨Z1628,(R Z6335 u52 52),Z1628,Z1628⟩,⟨Z2828,Z7083,Z2828,Z2828⟩⟩,⟨⟨Z560,(R (R Z4733 u8 8) u72 72),Z560,Z560⟩,⟨Z1183,Z5678,Z1183,Z1183⟩,⟨Z2150,(R Z6670 u46 46),Z2150,Z2150⟩,⟨(R u57 Z2951 57),(R Z7281 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z715,(R (R Z4840 u8 8) u72 72),Z715,Z715⟩,⟨(R u27 Z1362 27),(R Z5962 u4 4),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2388,(R Z6781 u4 4),Z2388,Z2388⟩,⟨Z3204,(R Z7477 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R Z828 u72 72),Z5043,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1513,Z6149,Z1513,Z1513⟩,⟨(R (R Z2618 u35 35) u52 52),Z6932,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3317,Z7731,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3418,(R Z7851 u52 52),(R (R u1 Z18 1) u33 33)⟩,⟨Z920,Z5095,Z920,Z920⟩,⟨Z1535,(R Z6209 u46 46),Z1535,Z1535⟩,⟨(R Z2698 u100 100),Z6981,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3784,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1106,Z5386,Z1106,Z1106⟩,⟨Z1658,Z6393,Z1658,Z1658⟩,⟨Z2874,(R Z7163 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z640,(R (R Z4761 u8 8) u72 72),Z640,Z640⟩,⟨(R Z1225 u8 8),Z5741,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6716 u4 4),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7317,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z753,(R (R Z4875 u8 8) u72 72),Z753,Z753⟩,⟨Z1394,(R (R Z6007 u4 4) u46 46),Z1394,Z1394⟩,⟨(R Z2433 u103 103),(R Z6827 u4 4),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3260,Z7519,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z967 91),Z5136,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1552,Z6246,Z1552,Z1552⟩,⟨Z2766,(R Z7032 u52 52),Z2766,Z2766⟩⟩,⟨⟨Z483,Z3829,Z483,Z483⟩,⟨(R u85 Z1128 85),Z5461,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z6488,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨(R u104 Z2904 104),Z7186,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z672,(R (R Z4780 u8 8) u72 72),Z672,Z672⟩,⟨(R Z1252 u72 72),Z5815,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2291 37),(R (R Z6742 u4 4) u46 46),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3132 121),(R Z7387 u46 46),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z774,(R (R Z4903 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1429 91),Z6030,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2484 u108 108),(R Z6877 u4 4),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3279,Z7640,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3589,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1018,Z5181,Z1018,Z1018⟩,⟨(R u91 Z1596 91),Z6301,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2800,(R Z7064 u52 52),Z2800,Z2800⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1155,Z5540,Z1155,Z1155⟩,⟨Z2064,(R Z6656 u46 46),Z2064,Z2064⟩,⟨(R u121 Z2939 121),(R Z7234 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z703,(R (R Z4810 u8 8) u72 72),Z703,Z703⟩,⟨Z1345,Z5886,Z1345,Z1345⟩,⟨Z2359,(R Z6763 u4 4),Z2359,Z2359⟩,⟨(R Z3184 u46 46),Z7429,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z804,Z4999,Z804,Z804⟩,⟨Z1501,Z6105,Z1501,Z1501⟩,⟨Z2574,Z6902,Z2574,Z2574⟩,⟨Z3303,Z7686,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3639,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1037,Z5233,Z1037,Z1037⟩,⟨Z1636,Z6342,Z1636,Z1636⟩,⟨Z2833,Z7094,Z2833,Z2833⟩⟩,⟨⟨Z592,(R (R Z4740 u8 8) u72 72),Z592,Z592⟩,⟨(R u85 Z1189 85),Z5700,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2166 u108 108),Z6681,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2956 57),Z7286,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z719,(R (R Z4846 u8 8) u72 72),Z719,Z719⟩,⟨(R u27 Z1377 27),(R Z5966 u4 4),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R (R Z6789 u4 4) u52 52),Z2401,Z2401⟩,⟨Z3208,Z7481,Z3208,Z3208⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5058,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1517,Z6158,Z1517,Z1517⟩,⟨(R u99 Z2630 99),Z6941,(R u99 Z2630 99),(R u99 Z2630 99)⟩,⟨Z3372,(R Z7835 u46 46),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,Z5100,Z927,Z927⟩,⟨Z1539,Z6221,Z1539,Z1539⟩,⟨(R u37 Z2714 37),Z6989,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1110,Z5415,Z1110,Z1110⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),Z6450,(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩,⟨Z2890,(R Z7167 u52 52),Z2890,Z2890⟩⟩,⟨⟨Z645,(R (R Z4766 u8 8) u72 72),Z645,Z645⟩,⟨Z1229,Z5750,Z1229,Z1229⟩,⟨(R u44 Z2236 44),(R (R Z6725 u4 4) u46 46),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3089,(R Z7339 u52 52),Z3089,Z3089⟩⟩,⟨⟨Z759,(R (R Z4883 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1399 27),(R Z6011 u4 4),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,(R (R Z6835 u4 4) u52 52),Z2445,Z2445⟩,⟨Z3265,(R Z7554 u46 46),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z977 91),Z5146,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1564 27),(R Z6269 u46 46),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2776 u38 38),Z7036,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z488,Z3840,Z488,Z488⟩,⟨Z1132,Z5478,Z1132,Z1132⟩,⟨(R u101 Z1939 101),(R Z6509 u46 46),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2918 57),Z7197,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z677,(R (R Z4787 u8 8) u72 72),Z677,Z677⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5840,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R Z6746 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3142 121),(R Z7393 u52 52),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z780,Z4910,Z780,Z780⟩,⟨(R Z1469 u21 21),Z6046,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2516 121),(R Z6881 u4 4),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3288,(R (R Z7674 u46 46) u52 52),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3602,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1025,Z5188,Z1025,Z1025⟩,⟨Z1614,Z6308,Z1614,Z1614⟩,⟨Z2804,Z7070,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z544 91),Z3880,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1169 u21 21),Z5592,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2102 121),(R (R Z6660 u46 46) u52 52),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2943 121),(R Z7242 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,(R (R Z4815 u8 8) u72 72),Z707,Z707⟩,⟨Z1351,(R Z5930 u46 46),Z1351,Z1351⟩,⟨Z2371,(R Z6768 u4 4),Z2371,Z2371⟩,⟨Z3195,Z7433,Z3195,Z3195⟩⟩,⟨⟨Z813,Z5009,Z813,Z813⟩,⟨Z1505,Z6113,Z1505,Z1505⟩,⟨Z2585,Z6915,Z2585,Z2585⟩,⟨Z3308,(R Z7720 u46 46),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3666,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1072 85),Z5292,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1643,Z6353,Z1643,Z1643⟩,⟨Z2843,Z7115,Z2843,Z2843⟩⟩,⟨⟨Z603,(R (R Z4745 u8 8) u72 72),Z603,Z603⟩,⟨Z1199,Z5705,Z1199,Z1199⟩,⟨Z2170,(R Z6693 u52 52),Z2170,Z2170⟩,⟨(R u121 Z2976 121),Z7291,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z723,(R (R Z4851 u8 8) u72 72),Z723,Z723⟩,⟨(R u91 Z1381 91),(R Z5970 u4 4),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,(R Z6794 u4 4),Z2407,Z2407⟩,⟨Z3214,Z7486,Z3214,Z3214⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5076,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1523,Z6166,Z1523,Z1523⟩,⟨Z2674,Z6945,Z2674,Z2674⟩,⟨Z3378,(R (R Z7839 u46 46) u52 52),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3469,Z35,Z35⟩,⟨Z932,Z5115,Z932,Z932⟩,⟨Z1543,Z6226,Z1543,Z1543⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7023 u46 46) u52 52),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1114,Z5432,Z1114,Z1114⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z6472 u46 46),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2894,Z7171,Z2894,Z2894⟩⟩,⟨⟨Z656,(R (R Z4770 u8 8) u72 72),Z656,Z656⟩,⟨Z1236,Z5793,Z1236,Z1236⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6729 u4 4),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z3100,(R Z7347 u46 46),Z3100,Z3100⟩⟩,⟨⟨Z764,(R (R Z4891 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1421 91),(R (R Z6016 u4 4) u52 52),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2465,(R (R Z6869 u4 4) u46 46),Z2465,Z2465⟩,⟨Z3269,Z7559,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,Z5162,Z985,Z985⟩,⟨(R u27 Z1572 27),(R Z6277 u52 52),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2781,(R Z7047 u46 46),Z2781,Z2781⟩⟩,⟨⟨Z498,Z3859,Z498,Z498⟩,⟨Z1137,Z5496,Z1137,Z1137⟩,⟨(R u37 Z1973 37),Z6516,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),Z7201,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z685,(R (R Z4800 u8 8) u72 72),Z685,Z685⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5857,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6750 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),Z7399,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z793,Z4918,Z793,Z793⟩,⟨(R u85 Z1481 85),(R Z6080 u46 46),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2529 121),Z6887,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3292,(R Z7678 u52 52),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3614,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1029,Z5192,Z1029,Z1029⟩,⟨Z1621,(R Z6328 u46 46),Z1621,Z1621⟩,⟨Z2811,(R Z7078 u52 52),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z554 91),Z3884,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1177 85),Z5660,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2117,(R Z6664 u46 46),Z2117,Z2117⟩,⟨(R u57 Z2947 57),Z7247,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,(R (R Z4824 u8 8) u72 72),Z711,Z711⟩,⟨Z1355,(R Z5957 u4 4),Z1355,Z1355⟩,⟨Z2379,(R Z6776 u4 4),Z2379,Z2379⟩,⟨Z3200,Z7441,Z3200,Z3200⟩⟩,⟨⟨Z822,Z5026,Z822,Z822⟩,⟨Z1509,Z6125,Z1509,Z1509⟩,⟨(R Z2591 u98 98),(R Z6926 u46 46),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3312,Z7725,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3739,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1083 85),Z5307,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1648,(R Z6377 u46 46),Z1648,Z1648⟩,⟨(R Z2855 u103 103),Z7123,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4752 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1206,Z5721,Z1206,Z1206⟩,⟨(R Z2219 u108 108),Z6701,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7301 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z729,(R (R Z4857 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1385 91),(R Z5974 u4 4),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2414,(R (R Z6802 u4 4) u52 52),Z2414,Z2414⟩,⟨Z3234,(R Z7506 u46 46),Z3234,Z3234⟩⟩,⟨⟨Z901,Z5085,Z901,Z901⟩,⟨Z1527,Z6174,Z1527,Z1527⟩,⟨Z2682,(R Z6955 u52 52),Z2682,Z2682⟩,⟨Z3385,(R Z7843 u52 52),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7848,(R u1 Z9 1)⟩,⟨Z911,Z5090,Z911,Z911⟩,⟨Z1532,Z6186,Z1532,Z1532⟩,⟨(R Z2694 u100 100),(R Z6978 u52 52),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3757,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5354,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1655,(R Z6385 u52 52),Z1655,Z1655⟩,⟨Z2861,(R Z7160 u46 46),Z2861,Z2861⟩⟩,⟨⟨Z618,(R (R Z4757 u8 8) u72 72),Z618,Z618⟩,⟨Z1219,Z5735,Z1219,Z1219⟩,⟨(R u44 Z2229 44),(R Z6713 u4 4),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7309,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z749,(R (R Z4872 u8 8) u72 72),Z749,Z749⟩,⟨(R u91 Z1391 91),(R Z5986 u4 4),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2429 u103 103),(R Z6824 u4 4),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3257,Z7511,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3491,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u27 Z941 27),Z5132,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1549,Z6237,Z1549,Z1549⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7028,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,⟨(R u85 Z1125 85),Z5452,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1891 101),Z6482,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u104 Z2899 104),Z7183,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4776 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1249,Z5812,Z1249,Z1249⟩,⟨Z2276,(R Z6734 u4 4),Z2276,Z2276⟩,⟨(R u57 Z3111 57),(R (R Z7384 u46 46) u52 52),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z771,(R (R Z4900 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1426 91),(R Z6024 u4 4),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2476 104),(R (R Z6874 u4 4) u52 52),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3275,(R Z7637 u46 46),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z5176,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u91 Z1590 91),Z6294,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2794,Z7052,Z2794,Z2794⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨Z1147,Z5507,Z1147,Z1147⟩,⟨(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),Z6530,(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2936 121),Z7227,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z700,(R (R Z4806 u8 8) u72 72),Z700,Z700⟩,⟨Z1329,Z5871,Z1329,Z1329⟩,⟨Z2325,(R (R Z6760 u4 4) u52 52),Z2325,Z2325⟩,⟨(R Z3179 u46 46),Z7409,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R Z801 u8 8),Z4959,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1493 85),Z6094,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u34 Z2560 34),Z6898,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3300,(R Z7683 u52 52),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3633,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1034,Z5213,Z1034,Z1034⟩,⟨Z1629,Z6338,Z1629,Z1629⟩,⟨Z2829,(R Z7089 u46 46),Z2829,Z2829⟩⟩,⟨⟨Z565,(R (R Z4734 u8 8) u72 72),Z565,Z565⟩,⟨(R u85 Z1186 85),Z5679,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2162,(R Z6672 u46 46),Z2162,Z2162⟩,⟨(R u57 Z2952 57),(R Z7282 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z716,(R (R Z4842 u8 8) u72 72),Z716,Z716⟩,⟨(R u27 Z1367 27),(R Z5963 u4 4),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2389,(R Z6782 u4 4),Z2389,Z2389⟩,⟨Z3205,(R Z7478 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R Z829 u72 72),Z5051,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1514,(R Z6153 u52 52),Z1514,Z1514⟩,⟨Z2621,Z6934,Z2621,Z2621⟩,⟨Z3321,Z7732,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,Z7852,(R u65 Z19 65)⟩,⟨Z921,Z5096,Z921,Z921⟩,⟨Z1536,(R Z6210 u46 46),Z1536,Z1536⟩,⟨(R Z2699 u100 100),(R Z6986 u46 46),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z406,Z3786,Z406,Z406⟩,⟨Z1107,Z5387,Z1107,Z1107⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6394,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7164,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z642,(R (R Z4762 u8 8) u72 72),Z642,Z642⟩,⟨(R Z1226 u8 8),Z5747,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2233 44),(R Z6717 u4 4),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7332,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z754,(R (R Z4876 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1395 27),(R (R Z6008 u4 4) u46 46),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,(R Z6828 u4 4),Z2435,Z2435⟩,⟨Z3262,Z7521,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z970 91),Z5139,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1553,Z6248,Z1553,Z1553⟩,⟨Z2768,(R Z7033 u52 52),Z2768,Z2768⟩⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨(R u85 Z1129 85),Z5462,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6489,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u104 Z2905 104),Z7188,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z673,(R (R Z4781 u8 8) u72 72),Z673,Z673⟩,⟨(R Z1253 u72 72),Z5816,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2294 37),(R Z6743 u4 4),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3136 121),(R Z7388 u52 52),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z775,Z4904,Z775,Z775⟩,⟨(R u91 Z1430 91),Z6032,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),(R (R Z6878 u4 4) u52 52),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3280,Z7641,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z175,Z3591,Z175,Z175⟩,⟨Z1019,Z5184,Z1019,Z1019⟩,⟨(R u91 Z1597 91),Z6304,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2801,Z7065,Z2801,Z2801⟩⟩,⟨⟨Z510,Z3876,Z510,Z510⟩,⟨Z1156,Z5586,Z1156,Z1156⟩,⟨(R u121 Z2093 121),(R (R Z6657 u46 46) u52 52),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),Z7235,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z704,(R (R Z4811 u8 8) u72 72),Z704,Z704⟩,⟨Z1347,Z5890,Z1347,Z1347⟩,⟨Z2367,(R Z6764 u4 4),Z2367,Z2367⟩,⟨Z3186,(R Z7430 u52 52),Z3186,Z3186⟩⟩,⟨⟨Z807,Z5001,Z807,Z807⟩,⟨Z1502,Z6109,Z1502,Z1502⟩,⟨Z2578,Z6905,Z2578,Z2578⟩,⟨Z3304,Z7687,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z290,Z3641,Z290,Z290⟩,⟨Z1040,Z5279,Z1040,Z1040⟩,⟨Z1640,Z6344,Z1640,Z1640⟩,⟨Z2834,(R Z7112 u46 46),Z2834,Z2834⟩⟩,⟨⟨Z593,(R (R Z4742 u8 8) u72 72),Z593,Z593⟩,⟨(R u85 Z1190 85),Z5702,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6686,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),(R Z7287 u52 52),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z720,(R (R Z4847 u8 8) u72 72),Z720,Z720⟩,⟨(R u91 Z1378 91),(R Z5967 u4 4),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,(R Z6790 u4 4),Z2403,Z2403⟩,⟨Z3209,(R Z7483 u52 52),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z866 65),Z5065,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1518,Z6160,Z1518,Z1518⟩,⟨(R u99 Z2632 99),(R Z6942 u52 52),(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3373,(R Z7836 u46 46),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z5101,Z929,Z929⟩,⟨Z1540,Z6222,Z1540,Z1540⟩,⟨(R u101 Z2729 101),Z6990,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3811,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1111,Z5416,Z1111,Z1111⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),Z6452,(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩,⟨(R u104 Z2891 104),(R Z7168 u52 52),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z647,(R (R Z4767 u8 8) u72 72),Z647,Z647⟩,⟨Z1231,Z5751,Z1231,Z1231⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6726 u4 4),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z3093,Z7340,Z3093,Z3093⟩⟩,⟨⟨Z760,(R (R Z4886 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1400 27),(R Z6012 u4 4),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2454 44),(R Z6836 u4 4),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3266,(R Z7555 u46 46),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨(R u91 Z979 91),Z5147,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1565 27),(R Z6270 u46 46),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2777 u38 38),Z7037,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z489,Z3841,Z489,Z489⟩,⟨Z1133,Z5479,Z1133,Z1133⟩,⟨(R u101 Z1940 101),(R Z6510 u46 46),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2925 57),(R Z7198 u52 52),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z679,(R (R Z4790 u8 8) u72 72),Z679,Z679⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5850,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),(R Z6747 u4 4),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3143 121),Z7395,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z783,Z4912,Z783,Z783⟩,⟨Z1470,Z6054,Z1470,Z1470⟩,⟨(R u121 Z2519 121),(R Z6882 u4 4),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3289,(R Z7675 u46 46),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3603,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1026,Z5189,Z1026,Z1026⟩,⟨Z1615,(R Z6325 u46 46),Z1615,Z1615⟩,⟨Z2805,Z7071,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z546 91),Z3881,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1170 u21 21),Z5596,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2106 121),(R Z6661 u46 46),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2944 121),Z7243,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z708,(R (R Z4817 u8 8) u72 72),Z708,Z708⟩,⟨Z1352,Z5946,Z1352,Z1352⟩,⟨Z2376,(R (R Z6773 u4 4) u46 46),Z2376,Z2376⟩,⟨Z3196,(R Z7438 u46 46),Z3196,Z3196⟩⟩,⟨⟨Z815,Z5021,Z815,Z815⟩,⟨Z1506,Z6114,Z1506,Z1506⟩,⟨(R Z2588 u98 98),Z6917,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3309,(R Z7721 u46 46),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3668,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1073 85),Z5297,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1644,Z6354,Z1644,Z1644⟩,⟨Z2845,Z7116,Z2845,Z2845⟩⟩,⟨⟨Z605,(R (R Z4748 u8 8) u72 72),Z605,Z605⟩,⟨Z1201,Z5706,Z1201,Z1201⟩,⟨(R u99 Z2207 99),(R Z6694 u52 52),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2977 121),Z7292,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,(R (R Z4852 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1382 91),(R Z5971 u4 4),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2409,(R Z6795 u4 4),Z2409,Z2409⟩,⟨Z3219,Z7487,Z3219,Z3219⟩⟩,⟨⟨Z883,Z5079,Z883,Z883⟩,⟨Z1524,Z6167,Z1524,Z1524⟩,⟨Z2677,Z6947,Z2677,Z2677⟩,⟨Z3380,(R Z7840 u46 46),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3470,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,Z5116,Z933,Z933⟩,⟨Z1544,Z6228,Z1544,Z1544⟩,⟨(R u101 Z2738 101),(R Z7024 u46 46),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨Z1115,Z5434,Z1115,Z1115⟩,⟨(R u37 Z1879 37),Z6473,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u104 Z2895 104),Z7172,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z660,(R (R Z4771 u8 8) u72 72),Z660,Z660⟩,⟨Z1238,Z5799,Z1238,Z1238⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6730 u4 4),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R Z3101 u108 108),Z7348,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z765,(R (R Z4892 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1422 91),(R Z6018 u4 4),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u104 Z2469 104),(R (R (R Z6870 u4 4) u46 46) u52 52),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3270,Z7560,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z5163,Z989,Z989⟩,⟨(R u91 Z1580 91),Z6282,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2783,Z7048,Z2783,Z2783⟩⟩,⟨⟨Z499,Z3860,Z499,Z499⟩,⟨Z1138,Z5498,Z1138,Z1138⟩,⟨(R u37 Z1974 37),(R Z6517 u52 52),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z7203,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z688,(R (R Z4801 u8 8) u72 72),Z688,Z688⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5861,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6752 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3155,Z7400,Z3155,Z3155⟩⟩,⟨⟨Z796,Z4920,Z796,Z796⟩,⟨(R u85 Z1482 85),Z6082,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2537 u97 97),Z6889,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3296,Z7679,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3615,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1030,Z5199,Z1030,Z1030⟩,⟨Z1622,Z6329,Z1622,Z1622⟩,⟨Z2815,Z7079,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z555 91),Z3886,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1178 85),Z5661,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z6665 u46 46),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u57 Z2948 57),(R Z7278 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z712,(R (R Z4827 u8 8) u72 72),Z712,Z712⟩,⟨Z1356,(R Z5958 u4 4),Z1356,Z1356⟩,⟨Z2380,(R Z6777 u4 4),Z2380,Z2380⟩,⟨Z3201,(R Z7474 u46 46),Z3201,Z3201⟩⟩,⟨⟨(R Z824 u72 72),Z5029,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1510,Z6126,Z1510,Z1510⟩,⟨(R Z2592 u98 98),(R Z6928 u52 52),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3314,(R Z7727 u52 52),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3750,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1086 85),Z5308,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1651,(R Z6378 u46 46),Z1651,Z1651⟩,⟨(R Z2856 u103 103),(R Z7124 u52 52),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4753 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1208,Z5722,Z1208,Z1208⟩,⟨(R u44 Z2224 44),Z6702,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2981 121),(R Z7303 u52 52),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z732,(R (R Z4858 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1387 91),(R Z5975 u4 4),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2415,(R Z6803 u4 4),Z2415,Z2415⟩,⟨Z3237,Z7507,Z3237,Z3237⟩⟩,⟨⟨Z904,Z5086,Z904,Z904⟩,⟨Z1528,Z6175,Z1528,Z1528⟩,⟨Z2684,Z6956,Z2684,Z2684⟩,⟨Z3386,(R Z7844 u52 52),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R Z7849 u52 52),(R u1 Z10 1)⟩,⟨Z914,Z5091,Z914,Z914⟩,⟨Z1533,Z6189,Z1533,Z1533⟩,⟨Z2695,Z6979,Z2695,Z2695⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3763,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5360,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1656,(R Z6388 u52 52),Z1656,Z1656⟩,⟨Z2863,(R Z7161 u46 46),Z2863,Z2863⟩⟩,⟨⟨Z621,(R (R Z4759 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1222 u8 8),Z5736,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2230 44),(R Z6714 u4 4),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7314 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z751,(R (R Z4873 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1392 91),(R (R Z6005 u4 4) u46 46),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2430 u103 103),(R (R Z6825 u4 4) u52 52),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3258,(R Z7516 u46 46),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3493,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u27 Z945 27),Z5134,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1550,Z6238,Z1550,Z1550⟩,⟨Z2753,Z7029,Z2753,Z2753⟩⟩,⟨⟨Z481,Z3824,Z481,Z481⟩,⟨(R u85 Z1126 85),Z5458,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1892 101),Z6485,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u104 Z2901 104),(R Z7184 u52 52),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4777 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1250 u72 72),Z5813,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2287 37),(R Z6736 u4 4),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3112 57),(R Z7385 u46 46),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z772,(R (R Z4901 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1427 91),(R Z6026 u4 4),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2477,(R Z6875 u4 4),Z2477,Z2477⟩,⟨Z3276,Z7638,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3577,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1014 u4 4) u52 52),Z5177,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u91 Z1591 91),Z6295,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2796,Z7056,Z2796,Z2796⟩⟩,⟨⟨Z507,Z3873,Z507,Z507⟩,⟨Z1148,Z5508,Z1148,Z1148⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z6532,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨(R u121 Z2937 121),(R Z7232 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z701,(R (R Z4807 u8 8) u72 72),Z701,Z701⟩,⟨Z1330,Z5872,Z1330,Z1330⟩,⟨Z2356,(R Z6761 u4 4),Z2356,Z2356⟩,⟨(R Z3181 u46 46),Z7423,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z802 u8 8),Z4960,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1496,Z6098,Z1496,Z1496⟩,⟨Z2568,Z6899,Z2568,Z2568⟩,⟨Z3301,(R Z7684 u52 52),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3635,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1035,Z5216,Z1035,Z1035⟩,⟨Z1634,Z6340,Z1634,Z1634⟩,⟨Z2830,(R Z7091 u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4736 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u85 Z1187 85),Z5696,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6676 u52 52),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2953 57),(R Z7283 u52 52),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z717,(R (R Z4843 u8 8) u72 72),Z717,Z717⟩,⟨(R u27 Z1368 27),(R Z5964 u4 4),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2392,(R (R Z6787 u4 4) u46 46),Z2392,Z2392⟩,⟨Z3206,(R Z7479 u52 52),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z840 1),Z5053,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1515,(R Z6154 u52 52),Z1515,Z1515⟩,⟨(R u99 Z2623 99),Z6935,(R u99 Z2623 99),(R u99 Z2623 99)⟩,⟨Z3331,(R (R Z7833 u46 46) u52 52),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z5098,Z924,Z924⟩,⟨Z1537,Z6213,Z1537,Z1537⟩,⟨Z2700,Z6987,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3787,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1108,Z5388,Z1108,Z1108⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6398,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R Z2881 u52 52),Z7165,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z643,(R (R Z4764 u8 8) u72 72),Z643,Z643⟩,⟨(R Z1227 u8 8),Z5748,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6719 u4 4),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z3052,(R Z7337 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z755,(R (R Z4880 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1396 27),(R Z6009 u4 4),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2441 44),(R (R Z6833 u4 4) u46 46),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3263,(R Z7552 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z971 91),Z5142,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1554 27),Z6249,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2771,Z7034,Z2771,Z2771⟩⟩,⟨⟨Z485,Z3833,Z485,Z485⟩,⟨(R u85 Z1130 85),Z5463,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6490,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2907,Z7190,Z2907,Z2907⟩⟩,⟨⟨Z674,(R (R Z4782 u8 8) u72 72),Z674,Z674⟩,⟨Z1254,Z5820,Z1254,Z1254⟩,⟨(R u37 Z2296 37),(R (R Z6744 u4 4) u52 52),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3137 121),Z7390,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z776,Z4907,Z776,Z776⟩,⟨Z1447,Z6042,Z1447,Z1447⟩,⟨(R u57 Z2499 57),(R (R Z6879 u4 4) u52 52),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3282,Z7642,Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z181,Z3593,Z181,Z181⟩,⟨Z1021,Z5185,Z1021,Z1021⟩,⟨(R u91 Z1598 91),Z6305,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2802,Z7067,Z2802,Z2802⟩⟩,⟨⟨Z511,Z3877,Z511,Z511⟩,⟨Z1158,Z5587,Z1158,Z1158⟩,⟨(R u121 Z2096 121),(R (R Z6658 u46 46) u52 52),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),Z7236,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,(R (R Z4812 u8 8) u72 72),Z705,Z705⟩,⟨Z1348,Z5894,Z1348,Z1348⟩,⟨Z2368,(R Z6765 u4 4),Z2368,Z2368⟩,⟨Z3193,Z7431,Z3193,Z3193⟩⟩,⟨⟨Z809,Z5003,Z809,Z809⟩,⟨Z1503,Z6110,Z1503,Z1503⟩,⟨Z2580,(R Z6911 u46 46),Z2580,Z2580⟩,⟨Z3305,(R Z7718 u46 46),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3661,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5282,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1641,Z6345,Z1641,Z1641⟩,⟨Z2839,Z7113,Z2839,Z2839⟩⟩,⟨⟨Z596,(R (R Z4743 u8 8) u72 72),Z596,Z596⟩,⟨Z1193,Z5703,Z1193,Z1193⟩,⟨(R Z2168 u98 98),Z6688,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2974 121),(R Z7288 u52 52),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z721,(R (R Z4848 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1379 91),(R Z5968 u4 4),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,(R Z6791 u4 4),Z2404,Z2404⟩,⟨Z3210,(R Z7484 u52 52),Z3210,Z3210⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5066,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1521,Z6162,Z1521,Z1521⟩,⟨(R u99 Z2639 99),Z6943,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3375,(R (R Z7837 u46 46) u52 52),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z5103,Z930,Z930⟩,⟨Z1541,Z6224,Z1541,Z1541⟩,⟨(R u101 Z2732 101),Z6991,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1112,Z5425,Z1112,Z1112⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R Z6469 u46 46),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩,⟨Z2892,(R Z7169 u52 52),Z2892,Z2892⟩⟩,⟨⟨Z648,(R (R Z4768 u8 8) u72 72),Z648,Z648⟩,⟨Z1232,Z5752,Z1232,Z1232⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6727 u4 4) u52 52),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z3096,Z7341,Z3096,Z3096⟩⟩,⟨⟨Z761,(R (R Z4887 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1401 27),(R (R Z6013 u4 4) u52 52),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2463 104),(R Z6837 u4 4),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3267,(R Z7556 u46 46),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z980 91),Z5159,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1566 27),(R Z6272 u46 46),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2778 u38 38),Z7038,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨Z1134,Z5480,Z1134,Z1134⟩,⟨(R u101 Z1941 101),(R Z6512 u46 46),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),Z7199,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z682,(R (R Z4797 u8 8) u72 72),Z682,Z682⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5851,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),(R Z6748 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3144 121),Z7396,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,Z4913,Z789,Z789⟩,⟨(R u85 Z1475 85),Z6058,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u121 Z2523 121),(R Z6883 u4 4),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3290,(R Z7676 u46 46),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3604,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1027,Z5190,Z1027,Z1027⟩,⟨Z1618,(R Z6326 u46 46),Z1618,Z1618⟩,⟨Z2806,(R Z7076 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),Z3882,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1175 85),Z5606,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2109 121),(R Z6662 u46 46),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2945 121),Z7245,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z709,(R (R Z4819 u8 8) u72 72),Z709,Z709⟩,⟨Z1353,(R Z5954 u4 4),Z1353,Z1353⟩,⟨Z2377,(R Z6774 u4 4),Z2377,Z2377⟩,⟨Z3198,Z7439,Z3198,Z3198⟩⟩,⟨⟨Z816,Z5022,Z816,Z816⟩,⟨Z1507,Z6121,Z1507,Z1507⟩,⟨Z2589,Z6918,Z2589,Z2589⟩,⟨Z3310,(R Z7722 u46 46),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1077 85),Z5300,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1646,Z6357,Z1646,Z1646⟩,⟨Z2850,Z7117,Z2850,Z2850⟩⟩,⟨⟨Z608,(R (R Z4750 u8 8) u72 72),Z608,Z608⟩,⟨Z1203,Z5707,Z1203,Z1203⟩,⟨(R u99 Z2211 99),(R Z6697 u52 52),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2978 121),Z7293,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z726,(R (R Z4855 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1383 91),(R Z5972 u4 4),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2411,(R (R Z6800 u4 4) u46 46),Z2411,Z2411⟩,⟨Z3221,Z7488,Z3221,Z3221⟩⟩,⟨⟨Z896,Z5083,Z896,Z896⟩,⟨Z1525,Z6168,Z1525,Z1525⟩,⟨Z2678,Z6948,Z2678,Z2678⟩,⟨Z3382,(R Z7841 u46 46),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3471,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z5127,Z934,Z934⟩,⟨Z1546,Z6229,Z1546,Z1546⟩,⟨(R u101 Z2740 101),(R Z7025 u46 46),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,⟨(R u85 Z1122 85),Z5437,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1880 37),Z6476,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2896,Z7176,Z2896,Z2896⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4772 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1242,Z5803,Z1242,Z1242⟩,⟨(R u44 Z2242 44),(R Z6731 u4 4),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z3102 u108 108),(R Z7349 u52 52),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z766,(R (R Z4893 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1423 91),(R Z6020 u4 4),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2470 104),(R (R Z6871 u4 4) u46 46),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3271,(R Z7561 u52 52),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,Z5165,Z990,Z990⟩,⟨(R u91 Z1584 91),Z6284,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2784,(R Z7049 u52 52),Z2784,Z2784⟩⟩,⟨⟨Z500,Z3861,Z500,Z500⟩,⟨Z1139,Z5504,Z1139,Z1139⟩,⟨(R u104 Z2051 104),(R Z6518 u52 52),(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u121 Z2933 121),(R Z7209 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4802 u8 8) u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5868,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6753 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3158,(R Z7405 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R Z798 u8 8),Z4928,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1483,(R Z6086 u52 52),Z1483,Z1483⟩,⟨Z2541,(R Z6895 u46 46),Z2541,Z2541⟩,⟨Z3297,Z7680,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3616,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1031,Z5201,Z1031,Z1031⟩,⟨Z1623,(R Z6333 u52 52),Z1623,Z1623⟩,⟨Z2824,Z7080,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3890,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1180,Z5676,Z1180,Z1180⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z6666 u46 46),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u57 Z2949 57),(R (R Z7279 u46 46) u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z713,(R (R Z4829 u8 8) u72 72),Z713,Z713⟩,⟨Z1357,(R Z5960 u4 4),Z1357,Z1357⟩,⟨Z2381,(R Z6778 u4 4),Z2381,Z2381⟩,⟨Z3202,(R (R Z7475 u46 46) u52 52),Z3202,Z3202⟩⟩,⟨⟨(R Z825 u72 72),Z5033,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1511,(R Z6145 u46 46),Z1511,Z1511⟩,⟨(R Z2593 u98 98),Z6929,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3315,(R Z7728 u52 52),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3752,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5312,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1652,(R Z6379 u46 46),Z1652,Z1652⟩,⟨(R Z2857 u103 103),Z7127,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4754 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1210,Z5723,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6704,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2982 121),Z7304,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z733,(R (R Z4868 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1388 91),(R Z5981 u4 4),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R Z6805 u4 4),Z2418,Z2418⟩,⟨Z3245,(R Z7508 u52 52),Z3245,Z3245⟩⟩,⟨⟨Z906,Z5087,Z906,Z906⟩,⟨Z1529,Z6177,Z1529,Z1529⟩,⟨Z2686,Z6971,Z2686,Z2686⟩,⟨Z3388,(R Z7845 u52 52),Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30635 ok30635)
