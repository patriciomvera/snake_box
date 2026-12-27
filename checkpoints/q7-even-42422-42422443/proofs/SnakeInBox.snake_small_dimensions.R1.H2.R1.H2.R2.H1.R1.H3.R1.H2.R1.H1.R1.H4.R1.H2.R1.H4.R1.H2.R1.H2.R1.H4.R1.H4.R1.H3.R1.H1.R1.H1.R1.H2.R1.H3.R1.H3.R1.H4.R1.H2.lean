import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s22505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319690324) (lf 57349) (lf 57349)) (node (lf 1466535) (lf 1112511166905303108) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 140748495257636) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808577)) (node (node (lf 46731190542357) (lf 7895963154052764991516) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100905906333) (lf 107756703318024) (lf 139100905906333) (lf 139100905906333)) (node (lf 127008828350631) (lf 990900775847247920) (lf 127008828350631) (lf 127008828350631)) (lf 3178789)) (node (node (lf 6375596047) (lf 864783494948585512) (lf 6375596047) (lf 6375596047)) (node (lf 13490512069) (lf 14764703758) (lf 13490512069) (lf 13490512069)) (lf 140203773485287) (lf 3260781)) (node (node (lf 101166412513444) (lf 1144024264971518024) (lf 101166412513444) (lf 101166412513444)) (node (lf 9076798001593970114710) (lf 7305793440084505690132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018041) (lf 107213658914856))) (node (node (node (lf 1335443) (lf 1035953271707844708) (lf 1335443) (lf 1335443)) (node (lf 12953526453) (lf 3221340168) (lf 12953526453) (lf 12953526453)) (node (lf 6510338141) (lf 8117459195324550135844) (lf 6510338141) (lf 6510338141)) (lf 116061638501487749844697152)) (node (node (lf 7822230220957885309060) (lf 7822320292945868685340) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 17114325167) (lf 990900775847247880) (lf 17114325167) (lf 17114325167)) (node (lf 8121098341) (lf 8117459212916736180292) (lf 8121098341) (lf 8121098341)) (lf 3408183)) (node (node (lf 6510092317) (lf 7084333445201925619756) (lf 6510092317) (lf 6510092317)) (node (lf 5302181903) (lf 990899676335603726) (lf 5302181903) (lf 5302181903)) (lf 1007699) (lf 3375485)) (node (node (lf 12752117926) (lf 98417296834568) (lf 12752117926) (lf 12752117926)) (node (lf 16711950537) (lf 8781650059574266019860) (lf 16711950537) (lf 16711950537)) (lf 2072701) (lf 878307492130979886))) (node (node (node (lf 1105927) (lf 6420169582758764707864) (lf 1105927) (lf 1105927)) (node (lf 1126004372998078618) (lf 1071938082556772360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772459235) (lf 17180917808) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 32437673631771) (lf 9150593952646429409308) (lf 32437673631771) (lf 32437673631771)) (node (lf 565315) (lf 738671705165299726) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 8781641079862801956934) (lf 16040943843) (lf 16040943843)) (lf 3227975)) (node (node (lf 88255274378863047984037892) (lf 9297996781644673400884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698602707) (lf 6936669407425293664276) (lf 14698602707) (lf 14698602707)) (lf 8389599349) (lf 107212585173016)) (node (node (lf 11216124835161333678120) (lf 129754385448974) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832853147) (lf 130852219371546) (lf 14832853147) (lf 14832853147)) (lf 141304224719085) (lf 1135014320561684532))) (node (node (node (lf 1417349) (lf 9371954879332323426328) (lf 1417349) (lf 1417349)) (node (lf 95509714830349899516968988) (lf 882795691481792520) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307497435301) (lf 129757136912476) (lf 130307497435301) (lf 130307497435301)) (lf 3195157)) (node (node (lf 6241624093) (lf 8264916051025648255006) (lf 6241624093) (lf 6241624093)) (node (lf 1630279) (lf 990876586591076366) (lf 1630279) (lf 1630279)) (lf 138554371817700) (lf 3195229)) (node (node (lf 6912598055) (lf 9371954901322555981888) (lf 6912598055) (lf 6912598055)) (node (lf 14832803989) (lf 9932505108) (lf 14832803989) (lf 14832803989)) (lf 16980549813) (lf 954870333990141982)) (node (node (lf 101716973625493) (lf 1062947929356861476) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788973043740) (lf 8117459189826991996954) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2089087) (lf 1116999922857476160)))) (node (node (node (node (lf 286727) (lf 1008923977362178134) (lf 286727) (lf 286727)) (node (lf 2023615) (lf 1112519962998456388) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 999889283538354212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889590897)) (node (node (lf 83418980732527781374738436) (lf 756690506821730332) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341807) (lf 129749620228104) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720617126) (lf 999920069864292400) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309861)) (node (node (lf 122056462254230) (lf 9150485872852442087464) (lf 122056462254230) (lf 122056462254230)) (node (lf 647179) (lf 17180917774) (lf 647179) (lf 647179)) (lf 9372022478413690945710) (lf 3285391)) (node (node (lf 1417261) (lf 1135030259722092640) (lf 1417261) (lf 1417261)) (node (lf 14430150809) (lf 8781532965983954173972) (lf 14430150809) (lf 14430150809)) (lf 8389615675) (lf 783720897659125804))) (node (node (node (lf 1409359877) (lf 1144039662764933220) (lf 1409359877) (lf 1409359877)) (node (lf 12953526441) (lf 120952453185544) (lf 12953526441) (lf 12953526441)) (node (lf 15101321437) (lf 8781641061171104284708) (lf 15101321437) (lf 15101321437)) (lf 141304358969569)) (node (node (lf 10671562903) (lf 9150485866255372320796) (lf 10671562903) (lf 10671562903)) (node (lf 4362575921) (lf 1153030364848504840) (lf 4362575921) (lf 4362575921)) (node (lf 8120999977) (lf 9445624786226239815748) (lf 8120999977) (lf 8120999977)) (lf 3522875)) (node (node (lf 1297089473536049180) (lf 7084387488397454164012) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1695943) (lf 1153029265336860686) (lf 1695943) (lf 1695943)) (lf 2007267) (lf 3506557)) (node (node (lf 26941189365801) (lf 107764152565768) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117015867253227720) (lf 9445804903823055896596) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889361469) (lf 95665028358190))) (node (node (node (lf 13355901063) (lf 702645112269930520) (lf 13355901063) (lf 13355901063)) (node (lf 35738222026781) (lf 84665616777224) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 129754989428796) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 981871590655615122) (lf 9150611967044938924060) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1728707) (lf 882786895388639246) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 9445795924111591833670) (lf 68727060930661) (lf 68727060930661)) (lf 3195211)) (node (node (lf 125905692598437) (lf 9298023803242437673012) (lf 125905692598437) (lf 125905692598437)) (node (lf 51132995510293) (lf 8707556838504631844884) (lf 51132995510293) (lf 51132995510293)) (lf 8389566565) (lf 878300893853155356)) (node (node (lf 417827) (lf 1112492471986126868) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 990876586591256602) (lf 14698569883) (lf 14698569883)) (lf 141304224653501) (lf 1008913531397734458))) (node (node (node (lf 9961593097067773902854) (lf 6641539521041959993372) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103916399665325) (lf 1062939679260966920) (lf 103916399665325) (lf 103916399665325)) (node (lf 1062975421309026468) (lf 130856782774366) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408153)) (node (node (lf 121506572230805) (lf 8265006123018195828766) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 90163174998030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 138554371768492) (lf 3342685)) (node (node (lf 15503532199) (lf 9372062987713613070400) (lf 15503532199) (lf 15503532199)) (node (lf 134705007206549) (lf 129752305074196) (lf 134705007206549) (lf 134705007206549)) (lf 991351) (lf 107212987826206)) (node (node (lf 6936804533563976614036) (lf 107764152565808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709890928797) (lf 8191345245313766752282) (lf 123709890928797) (lf 123709890928797)) (lf 141304358887647) (lf 1026930679290298440)))) (node (node (node (node (lf 548883) (lf 1135024766928781398) (lf 548883) (lf 548883)) (node (lf 9076653869361316282518) (lf 1062971569863491678) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 7305757420083579682852) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889525313)) (node (node (lf 99516339658901) (lf 7084360458003596869660) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953575611) (lf 990895278289027080) (lf 12953575611) (lf 12953575611)) (node (lf 6913040457) (lf 1071978764487606320) (lf 6913040457) (lf 6913040457)) (lf 3309873)) (node (node (lf 2080612377) (lf 9298167911833444024360) (lf 2080612377) (lf 2080612377)) (node (lf 1794255) (lf 122052099309582) (lf 1794255) (lf 1794255)) (lf 8657969263) (lf 3391859)) (node (node (lf 59927477723173) (lf 9372081019704308629600) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430052505) (lf 8707754996888236507156) (lf 14430052505) (lf 14430052505)) (lf 16980599003) (lf 954870334929666092))) (node (node (node (lf 4630683653) (lf 1144040762276560998) (lf 4630683653) (lf 4630683653)) (node (lf 16711622825) (lf 738671705165299720) (lf 16711622825) (lf 16711622825)) (node (lf 17248821471) (lf 9445795905419894161444) (lf 17248821471) (lf 17248821471)) (lf 141304224751809)) (node (node (lf 1253401) (lf 954848890426392604) (lf 1253401) (lf 1253401)) (node (lf 8657575985) (lf 1153042459476590600) (lf 8657575985) (lf 8657575985)) (node (lf 7583899689) (lf 9445723865418042146884) (lf 7583899689) (lf 7583899689)) (lf 3178821)) (node (node (lf 15235063971) (lf 9371846803936382615596) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 1153030364848504846) (lf 16040714439) (lf 16040714439)) (lf 2023603) (lf 878287699444989976)) (node (node (lf 62126769446959) (lf 135804584968200) (lf 62126769446959) (lf 62126769446959)) (node (lf 1117015867118911640) (lf 8191093043734633545754) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 114852675792889672121417788) (lf 878304193998700596))) (node (node (node (lf 9740061028098481635332) (lf 8486258962213521129496) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 68723570860077) (lf 990876586591076360) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 122058944790596) (lf 7315693605) (lf 7315693605)) (lf 3326217)) (node (node (lf 1286173) (lf 1116978477548830748) (lf 1286173) (lf 1286173)) (node (lf 11953940565910847266882) (lf 1062930883167813646) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429788193594314408036) (lf 9445732885811436437596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375445)) (node (node (lf 8412526040113757855906) (lf 8265042170506912530496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12544308438262509764628) (lf 738671705970737172) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 7852564533) (lf 1008913529384468508)) (node (node (lf 1466515) (lf 990890334245060628) (lf 1466515) (lf 1466515)) (node (lf 68725987057755) (lf 7231970438291049119770) (lf 68725987057755) (lf 68725987057755)) (lf 139104664395965) (lf 1144021520219095098))) (node (node (node (lf 1812111379) (lf 8412426952121298173980) (lf 1812111379) (lf 1812111379)) (node (lf 106115557138589) (lf 12616957960) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892455) (lf 140753461313646) (lf 1892455) (lf 1892455)) (lf 3277083)) (node (node (lf 12684861589) (lf 900806794409476126) (lf 12684861589) (lf 12684861589)) (node (lf 8486430125394151096454) (lf 990882084149297166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856897071) (lf 3318163)) (node (node (lf 15503581351) (lf 8486529204579442917448) (lf 15503581351) (lf 15503581351)) (node (lf 52232641372183) (lf 891794094777827348) (lf 52232641372183) (lf 52232641372183)) (lf 2040055) (lf 878300894658461736)) (node (node (lf 9002857884217955877012) (lf 135804584968240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008927827197329564) (lf 8707863086577828479002) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445881521099733975230) (lf 1135017070347386952)))) (node (node (node (node (lf 1597573) (lf 123158389456992) (lf 1597573) (lf 1597573)) (node (lf 8120639541) (lf 81365202747400) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918370892693662) (lf 8191237164420267802660) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926620958785)) (node (node (lf 7822122132367603810436) (lf 7822284264148849655836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819325103) (lf 999906875724562440) (lf 12819325103) (lf 12819325103)) (node (lf 7584145449) (lf 8781532987974186729532) (lf 7584145449) (lf 7584145449)) (lf 3424565)) (node (node (lf 6509813785) (lf 1035920280788975656) (lf 6509813785) (lf 6509813785)) (node (lf 1925339) (lf 891816085010481166) (lf 1925339) (lf 1925339)) (lf 7584194609) (lf 3449251)) (node (node (lf 15906349229) (lf 1117019159479058534) (lf 15906349229) (lf 15906349229)) (node (lf 15101239449) (lf 8707854076080038838292) (lf 15101239449) (lf 15101239449)) (lf 17114816699) (lf 1116999921515298860))) (node (node (node (lf 1613957) (lf 1135043458626453624) (lf 1613957) (lf 1613957)) (node (lf 855787295844221082) (lf 882786895388639240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2105569) (lf 14764703792) (lf 2105569) (lf 2105569)) (lf 1157564759124410560)) (node (node (lf 10268893333) (lf 9150548916650155622428) (lf 10268893333) (lf 10268893333)) (node (lf 1153027620231151800) (lf 1071986461069115400) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 9445795923012080205892) (lf 7449976939) (lf 7449976939)) (lf 3293509)) (node (node (lf 55528894308389) (lf 9371846805035894243374) (lf 55528894308389) (lf 55528894308389)) (node (lf 15034073288) (lf 1062971565098647566) (lf 15034073288) (lf 15034073288)) (lf 1859795) (lf 954870333587488792)) (node (node (lf 62126769446953) (lf 2023438) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376087579) (lf 107762474844186) (lf 6376087579) (lf 6376087579)) (lf 141304224768189) (lf 1026927929504596020))) (node (node (node (lf 9740205152083657170950) (lf 7084360455804573614104) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 68723839311925) (lf 1153006175592333320) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 129755660517446) (lf 130307497681061) (lf 130307497681061)) (lf 3260687)) (node (node (lf 33537051025429) (lf 8412471989217083588638) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953940565910645915652) (lf 10334978062) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314358828) (lf 9445795937305731367006) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359063)) (node (node (lf 8412526040113757855876) (lf 8486511185782886891584) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510330785989) (lf 8191093040436098662420) (lf 121510330785989) (lf 121510330785989)) (lf 16712114389) (lf 1144021518205829148)) (node (node (lf 93091568025198314593337380) (lf 999897533902471194) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718556701) (lf 8191237158922709663770) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513900345000124) (lf 1008913531800387648))) (node (node (node (lf 14161240211) (lf 6420223628153316507676) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472861) (lf 14898937864) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449927719) (lf 999906875724562480) (lf 7449927719) (lf 7449927719)) (lf 3211553)) (node (node (lf 990895282651873428) (lf 7084324435803647606824) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 40136939708425) (lf 393230) (lf 40136939708425) (lf 40136939708425)) (lf 110621361578709332567834702) (lf 3309929)) (node (node (lf 3288670245) (lf 1035937872975020104) (lf 3288670245) (lf 3288670245)) (node (lf 14430134471) (lf 1071938082557001748) (lf 14430134471) (lf 14430134471)) (lf 2039929) (lf 963877533915988008)) (node (node (lf 1515687) (lf 891820483057057843) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 108862657576996) (lf 1826911) (lf 1826911)) (lf 70927023841377) (lf 963886881576763476))))) (node (node (node (node (node (lf 155653) (lf 1117009268907638868) (lf 155653) (lf 155653)) (node (lf 1466519) (lf 1062957276212330564) (lf 1466519) (lf 1466519)) (node (lf 69825364451359) (lf 882795691481890852) (lf 69825364451359) (lf 69825364451359)) (lf 70927023743073)) (node (node (lf 46732801155093) (lf 8264898035527627112476) (lf 46732801155093) (lf 46732801155093)) (node (lf 9298023808194401697948) (lf 108856349163528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108016365720846534) (lf 999907975236206640) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195173)) (node (node (lf 52228882915343) (lf 8412616109902717845544) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646791) (lf 14898937870) (lf 1646791) (lf 1646791)) (lf 1144045712696983758) (lf 3309933)) (node (node (lf 11342758052) (lf 9372081006510169096264) (lf 11342758052) (lf 11342758052)) (node (lf 15101255893) (lf 8117450179329202356244) (lf 15101255893) (lf 15101255893)) (lf 1153058410315284664) (lf 1116999921246863400))) (node (node (node (lf 1597587) (lf 125357412712548) (lf 1597587) (lf 1597587)) (node (lf 12416622761) (lf 103358119657480) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 8191246171619522560036) (lf 8657838175) (lf 8657838175)) (lf 141304359002361)) (node (node (lf 2080579607) (lf 8265042150715703230492) (lf 2080579607) (lf 2080579607)) (node (lf 17114325151) (lf 999907975236206600) (lf 17114325151) (lf 17114325151)) (node (lf 7584129097) (lf 8191246189211708604484) (lf 7584129097) (lf 7584129097)) (lf 3522871)) (node (node (lf 6510092313) (lf 6862999537914772619308) (lf 6510092313) (lf 6510092313)) (node (lf 7449862223) (lf 999906875724562446) (lf 7449862223) (lf 7449862223)) (lf 111830139851395718072385586) (lf 3391869)) (node (node (lf 15973343398) (lf 135800692178952) (lf 15973343398) (lf 15973343398)) (node (lf 15101141145) (lf 9445732846229017837588) (lf 15101141145) (lf 15101141145)) (lf 70926889607277) (lf 954870335063883822))) (node (node (node (lf 1006706695) (lf 6641530511643681980440) (lf 1006706695) (lf 1006706695)) (node (lf 1548349) (lf 1153002877057400840) (lf 1548349) (lf 1548349)) (node (lf 15772475619) (lf 107764756545596) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 9298167905236374257692) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 581699) (lf 9932275726) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 9445723866517553774662) (lf 16846282987) (lf 16846282987)) (lf 3293511)) (node (node (lf 88255274414894044227608580) (lf 7379562419573154644020) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14430134419) (lf 7231817312605183361044) (lf 14430134419) (lf 14430134419)) (lf 8121131109) (lf 1116999920173121560)) (node (node (lf 11216124835161333661736) (lf 135805524606990) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967070931) (lf 140747824168986) (lf 14967070931) (lf 14967070931)) (lf 141304224719069) (lf 1144021519816441908))) (node (node (node (lf 1417373) (lf 6198817663272125448220) (lf 1417373) (lf 1417373)) (node (lf 106115557187765) (lf 891802890870751240) (lf 106115557187765) (lf 106115557187765)) (node (lf 134705543946405) (lf 130856648556636) (lf 134705543946405) (lf 134705543946405)) (lf 3227925)) (node (node (lf 51131384569877) (lf 8412490003615593103390) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630687899719) (lf 1062934181702746126) (lf 56630687899719) (lf 56630687899719)) (lf 130307833233580) (lf 3244381)) (node (node (lf 11342766243) (lf 1116998268758130752) (lf 11342766243) (lf 11342766243)) (node (lf 16443416773) (lf 107762072190996) (lf 16443416773) (lf 16443416773)) (lf 16443547861) (lf 963877533244899358)) (node (node (lf 103915996881045) (lf 1466416) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492374438441811996) (lf 8191246166121964421146) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023726687) (lf 1135014321366990912)))) (node (node (node (node (lf 548871) (lf 1026938375871692886) (lf 548871) (lf 548871)) (node (lf 1368215) (lf 1153030368271532102) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 1062939679261065252) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 83418980840616371656237074) (lf 9150341751067296202780) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4228341791) (lf 130849266073608) (lf 4228341791) (lf 4228341791)) (node (lf 9076870067985174806694) (lf 1062970465587003440) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801)) (node (node (lf 999903581552459926) (lf 9371846801737359360040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 876635) (lf 107756703318030) (lf 876635) (lf 876635)) (lf 7584211053) (lf 3309935)) (node (node (lf 33538393350181) (lf 1144037459111051360) (lf 33538393350181) (lf 33538393350181)) (node (lf 16711950551) (lf 9445615752638705991700) (lf 16711950551) (lf 16711950551)) (lf 8523833403) (lf 878300894926897196))) (node (node (node (lf 2483101701) (lf 126456924340326) (lf 2483101701) (lf 2483101701)) (node (lf 12953526425) (lf 122052099031048) (lf 12953526425) (lf 12953526425)) (node (lf 15101321437) (lf 8707863092075386617892) (lf 15101321437) (lf 15101321437)) (lf 141304358969537)) (node (node (lf 14429642899) (lf 9298059818845317169180) (lf 14429642899) (lf 14429642899)) (node (lf 70922862567473) (lf 999920069864292360) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778593321) (lf 8191345268403510935620) (lf 6778593321) (lf 6778593321)) (lf 3195197)) (node (node (lf 1297089473536049176) (lf 9297996777246626889772) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1827023) (lf 990900775847247886) (lf 1827023) (lf 1827023)) (lf 2007251) (lf 3539325)) (node (node (lf 35737416622125) (lf 120958292295688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008923978503880856) (lf 738675004505620506) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 68726792364093) (lf 107214061568046))) (node (node (node (lf 13356032135) (lf 7084261376612771282968) (lf 13356032135) (lf 13356032135)) (node (lf 68723839311931) (lf 846761396367736840) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162520101) (lf 140750105870396) (lf 59930162520101) (lf 59930162520101)) (lf 3227913)) (node (node (lf 981886983952629915) (lf 9298185919634883772444) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1859779) (lf 891794094777597966) (lf 1859779) (lf 1859779)) (node (lf 62129722662957) (lf 9445804931310846591046) (lf 62129722662957) (lf 62129722662957)) (lf 3244363)) (node (node (lf 125906229469349) (lf 9371846808334429126708) (lf 125906229469349) (lf 125906229469349)) (node (lf 12544308438262509879364) (lf 8781343814799604269076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8389566549) (lf 878304192388087836)) (node (node (lf 1482931) (lf 882803943187972116) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 999883785980215322) (lf 16846119067) (lf 16846119067)) (lf 141304224522429) (lf 1035935129162006586))) (node (node (node (lf 9961593105863866925062) (lf 7084261378811794538524) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 139100906021045) (lf 1071946878649925640) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099004218327990436) (lf 140752387571806) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162395)) (node (node (lf 12684861595) (lf 864777997390446622) (lf 12684861595) (lf 12684861595)) (node (lf 127007083520135) (lf 846766893925957646) (lf 127007083520135) (lf 127007083520135)) (lf 1957999) (lf 3162463)) (node (node (lf 11745419427) (lf 9371900862525073948744) (lf 11745419427) (lf 11745419427)) (node (lf 9003002017000365523092) (lf 130851816718356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040503) (lf 1116999920575774750)) (node (node (lf 9002857885867424759972) (lf 135802839924784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218653) (lf 8707854079378573721626) (lf 139103322218653) (lf 139103322218653)) (lf 140203773386943) (lf 1035937878545055816)))) (node (node (node (node (lf 1106053) (lf 1144031966183538774) (lf 1106053) (lf 1106053)) (node (lf 4362543157) (lf 1112518865231642718) (lf 4362543157) (lf 4362543157)) (node (lf 8265145767599913156766) (lf 8781496945983028166692) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889394241)) (node (node (lf 99516071190661) (lf 8264952078723155656732) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953575599) (lf 1071960072789655560) (lf 12953575599) (lf 12953575599)) (node (lf 6913040425) (lf 1071986461069115440) (lf 6913040425) (lf 6913040425)) (lf 3326257)) (node (node (lf 4362330141) (lf 8486529186987256873000) (lf 4362330141) (lf 4362330141)) (node (lf 1925327) (lf 129749620228110) (lf 1925327) (lf 1925327)) (lf 7584210993) (lf 3539315)) (node (node (lf 12684992677) (lf 1035953266137808996) (lf 12684992677) (lf 12684992677)) (node (lf 16711868569) (lf 8781541973183208931348) (lf 16711868569) (lf 16711868569)) (lf 16980598971) (lf 1026927928967725100))) (node (node (node (lf 4630814725) (lf 136352529055856) (lf 4630814725) (lf 4630814725)) (node (lf 16711622809) (lf 9932275720) (lf 16711622809) (lf 16711622809)) (node (lf 1843421) (lf 12616958000) (lf 1843421) (lf 1843421)) (lf 141304224555201)) (node (node (lf 1677910025) (lf 9150539909450900865052) (lf 1677910025) (lf 1677910025)) (node (lf 141300197728441) (lf 1062971565098647560) (lf 141300197728441) (lf 141300197728441)) (node (lf 8120770601) (lf 8781650085962545086532) (lf 8120770601) (lf 8120770601)) (lf 3195205)) (node (node (lf 1351717) (lf 8265006131814288850990) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 999920069864292366) (lf 16040845519) (lf 16040845519)) (lf 2056419) (lf 878294296514854936)) (node (node (lf 35737416605737) (lf 98416222961678) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 8707601877799440515098) (lf 1794139) (lf 1794139)) (lf 114852565098911132447113276) (lf 878307492533633076))) (node (node (node (lf 9740205143286557491204) (lf 756688307798474776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 68723570860061) (lf 999883785980035080) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 129755526299716) (lf 6778560549) (lf 6778560549)) (lf 3162383)) (node (node (lf 1946378261) (lf 9298275991627431346204) (lf 1946378261) (lf 1946378261)) (node (lf 11953868501719538221060) (lf 1071938082556772366) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429734148749317144620) (lf 8781713149551467921500) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391829)) (node (node (lf 8412490009117514285188) (lf 900825486107148352) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832804051) (lf 7231862348601457147924) (lf 14832804051) (lf 14832804051)) (lf 7852433461) (lf 107212853608476)) (node (node (lf 1482805) (lf 999897533499818004) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 8781496940485470027802) (lf 68725987057749) (lf 68725987057749)) (lf 139104127525053) (lf 900827140743299136))) (node (node (node (lf 10403094675) (lf 711654510547943452) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472885) (lf 13153894408) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449927779) (lf 882808885621522480) (lf 7449927779) (lf 7449927779)) (lf 3293467)) (node (node (lf 14832345237) (lf 9371846796239801221150) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 999889283538255886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826572574767) (lf 3342687)) (node (node (lf 15503515783) (lf 1026930673720262728) (lf 15503515783) (lf 15503515783)) (node (lf 12618104422856248672278) (lf 990873288056373268) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2089207) (lf 878307491728326696)) (node (node (lf 93696104730989123072213014) (lf 882808893070671932) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232520860) (lf 8781650062872800903194) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105473) (lf 1144024264971190283)))) (node (node (node (node (lf 1204359) (lf 1117015865977405536) (lf 1204359) (lf 1204359)) (node (lf 4362543145) (lf 84664140283912) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 8707745998485074772004) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926084087873)) (node (node (lf 7822230220957885309074) (lf 8265006121918684200988) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819325087) (lf 1062957271447273480) (lf 12819325087) (lf 12819325087)) (node (lf 8121016393) (lf 9445615774628938547260) (lf 8121016393) (lf 8121016393)) (lf 3506485)) (node (node (lf 6510092319) (lf 9150620980841263448104) (lf 6510092319) (lf 6510092319)) (node (lf 128657491869890) (lf 990895278289027086) (lf 128657491869890) (lf 128657491869890)) (lf 70926084186161) (lf 3506553)) (node (node (lf 129754989961380) (lf 1144040757645934694) (lf 129754989961380) (lf 129754989961380)) (node (lf 16711852233) (lf 8781641052375011262484) (lf 16711852233) (lf 16711852233)) (lf 16846250171) (lf 1135014320024813612))) (node (node (node (lf 11074183301) (lf 1144050657881211000) (lf 11074183301) (lf 11074183301)) (node (lf 1126004373065261234) (lf 891794094777597960) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 14898937904) (lf 6913040483) (lf 6913040483)) (lf 1157564759124213952)) (node (node (lf 12416393365) (lf 9371909845535072895004) (lf 12416393365) (lf 12416393365)) (node (lf 140750441922748) (lf 1153051255569743880) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040960235) (lf 9445804930211334963268) (lf 16040960235) (lf 16040960235)) (lf 3342661)) (node (node (lf 55528894341157) (lf 1008901981559586862) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 1153051255569743886) (lf 5839167571) (lf 5839167571)) (lf 1859763) (lf 1008913529116033048)) (node (node (lf 11215908654132681343016) (lf 16576282638) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967087323) (lf 108861986488346) (lf 14967087323) (lf 14967087323)) (lf 139105067180253) (lf 1035935128759353396))) (node (node (node (lf 9740205152083657170948) (lf 7822284261949826400280) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 68723839311917) (lf 11006148616) (lf 68723839311917) (lf 68723839311917)) (node (lf 125909316706469) (lf 130855172161606) (lf 125909316706469) (lf 125909316706469)) (lf 3293455)) (node (node (lf 51129237069845) (lf 756691606333358110) (lf 51129237069845) (lf 51129237069845)) (node (lf 954873085387358340) (lf 84665616777230) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104127639781) (lf 9445804944504986124382) (lf 139104127639781) (lf 139104127639781)) (lf 3408215)) (node (node (lf 1368103) (lf 1008911877164236864) (lf 1368103) (lf 1368103)) (node (lf 121510330785941) (lf 8707601874500905631764) (lf 121510330785941) (lf 121510330785941)) (lf 16712114357) (lf 878294296917508126)) (node (node (lf 93091568025198314593337364) (lf 882803944261713956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861204) (lf 8707745992987516633114) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513899808129212) (lf 1026927930309902400))) (node (node (node (lf 7748434236364146507923) (lf 7084306414808068325404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996946589) (lf 15838576648) (lf 103915996946589) (lf 103915996946589)) (node (lf 6912794663) (lf 1062957271447273520) (lf 6912794663) (lf 6912794663)) (lf 3244321)) (node (node (lf 1302559) (lf 8412490009113151242280) (lf 1302559) (lf 1302559)) (node (lf 4899528713) (lf 12616957966) (lf 4899528713) (lf 4899528713)) (lf 110620845065368920025317422) (lf 3178861)) (node (node (lf 2751766537) (lf 9150620998433449492552) (lf 2751766537) (lf 2751766537)) (node (lf 14430134423) (lf 7231970434992514236436) (lf 14430134423) (lf 14430134423)) (lf 13872528070710259515448) (lf 1008913530189774888)) (node (node (lf 1515671) (lf 1112497972765573188) (lf 1515671) (lf 1515671)) (node (lf 69825498701915) (lf 120957285662756) (lf 69825498701915) (lf 69825498701915)) (lf 70927023841345) (lf 1008922877850550356))))) (node (node (node (node (node (lf 286725) (lf 1135023667417153620) (lf 286725) (lf 286725)) (node (lf 1564839) (lf 1071964470836232243) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 891802890870849572) (lf 69825364418591) (lf 69825364418591)) (lf 70927023743041)) (node (node (lf 46732801187861) (lf 8412471988117571960860) (lf 46732801187861) (lf 46732801187861)) (node (lf 9298023808193998979228) (lf 120952453464072) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108016365720846502) (lf 1062958370958917680) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227941)) (node (node (lf 122608365592731) (lf 8486403086197690269736) (lf 122608365592731) (lf 122608365592731)) (node (lf 1646789) (lf 15838576654) (lf 1646789) (lf 1646789)) (lf 1076488969238724782) (lf 3342701)) (node (node (lf 12349415590) (lf 1026943867859796064) (lf 12349415590) (lf 12349415590)) (node (lf 14430150857) (lf 8191237155624174780436) (lf 14430150857) (lf 14430150857)) (lf 2056315) (lf 1135014319756378152))) (node (node (node (lf 1597603) (lf 1117018065000661092) (lf 1597603) (lf 1597603)) (node (lf 12416622745) (lf 107756703039496) (lf 12416622745) (lf 12416622745)) (node (lf 8657838173) (lf 8707755005684329529380) (lf 8657838173) (lf 8657838173)) (lf 141304359002337)) (node (node (lf 5838675991) (lf 8412616103305648078876) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 1062958370958917640) (lf 1581121) (lf 1581121)) (node (lf 7584129065) (lf 8707755023276515573828) (lf 7584129065) (lf 7584129065)) (lf 3359035)) (node (node (lf 1297071879068287000) (lf 7084360466799689891884) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 6375989263) (lf 1062957271447273486) (lf 6375989263) (lf 6375989263)) (lf 2023669) (lf 3416479)) (node (node (lf 15973466287) (lf 103366105989128) (lf 15973466287) (lf 15973466287)) (node (lf 16711950489) (lf 8781713109969049321492) (lf 16711950489) (lf 16711950489)) (lf 70926889492573) (lf 1008901980485607470))) (node (node (node (lf 4764803079) (lf 7084252369413516525592) (lf 4764803079) (lf 4764803079)) (node (lf 35738222026805) (lf 738675003700232200) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 108864268189756) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 102815008792731) (lf 9371954881531346681884) (lf 102815008792731) (lf 102815008792731)) (node (lf 1614019) (lf 81367081844750) (lf 1614019) (lf 1614019)) (node (lf 1126030764565946594) (lf 8781650087062056714310) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342663)) (node (node (lf 99517413499043) (lf 7822284277342989189172) (lf 99517413499043) (lf 99517413499043)) (node (lf 8043744303020015894674) (lf 7305604288900155785236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131093) (lf 1135014318682636312)) (node (node (lf 434227) (lf 140749501890574) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 882790193923751962) (lf 16846151899) (lf 16846151899)) (lf 141304224719037) (lf 878307492936286266))) (node (node (node (lf 11544002692) (lf 6346391615862070296604) (lf 11544002692) (lf 11544002692)) (node (lf 106115557187757) (lf 990882084149297160) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820260036) (lf 140752253354076) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277077)) (node (node (lf 10537361557) (lf 7084333437505344225310) (lf 10537361557) (lf 10537361557)) (node (lf 98530627489893313900199942) (lf 1071941381091704846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 138554371817644) (lf 3277149)) (node (node (lf 11745435815) (lf 1135012667536048192) (lf 11745435815) (lf 11745435815)) (node (lf 14295802005) (lf 120956211920916) (lf 14295802005) (lf 14295802005)) (lf 16443547829) (lf 1008893184392585246)) (node (node (lf 134702859460773) (lf 13154803780) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053766813) (lf 8707755000186771390490) (lf 139103053766813) (lf 139103053766813)) (lf 141304358985967) (lf 1144021520621748288)))) (node (node (node (node (lf 155659) (lf 1035945575126450262) (lf 155659) (lf 155659)) (node (lf 2023591) (lf 1153057307581481030) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 1071946878650023972) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590849)) (node (node (lf 83418980840616371656237060) (lf 9297915703657241051164) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8523341883) (lf 882808885621522440) (lf 8523341883) (lf 8523341883)) (node (lf 7584145509) (lf 1071977664975962160) (lf 7584145509) (lf 7584145509)) (lf 3211569)) (node (node (lf 122058542669978) (lf 8412724196293774934056) (lf 122058542669978) (lf 122058542669978)) (node (lf 12175328519692063621130) (lf 108856349163534) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 70926084202605) (lf 3342703)) (node (node (lf 59926672416805) (lf 9298276029010826690656) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101255833) (lf 8117459186528457113620) (lf 15101255833) (lf 15101255833)) (lf 17114833147) (lf 878304193461829676))) (node (node (node (lf 4630585349) (lf 1117019164512288870) (lf 4630585349) (lf 4630585349)) (node (lf 16711688377) (lf 130849265795080) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 8781650068370359042084) (lf 1843423) (lf 1843423)) (lf 141304358772929)) (node (node (lf 10671546503) (lf 9371846795140289593372) (lf 10671546503) (lf 10671546503)) (node (lf 8657575997) (lf 1062970465587003400) (lf 8657575997) (lf 8657575997)) (node (lf 8121098313) (lf 8707854102468317904964) (lf 8121098313) (lf 8121098313)) (lf 3350935)) (node (node (lf 1297089473536032792) (lf 7379562415175108132908) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1958095) (lf 999907975236206606) (lf 1958095) (lf 1958095)) (lf 2007219) (lf 3383707)) (node (node (lf 35737416622121) (lf 135804450734088) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867253227672) (lf 7231862351899992031258) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 114852675792889672658419772) (lf 1135014320159031342))) (node (node (node (lf 108862792450183) (lf 8264852997332330070040) (lf 108862792450183) (lf 108862792450183)) (node (lf 33539064504365) (lf 882790193923571720) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852630117) (lf 108864805060676) (lf 7852630117) (lf 7852630117)) (lf 3260681)) (node (node (lf 981886983818403986) (lf 1035913683719208988) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1613893) (lf 990873288056143886) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 8707863122861712195676) (lf 68727060930605) (lf 68727060930605)) (lf 3260747)) (node (node (lf 125906229502117) (lf 9298023806540972556346) (lf 125906229502117) (lf 125906229502117)) (node (lf 12544308438262509879316) (lf 9445426601454356086804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389566517) (lf 878307490923020316)) (node (node (lf 1532083) (lf 1112496870032703508) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 1062934181702926362) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664527069) (lf 107214866874426))) (node (node (node (lf 9961593105864873598986) (lf 7895918118056491204636) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 139100906021037) (lf 1153011673150554120) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074083391570215076) (lf 130857722298476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195163)) (node (node (lf 14832345243) (lf 9371810767442782191646) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489772093634) (lf 882795691481792526) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 69826572574827) (lf 3211615)) (node (node (lf 15503515811) (lf 9371909869724328706120) (lf 15503515811) (lf 15503515811)) (node (lf 1761367) (lf 140747421515796) (lf 1761367) (lf 1761367)) (lf 974951) (lf 1135014319085289502)) (node (node (lf 9002857885867424759956) (lf 135802974158896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053717661) (lf 8781641055673546145818) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106334) (lf 109964249923656)))) (node (node (node (node (lf 1204357) (lf 1026943873429831776) (lf 1204357) (lf 1204357)) (node (lf 3825639465) (lf 1153043562411065438) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194654) (lf 7305793448880598712356) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926621089889)) (node (node (lf 117110136316053) (lf 8264979100320919928860) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953575583) (lf 891820483057057800) (lf 12953575583) (lf 12953575583)) (node (lf 8121098343) (lf 7305793462074738245692) (lf 8121098343) (lf 8121098343)) (lf 3375413)) (node (node (lf 6509813789) (lf 1026913081534218280) (lf 6509813789) (lf 6509813789)) (node (lf 1794243) (lf 130849266073614) (lf 1794243) (lf 1794243)) (lf 70926084202545) (lf 3252619)) (node (node (lf 130304812884133) (lf 9150621013826612281444) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101239497) (lf 9445624759837960749076) (lf 15101239497) (lf 15101239497)) (lf 17114816747) (lf 1035935128222482476))) (node (node (node (lf 1220741) (lf 138551552344176) (lf 1220741) (lf 1220741)) (node (lf 11585104751533025091634) (lf 81367081844744) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17248821469) (lf 13153894448) (lf 17248821469) (lf 17248821469)) (lf 141303956119745)) (node (node (lf 1677893641) (lf 8265105201110486532124) (lf 1677893641) (lf 1677893641)) (node (lf 106115624304824) (lf 1071978764487606280) (lf 106115624304824) (lf 106115624304824)) (node (lf 13282160192310947151912) (lf 9445732872617296904260) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3227973)) (node (node (lf 29140078370853) (lf 864786793483468846) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695945) (lf 1071977664975962126) (lf 1695945) (lf 1695945)) (lf 2056403) (lf 878300893584719896)) (node (node (lf 62125695672361) (lf 98416625664014) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376104027) (lf 8781388854094412939290) (lf 6376104027) (lf 6376104027)) (lf 114852675792886373586534460) (lf 954870335466537012))) (node (node (node (lf 9740205152082650513412) (lf 9150341748868272947224) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35738221977645) (lf 1062934181702746120) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162274341) (lf 130855037943876) (lf 59930162274341) (lf 59930162274341)) (lf 3211535)) (node (node (lf 4093878299) (lf 6420223629252828135454) (lf 4093878299) (lf 4093878299)) (node (lf 11953940559313576148996) (lf 1153002877057400846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314407980) (lf 9445795936206219739228) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490133)) (node (node (lf 8412526037914533249156) (lf 9371846814931498893376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295916741) (lf 7305649324896429572116) (lf 14295916741) (lf 14295916741)) (lf 16980582645) (lf 1116999920441557020)) (node (node (lf 33538930286613) (lf 135800021188634) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555767837) (lf 7305793443383040573466) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131228) (lf 954870336271843392))) (node (node (node (lf 14161191059) (lf 9150296715071022415900) (lf 14161191059) (lf 14161191059)) (node (lf 106115557073053) (lf 13288128520) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913024071) (lf 891820483057057840) (lf 6913024071) (lf 6913024071)) (lf 3326235)) (node (node (lf 121508719730837) (lf 1008893185466564638) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 1062939679260966926) (lf 1646665) (lf 1646665)) (lf 69826438324271) (lf 3490145)) (node (node (lf 1384489) (lf 9150611991234194735176) (lf 1384489) (lf 1384489)) (node (lf 12618104419007622332438) (lf 999880487445331988) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2023655) (lf 900827139132686376)) (node (node (lf 1515699) (lf 1112496872717058108) (lf 1515699) (lf 1515699)) (node (lf 1135028616763703452) (lf 9445732849527552720922) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023841401) (lf 1144024264971190339)))) (node (node (node (node (lf 1335431) (lf 1135030264486920288) (lf 1335431) (lf 1335431)) (node (lf 4362543129) (lf 90162369511432) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 8781532974780047196196) (lf 1843297) (lf 1843297)) (lf 116061638510497148122693696)) (node (node (lf 7822230218758660702340) (lf 8412580074508629049372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114325179) (lf 1071964470836232200) (lf 17114325179) (lf 17114325179)) (node (lf 8121016361) (lf 8117459208518689669180) (lf 8121016361) (lf 8121016361)) (lf 3522869)) (node (node (lf 4362313753) (lf 1116985074618597416) (lf 4362313753) (lf 4362313753)) (node (lf 6375989319) (lf 1071960072789655566) (lf 6375989319) (lf 6375989319)) (lf 8657969201) (lf 3187075)) (node (node (lf 1433647) (lf 1144050653250650224) (lf 1433647) (lf 1433647)) (node (lf 14295834777) (lf 9445723839029763080212) (lf 14295834777) (lf 14295834777)) (lf 16846119099) (lf 1144021519279570988))) (node (node (node (lf 13221666949) (lf 1144052856904466556) (lf 13221666949) (lf 13221666949)) (node (lf 9224227824150620029082) (lf 990873288056143880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 15838576688) (lf 7181475939) (lf 7181475939)) (lf 1157564758855778496)) (node (node (lf 101165338640532) (lf 8412724189696705167388) (lf 101165338640532) (lf 101165338640532)) (node (lf 140750441922744) (lf 1153052355081388040) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726115) (lf 8191345269503022563398) (lf 15906726115) (lf 15906726115)) (lf 3162439)) (node (node (lf 88253503491431971867082756) (lf 1035923579323858990) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430150867) (lf 6051225691885624573972) (lf 14430150867) (lf 14430150867)) (lf 9224480056518695862450) (lf 1026927927625547800)) (node (node (lf 11216124826914795126824) (lf 120958292295694) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832853203) (lf 122056126218266) (lf 14832853203) (lf 14832853203)) (lf 139105067180221) (lf 107214464221236))) (node (node (node (lf 122891) (lf 8265006119719660945432) (lf 122891) (lf 122891)) (node (lf 68723570810925) (lf 90163174998024) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079493) (lf 140750776959046) (lf 134706081079493) (lf 134706081079493)) (lf 3326223)) (node (node (lf 4093878293) (lf 6420241643651337650206) (lf 4093878293) (lf 4093878293)) (node (lf 1026930679425286276) (lf 846761396367736846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127639725) (lf 9445804952201567518828) (lf 139104127639725) (lf 139104127639725)) (lf 3539287)) (node (node (lf 3154452519) (lf 9150593972437638709312) (lf 3154452519) (lf 3154452519)) (node (lf 14832804037) (lf 8781388850795878055956) (lf 14832804037) (lf 14832804037)) (lf 16980549861) (lf 783713201077731358)) (node (node (lf 93091568007182266614972436) (lf 1112510065246175268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839366271999406669852) (lf 8781532969282489057306) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9335178535360133824700) (lf 1035935129564659776))) (node (node (node (lf 1220629) (lf 7379454319987958022172) (lf 1220629) (lf 1220629)) (node (lf 139100905971885) (lf 15972810760) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 1071964470836232240) (lf 131407143526599) (lf 131407143526599)) (lf 3277089)) (node (node (lf 2080595983) (lf 8265006128515753967656) (lf 2080595983) (lf 2080595983)) (node (lf 4899512329) (lf 13153894414) (lf 4899512329) (lf 4899512329)) (lf 110621361578709332567638062) (lf 3195245)) (node (node (lf 3288670217) (lf 9371981927318366765128) (lf 3288670217) (lf 3288670217)) (node (lf 14967038151) (lf 8117414150532183326740) (lf 14967038151) (lf 14967038151)) (lf 17249018101) (lf 1026927928699289640)) (node (node (lf 2023609) (lf 990899676335603763) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 122056797306916) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808625) (lf 1026937276360065108))))) (node (node (node (node (node (lf 155655) (lf 1144030866671910996) (lf 155655) (lf 155655)) (node (lf 1564823) (lf 1071964475467087940) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 990882084149395492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023611969)) (node (node (lf 83417800140907063963435012) (lf 8486258964412544385052) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362592315) (lf 122052099309576) (lf 4362592315) (lf 4362592315)) (node (lf 1108012517094375590) (lf 1071965570347876400) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260709)) (node (node (lf 104464276209814) (lf 900812291967615016) (lf 104464276209814) (lf 104464276209814)) (node (lf 745551) (lf 15972810766) (lf 745551) (lf 745551)) (lf 1144045712696787118) (lf 3162479)) (node (node (lf 12349415588) (lf 1117015860944175200) (lf 12349415588) (lf 12349415588)) (node (lf 16711868629) (lf 8707745989688981749780) (lf 16711868629) (lf 16711868629)) (lf 8389615723) (lf 1144021519011135528))) (node (node (node (lf 873787397950718084) (lf 1135032463510175844) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16711622837) (lf 108856348885000) (lf 16711622837) (lf 16711622837)) (node (lf 1585337444088922204) (lf 8707854084876131860516) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304359002305)) (node (node (lf 5838725143) (lf 8486403079600620503068) (lf 5838725143) (lf 5838725143)) (node (lf 4362592305) (lf 1071965570347876360) (lf 4362592305) (lf 4362592305)) (node (lf 8121000009) (lf 8781541999571487998020) (lf 8121000009) (lf 8121000009)) (lf 3391803)) (node (node (lf 1297089471254331416) (lf 9297969755648862617644) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 7449731087) (lf 1071964470836232206) (lf 7449731087) (lf 7449731087)) (lf 2056437) (lf 3441021)) (node (node (lf 130854635823270) (lf 135802302988296) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711753881) (lf 9445795896623801139220) (lf 16711753881) (lf 16711753881)) (lf 70926889492541) (lf 1035935128356700206))) (node (node (node (lf 4764852231) (lf 8264843990133075312664) (lf 4764852231) (lf 4764852231)) (node (lf 35738222026797) (lf 10334978056) (lf 35738222026797) (lf 35738222026797)) (node (lf 8634112179769926238370) (lf 122058407919676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178761)) (node (node (lf 837756402579759250) (lf 1026906484464451612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1630403) (lf 846758097832804366) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8781713137456840015942) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 99517413531813) (lf 8265006135112823734324) (lf 99517413531813) (lf 99517413531813)) (node (lf 1744981) (lf 8191048004439824875540) (lf 1744981) (lf 1744981)) (lf 8121131061) (lf 1144021517937393688)) (node (node (lf 483379) (lf 135799618535444) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 891797393312710682) (lf 14967070875) (lf 14967070875)) (lf 141304224653533) (lf 954870335869190202))) (node (node (node (lf 9961448981879698046982) (lf 6420178592157042720796) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106115557187741) (lf 999889283538255880) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008066820260004) (lf 129757271130206) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375385)) (node (node (lf 103914386186389) (lf 783713204097630238) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 11006148622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135037413930598572) (lf 3293533)) (node (node (lf 11342766215) (lf 1144019866925006912) (lf 11342766215) (lf 11342766215)) (node (lf 16443416725) (lf 122055723565076) (lf 16443416725) (lf 16443416725)) (lf 16443416757) (lf 1008913529518686238)) (node (node (lf 134702322458773) (lf 15973376110) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218709) (lf 9445624763136495632410) (lf 139103322218709) (lf 139103322218709)) (lf 141304358985951) (lf 954873085252239432)))) (node (node (node (node (lf 286739) (lf 117660831318102) (lf 286739) (lf 286739)) (node (lf 2023575) (lf 999920075568562268) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 7231970443788607258660) (lf 140202699579551) (lf 140202699579551)) (lf 70926889525345)) (node (node (lf 99516071190675) (lf 7084333436405832597532) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243487) (lf 891816085010481160) (lf 4228243487) (lf 4228243487)) (node (lf 8121016421) (lf 1062971565098647600) (lf 8121016421) (lf 8121016421)) (lf 3244337)) (node (node (lf 122058542669974) (lf 1008898683024703528) (lf 122058542669974) (lf 122058542669974)) (node (lf 1695939) (lf 120952453464078) (lf 1695939) (lf 1695939)) (lf 62129856946225) (lf 3359091)) (node (node (lf 59927477755949) (lf 9372063005305799114848) (lf 59927477755949) (lf 59927477755949)) (node (lf 16711868617) (lf 8191246162823429537812) (lf 16711868617) (lf 16711868617)) (lf 16980599019) (lf 878307491996762156))) (node (node (node (lf 2483200005) (lf 1135033563021803622) (lf 2483200005) (lf 2483200005)) (node (lf 12416524441) (lf 140746078404616) (lf 12416524441) (lf 12416524441)) (node (lf 17248821471) (lf 9445732855025110859812) (lf 17248821471) (lf 17248821471)) (lf 141304224751841)) (node (node (lf 14429708439) (lf 8412670146501176623132) (lf 14429708439) (lf 14429708439)) (node (lf 4362543153) (lf 1071977664975962120) (lf 4362543153) (lf 4362543153)) (node (lf 8121098281) (lf 8781641078763290329156) (lf 8121098281) (lf 8121098281)) (lf 3547567)) (node (node (lf 2617548835) (lf 9298023798844391161900) (lf 2617548835) (lf 2617548835)) (node (lf 14966972615) (lf 1062958370958917646) (lf 14966972615) (lf 14966972615)) (lf 2056439) (lf 3309953)) (node (node (lf 62125695688745) (lf 122057803939848) (lf 62125695688745) (lf 62125695688745)) (node (lf 1117015867253129368) (lf 7305649328194964455450) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 114852675792889672658288700) (lf 1144021519413788718))) (node (node (node (lf 40134926082057) (lf 8264898033328603856920) (lf 40134926082057) (lf 40134926082057)) (node (lf 68723570860085) (lf 891797393312530440) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 120959433146436) (lf 7315693637) (lf 7315693637)) (lf 3293449)) (node (node (lf 981886983952621714) (lf 9150620974244193681436) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042054213) (lf 999880487445102606) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792429613) (lf 8781650099156684619868) (lf 68726792429613) (lf 68726792429613)) (lf 3342667)) (node (node (lf 6641602578041397330052) (lf 9371846811632964010042) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12544308434414017740820) (lf 90169885884436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7852564565) (lf 954870333855924252)) (node (node (lf 1466531) (lf 891811142442729492) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 1071941381091885082) (lf 1810525) (lf 1810525)) (lf 139104664527037) (lf 1116999922454822970))) (node (node (node (lf 1204243) (lf 8264852999531353325596) (lf 1204243) (lf 1204243)) (node (lf 106115557138605) (lf 393224) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820014244) (lf 140753327095916) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3244315)) (node (node (lf 121508719730843) (lf 8265042151815214858270) (lf 121508719730843) (lf 121508719730843)) (node (lf 7896134315035445444742) (lf 891802890870751246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 69826572574823) (lf 3277151)) (node (node (lf 11745419399) (lf 9371954905720602493000) (lf 11745419399) (lf 11745419399)) (node (lf 52232641470535) (lf 882786895388868628) (lf 52232641470535) (lf 52232641470535)) (lf 974935) (lf 1144021518340046878)) (node (node (lf 9002839869819446395028) (lf 135804450734128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232520916) (lf 9445723842328297963546) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445881521099734106302) (lf 1117002671837872200)))) (node (node (node (node (lf 1335429) (lf 1035951072684589152) (lf 1335429) (lf 1335429)) (node (lf 3825639449) (lf 1153057309192093790) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161129118) (lf 8117450188125295378468) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926621089857)) (node (node (lf 6641530511650192507012) (lf 7379562406379015110684) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17114341567) (lf 990899676335603720) (lf 17114341567) (lf 17114341567)) (node (lf 7584145481) (lf 8117450201319434911804) (lf 7584145481) (lf 7584145481)) (lf 3391797)) (node (node (lf 4362330137) (lf 9150611973642008690728) (lf 4362330137) (lf 4362330137)) (node (lf 1925315) (lf 882808885621522446) (lf 1925315) (lf 1925315)) (lf 8657969261) (lf 3408249)) (node (node (lf 15906218149) (lf 1117018059967430756) (lf 15906218149) (lf 15906218149)) (node (lf 16711950549) (lf 8191345242015231868948) (lf 16711950549) (lf 16711950549)) (lf 17114816731) (lf 107213927350316))) (node (node (node (lf 1351813) (lf 139651063988336) (lf 1351813) (lf 1351813)) (node (lf 138001394393243) (lf 846758097832804360) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821469) (lf 13288128560) (lf 17248821469) (lf 17248821469)) (lf 1157564759124410592)) (node (node (lf 10330428896601853558792) (lf 8412679153700431380508) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231151800) (lf 1153043558988234760) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 8781713136357328388164) (lf 1925227) (lf 1925227)) (lf 3260741)) (node (node (lf 55528357437477) (lf 8265042160611307880494) (lf 55528357437477) (lf 55528357437477)) (node (lf 1843401) (lf 1153042459476590606) (lf 1843401) (lf 1843401)) (lf 2056371) (lf 878307490654584856)) (node (node (lf 62126769446957) (lf 1466382) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241869851) (lf 10335158298) (lf 6241869851) (lf 6241869851)) (lf 141304224768237) (lf 1008913530995081268))) (node (node (node (lf 79791760605869319544422404) (lf 774702706307989528) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35738221977629) (lf 1071941381091704840) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497681093) (lf 140750642741316) (lf 130307497681093) (lf 130307497681093)) (lf 3244303)) (node (node (lf 6241361947) (lf 7084306415907579953182) (lf 6241361947) (lf 6241361947)) (node (lf 97926681115941660810297348) (lf 738675003700232206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845590572) (lf 8781713150650979549278) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539285)) (node (node (lf 8412526040113556504708) (lf 8412724209487914467392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916693) (lf 8117306064141126238228) (lf 14295916693) (lf 14295916693)) (lf 16712114405) (lf 1135014318951071772)) (node (node (lf 33538661720085) (lf 882803943590625306) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057693) (lf 8117450182627737239578) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131196) (lf 963877535526600768))) (node (node (node (lf 14161207443) (lf 9371657643955939688476) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472877) (lf 14764703752) (lf 139101174472877) (lf 139101174472877)) (node (lf 7449927751) (lf 990899676335603760) (lf 7449927751) (lf 7449927751)) (lf 3178785)) (node (node (lf 14832607389) (lf 9371954882630858309662) (lf 14832607389) (lf 14832607389)) (node (lf 4899528773) (lf 1071946878649925646) (lf 4899528773) (lf 4899528773)) (lf 69826438291503) (lf 3514795)) (node (node (lf 26940786647049) (lf 9371972920119112007752) (lf 26940786647049) (lf 26940786647049)) (node (lf 14967038163) (lf 1062930883168043028) (lf 14967038163) (lf 14967038163)) (lf 2023639) (lf 954870334661230632)) (node (node (lf 1564857) (lf 1112519962461585468) (lf 1564857) (lf 1564857)) (node (lf 1135030266232471708) (lf 107763145932836) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023841393) (lf 1144024269602144328)))) (node (node (node (node (lf 1597575) (lf 1144037463741677664) (lf 1597575) (lf 1597575)) (node (lf 8120639529) (lf 114696) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 9445615761434799013924) (lf 70925010329693) (lf 70925010329693)) (lf 116061638510494949099438144)) (node (node (lf 7822230220957683957892) (lf 9298023790048298139676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226783) (lf 1153029265336860680) (lf 12819226783) (lf 12819226783)) (node (lf 6912811049) (lf 8781541995173441486908) (lf 6912811049) (lf 6912811049)) (lf 3359031)) (node (node (lf 6509797401) (lf 1144006672785473576) (lf 6509797401) (lf 6509797401)) (node (lf 7449731143) (lf 891820483057057806) (lf 7449731143) (lf 7449731143)) (lf 1007733) (lf 3219847)) (node (node (lf 61026184060943) (lf 12012601352) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711852185) (lf 8707863083279293595668) (lf 16711852185) (lf 16711852185)) (lf 9372081034554964132026) (lf 864786790463569966))) (node (node (node (lf 13221798021) (lf 5829873772398985314328) (lf 13221798021) (lf 13221798021)) (node (lf 1126003273486450842) (lf 999880487445102600) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 15972810800) (lf 15504023779) (lf 15504023779)) (lf 1157563659344150720)) (node (node (lf 1269787) (lf 1008892085954936860) (lf 1269787) (lf 1269787)) (node (lf 140750441906360) (lf 693635708220506126) (lf 140750441906360) (lf 140750441906360)) (node (lf 16846266603) (lf 8707854103567829532742) (lf 16846266603) (lf 16846266603)) (lf 3211591)) (node (node (lf 88255274414894044227608610) (lf 7084387492795500675124) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14698586323) (lf 693635709696950292) (lf 14698586323) (lf 14698586323)) (lf 2007157) (lf 1035935126880305176)) (node (node (lf 11216124835161333678124) (lf 122057803939854) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16846135515) (lf 129752707727386) (lf 16846135515) (lf 16846135515)) (lf 139105067049149) (lf 1116999922052169780))) (node (node (node (lf 221195) (lf 9371846792941266337816) (lf 221195) (lf 221195)) (node (lf 68723570810909) (lf 846766893925957640) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079461) (lf 122060555403356) (lf 134706081079461) (lf 134706081079461)) (lf 3178773)) (node (node (lf 6241361941) (lf 7084324430306089467934) (lf 6241361941) (lf 6241361941)) (node (lf 1026937276495052932) (lf 882790193923571726) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104127590573) (lf 3178845)) (node (node (lf 6912548903) (lf 9298167925027583557696) (lf 6912548903) (lf 6912548903)) (node (lf 16443482325) (lf 9445471637450629873684) (lf 16443482325) (lf 16443482325)) (lf 16980549845) (lf 878300893987373086)) (node (node (lf 103916265447573) (lf 999897534573559844) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839492374438441861148) (lf 9445615755937240875034) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872510601273245884) (lf 107215269527616))) (node (node (node (lf 29139004497941) (lf 7822176177757792567324) (lf 29139004497941) (lf 29139004497941)) (node (lf 139100905971869) (lf 17180917768) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526567) (lf 1153029265336860720) (lf 131407143526567) (lf 131407143526567)) (lf 3326241)) (node (node (lf 6375596059) (lf 8412580081105698816040) (lf 6375596059) (lf 6375596059)) (node (lf 13490512069) (lf 13288128526) (lf 13490512069) (lf 13490512069)) (lf 110621361578709332299202606) (lf 3244397)) (node (node (lf 101166412513444) (lf 1117002666804641864) (lf 101166412513444) (lf 101166412513444)) (node (lf 122609976533143) (lf 8781496937186935144468) (lf 122609976533143) (lf 122609976533143)) (lf 16712114361) (lf 1035935127954047016)) (node (node (lf 1564851) (lf 990899682174271556) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 130852890460196) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808609) (lf 1035944475614822484))))))
set_option maxRecDepth 524288 in
private def p22505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15bc1ba42e985860ba2173c2c305cd1abe2478cde8187017c061406d80ba01b20ecc1c503b107760e281dc80cf0174033406980ba01a2172c2c305c91ab60e68d988d531abc35446758d5a19d232ec6ad0cb91b2638f86c88d071c7c34146d58dee1b52383c7250e451a9e39286a68de31bc439746c18e2a1b02363c71d0d8d1bae38e87068d9b1c7437545238e26148a186c6cd06191b2e365830c8d931b2418646c78d8e0c32388c2c105fa113c016871099e30c8402e8cf09a2315d46af41878aea061a384c2fd1a210bce16382f285db0b1c17645ed8ae617b2120c1cd048108fe0e6823e8bdf15cc2f7434585920d1203dc1d100f507b60e581ec890f15d4243448b8aea122a241c575090512162ba848485df0b1c17744478596111a16fc2c505bd0b7616282dc870315dc1c045318a62360a244c2c509111bbe38486ee9bd71acc3244de1877e37826acc32f1ab137a618883f08e171bc43854de78bc613f2388c2d50d43344c26946518d5a194216dc55d0bad00fe162835d007e0b6a31ec5ab07bd07ce217863c82b307cc29187110d4105460ac801702a13796110822b012d378e19f83cc9bc30ef429e466b8cd61c746efc67702511a8e0f986af0d45366e31d8d9b0c7919b638f866c9bbb08a415a4ddb87be34ee09686e19a761b826ecc2c505b5375e0be80589bab05240c14dd385920c6a6e8c42d0671373e162803f05b9326e64b85a5193508f60e6823c9b9b1f643f285ff0fc11b9637287090d6d372e2cb82389b9316ac26a4daf845636bc05e4dc7878e041a6e2c3070b52370e21283de9b8310944af4dbf8a7a3684165831a9b7b19f40924dbb8cd6022438e865e9b730aa40df46938d5a1a4a6dbc33d0a79358e2148d629b6b05f40284db382fa33ea6c3cd87113d36c601a80e500e6027a4a9c33712a51986324805b8e3e198202cc05b000201626d7c2070569192e32587150d1d36460218d908cc71c543314dad8cd61c74358423b839a08ea6d5c0b5061236a60928da78cd61c7433b4d8f8bd2363a6d2c43507e519fe356867e9b470c6c6d0c4c3098214f2369c2a9025119a633486d29b3f008c18d4d9d816202622eec5290a6617726cdc5550bb936662c9823a9b2f0b2c29e46ab8d1a1c7c3554d9584560ad26b3c229056d07860f0809c86130c241838d668cfb1c2433e4d938e3e1b826c8c17d00a9363e21784169b1b03841ef4d8b80e6177a6c4c2b1037d361e031892e883715dc2b9841a9b0b15dc2b984109b07080429d84849a5b15cc2c08d2c8df31be416a4671813209c404e45c58e1219c22dcc5b90b8a14f26c0c581075d35fe0e881cf004d35f60bb813c9af705f448346918de21a42381c01500c910663788702882b106418884149a530c4c18c84128be315cc14e8d28847315cc2f841eb839a09a40f681eb047200ec0a28073004d35e611881849aef072c048822503d935d60e68d748ca7194c38e86468d9f1b3c1864d75853608e26b9c297056d35c638a864a9adf195437ec71f0df935b60fd81f7020d35ae1dc8103018535a610382bc9acf01c40614d658caa1ace38f86b29ac70d841f84d618416041a38cc6c10e2a195a34cc7190d311cb604181da8d4b1cb43524d5f82d2121a6aec0a706760dd26adc28109c5349e2b88d269ab30df42094d57845e02f26aac3530a79354e14a82bc9aa305940d04d4f8a6a17626a6c5710462349a150c2a10a09352e10281f70309160e2b882310b051a762b885828c87190c34e41db838a076a6a4c5730b1a17b26a3c7250da509ce0e58273044215840f64d2b8aea34aa6a2cbb7020630ea68cc573085a34626a1c55d0bb107c60e581f09a8316342eb4d3f8d2e1c5a69ec2a3020d04361b0809e82130424103810c9a771c7c33c4d398ac2176269bc43307e134d621983ee9a6710fc2324d318ae2155c69581f90b051c3e2b8855b044e160a334c7250cd11916322870f0a45199e0d286669a5f1a5c3344d2d83f207dc2f78533090934ae21f84868d2f1c9434b4d298b3217c234fc6450d3e07ca67bc33b19ee339a693c5550b0534962c6853c8db3073436c4d23839a15cc2cc853c9a43072c0f541ef839607ba671cc7b0b4a31da144c2890b1208d60e382348db3166467141a58e5a1b620d1c1a3040a069268fc0890d6e199638486648bbf0f0406441e9839607a22edc5df0a4e176a68ec1cd0b2608fa237c1cd047111a62ba816d088a121215fc4690a5211ba15dc2bf03ee0aea4c5c9611316185c4c74d1b8ac6119268cc62d052e17c268bc22f030934561be82ee8df31ae425a86418c821be2689c6ff0d6b1c5435a448980720b72178c2c705e1061e0b484888307060c0fc818699f70bec67d4d118582113c01682d49a1f113c2694d0d8e121b92685c2c108aa00cc16a4d09805605ec02a4d078d721a2637886889a0b0f0c29e4d038976138a680c19f00d533fe1e3831a99fb00cc0bb82f919f7011402a406b80ba01aa67cc22b057933de29186db0e231c9438846bd8e3a1af267ac50f09a533ce05a812699e3011c0354ce5854616346724cef8e3a194a676c64719d71c743354ce98cda1c7c32a46858e2a1a1237ac6f70de9339e19d837299cb15cc20586250be1338e14e8240847b0a742cc823c99c333844cc84a51235338624684931239337e246849112fd) (q (ReplayFast.packedGroup 6 0x3c3279ec8451122020c44c4f2d82063452497c0f5013515162a2856892570f9c2af85d4925324a4576844f15e924a622984511649242607b8064920b3cb448484951209249e0218dff00a904360e581d10219248e491892f124e09144954923924624a412789249247092c12c89229e770ffc1b94e05839607447024f398b960fda79bc17912293cd60bc81d702853c7e6f58cfa9e3b3c7c78e4f3382fa05e45344f3186321382797c54d04be076c2da86430e55233624e88cc9e5b12bc24c897a9e57125c25684b112353ca618c83111e4f15d42b985029e4b011c0218a829e47010c02a4e13805a384a790c315040601346bf4e41889e11444ed4ce99c821c4e67487129e3f3c7c79084b10946245a790cf1f123a12ac4cb4f1f895a12cc25389149e3b3c7478f8973095225fa78fc4a5095e25d278ec907121212844814f1b865a0ce278cc0fb08253c5e39280c29e2b1acc70c4f13808e0b9a73ec0d31cf93a0e0cf8e829e2334341f14f0f8bc61022786c04705c93c2e1828f0980723762700c3b71c010f8637283e09e0f19d437446ad85a61b941ee41df83be025a184c0b501a601c4044865f19de33ac18445df8026006c1e080ed019a177c03283f3053609b43564d2f83ba34bc05b4f058e1e053a781c165030116461e380ca82d7009c6bf816b0421163e2c7859106353c06009801d02ad3bfe2c686250ba93bf613882b89df7152c10e82590e593be613f8d769def12ec2724ef58b1a08e2763c05d02060ee476380689de70eec199831a9de312d432086c29daf10d476b4eef896e16842724eed87e20fdc1d985a10d8e1bec26a4eeb862634a66948411054617ba74bce971ab93ba618c84e29dcf0f041f84ee586320fc2771c03501e60192725c0291c953b861a9835f1c793b7e1e38edd81ca3572701c3331c0537fe6ff86469c7734341ed44e989d2138c2c78e3a9db703f40344ed98bd2105276bc5c707dd3b561db86c89da706f40368ed199de1a2a767c69103853b36192810100d9368e1638da29d970f1c0874ec98dfe1c146b886850d2605040e18009023a0142763c65d0d9d3b16016832105f234546b282d49d5f15947574ec3801201526f8c2f9005a37c2760c0ff10cd166e11d859b063533f63238cfc9d7f341c0a04ebd8ca201526f8ccfd08aa37c275dc00700a13ae61e283c31d190b66019845505b13ade023832100d13ad632a8eb38d661c22390c6450e41358e1dd80f31ac53ac6105810e9d5f05346904ead880e0db41774da38662368a755c19f00d9393e0668e4f019134061938d009d530d2470c86e51c1933c60cf8cf11d4f195c3608d6a9d4b169421283e29d47110c1794e9f8d6e1aec33286511d3e022274cc031008a0be474c4ea187e60fc42af858f0a793a7e00380528b3301c4732429d8b320a742f74e9d85fa3a6e02180311d33392c6f58e189d2f0a6c0664e198062386274ac7070b593a4e025848505d93a4608084211cb93a3e1e583c91d1b115c22e853c9d17011401482fb1c963a263238e878d7a35aa742ce0d1cae19743744e8381fa0c9c0368e8189f639fe385865a8613010c1844e7d8052010c72586490c8e19b467783089cf70c8473cc0fd1a2939de1808dd89ceb115467a4e7388520fba708cceb1cc933d625c8cf4867f384419f4e7186461b1a737c22503d939b616787da9c1b10847064e6b81d239a603980cc9ccf0c6c066859b04751c8639085ac9ccb03fc731c3b90185398621a83ee83c302ec0f04d479c7a0c6a1b9c33b06e60d346a386da9bfb0edc07e8dfd0185397e05d80b90421397672b8127824e396e33e86589cb3012c1084e57864a395a184c0fd061201a272bc10100d139561bb83449ca712ec67f4e5187ea0334727c29b0d5939360bd8cfa9c9702d40294e4985ce1c640344e47883e0f6a722c1971c8700dc0324e41864a040c0364e3f812e159c04c4e3d897e38ee25e853c9c73025c04c85671a4138de2b281f09c6b053c0a9845f03d938ce173819d08e21412718cde10a7a12fc18d4e2f894e222a716c6c90dd938ae1bc83449c53171432980509c3f0c9470f4e278042054a712c4611b9d388e17380a18e3233c204dc0a1002a026a710c3c90a79374e2e685bb1bc2374c29e4e1f820601a219fc2c505ba376418d845708ba0cfc1e2853c9c3b171c2704e1b88a60b5270cc34905a5385e2d084e09c2b10fc2424dc58c4617626b5c31f1ad517161938dc4861b17141864e1382fa0bf402a8deb05a5384625f84bd1c1f0d541b1853c9c1b0ed41ee4e0b8d7a1ac2704c45305fa0b52703c55f0bb137de6fb8e009c0b00d404f4ded806237b2701c5e90821380603880db018537fe67780689bfb171432c80689bf716946fcc51b09b137de6d68d8299ff0ccc67f4df58ac6119a6f9c37d05d937c66f582d49bdf1b7c1ee4ded89a6344c6c14dc5808634026d5c4a3094a01526ccc3b50d9d116e22d84630a79360e1a482d89ad711dc1734d5f85ce13ec38586c29abb01cc0644d15808601a2673c41719bf166414e823a8e5f067c6784725800e01a2391c4b9033e13f237cc2c10df11c7e0698daa8e3b03846e247158ade3572389c05f1ad51bde1978d1485a70b0416942d785820b5a16cc2c105b10b4616082d085ab0b0416a43738ade0dca2bdc56f19cd15a62b4857a86eb) (ReplayFast.packedGroup 6 0x35561af8d54a05310dc78d4dc38b4a370a813c56b0ada13e2812c3c101de0fca7f4c0e91fd13eb62108fac9e7305946bc4d0f81ea3ce20f0c4b90a16343a0acc28702b100ee01d81e0a04705f47445021856204b280fc2cb0262009a80ec423056204aa80dc1cb0139362628d8d889db310bc76c50198782033a80bc55d08d9405611082109bef0edc6fb501387ee0d1c16c4f1f805a1c240be8f1e9e0f404c7838e00a0270edc1a480db07b9404664084771919403e2bb8573082940360c785ab09b1402e04a81ed0ac20fda761c293056d0ebe2b883ae89af344c26b4e71897239c2759ceb30c9136a607f8da90b313afe06e80889a1700b46858455031a05dc35d8ebf0ca23b0a74fc02d016a38641a480df1d3d1b761ab86dc9bf3169c6fc46218a3610943104f119c320d2406f8f110d6d395607f83b908111b7603a8e548c430ac42d2862085170a2c36e4e098c921acc70450098262111a803c47105e140160c48ee28c3b0ac42f1861c89ab12e426a4e6981ca39a2801c33b02b13ffe25c850f1ffd400613d81549fff00cc22a818d0d413ff60e581cf02a936b66d685989ff7113c26c41f38bd207ca70dc0331c3514ee0e581cf0a5a14ec23281549ff3039c0664ff7815208426dcc18f1b713fd607f8ff09fe700840a74ff181aa1b4a6e4c18f1b913fbe09686e107c53e8637384191bf519ce05a85990ce619bc3448d711f4139461b08f6d1ca13fb61588423025137be1da842101be0d246f74feb88520eec07b83f09eab064c7aa4fe987820fd26ddc0b50b32034c0388dba861b017c1dc830d0b313f9e0e18fe58dfa1a327f0c0df1fc13f8e03980e501313f861a48e0c9f8b0f1c7e24fdf88aa06342694fdd852a0ad27edc0e51f2918f607084210c7a1b843694e6b878239aa7ecc4251faf0ab40944e27802a389a7eac1cb039e055a7e9c3b7076a294a7e8ce191b5a38027e7c4e106320fba7e6c1d1039a03327e5c42d082d3f262e980ef078210cc1f94e2187963882273c31909cd3f1e00c8025029d3f1603980ce9a4315946904fc38a4e14cc2354de78b923bd2191c3231bcd3e3e2ae846a9d7f00cc75f4f35805e3cd2697c2171a5d3b1e1928ec69bfb035c6fe4df7806237da2b3c5530acd3c361928f0c8e47143c39141c980560722795c5491f1d22662168898861300a418449059e562412790c2011e413bf61108efc9e0708c47814d838062360a7c4c2191f113c4e1908f129e9b0cac7a64e5587863952350c6a105a93be62b08ef89f830c4c2724fbf85ee35aa7dec0a9021d3eee20f8f0e83bf02ec0ef4fb98aca1192150c2a10a053ede35882d49eab00ec7aa4d8b807201926bec0e91b1507260e481c51af939d60c68e749ce70eec7394ea981be3aa2678c04719e13ed61958f529f670cbc18d4fb1811e009a7d7c0431cad3eb61da83de9b2f0b246cb4fab85fa3eaa6c8c2fd1b213eae0be8ebd0e113ea602182fd1c95394607980730782394476e459981a616627d3c19709cd3e9618284889f471af43234fa180a23e7e00481409f3b0e0c176433f867e3762756c3251d593afe75f82d486bb00e41ae8dd8880f04041928421076a101a7cdc32500d13e6601a80649d7b3af435d4e71876a39c27cbc2fb1ad539760808e5c9f2b01cc0634f938b1216ba7c8c55103b53d261ff8f488acf02141ea885a812b159c04a8e6e9f1f097409d81d8846b162c11a4f8d873e025a7c5c54d03b53e262a381d89f0f15846904f858152041a2b4c5470ad13e0e14c850680cf035c0334f818e0e1c5a27ec32709f93dfe2e583f29efb089c0f64f7b844e156c69046bd86421af27bccd7100a13dde2e984e49ae708b43158d729eeb17841b684109d4f011c75346618aae160a203c661080d3dce32e86f29ee309d415d4f6f80da3b440df4f6d81ee1c7a7b5c0ed00c93da62e8853c9ecf0eec195842b082d3d9601480b51b693d8e2e2819f1ebd049606c80fd055202d40924f2d864a3cb27b0c17d03813d7e76881bc8e3f00dc7af41258e3e049472d8d149ebf064c0324cf381be33ca7aec20b02fd07a611281e89be70cbc6f944fd89fa01aa7adc37d128937fe6ff805289fb196c38584fc803b007423482f09c9b00ac72642e7863e0b9a7acc43f09051986379865d00d1015e02b8661010d3a2602282fb1d1233ea033c0fd025219e433b866d19de01b40338307000e030a7abc0e10da53d560f1814e8d47117c22c853c8517071c14586a29e1b04044934d9f879608dc6cf4e3386423c3235ec04719de1af4719806a9e330edc06b80c28c7b038421083b50c793ab61da86cd19de108472b810100823ab2786c6bd19de011c786806906da3c627a9c43306710b9e02282e69ea314a41b54f4f8a7214a421f82dd06d53d3621883388def0b1c18086f68d6b1ad41684f4b858e1bda7a4c0a70af50d461e9854b06a115a610c85689cb3012472c4ee781da3b9a7a3c22f1e8b355c79ec20b030925161dd832f0821225644a889b048a224a16fc03905bd22661818898913b011417c805285cb0c7c172489986fa0ea242dc33b069908ae14a822a90b33cf442c808100fe251242cc8591089210e05a81d71085216642c808510b50dce0538372912f225c44c82cf113908ae11582b89b3f367c0664f439a7e0772704c0331c113d061b68f3f8642))) (q (ReplayFast.packedGroup 6 0x24744838905093612cc48c4887914e233444384951111233625788cc914f222c4688499119d21f643e849b0966221a43ec87d093a229a4cac573052e40524c9c08f203e059c4bdc2c7090d247648389051332127c48e4979a09e041a454c8a91116127c4674975812202f24b9c3310a0e0c647158da08d5f1abc852897b094225e248dc4491f623d7248bc87d095222a2489c1ed0a5601ea253c913092212ac253891a9227244c24d849f122d244e48984b3132925c64b88973132612b44ca49738936125c4cb497192ea25c424a8972a14b128c2538998a09f413c0634fb1895212843c04f5d8f0620cc252882499c342946708997214e265245dc3d907ae1fea45ac22505220ad243bc4e508c921b64368877116a1014462487788020ffc45d486d90de21b41fe887682cf024c7d8416382ce058a117c22f1eba355a7e7c2f51f9d42de7198646a16b0f1c17b8e32a1670be481844078086101a6ffc1011bfd380e1908f3f21220db418c8e029c47011c1908e22a1630404755509f828e427a0b1c163004d3a562ca85ec9ab3171c1fb4d3d88520eec1be8f4b1ab225140248d3c82873a5438b413f80560142002c143000a04fa857d0ad180e05f453250ad82f205ec54250ab8a7214cc1e650a9820203fc56c410b8816042a853c499122d3f161638fc4a14b42948538915091e2462853c4a9093a264a852c4af092a12844894fc586520c6a553c2e3154d3e660788f989f5708140fb817e9dbb010c75cc02d1f55351e1628eb91a8d339e37f8cf48b370f1c76e8e69020a41a42cd40e7878e3f140738ce6a147141c2818171090d08d63528234a1430f1c6ac4ea79d4e386a739c2fd1d3d0d7e1af8e729f3306647cc4e099c123c8a84fc2231f0d16c62d8851f0b6924fe0e582230421097614a810e84a30974128893e9d7f02d475f509d8c02181448e4941848e096c12a89409c630b1422b8e30a10305f40bc8a5ea0bf18048404f8f849e417a350c2f70d413a5e1628f8e9b7700a46dd4723864e1c8a146c0731d2d07762a981dc846b0a3411a4079879201e202bc02900ad3a8618c8ea09b5736ac16a509b8b2a0c6a01fc305007d426621c8f1aa12f010c70950958bca140a849ccef1c35424602385e90666388e2838503033a11c4711508f81fa21ba02ac02b02ee0152846c19709c5422e0c68140a113140c1508dcaa10f0be47d150858562312a841c43906710d9617c86bc807b00f41b24eab864e3aaa6ebc2fd1cf936f66de865886bb0c141ae4cb985fa375a63fcc7f1972147463d4c7f8a32145c63f44fb8a1611dc25c831f09f540068008152a10317d42ff895e9d8708a47614f5f9ebe01aa1b2c30506c93a4606f8e90a0ff0c147e74443858e03b41e0843300f20c6c2ef8ea108860bc21b2c3651bb141f60258e86a0f70f0407483f09b4b171c6d2507988920b7a0dfc19f037d3ece1e382c71f6524260cc8908a0ef004c0258e1505b941d625c850f1b913dbe2878f6ea0e7143c6dc50718332172477b506f88623c6a836c72b0b5941ae1828f52a0d303ac38f444582da11142434e1b81fa3ada0eec217010607724b4ce1b12d22574302898e92d3180c30d89689c37185c30a85fd12c137ae6f58e1aa0430bdc6784d8f8666363a1a1c425204102ae1a180ab00f53dfe21a8f7e9f37010c7cd40c38cda030a0e7c20103ea06140e7506786c2026a0e7c1cf039600dc0cb814ea0cb12ec77949a182f22682830c20103ea073c830506389be11b2830c1cb030a053a433c06310cd40660758eca908b211408c81111135211642e811510893b467688db89f9b07340e890189d9707fc10181cd03a2031c7658fcca09703b48254e0581e63812077c0ef2095417e2a68f92a0bb0664032505b80e237f2828c3c701d63f32825c3c11f993d6604c8225013d131607084c49d0f110c242407986f201e2350c6a103c2000474386fa830f061c7ac846902a5402e82886c29f9f0d1c7844f118b4a3c4203cc079209534a6112900a86ef0c4c21483771a513b8621a85c71f9e3b842704f97808a3e5a7fcc0731ff141661db80d71b853bc6015817b1d11382e0228fbf1c161c22286c5a50a190b9e23b850b05f605ec2288ef105cd13162d583e283e315840f844678882131429384668de719d437950578f1604e43c94087805e03740eb80869f6f113c7db50558d62386a7c7c2cb062e13947c784e2a0a70c2c2044e39815238e26a7c52b1a9d414638584f8a04b174c8124f698b9640922dfc5bf1ed1230e44d88c30bf623124bfc5290989241e482897f12f212744834e4b8086392a827cecb0199413613d809ca0970d4c1a24f1987763562392c0fd0e4a3c62687c3611a1d41261e08d3786c234da823c16b02de08421bdc37b068940e61949038a0630cac2159030a08b10b46ac4d6585aa359472b4dff864a37fa821c0fd1e31410608a811f1bfd3c3e19383b902063c3a80dc2970a0d35760e8901a81cf039c6ae503f81f63ada81ec3471ce540ee194903a9e231094788503b86063d4a81cc303067140560e59014885f10bc7015037815202f2350c4b9089e142c350502f8b4a40ba81ac70f02a90dfe72c837f05e5143625c850d09a140ce25c850b09a137fe0218dfe8043008400b809ea0630eec719502f8a1a1352816ce591e9540ae25c850b0e21) (q (ReplayFast.packedGroup 6 0x7142948161023225f44b7838b12da15bc38a828f05c2056c24340a38146029c42f839312d91a66149822d057908ce11983a51a4e25bc3098982818b031447945ad84fa427a144c289129d0f5e11682b513020a4c0d78938811f17cc12186350c6225bc4c089830a9a023c49884cd0d5234e449c88ad04ce253c2c485ad0e4e1a640ec8133026a3c0c485408f8a9a090c13a8265115a253c1eb808f0e4e1a647c5897100fe34ca354c54d0486133469c88ad04ce253c14485890d5241b269cc3d71e5e01fc0428d3390be0e7c4b54d2987760fca179ce5905e5020604280810e6934860498b8301a62f5a0b0c56d02c20a3a0b8c57502e2084268ecd6d1fb9340628181710a0d326e22284870596009a4eccf7308110da6074904886b70d6c1b48dbe934317140cf83271d010d4e22f8e3d06a63b5a4cdcc35033e31521d7c577075d221e0b2888693330efc2c783f4932f33bc25c86c7001634024cac47720163e5a4c8c5770aea0bb24c7c98f132218344b0497583f607dc087497381da04224b8c08503b5247626d831a9233413404c491781e21c7a489c8d109c924167278d1c91ef16dc2e08d9691a70e843e948d18b7a173c6cb48cf86161342465c3b50b4a391a464cfab1bb9161e0bb802b0ca5148e2118f0e887b15242c3843d0a450f7e6c986c91dde0f7a460c18d186522960c68177114922f63898f2c91733cb408183b900e2030e0618654916f0cac1e1831a916b0c1471248b38a2605f47b148b1864a067c2f184fe86b30d6471848afa10e3c8a329c0431e46194c68048a9876a37ec2d2841f1c761c02452c50f1ec5228638c8f96911b097c04285ae9117188c77a4889845a1a72443c29f1fed220e2a6825903b1148619d8083069d147e28f85210699220613f8d3890ff156c7be40c5818a35d20f7c55b044e07ba43ec09104e2156c73740b7814a02da333c0a50676020c1ba8667016d16be2a581db0d36190c36a872b069a14842d748759d2a3524272486d868e41e238dc4eb0be614442f18d491302266c24d849f133a160c48f46f582f63c32367c4b9064e1b3a357c6af020203fc4de8fcd13691abe4df8a0f01fa3f344ec465f86563742319ccef1e5917762f48d9a8acb0e6c1ca863e8a8b39f47e783088a7708040fa81850a75150e2f1842311ed128e0cf83271ebd109e17f8488874705f44d0428f851e028c34f438d88ba351a1b9c5050bdd0bae16482c507e60daa16fc59f1b2d09ce1e38ff8844b0b14272846c843f0a4c15e41e9852e08e20f3c2970c560af20cdc0471f7d051e677865e828b035c847409381ae037c5a14017802e25d4049826f04e20192065cc39031a2fea063cf811f25025618a802680f70f041de807a802f089400b82050569023e1298f92802f241c04780950576005c31888ce802f023c00b82bb12ea3b8c0638095086a0fdc84f80ca818f023c1e78017123a0a544ca8095044a107469483f707e23b8c1de8eaf213e0aec2f98631018e0514442888b094222220a2c145028e066c46884a51191066e10f8544828f1c6c37a8426828b22cc25788b08197230445f84af1105023e06585611df208947c38e450bb618c42ee819b011d031e1fc886d20720e02047c0c7011e005c48e82091232265404a81cb110e121c4b98484819725d40498225012a031c48e80cb002e0a544ca8d17028a0e9c1d28393082a21b40a3838d110a229425888c6828f317c45084a3095622220a2c07d012a051c22481e904e60e8c1c8814510da079c459887511a622e42a782ea83cf150c254887f10c622341758880828f024c03e8225012a0b7c0a381e71c8a0dcc2b28d3303d209ca2b2c87d11510dce112809507460e444368373071b3abc0324373919221c445788cb028a22dc2a082eb87a60dca0a3c095044a34840f488af1196221413990af0746051a0f4c1e9095638ba0f4c8c909662212065c09101f1031e48e8295116a031c18c80cb019e35dc048856503d2355c0318e26818f241c0634273922e22920cdc2250309051e1e98145918222f42548882818f246445a891d052a032c18880c7003608947ca81ed0aca156c2948273132a141c15d863707460e340a34017923a0a5448c8995116a08940688145057618d400b8f95018e032c0f6838d00360c4418c85290aca0e8c283814785de122c3578970802f03440cd8317028e019400980171225051e0a28225123a3abc0a382bb0c6a0e8c7d58f1c833708940a282bb0c66066c4828eaf09c210d4175419b833624160688e4303d2024c032419b8336051e1128eaf028a0aec31a814707463c720cdc4c703350bae17580e118910bae62480d517d50b7e16f8eaf1b15051606882eb132e024c15d899500ca40e402686371ef60e9c0a28339061e059a175c0d1132e02541128f8705d63b8c482814502ce40ec02642eb81a208947c3899701260bac0a3806485d7265c06882251f0e39142ee809305d601924c9cc4301c2313a175c2bb0c6208947c38997044a3abc78e81450126338424382eb1325265e15d899504e608940f6855b0c6d25d611280bc923b089415a4919844a0a4c15a4913844a059c05e408f844a023c4894907844a25d2482c31507e1233e31a83f6915715c42b986369147228c64d8c48914716a42d38cac9143228445583d3114523361628464914f) (ReplayFast.packedGroup 6 0x137c2b9858d1d2e1a8c0ff842d04711e3e2b9858d1b2d1cae1098882811f1ee43fe873d1016085c047472981062d4a047c083011d1c9e1e987508e2b0b1416389fb08ee282236dc2c5058e31f423b8c748da70b141638c4d08ee3152365c55708d51a9e16382cb09060b144fd86a71411093e0128019049d1b2627b8c548d6b12743c044e985960b141648fc708d613a2356c3171a4e1a742ab84e08a5b07d4296869c8d530c5c165830f1ba616346a146a788ee144441546a5905e20b430687dc8acf159c41a88330c1a1f7a34cc6991036207430488188d331a6441a861510711a66307860b106519a62c685af106e180441945b58f6e181c3e145af8b5e181430b883a8b6716cc3028611107916ce41b85fb106916be3f285fd0fc115ee02787448acf159c3f186090fc1159e30b86111071153630b881a8a3f3a5c2c686a288df063c62543e1862e244a1a7c7fb066e1f9a18ec49509321e0a12fc4af0efd094e24687dc836b34443b9414d862e00640a68253036a0aec0cc905d04f21392129c14d04be0664129425f829a3a5c2da825398820aa462541b584a6312c0a68317063a1e3c12f87c51882138c3ef8e97048e06d40a58772863b05340cb8c410306147c3b9425f839a053418b82c90f1e13942c98c4109c61f7c74b86a3036a07f410681850ee5094e0a6801920ba03ac4848f99063a0b1c2d7414d863a0b1c1a785b3069e15ec620854d0ace0c540118c4b031e1e3c0318253019a393c12f87e30f66053414cc7db09921f7a129c34f0af6159c2a68c411896063c3c780630e9a0c5412985db01aa037469b8b4c84a70d3c2bd85670a9a3104625818f0f1e018c1f0877304a611bc14c87a1035e1f7a1f0c34f0af631042a68567063a19a4625818f0f1e05241f0425f862a008c3a6825f120a1f8a334c34f0b6b0c7416385b3a0d2245c7b685af98ba29fc5b682f90b5d15ee15d871f032609c47e382291a960af22a6cabb058e0c742a68c41167605f401682c719920c5c18788af0ca633722b3c31d058e0d3c620857b0552312c48b8f6d0acd15ee1a78c41063a0b1c2bd8c4b20d2245c7b685b3155229645588a2f148601c419080471bf916ce1638f1f172a2cc46618be706920c222d7ce9f17de39f459b457b855231022b3cabb0a9a335459d8e9b174d153666482f915750d3e18e82c5057e31040c1851f069e1df228fc17d09db05e4536434f889e0d3a21ece6d0fa90f8622787da87af208c3be84af1049091e123878f049a1eca123c247048a1e2a1bac73302461dea1a8c1b50f1d0d3e2298c30869b05f4329431d858a315a15ccd711b650a6e2ae846484a71d343e282530fc50a3e0bd82fd1c110a2e0fd8d68851312ec196850684b3396c369424f8cc23c12119c349212d08ae6808d2b0a05076e27686c883b30f846c141a5878a1a8a0b8c17d1e19058610284870541057604e89191ef5056e014834905fa1ab2062c31f1abd02de2c685550c46175a053c55708c9028e35a86ca811f0cec05b8669069d005e05388890c6a25bc00b885f023e22b405182711296085c04740a38c6a25bc00b885f023223cc14a822d0569005e1d2896f0146252c43e8017115a02a408a88f281470e944b7817102b6242c10a80a30c62023c4c1854d0be608541c9839f12da25ac19d83d3069a16bc44686d1049e22b40d2894f1e920312051c0a302b6242c10a8171074a25bc116839f05720e4c4b5824312da154c0ed869b0daa159c42d88ad07a609e44c140a382b6242c10a83a512de0a4c14a8291127223cc4a7815d073e0e4c051896b12da3d242b7828a82b7056c053888882b705c4116815b1a960ad20adc631130605842a685f313020e944b78393073e25b44b5833b07a60d3436a87290b6a3e3c266815b129d05c61cf80a702e20756318888882e301f4116898302e208547a2890a82e325ac04288ad00fa05c40eb8133045e242c0ea813504ea24c20eac3d7186505c64c083a512de183c4b583d30aa605840ec86430e563e3c4a7829104ce36520b0c243049e253c1488d9482b7099449840a78ab6252c2ac896b0aaa260c2be857f02c2056c4aa80a70486093c4a782910571056e2ad894b02c2217c10b855912d6020c0e2855712ee15544c1811704b23bec34a869b0c86069436a815b071625bc1e986130b5d05861d2896f02e223cc0b0811b12a905862ac896b0ab6252c0b888f30aaa260c2be83a512de0f4c1c9896d0a7e028c79d8085115a3d2436d86a70d2e0ffc20a855712ee1a6449c81611e563dc4498416183aa058462341718afa15fc0b88d5312a905c62ac896b02e202a42aa89830ab6252c2ab8977042609644418f91027201f46ab890a82e302a41c9896d067615544c183a512de0f4c2bf855712ee156c4a5853f0a5a15c434a869b0c861a9436a872b0ace0d2c4568233045624e40b8888712fa124c48542338afa156c4a5855513060a5414d8955129e08cc7c7422b8afa155c4bb855b129615544c1822b12aa0964119844f0b6108ae115824302c3099c14440a78d3224e42ad894b038a155c4bb89830a96217c041821703b61a5434d8643034a1b5439580a702b60e2c4b783d306a2147c22785b282b7217c2a583470fe61fd44b683ab0ade0cec052857b06ea216c20e843d063a0ed47168408814f06942ad894b042e)))) (q (q (ReplayFast.packedGroup 6 0x2062140c7810c361dea127c57102760b2c16481398a5a16fa09ac1c50aaa074c09d83eb049e11243348181029a0b1409c853713b6175c1408134827315542b882cb058a0b242df8d97016e164c2da8139181e09143e486070fa107161278449038a112c255844b0fe20b2c1638d110921112e09d831507360e841f741c5849e19a409d81d3029a07142a486130c220f3c3de8819071604e41f4880f0e56200419d857b0d35071612785490cd20534309813b079e074c0c082c518a6168c30587710ef607141f4838b0eee1de42b7833b06961b4436b86450c86112c395460b862a182a127c6690276074c0c0814d0e520b2c16283eb049e405c3a6c8150c322092127c24f102a186c41147298cd2053439488270c22208a394c181058a0afa352c5ff0fc919a609d81d3043e06040a687df0cd21f8c2b3821f029a1f7c30787d9061e0e847a9466985960b1416483eb0fb2180c30a87e50fc215cc05b89e50b7d182e2c185591a6915ee36a834a827704ec13dc21f0fbe06041628c7e827704ec0a68181058a314c2d28c4e8277074c10f8181029a009400c813b04f6176c13f82810af6055c2ae86690ba915ee0c085db050205342bd87990c2e1e5a2bdc2c508da314c290c18d186911b61628bf684f704ec0ae4235904e123c352415d829a087c2b3413b83a608d409d81dd02ba09ec7bd415d83ba1f0429085830302093c41382c50032008c2ac88050af61d14236815d010611445c3457b85960b1c1d38d110fe21246248882e8a431f040c0824f104e154416287850272305c290814d074a109440e4521858a0b243a2846d070e15641b5881100fa02941cd857b1a5d11b63a282c50032008c402815d0e51093e16582c508d907760c082cb058a029c09988270e1e1f042a8824f103a0e5c40283a50e8a077434d86d507161484408424f829a186c41a413b804a006409d824f0e1e055a09dc1d303020b2c162860b027611b62ab846c8c173dec07881ee827708d4413879b02761f0211ac1d3030205342ed85550aa608d430288230c0a09fc3de860504fe0a0401280190aaa154c0ab879702770b1409d8bf6846b074c0c085db04fe0a0401280190aaa154c0ab85d50b1a0b143ce87c3046a20a4265860a8aa70b2c46642358aaa06042ea858d106d074e10f8181029a1d343f387530eaa074c30986070eae1d642aa858d0ba9074e3a9875503a61c3c3a441d38ea21d4c3aa87e7043e1d340c082c500320b2401181d304261fcc39880970fea1d5c2ed855504860dac2ea8eff0e9e164c3ac85530e5a1d2c11a86948feb074c3a987550fce087c3a68181029a0b2c16282c90b4217ec45187590506314c69185a50ab22e0c041874e8fe71d4c1d287548ea7087c3a6814d0c2e1d4a3f3c21f0e9a053421987510c361d4a2fac833106e17d441a47b98bfe20ca3d0c9cb0b7d0a4e149901a8c1704ec60d45f189921e4a205c40b0be10e6600c8023012e0e6404f421f85760604162860b04ea09e463f87a10452087a3d0c181029a07943d087b889571e143f884ab104d1ee61628c528f43145c3cb84cf9046133c41a460b8032182c03243d792360f5a0f2c2cb058a009400c82bf08ca07940a7421f857a087c0b0857f0f55182e0c082c518fe1d4c0c082c518fe008c13b826f0032182c41a87bd0f42025c3a0807f0e3e2d4c5c382bf08a2208a3d0c14d074a33e441982970bea20da305c023062a0994066827704de053400c83f30d92025c04f839f19f20a5c30546c9858a3482305c6c90c16207c2fa881c8c1717fc305883c8d9320e441d85f9103504de0608bd0826b415c09a81370f711ad63f1814d058e159c3ef8d310c1e1f743ec82e307161f5a2bdc57b0fe11ab6356883d0c0e2072356c6130bf6207a250c4a11072186440e46a9862e0b2c16284e509c2065436546a7907617ec41c457f93362bf22bcc2ad056231ca1f0c51f07c21e1228fc78104521f7a274c60b0fb11286306861310350f863048782836b0b2c16381b50fb90ade15e87e084bf0b2c16388211a221df20c0c181029a0c5c16582c5061e0b1c35382b70a3a14444f48c7d04be1ab40fc822d0afe121c6cb85030fba1634308882e84bf0b140a682b70a3a27a4353818105960b1c12f85670b5e234435483731a22246c28f87da86e720b4250882084bf0b140a682b70a3a144463e816103020b2c16382bd03f208a4243825f1059058618b82cb061e0b1c0b042b783020b2c163882b1a22121c0fc82050d5a246c28f82bd0fbd060627487a10af2053435384e90f420c742388317058a0c3c1b9851d092a27a436d87e1104a0a842828229056e05941f0814903010dce0a686a709d21e8418e8471104620cc3ef822906e61ad4100818486e7053418b82c5061e139441a81490bea3f0c0c08837040a05941b946a7862e0c3c79386a68d6b0c5c162830f058e23443548ec3045620dc36487aa863b0c7435a88328f431ab43d0822d0fbe12643b944e9829a1f9c2b8870f0a5a1ab43d0857f09d2124c3f984990c221df426f87848fe7124c411878109be127c41a87ed0c260e8440c4493891a124c3c047e78a3e15e6247848d1065147e152814d0af2147a3d0c2310d59147e16282c91066159c412851d0b5e137c4f489eb0a3d15e6152814d059215e430b86190c02159c4118819106e) (q (ReplayFast.packedGroup 6 0x34620c0c1dd045a053407a81e70301077606d814d03ba1f6430787de83bb0fa406d81dd0f66234c06d838b0fae0e5c3ea8085059e1f6c33086b50ee60e9410a8737009e199a0eec70f07d1060641b860f103d04ee0a482be81eb05342f080f5027617d20aec317062a082414882de827717f42fb883881eb17840a680f502760e5c0ae809903021f040dac085058e0e2c1d083a510221fc43a282cf042e209c3308d310f0a057c4174099872e072c04c4181829a17dc09d839702ba021416387bd07160e841d2880f0fda1d0406082170cc234c43c0882b02bf013c171866682bb20142fb8800827704ec2fb85f9103104ee41a8603103902662b88317062a006401183a50ab6365c2cf829104c63bf404c887e81eb036c0a687e30bee1f7a06dc0db01ea0b1c09d86611a621e144178499106904ee07a8827010a04ec40e83a10fe20b3c1cb8804827703d409d87f1074e048c3a2413b904e021417a82cf100a15642c184aa81eb053409d80db072e05740a68611010a030407a415d829a184416582c9058e19842ab8d31074a16cc40087810e8220ac1c58d230a96086c2b6815f101e1f3405281c7050e092c34f86950e5a1c3c3de41358fee20a4167880681eb0e843f640db829a0a942b340c190460b3c400408181021ed403f8738810b05341628181043e03d406880c1010a057409a80db03de077462981b5107a16945c1839704fd06d60a680db04f603d409a815d0bf61f0411e81b50e8908f6060814d010a036c10f83a503bb1ab43f287e30bf21f6206dc085043e053406d823d027307743f286030fbd036e06d80c10ae20b2c164813901b60f9c06083a50aaa04d40ae80f501a2087c0c0814d062a0b1401185d70b260334135857910b109ae5bd80d5168508f6042821f029a08d60ee87d881b703042aa813501ea03440c08317058a0c3c2ed85d51b3e036c5b1413582ba030407a80d10032008c09a408581821c3c06080f501a200640118085026b3e3404f4085843e08d404287b30fc6030407a80d10302053416582c5059207bc45182831a4615643ea83d9026908d606081d38aaa0716296878e810b030407a80d1062a07141cf83f503a603d4068801902ba008c06081c5073e027c3e08805010a08f20e2c1c501ea034406081d303df0c541f9839707e9074e0a68181058a0ac467141c581ea03440ae80190046025c3a287c1036b01fc11e415d8e1e030209dc13b106a186c40e413b8c22184c40c413783de1c7c43f40c1843e05342b381b501ea071409b87cf0492128401180d1062a03340a682c50922112c672876b0182275c3c782350ac204ea09bc1b5094205740e98137039615843c741b5843e05342b3821f0fc212840c0814d04d61e3c2ae87db0952123c0da41d381ea034400c802303a60faa250c14d043e16bc3ef814d043e16bc2508601106d12860a6821f0b5e20ca09dc0d1058a0b2409d855f07320daa11ac0f501a20b2c16280190592008c11a83e70b7e1efc04f8803010a2732225c0f501a2060416280190046176c11a83e70f7e027c401808516f5071607a80d1043e06040a68019004612842d781c509d2112c2c9824f1256027c09b883289d3053410f84a10b5e1f7a0e2c1c51b99128610f814d05960b24691854d0aa212843f084e90fc5154607a80d103020c5400c855f07e2176c13680648a9b03d406886d908170c5401180cd08160322225c6a70c1a180441e41d38302093c07a802301a20c54066801903a60b145dc82c501aa310a1f5c09f06c203d406880190046027c2af821f030205342ea83990b1a071435287d884d70b1450187df0a36278a09bc14d058a0b2430c86010c2e04dc2af836b07ce206209bc0f501a2060418a8019004604dc2ed806504da033436440db858a313c06d8bb8847b0b145b1413781ea03440a68315058a0fc41358137055a2dea09bc0d1062a0b14011827f19ca032411e83eb026e1ec404287c6826f092409b43eb8ebe02143b0426b862a03441f882cb058a0b2401185d104d609fc2b98ce51a4616fc06489d70ed203043e6427f900e02143e1426b85960b1416489cd0f4108d60a680f5043e08d43f0424f8ac2164c13585d6846b034416285790032074e13e80648277200c068801900461efc04f8085058a2e0c0688315004603340494135810a2e0a07ac181058a053409a821f01ea0b2c232855d0acd03d613f813501ea19a409d81d3043e0534165802500320b1c0aa8d110896183411a861905960b1c68883eb049e1d32225c1350cd204ec0e9814d08960fac248c4911035112e09a815c87d3159c0a6428185960b147dc427f830204d40e9813b0cd209fc0ae413581ea06040128019026a40d4053c2cb058a029a0eec44b0c36181440f41358e1e053433481750502198407a813302760f3c0e981dd0c22184c3de88191046154439583e907161a6c400880f0daa0cec1a540f58276074c09a854d1ef603d40f7454d826a19a409d81d3043e06040a6856704ff05341f5827f0ac235040e24135843e053409a8567026a19a409d81d3029a0fac29bc4910a9a2062248c61b0c3220ca127c48f102d07160e2881f0c02206a0e2c6190c0e20ea09ac6690276074c0c0814d038a0fac2aa8135049e02dc2c1877b0c0e1e1a140c1d302760fac334814d1a9a0a02225c8370c0e) (ReplayFast.packedGroup 6 0x13cc3548553038a072c13182de838b013c3548571062e0c540128019038a35e40c1820102ae365c132859e838b0574012801902aa06cc2258493105506ce1f0877c82bb00640118670827308b400c80231aba02742ad815d0569030602780f50c6e08b407a82b503fe15f40ae404f809e06cc05780b785960b1c1b98d1107ad02be16582c50535013e0ea81c5062e0c3c16380af029a04e419b83a5072e0e2c0e980c11a62198428180b7044e1dcc39b87df0fae1f7402784ef154d089e302882b093e1e0205bc787093e20c2057c0b70ae206cc16582c90c5e16e44f1820103ea0c3c19c8315058a00641c783a709e6132c0c284110a76095c1d187810f0e02bc14040b7880a15540d9830f016e089c31783390aa60e6c1c783a70462207c3f281230e8d08c626584f304ee08c440a848d102d08c618a830f08220a0415b83fd046212344054281850213bc3ee81230e7d0a06648851919ad09de2b588190f9a208c4008741101e20ac0e3858b0a9e10ec05283fd19ed08d618a830f082231246198c470a3208d212bc8190fb206e43bd4235903214dc41b42318a6a205a113c1b3016e053409c81b30866176a0d9c235066e04442b885550c5e10140a6839704ae1e3c4688277044e08b411880c109be06cc1238c3284ef08d419b85af022106ce13b87df0f0206cc3cb427785021e1c302877284af08d419b81110c5e14b211ac257038a09dc0a682570ae608d414b83990b6623446b383d684ef095c2b986230a8223dc00c8023003e0b1c64d840084af0064187836b0b6e0ce42a0840b0c62095c0fa89e307360e9c6bc8d5d04ee3ff41d183750ee5102e1b5854109e6102c47b840183ea1002205c4f303fa10060c284ce86d705341b58401029910160e6859304ad10060ea813884ef157416582c5004a0064232846b0b92137c71a42578ae215546cb425584ee0aea123c2470f8a09543d8424984ae1d2412487b084af095c122874a87eb326c0af41c58aaa188c0e24135862a0c3c2f384108183074c21e80c10c0a04d21a8c0eb20b90a060dc8350829f0a0416280250032053a088c11103a613cc2568833092e20b21f3c5f110710e660fa81ff05790dae2a8883b09ee20da15bc2b7103e0fd43b742b7856e1d9c1fe8762856f100420288088223126415b81d30872044215bc2b70ae60c5c16282c90b1a153424c86250816157c1f3892b0bb20e641b5440b893218940a6840b056e074c06086170b45102e259840a8a9b0b2c164857888170adc2d187e10a9a0a5c31381f505790ade0e984ad081616cc4f181ff03ea20cc2e882b70aba0b2c16281b9036e1e0c2bd87988ba30c3c31283388967074c256c2cb058e12cc24d84ad0ba21e02205c1d30932102c21c80da8be320cc2668798829f053c15f45d19a2220aa205c62d0223005c2e8410b8c5a005c14b8f7119f20a2c3ab840b0e8a0444085876c85d70c5417545d1906a12b441c42eb8ac60baa2dac2d91a263f7a2d9c55d0f1d1266187833883a70c3c19c87ed03a612643f782cb058e125468887ea8933074c11884990fe216be3178d268933074c04c87ed0fd61684221848d0fd1074e3f687750b5e1fbc0e987f1002e18a427984990fd5074e2d787ef0fda18bc0a681d30fee18140ea87d28b5f1dd425787ec8b47200c3f782cf104915ee0a490628733356c1cc45798396158429e425584aa1e322b3c58d0aaa371229bc3fd101d08d629b87d90fc218543ef4139827208d2057c0af0f0d156600c80231bc9155e0fe8209056915462a886030bfa206a2a8c7b9103115362af878e8a8f0b2c16484cf07ae15d4279855d1a4913de2fe8615103d13ce16582c70996120a1f5c4f307d620da279c4f309ee20aa14ac295015225e2057c0af08021d6a2a0c20d040223da057c3f907fa02bc3bc453587f20ff4057880c8a3f2014264880089d30c5c2708eaf09c912862a384a083cb09d418b84e503c9133e18e877f105612bc416415f82be0c743bf44cb862e006400f830f00460b1c6808c9b0a0512c624a8798895715c42b9863886e70dcc41983731056123c411437386e6123424a882489530b2c4bd41fb83f63cf2250c2191e8615a2057c2c9058e02bc1c0449185960b1429f85410a92119441240db81b6005c3f140f5802e03d441e444b891a113c229873f0ffe1eec0418b5a88870c5c16582c507b2155c0a4887687ff0ffc3cd85f10f2d0ffe26784cd0996209a1fac3ff10250fae278883087d313bc3d343e19046126441043d985960b14365415f82be0c74257882a86ff00a475f4217877a085a1bbc3191dd50856101821482bb0a5c0ae4139883a04e2171c02d11390a4616488b684b703ec357425184b609420f3c22d03cd09fe2148f1884f700d47f141d58aaa075200bc5a1002d09ae1818442847b00a4339421f8642424210bc53506ed08560fd837e83df034c6d441dd81c23f620c0c18b1e69026616582c71a21005e0a6801701321a620afc2cb058e0c74243882c81330cdc00b81dd01ea036c0a68099052e057c3f78833057a08a425883e082bf053430487ed029a18240ee80f5002e026414b80db057a12cc28f40999076182441b401783020e840c0839703ba03d404282c703de026400b8135100e1f0c3308d3107160e943c3883110261d1c10a815e83df07740c088890a4e))) (q (ReplayFast.packedGroup 6 0x1f2c28583d3049632b43548c96811f0b2c1638483062a0fbc00b82c510221fe4404880d07a6328423b8cae803f020400b8317058a009400c830f058e023c00f84e5014e02741ff81571e72329454d8c1b0a0a3bc465b409d803e0532047c09101020cdc1d3839b0107018c011c0230032027418a83ef002e0b14060404f803e02bc08580910102149c2a98017058a006401182c707360e9c04e808f15362a7454a8a39009e147c23b80830f75042e00b8085062e0c3c84a40af810215c400b8085058a15f44d48d96803f02042b88017010a0b2c00c801f00460b1c2798c9b090608042f28110810302bc0408142815f0204057814902ba042c3ee813b039607343dd82450f9504ee0a4810b0276205c0578017010a170418a82c5061e23dc3c785771b0a20c440683fd140104ee19b8090821702bc00b80850a8212a2040c0af002e021416380810a82042c04c8d2b07ad042e00b808501020c5c313830f0a06052441580af0b920b142ab88f713c6144c5034081815e0c5c27284e101023754267408182760c5c0578017010a052c272862d0ae60c5416582c50032007c01182c70906326c2f2820b040207e46cb810b07de018c113814f170602f4040414b84420c5c272826f09d104ee0488017010a0cdc31b40c18102089c5c140b7862e0c3c2818017058a036c62a40af8276030409d81490122005c042831505960b141638d1110561e5419b8817016e02bc68d882f1cc21ffc26683d3195904ee16482c7027613cc00b80850596120c2f480190046007c64d820b070207e41008161058a024404c8337016e151c15f8d1b0c7e0eb405e89171b2904ee1b9813b099d05260a58017058a0524629414b82be052c6ea831c829f024400c8023013e0e7404b410b862e157c2b184e081030204085414982be131c0a781490f2e0c7409dc2c5027505260af84c7029e0b1418e82bf029212c20a7c14f02bd06560c888c082cb005c162852108d9057e238837282bb005c04285c9058a27cc4fa88f6829f06240a7814b802e021418b82cb058a0b24187831d09ca3a5c2ae85c90296057479384cb11ee189c691824713e5057600b80850a821c5447b81f50309053e0c48471002e021418b830f015e053c21c863f045206140b285050da504462be8d9681eb03dc7bf40db87d61eac1f583e90f5d024600b80910109031e00b80850bca132a027c0c70e89005e027801701b60244088804f002e036c18b830f05ea026419b863f07360e3c0af8f39032a03d428283d302b903d607a804f106a209c246882e832b03d43fe8801091a1ffa0aec15d009e005c06d8111066e18fc1cd83151cc205d418b80f509c20b1c6698cc1155e113c78f901104bd0576088804f002e036c19b863f1e720bd404c839b071e057c1d380f5032a06d41e981b3018e048c0ae41b590021ffc27887a2832b013c0ca88348367013c00b80db02220cdc31f839b062a39840ba831701ea13841638cbf155a00b47444195905e13c43d6415f8596005c02780db0c760b2431f857d1a4603d42f9881510321f6440e8817069e20243e48549099215b421d833b038e1624125872082bb03d400b8298822303d408881d302ba0e841eb415d809e005c06d84ab01ea0b2c163863f0c7615f40a68487090608042f28d96829b06cc249882b094a1dfa088c04f002e036c17a809081eb013c00b80db01ea0f6408883370c7d03d607a804f002e050e06d84390c7d03d6027801701b615f42a98317032e1392048c30f2105005e0a18499029a02dc04881430932057402780f5002e053431b8297058e065413a8ddd056a07e4695815e832b0c5c16582c509ca346a0aec091028612641ce804f05960b1400c802302ba158c17580970ab206542748d1a832b0c5c165826f03c608920aec143093202dc0a6c39b012103d60a18091009e03d441c839b093103d6027883501ea013c41a80990329050e0488397072a0442085c74f01021cc40418748818f1d04264873c8183053c05b40918122030414b8019003e008c1638d73056a07e411483f48123031c00c8023012203c404f4091818e057400c809104de0192063c0c1052e013c00c80c70c5a042c00b880502861f0477e8064828718b400b804f036a071207ac4af0f09031e12180f50182013c18b8315061e0fbc0a685f30c560acc116827504ce09c40a180c7106a20e40f384af0f0a02640c281650a09031e138826704ea18ac2f9831507de090c24880c704321efc1f38b99016e020c0f28f470e8508662f9831507de090c10c87bd0f1613346304219858a15a438b86970e0e3e242d88133057e0ffa063c8030f6a1f1c0638568828708c42488219100620043c887b50f8e13342b48589028508661e9834910361edc2b482191a7e3e2a118c04f100a20d441c87c1069212bc25087850266060a113c227100a1d5c1ea881c845b03d4162822d0e3e0afa116c0c1029a18ac05b422791761c9c3a741e783aa322c2898cd283ab14642858c8c832b1254417414d809e05340f3869881eb030414b804f062e03d427281e7052e006400f8023058e066415a81f907e903d618b8229030613940ca82b48183013c07a80c10c6a071619b811081830c3c0608338827315c418b83150396156c6cb859f04c604e443f40c1809e0c5407a83170c6e15c406083a70afa) (q (ReplayFast.packedGroup 6 0xe2e151829f0a0d09464b4898b130e18044ad424d8716248c1288949049a25321c5c2a51282248a0c0c45303010dd6031887a86e7037c0884371816a010c748423b99be3e0c11d436f9866075c562436b806a0394032435f81fa051403188e0869f035c07e832508420d2c7fa41818302360a1a5c6790cee19b46778f168677018c435431d884a03f478341119b061b9408841d98692076216bc34708920b5a18dc4231fad0c5e15881ee8303341c0c0431583323dda165c4491c2d06c611a81b0858f0ac42128128855700ac37a421183f6352c16541af9f8642ac1e6852b08d5038e2298180815305e407180a905561aac0d74165832e0b1a040c0b902ca0204108430f9d1e04e2054c51d01510bae8408c328227045408988fc8103020428242df805a3af416a42cb927e055a164c2051a560a82163c4611a050b1668d8020856f020424542b586aa3762159c49d0c3d0ab671982998c8e36ca14bcf150d7d091e25f8246851f12f4804426384c62cf2143c4351ab1030e0618eb685030ef41f74277831e310a13ac0ed078240941f984dd0e06393a012c17d004909c60ca818f14bd099e1a88b6884c72d745ad815d16b1098632382e284bf13046aa425382fa094a12bc2350bb9094e0bc8a30822f011c08b424b831a062c624424981ca3912056c333015908d61998234848f0f1409c4245a0d230ca11fc3c7085d08d61e284c30271074e0e9886d0989074e2d588cf03a508c61078209020e106a116c2e91eea13e2114c4bb1c39089e84986fa844b19b42cc4221855207ba10ec5c711563b8210dc1b318820ab4619421983ae250a109c20f0412041c80741eb897a35520f3c5cd06bd07962e980f71a51074e2d58d8c839703940e3c073051a050a0e2c3331e5236120dcc0b51bfd06d6397819f1da106ce154908483630ccc7938d05027106be0c581d70b5209820d6c0e11f5905ce07080d7149505b62d08fac80bf017c76a416b829a0f3200bc0171239059e00b899882cb005c8234163802e166a0b0c01702c5057e00b816682bb005c7294159802e41920a7c0171afd053600b858e8297005c7794149802e05aa0a1c0171ccd04ee00b8cfe8273005c18d4027802e009a09ac6a309cd045e3898e1e82230d241ee410b853e35840d340db8b3a08fa064c6e30cc6022a063c0d911710306015828e816f37ac72640af852e189c77a40ad8bd208aa054c2ab0385029e05388d711ca06bc47540a7814e23540d888da814f06b40dc88e6814b211408d81170226211a04ec3cb1b4502662b18db6812303cc77183c1011f005c03980351cd20324146810f12ea02a40568e3f03d6025a046c4b90a1e2682045c08d0006022a042c27d125d020e4ba8e39021d020600b816d02e6009a027c0171b96426c11c402582f229aa011c3052131007e19482ff05de41dc176401982fa05ec6044017803214fc00b801f098e154c01184f30996009441188210a321b6a012c01f089a0062011c0190a7e0244040801f098e154c00b80850c56188c2b280190046209c2a78804804700642a585490ff9007e0408017010a008c00f86230995007e01180190a7e02042b88017062e0b1400f84e11406031c6cb401f8102005c0428317061e0b1c1158629003d008e04085710122005c0428317058a008c65b8a0711ee13841d0801e804700940408017010a188c16582c70906036c0118f390299009601180190102024400b831705960b1416384e1194a0e6c2418477105e152c3ff402381220cdc00fc081003e0c5c00c853f0122154c27286a90132005c042839b0b0213a4041401f8102005c0428631011d00660408017010a007c00c86230c62023c3ef87db09e6094a00cc0810122005c0428317058a009400c82c70132027431a862b09960e6c1c781390046018c27280a7009e0ffc0ab8ca5196e3bc460d409d803e1f8c04085710122005c042831505960b1416482c707360e842be838f07de1f543ec863b0fae0cec1e98d230ade0d2c65089ff13fa1f143688d970b121914063847509061f7204cc081074e024200fc08101220a9400f821b043a084c04e80a501320e9c22187410e7a123439f40a5810202441d38732813b0204048809d074e1ccc2d68734803f0a940408017010a0b1400f8623011e13cc26580a5015e281a052c01f054a027400b8085010218bc20286230ae2024416582c911ee16e41c780a50b5a08d40318248814b020400b80850c4613cc152808f029902760478081002e02142b8831705960b24271809d0b72005c0428081062e023c2718623058a13cc26580a5196e02be0a68f3901b502960408017010a188c279808f004a006405281531e7202da052c081002e021431184cb080a0b147bd8165048e1e5c2858c98813b005c162801914063f5472081650f25023e0408555080a15c400b80850aa616dc0ae84df0a9a091a00fc01f039602042b8855b1b2e16141528091002e021416582c907420e3c31d8135018e348c048808107360e841c7808f0ade0b2c1638483062a0fbc00b82c5013a32bc6538a0519660dbc1b88421102e1f2423d847502b10276048808107360e841c7808f0ade0b2c1638483062a0fbc1d38017058a027423b847308f227e46518ca108421f2439d87fb050e0294801409d862a0fbc0408017058a20bc41588170ffe) (ReplayFast.packedGroup 6 0x14a621188ee86770cec46f411780e2034c08b443d82023fb2198ca73087a0cc45348303057e060c84c8a891e6614a42298914866328cc227843d20760afc181818321321524198840515090cc6181865f066115265328a6d01be0d242a5443d887a29cc181854d14660cc6198854914f11536181865e887b0c0c32f8a770606426419889911eda09ac5378a7914e229fc5238101084610f22a5cd830dca3a922a4cead1bdd151e31986b08a830cb425d822b84560b2402740af815e068229fc32d0976140c1508de68a033b7452d42c386420b0c02e86c7096e1af2268cde31ced11ae0c6846a886338cc18c8364843f0cb42f48431043d104e2d2851709a108561dd83331b0a251420985eb0a02085408341c7878204e2074c0e9038d14ee25d832d02720f940318ef68a6b029441f853510d505ae0b581388477080c0ff810f1f99020e25d832d02720f2c0ae807301ca08ec0414289864a33bc366806d081206742f0828881073f6c1c580828a6f0c8449344a189422aba29ac0b102460d6a295c0fd02022fca12bc43104ad14a628c851d1575071e19681c6866f040475686771ead0a5653c817f14e109be0bc88d8846f03f411ac0d720b21b8416340ef866e23d2074c32d078203bc074823704690996072807304de099404b82951fb511ce04f8f591f0d0d6e42688e9023a21ba146cedd1465093e15885a51fdd08de2158d8482872f2c2a28b7481d30cb41e080e900e635f4735828d0286043c11b8fbd041e0d6c294809b1fd210dc127423588560cb411a421f843e380c18c86c508e6105a0e5c333039508d611a852987820d6c83d446788ce0b72293cf99039514861588066879b1bac1e644af865612ba28fccad20e6325a283cf9717c913f67cb8cbe89f70f241e586a31dd1116e22d8dce824f049c68a438d86560a441c6405f80be195476d44d7833e30ea267c18f1165064622a82d90322135a1e6c3270799023e072808e8463412c11843d78846133a135d04b04d50bc617f82f081570c641eb4015802a02aa24fc02d093d0856103821481470b0405140a9831602a2267c5150c39100e16184030766133a27cc14d0ba913de6a485ed0b2e0fba279c3df0dd906ee154818b037513c605a84cd8056010c0bb8e2888f3090c07e80d5099a347423c44ef8a2612e40c7871089d3192c0e044e7805a0bf41a641e18a26063c6dc8fe503c10bc619482f11f3a004c73b41bd889e1bf435981bd2065128e21b8f6885a3067c3978e7f09f506f616885a1207900060bc8513031a06f400084a2837b05e40cf8513031a06f226ec42b1a5110ee287843a899f143c25c819f008e1cbc27e86570bc21b047a0841088371c642e241bd894606f4004841b0d190cbe19783bb027107ae76b824703d604e2266c86711b9040e6198103188113261e084c889972dd40488bca88371a0c20d411186920442264c0ed07e513160318fc0879b33bc1e642c59446067c54941e383263d5407881e302620b140a844b3830635ea258cc951f322e02257c3c7027112a60be84a8895b067c63644ab89ce0fba055cee31ed602aa254c0290ca5129675c844f02fa010480386f8892f35c465c41c7878203a40e34301820229e2179c44d14a603f4515417382e62a4406a8a50856b114c5d9427f9cfa2f92105c0c1184101e603c820a8463052c11a842909823554773409d80720cc418082b50912264404e407981da0f0403c832f06fa10a47d985df1b0a3a8c750420b865e0df41dd823104fe125c09c8d6d05460bcc083820b1d0d12862a28bec893f00ac0148b52893b00ac0148b56893300ac0148b5c892f10a47ad44638df6136204ec45b08c60272226c101089912564c8845d88ba125215ac3010569125671e830e89270c0437b84891be612460258e1483970f1c0e5448b9cea35bc755411180e200c41db80d70222360c6fb81191a3d11ee22782bf08f6018c438447b857e113c47144799242018c44744758a1e41d40cf87050d2636e212cc0e1084209620dac50f036909660808259216111ce32e903e8207169c2d48c8a81b3036408180711e1e1bcc7314135877a04d2236cd13201911ae2288dfa804f0bbc00e802688cb369c6794461962e035456f444d81fe286a225c2fd124d110e28c8872887b0c941dc80d506963fc221dc4b90b69053e1018201009a053a21ac0d319d10ff616083fd2161100e1fe872e879b100c1e644058a321012201c72308063aaa20dc17908a2422a205c0b503dd10162288f3682ff040431e416182c205fa200c0fd1fe10ffe21a8d0e87fb19741d143f5864e39e21f5c511117d0c6e0808faf1cb60c6a03fc07f16d50fa615d821b12b50f9e480909d123d09464b4825107ce1864303899c87cf09444b489670bfe258a1cdc55507350f8618c83bf077a1a8c27043d988ee24f21ebc31121110d3e1db834e843b10d410e431f863e265204cc57701310856197821487ab10e481c428f88b20a3a1e6c05d132d0f0e1fc871a84d70ca413543a78be6228a1d2c51511610e8e02e86ce83d307a40d0415f809a057a149c5290a661762106c1fd041a06120d0c29303410e861ce8b2301fa2f621cec10101fe2b7a0d2c3c303490e6e387858302a10e6600a8ff2872f25440d58936804f02ac0134395931e417c4c685fb12b9068668081a10a0d))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c0be8f790cf5038e0148cab04fe06e417a9082812b01ec01480e280f70834026807b085a40e454a84bb008e0c840ae8a4d1472416c0a58a9680f7013451c804d022e01ec1818a9480f7045c03d804d065a420c54a8a99152e2a7c5408ead01be025208bc07b009a083419684bb0642011c08b82f51c462a6454b85e11cae04041da81718842276208bc07b009a0cb48418a99152e2a7c5408e5701be396c21e40958cee10f203dc04d041a0cb425d81c7012a293408b8a98809b083403d804d02e210b481c84bb065a3c9c0d689cf018204e45aa81a5211906b625d802d0cbe0bd4216814b065a0a341038e230d6202c409c840d05a60b541a38449075a340c27081990acd05c6106804d00f610b432f82f52072057425d814b016a39f474f856517c101360f4807b041a12ec0268b7502e204245a380fd035a2e3c18183d51746147417e88f0835b00b419082f91d8a249c2248177211a2d620b8c4bb065a04e44e98f27098e13ac05f822b0182098a026c04d03d201ec0168043041a12ec1968f27035a0c0c09c817102123ebc08086550cae1acc6b882fd1b5623c20b8c02d05fa05c417e802d13c608ac786817b16a106b6192802d065a06b47d781010cb219f41028927047205f45b84239864a00b408089271f5e1964377832d0976388c2f0817d167e2dcc2108e54840b0bd417c9083171a2dc45a28b9501ae3fb20d6c02d09760cb47938139040a0bf40d68b71139e3c340bb822b16a906b625d832d005a1af432386b10dbe3c8c16a84491a0613842d0819902fa06b4619420589760cb409c8f2713a22e345b9822b05f21af467e8b56809b07a403d802d041a081481d804d171d0816106832d1ea60bd481d807b03d200b41928101124e14ec0268e4504a62dc20f4c26103d201ec106832d016a081c11c9083040a15646eb8be884c3083425d832d027207a403d8f27016a081c11c9083040a15645078c8919a208ac28e82fd096508e601682f506063a7c0dc8cbc840f0cb425d826083d301ec01680e3841a12ec19681c720763d4c17a80e2809b14ec1968f5305ea40ec25d8e230d7a1ac402640e3865a12ec0dc8e4b1cfa3e8c5f1407b9466083425d807b02ba10b432f903905ea038c52780fd1fa2052c55040e38cbe0bd40ae832d09760a343588e1902b229442ab83b3027101ee106807b012a038c78d841d065a420c0f4820589760cb409c83b31e36107406f83730892340c270819900c602bc0a68e070436225a0f4c4bb065a04e41d98aab15622a1408082b10512147433b812901a2034c7228a51030642bc1e581e91201038e17a830315463aa45504095a07629d2027d0a3090e0814027407b808e083425d832d1e4e01ec04a8f1b05ea1af409c86810d620ecc70c8a851356081c2ab865714a21b047898471015641c4548822b01c62992115c19709f50256106841d00f60cb425d81390766025417b86bc840f395c55540958d621b7c53b83491b060b2c1ed407b85c200c419684bb1ea60bd435e8e230d6214ec026c04d050e0b5c114404d89760cb409c83bf047208ac0558207040a340c222807b009a018404a4233851a191a106c20d04662d8a146c3330aa2197c18c854a84630bec156420d851a0834119842d0a9a08c40148043016a0a6414d8c7517aa32840be80fd1c0233b4028429b816a0bec7258e7d043e19345e28bd717be19f406f8342853331341e3833305170bec12fd0b71c9508c62168333077636141188bb9061239f41a38feb05f632540928c74841b08cc5b18233041a314211dc32d0ad508361468233041a08ec014855b213108ee1b8827e841b0a34119832d005210cc106823b0ab640a211dcfaf0caa19b411d85990a9e2f7a11dc59917890836014823b038e097c26484c10aea15c4106829b094e06e213fcc771956153c658423386ca2da42b78365051a0cb4016842d0a9a0bf413f82fd051608cc14c428b9d3632fa119c2331c9639f414586468533321474c8c8a84ff10b419683bb1b0a08c42bc827f20620a622bcce7d179915be1b2856f16d115ce0be8b768adf0d94146832d0ab2284450982fd1cfa3a6c5f88ccd0ad710cc12f4569999a322c2a78cd488630ccc17c843086cb0d942b4828d0a9a15ac2b6cedd16e115ae21682fd06663b74384844f0d623b1471980fd078e2cfa2b4c28d09870bf42614215866610a41dd8d8506fa052c11882148acb0ccc17c82e30862191a1b2c36516ce0a342afceb51f5d151e76e8c3a849f10941274365851a151c2af8e7318bd09861b282608abf151c14683711dba30e22a3c28d1dba151a2a7c0b502023ebc72d901c80d70be4190802d00863b9c26483470b420b4c35c86b10d761064677865100d63c8c0d48ffa8a8f0a342a7855f138e2dd45b8826b0a8d157e2ac8c8313e209ac6eb8bca8ab70bd40dc4559805a154e17e81b88a9f278c146832d0a9e271c5ba843304be151e3848547167d153e17c84c39d66392a198c2f9005a06e2146ca73051a29ea12fc1c71dce130c12f428d866229d414685530062153c17b821f14ee3c4453f454f8aa60bdc2a74553866229d42a9828d851a28d22a9c031008e0bdc2a9455780e2034c07e80c28aa729e42278d648aa310b41968e3305ea197a2a7d0311f6d152e17a86bc8a930404628428ba16a2faa12ec28b04b9) (q (ReplayFast.packedGroup 6 0x647bc4127935e26c422e8ab2821b013424484491e120d1c63584c7009a10942d28ea50dce1ba420c867f14f2043462382bb0436176c0968d87016a063c5ba410d81d6362c0c48dfb187503be026832d01d33c241a381011c1a3a1436f86e90086011c756867f15520b1c79240ab809a024c62f804d004600f405540c388ba2ab2055ca7718ca3ebc32c867d02020c94211843d024e02d45b94093865a41aa040cd71015501d66e1830b0825013e19080471c9101360278075012612ec196842d048e013436e8f270cbe00d40ae854d02723c840d683b31f3205644c982f50186010c074817d010203f45d68bd504660152040c3b302ba0204015892706423132040cbad01023052074cbc518ea31dc0ee8c328187060c0268f9913262a0454b8a95043e03a2049c075009e0134041803b009a020c084832d01e6024c722811300562fda03ac04f00ea314a040c3210186000c493407580ea013c040810c819b23ec0318884810301346b180cd01de264c13b80810bb60aec10d8d87074e315a086c04f00ea03bc0268d63085a30cc63b85ab02de41bc2a682f5043e31d2077c04d019a245c2a68c3514e62ee45fb8c4d02fa03f4015808586420bec4934075809e314c03a80851869025615d821b0675021613b8c5114e6310c7d782a90a3205f4767865a80eb01d408483a1009a00d407880650312245c0428c53189e30d46288421177208d41af843918ad0216196836108660ffc0868d371dca0fdc15f8c7f077a3c9c042827d04aa16fc05c80bb0042111c693847d07020ea40778873024223aa03acc53009a024461a8c4f0a9231440268917064a29cc5fb8faf02ee00ac32a89270dfa0bd484c846b18ad013e026804f06661b7403a84bb02ba10b42a681c506720bd40ac8247027200d47cc83b31e4206b404a8043005a05cc0be8f230c92191c33686b30862082c16f82d308920d1c68184e100c611cc037904308a62eba0b9c02d186605cc07081b90396077607e8321043e0d2c0ee8c4082e72f248578c8101fa14da04ac333085a091c0ac833905ea153404a833306720bd453b815d02e6060c074821f14e903a607482bb0436018c44d887b084a13b204aca83012a29720d6c6a321190256146905480eb013c0268075035a025476e817d019a00b4021854d05fa3c8c3238cef05be0ad473d8c58812b010c0ef8c0b08a605ec04a41df889e03342a681b901fa3b140e5c0c1180906e60608baa835b01340668075085a358c48b8081037206b42a6802d05fa2efc07e817d124e0c8462c41b99dba06b6081816f1871020619985e90102095a0b7c5db0576310410d8dc0810334746c78319034101d60268d6301020afc0c180cd00ea2a2452a8aad14d2035c2298179110a03c4031824b11f501d62a68a6f009a358c0668081057e05bc03a8a7682df01340668d6301e229bc53b844f148e146406b88c6819b10b401a86dd0666039403983c70276072c0328ecb019a36146d0826906ce36c2040cd630666058c48b8a7b14de29dc2a6807594e229d42278519201a089c523404f809a013c016816f065a020c0848113007712ec19681391f3200d479390ab035a42340cb81cf1dee05ac03a83571a9e0d0401d843907aa428c164888b01020eb20d6c4bb065a04e47cc8035035e340c270816b00ea0d5c031847282273e641b080f31dc610cc7a98e45050e0fdc12a82f50306086c0d6801910f6044c46b41ad864a0404435904111d105be027816f0a8e319a0b7c55f028905867d786571ae200b402182fd1a123c347998c0a828b00b417e8f0d02fa30f2055c02d1b22322a04ac2fd05bd01ee1608d98809f01ec026809301063e640b9810914f212ec196813921560ecc0268f99058201741928101009e10e41ea90a30bc229dc210886f0812018c279404f89760cb409c83b30156086c04a8303009d020e7cc803506d6065c0414093865a3e6425d8361038e10cc0798e45050e0aec0c181090126086c07e886b11ae035417540e99a06350c77b40959e36107408082891bbd01ee03d804d012a04240748aad14aa2acc5448fd301fa035c1a78325084231241a580f11fda051421c8aba81d30254084804d14de03a401a80f1122e01940c48a7702c2294c07e80d708f505860808421148e051411a843914fd025604a8a7a82930c0c19b409594de0254074c29514ed038e2ed82bb0436312c2d2851b12c90256026807301ca00d448b81df02c2296c15f8404812704245298a4914b2040421182b111d101ee219804d06c203cc1fb85a11a6e0ecc771818901d20cb481d8f5305ea01ec026836101e63b941fb8e05006a29d407e8f2907660d8470d8e230cae1b0479f8f1306da11c428282a10156222c1ff83ad0172397c05d816f029201bc06180d514e101ee52a8a49149e1464161844f08c501361068093085a197c17a903902ba013425d807b02962dbc5c08b431706087c14680d701fa2e2c33b82c680f702541068093085a197c17a903902ba01ec0268e7d05362f5204ac20d02b2024e03d804d041a12ec1968f27012a272c5c283251f5e040432b865902722dbc6b8867d0dde0ecc0718b8308423d5c2048b7b0bc2066483885031a063bdc5c5843f0aba3fb4710809281c740ec29d8b811c8a05f424f8cfa812b025403d804d065a038c1b88c50822f) (ReplayFast.packedGroup 6 0x2db20acc75d04ba1e7a0a4c01304b20c9c0808eab0cb21bbc1028c4b033e0fe40ac81490f52143c0db8c6f03321e220acd0690326042446e81b711cd052600981011d5619741da83a3064e196437782050caa31bc53f801304b2312c0cc8f9908420ed4193805d06e22d7c266811d07bd045e0808013033e108421c801903461e941da83271d56196437784090caa01740ed893a82070a7c75881a681530c140544025820605ba009c143025a05f408b8025002604b400c82fb029200b476e80c1010a3c3466b8c2d049214aa0a4c117004a00f40968019196610840808faf1e1a1964015867d183a3d5c48b8c98822f009401e8013025a0064195842d02fa045c0a48bdd078e058c118802b18390526096801302fa045c216832b003200b411883c7178102a601c82dd038a3c22012c013025a0094021832120b600645e08013025a0bec01280a9003231a4195842d078e097a012c0a9002604b400c8ba1065610b40be82fb022e2d2c25783c7096e08c47198499004a1bec8348ba516fe14646e441178642010c07e8dfd00060212054c12d06e200645b54025805a126445a8b8880370d0c15c867a802704b4021801904c60094054814900262e8406f80b50052045a009c12d04c6009405481490036010c00c8371080e06e45d28b9306da0344070832906062dfc177801320b9052600c8cdb06e22ea2054c01b004a098c00c815919b6332c05484210291056600d815904ce006c012826300320aec0bf825319ad05fe01a812d008600647d781b90cb2038406b867d17a601cc0bf4253856200d400c8c4701c216a41298bf301ca01cc7228473113d099e01e8263025a010c00c834704ce384c6594267868e00f400d812d0086006421081011f5e196433e8f5702b2384c64c415980323e6463640a999ba3e64625401b804a00640ac8329060602a41338ead00361b7c1a388cb18e1099e131801918d1006e01a8303065204b40218019080e3ab41b6867705de006c638817f820206e480e80d11b3902a60ac830304c604b400c80a9068e3c240bf834916d502a60ac830306520094131812d003202a41b88ead17521b7c46540a9974202a466d402584c604b402180190872099c0ac80251d7205fc00f836d080e31a20bfc01917120dc46594025825a010c00c803d004a09dc0bf827d9d7232ca13bceb91931009601e8019122e31a426382bf030600640128421121a3154228850084cf098c096801907aa3314663842102020dc47d78b930cb23e6433e8f57193d098e216903902b1098619584af078e0ddc125841084af060c431414986520522129c42501c20edc07e84010cf20d2c6c9871c837705dc0dd424b878a165409c410580720cfa025c3c7085a0cac181837d2142077c2088105009508b61168d130e1108e62128520846f10941588932846b22842e240a181423e5a116c44f2065002e11a800b064e08b411ac3b709720c9c02f83a3000e19d4821422d802237f20f3c4770a1608b2025c5330096079a119c3031be5089e0e58a02843f00f45b2404b86063d2c025832b13220df4216904508220a8c2f7902d1cbe3602106cb8903ba2e6a103c32b085a091c103420b992e00f45be4207875e14f2102c3b51f7507a66788a8883cf0c0c7a580131be60df419489910a62077c8168f4f1a5a22620efce9305dd07761828fb483970c1432f41c58882383a0dcc43d1cb6395a0b9c1e71c7905c632b8d711b6905ae6f98f4b20fa0cba0aec01918a9056600c8c5a8287006461f412d803229f2095c0191571049e7df82f7052d03be66b851519b103a60bb802b1ae21a147cf80548187143c83a82a91fcd02ae192810102e23eba054c0df016a093a00cc04d060a197c00c4093971a2f842a28aa080330134011803d060a006405480d106ba00e478484891b160d1c22481890126037c06b80e1168e2cfc5a68b41115241745a440938156024c5b2854517de15142a78bc8815728f40698a50815300640268023007a0c1419680ab079e3c24244834706aa112405480e90286043407780f90186049c5cf854517e1049e12780b5046e2d1a086cbf50a8a2e8a077cd8b0312050c01c8109056203bc0868b47173e03f482e8094821b109401c8545016a2fc47f7905d0b52311a077cfa11d4903a651f8ab7150e294c21282b101fa19ac70040a9809a008c19680a8818712ec0cc816b1ded02a618280e881272fa42a28b968033013401e8093003202a462f80df16cd02a600c80d11d960134011803d060a0cb405480df01c200e478484891b160d1c1aa84490312030c1338c4913921172061c0c31f5e19546c988cb16d9030e51a88a9148502a600c80d11d9601340498023007a0c141968f0909120d5405480c301de12542a040ef8ad22e62061c9ad018502a602680d11b160624182848908920404011803d14ee3ebc32a86590dfa19f4054821b01de2e7406e8c4a81df108c09580b516e637e45be40a9a0d2013401e8b65009a00f424e8faf0cae35c402180b5215e014200cc04d00460c1405580ef009a0c1478483550912024c011803d065a043409380430032336450a8a1708b900661828f0906c60d542448039007a0cb42128019097622d41a88f27061e311c4f189d30152277a00cc32d1422284c6478b9f1b420ac401480b5027204b41e5867b08b6))) (q (ReplayFast.packedGroup 6 0x33c2005c06d001601241ea8aa300060094036801309ce328c01e88b5171e13c461140498016004c01285130006067c03680490b8a139c0be865b0d22070415881b3196a3e6401c83510219012602f800b8016012453a842d002600940cf801906fa098453f8239148d0126005842d002600942898003033e0c9c00c80430b8a139c0be865b0d22070415881b31f3201241be849304c22e2c82d8bde80930cac5068a0b19520c14082400b8092000c01280131e9a0f5417a83050016139c25484b080930cac001802500260c9c033868d0d1619b43598cef0b8a1c940248f4d07aa0bd41828a4f152a149c70c8a3a809300942168013033e0064121804880cf00941548243085a004c289819f003207040be800b00930aec0d1823714fd002e1ea8a748007004c012819f0006002c0248a7b0b8a196c348806718920aa42898f6080cf004c53d85c50cae1b047cb801314f6171432b86c100320f3c27388b3044e0624033807301d6012c6c58ca480e7141c2498bda80cf29ec00984e700860c9c00c905b18a600f42498b908093000c005806d18cd007601a80e5011e0192005c02500da004c23a800b003a010c2e288a50cae35c40248c4700ce2ec448b8f65168d019e009802508ea01b400e8049188e22948348bfc8093004c0468471114a11d4119804900ce31148348bf880cf08d400940498026171432b86c11f2e004c04684710466002c5dd401d802600940058475087200641e7805f0656019c52582d10002293c522830306fa3d2c6f9801d006e064c38f891703be012421f81571e9e241c1d54067802611d400c83cf00ce2694025806985a22a3a033c01300320f3c828804b05a229d202fc06d14f1000e036800300be29e40368013004a11d4623800b114a019c5fa9069185d019e01280130b8a196c37886550dfa0234286848f0c41017e0018013004a067c036801919b203bc21282b100ce2fc455985c50cb61964348867d037e07040c48177185600dc03280d101ca0d0c05a8b9e80070094009842d0cbe40e417a805f000633c4552400385ea004c19380190086171432b86591ae21b0433e8e4b00d2141c06b80fd1bfa0b1c0018db3199101a617a842d04c20db41c2839105ca09ec5c8405f8cbe0bd4216903903960cac009802508ea100c0348a750b8a161c32d86570d2235c402f8e4b0ada2e02034c3cf01c5017e01a8013033e03c448b806503123624600402580e602a402f8c41084a004c1938025076e035c07e800b06962a246798b76804b2edc03983cf00be01ec21680a9004a0cac620842500260c9c00c84af078e0984075837d1e4a02ac20b80fb00d2196433e80c1012e0a9409480df16c1030627c814d12fd025e00c805f00f610b413083cf0152009407580ab1882109404b83948157103c14e8590812f01ec00c805f085a09841be8f25079e02a401280eb00e631042128013064e0e4c09b80a5050a0a0c0348189053a195446186fd01be40bc5bb4073879e017c03d842d015200946208425003200d4078806501562edc1308edf00e609cc132840f04da09a41ca8393012d02ae08b80a980f610b4195805f1882109400c83cf048e02a47cc8c3304360aec2d4895f1c0e17646a182930aaa255c44c895d0906123c4ac40a9815601ec216805f188210944f18019079e02a4619821b057603e42d484af0096257c25e84db0906255c1f4848d12b102a6055807b0656091c21689e301d6084c0608305091202a41c640c1815603ac5b0805f1882004c19380c1063a416c0218a8081832f1474e8a48815701ec216805f1c8a03047cc81991b1602aa060cc41084a30cc10d82bb01c2226a055c07b085a017c620842500260fac06f8b6f146a03045a84089816a0222051cf99188d017e0368c3b02060cac05589e300260c9c16080e700be028c08bc013001630f2051c013064e00641e7805d022e028c537411793c632140258bcc81470bf425c822d089e0f4c1e880a281cf02ac0098f4d05ea11dc0cd804f0d8a046432882e314dd02ae03d84390656045c0558f4d05ea011c009812708ee013c07d80fd176e039c5b040ab815630f408b82c100f60cac4f18013064e017e1238f4d07aa0bd44f68a831e4a3a7c0608b71180a1b7429381ad178e12dc02f411780f6040e7a68305186902ae0368c3b0156197432880130872002c19589e300260c9c00c83cf14de345407d900f02062edc25783c700963b7c7e58b71049602a47d48c7482072edc19583c71f96178425c850b063d02ae00984b90872278c1938019079e1c1435d870d0d8a1ba403d832b0156040c1e3804b1e4a045c0f38a82822f004c00c8f97079e278c02584af098e142c3848c7500720c140e9824508cd040e5248f970e122f1c2498bc48157002c009407b987601b6009832700320fe41da84210202045c0a48c41087201ec036865d01560e8c3d281030ec902ae0558117187902ae0098327020201ec03686590dde0ed421084090bc219f432a8d93022e052462080ab01c2037c6198f9916c102ae21c842102520a940b6863a80f7004c08b83b5064e0174537837101563ebc5b084f50cba00f403d8c348293045c1da80130bc602ac53741178032068c0098259064e040475586590dde081408b8c4b0cfa19740cf8421076a0fe40a4812901be05641d18c6f1f32) (q (ReplayFast.packedGroup 6 0xac021801900660154786864718d2279c03c903118b5017e1ae8032809f10cc019c033009b000c53b4033803200cc024c003187100ce0198faf0cb61a4403980170016000c0cf84cd0b0e004c0dd80b500923e645b240498416312c17c83d5193900ce03980170016000c0268033033e13342e280b50cb61a440dd865f01462e5a019c073009a00cc00581330006013c857818318ee012422982fd1e9608cc2488902809f000c644404d8016000c17a83030b0e01267788c808067005c0058003007200cc02484cd0b0e02c405a82f51e120b742b18457007a0d545cb89d1040d012600b800313c627bc644830506560412019c043001604cc00190af1f5e195c6b8813f016a087a00bc00318c2002c099835d002e0c0c03d8c531a7a04240248033156604040c182bf08a609ba019c017060601ec69e8c67001601240bb835d18a600cc19281010895012600b830300f634f41ae8c53001604cc5448161191d005e53d8c5906ba013a00ac0f31a6d004e858819f00cd002e009803700da065c72281cf009a017c7b684331dc63dac04082bb0152005400b80970016012200bc0ab134d002e02f85cd002a065c0e780a90102013401b8ee31eda068c7b5853d00ee021400b8a35150e2a2c620800b1491005e026805f032e073c04080a91eda10cc00a82bb002e023c53f4085842e0a4200bce4507ca3db415d804d032e068c00b832b12e621d453f82511a9a0c04053407781020aec61982c51896147410d8934802b065c0e7805f01523db404082bb009a00dc77184331ed622d472280d10086021400a8c4b00ee025c02483e5011e005c19581b9188d01266aa8281009101de4fb84e713e901266aa86a30955005602f8197015200dc0cb804d00be10cc7228f6d1dc63dac0e78081057602ac04b8d55002a04d41f74015839e017c01b8197009a10cc7228f6d1dc63dac04082bb0156025c6aa85cd07ca005443f8e6f03da0ec40fc8223066a121400b8ce0802b073c02f8037032e01342198e451eda3b8c7b58081057602ac04b8d5507ca173429e8077002a07dc0248d27017a005c19a83b080ef01dc1bd4015832e073c02f8081009a17bc01b8e451eda3b8c7b580850576068c0838f67002a3534053810101fa2ef200ac05f032e39147b684331dc600dc7b5804d039e020415d80ab012e173429e83e51aaa02fc00a8379056e03041d882f504a22f0c73e8b6c81830e446ab88a6817f0d141d68d57073102ae2bb820f03fa0824292852f0ae207b405e8241075a0fb4126408581020aec0d18433186602144e389d50426031c4f84085812e0214054c4bf0b76139204bc28f026211640c384810422054a042c081188210cc0688d55010a12ac047cd55010210cc2e6839b0a7a138c128821709ed0216219845f1bc20fbc00b903b06560cd40c3808506363242042c3c30a22320c26b83d8810310cc2e3821d09ca22ac1f0835280bf000c61c88b50006021454b8081033e0134289902115420f540478ab100be2aaa047c42d0656091c722819706060df47a581df06ee11647d388811e010216040819f116a000c2e2865b0cae1a44360851302fa139c7cb81c119420ac41ea8cb081030134039c00318c501360b2804c80db01b4001801900e6278c6458a89190a00fc03c8c7b028a323a039c08100e63122040c01900063db448b9069155a334c5cc8beb07ea151432b8081195901ce0018c6100e62efc0368433048600640768e51078213247738e4f068e01bc03d8aa51722331c1bf81470b8901ee135832906062642039c00318c2006425680bf0032068c1548073200a11e2039ca7b024a2da2036c2e1000600640368cd3155a322c20d84fc80db00fc0278a9b05ee01b2027c01905f601cc6498c7b08ee00b40278e891d1603f408085731ac6132a039c2fb00e633c465b4073805a05f41a68db3010a191c08090b319ad01b60f4812a80cf145432c86ef0cb61c2c19385e308460404829832280bf0ac42f18ecd0846196c348870b0de2070415983a48093352c0a84025860605aa009c0130656000c01289e1184e00642168d63077607745348b5b183601e461282f904bd00960018019004a301c4ee8c2914ca139c60b849300bd009621680190656358c1dd81dd03ca04e413a8025181a29ac5ae8c13024a2ed2012ca5b004a300c5a98c0f024a2eb2012c2fd09ce2d4473e8baa8027004c53480131856000c613835d02c2306a009c01306ba000c5fd40138006004c0268c29180e305c2738a64802701345ff801314ce30642738c0880270134219801317ee009426483691f92171c6a48b5116be06cc15d85e308462582012c109009200942738a44809310cc5a88a5d01e60d840168de90225009685886590dde148c01284e7146100960798361050e3002009c4330026300c53090b10a9e195460f866d0b8e16642648bac802710cc01880130aa629744d18a63216209ac32a82251489004e08083311d6e297432a865b0cda1bc42cc8a45099216842e383d714d9002e21180d88007004c012806d00161cbc32b86c100063e5c53c4003804a004c005872f0cae1b0432d870b008e0b84001819f064e006421680490a263e5c23b819b05d213fc1b685e104c21054109810b1ada017c6a98237153d017e1958039060a053c0824049804a004c0058f4d05ea) (ReplayFast.packedGroup 6 0x624459801c809b3b74005401d802600f400080170086002c75c815c802f004c01e8c35020200047cd86550d661c2400540018002004c0058019007a005c1b48a8b14922a0425c82c11d8e40ec79240178002000c5424001802600f40808003002e2a5c009801d033e002c2878325098e3b8c0c48ed3011e00040ba8a8d03c6298200ec0191539005e00b812d00160b04009832500ba12e4287801d01e63b8c219803386c20624776401d8016000c1fe83b914a1005e00983f9001600640018369003a0ecc55783fd152d004e005804d0026005c251805500660d740278a81151a01ec02fc1b51529013e026835d00aa013c61a403380aa004c0268017094600cc00c835d18fa2a740388c9880ab013400b8033003201ec02a805f15160cc4643405f809a005c02a807b186e017c005804d002e004c21b84a300aa30cc25c8085099216841168a5c80bf013400b800b006e3dac0c486a080ab013400b807b002610dc26485a10946002c02a850f00ee01ac033818900be09c203bc04d002610dc00b8ee7068e002c21d850f0992168425180670312063c7b58037182101c615480dd01450156005803f80323b7453e4017802e01341ae800b0032040401f804f149a295c2458077148a3db4525404f806600a402180b502e23eba01fc017009a0d740198bc50ab2292200bc04d06ba00cc192800b0032005c01f8a8b150212e402a403f8066013c0cf803e809f04b400bc03300e2034c45e40138016025c00b804d0032004c287819f21620ff432d870b0e4610cc0d1804e8027013421980131882108c04b85e3020201341fc8019014e13246a48543118a25d46a9903712c2047443040a79882002c00b83250066025c25c82c1061a04041fc8019021229242a183310bda3a542cb8fc5178d004e04b804d01ee0aec2198012812f005c04b8c410846006402680331516010c05a83311cba321c069807b179d025e019801914fa153c6384017814e0134219835d012e02a47b682bb00270fe400580190436004c6208c330bc6169c21189611a92257a009c101064a002c00b801308dd02a660f80131805029e026835d012e002c05388a500262a7a053c04d06ba30d200bc1b3002d025e026803306ba006463e8a9d0a9e32ea039c00b08aa0b0402e8eed068e134c68982d8809b025c0198003009a31dc2ac8a84809b01cc01990b10cae35c402680431ec9028e08080b51b7a3eba04bc0190006025c6314073803201ca04bc097020200cc19280a3008600a405a8faf0cae35c4028800302fa30e2051c00300162a14548818f011d025e0198003009a010c01480b51f5e151432b8d7100a2028c0198029016a010c7d786571ae2025c02840a3a0d205f45e44097800642ba047c2a9002d01de00582a900ed021677384c9068e16840c84067801613541e686fa80ab0b04186404f87f624ea01fc071086900ce02a8033009e00fc0478b6e809f00cc02a800b00322d445bc84b906ba2dbc1608455009d00ce033805500663ebc15482b10caa1acc04282a906ba025c7b684e716f5025e00588a509ce025a042c00b00322dfc5d4835d08663db407b85cb1712404c5ae40678032290402a801314860d7401982a900aa002c51c8a37010a0ff2019c03300a9017e01b8f6a806700640198f6d007e017c0338b6a80bf017c5b7406780ce023e005855f1469019e047803386ba2d3c5b1800b0032019c5bc818d0065019e0058455058212e4033804f946a0404027406780160634033405f864a002c00c8b8916f6063c02f409786ba2d4a047c0371eda019c00580190312063c7b58b7f16820ee41fe4085876603d203bc18f00cf002c28781bf079a1a2a02fc101002d01560018b64809f010c7628ec716e201ec59f40339482002c00c83250202005c0018b9b1be240ec5c940178016067c7b7400b801604cc00b8033009e01541888313062a019c2e3805f04360aec00a81f100ee067c04290b10026196c6258691031606ec03f8a42810b01dc005813300aa00cc00b8313062a013c0338311002a07c41ae85c70576086c02f832b0652311c0c5807f147e2e3c5c282f90b0d01fe06e81d71122018c4924077801604cc02a8033002e0c4c18a804f00ce0c4400a81f106ba171c15d821b066a0cac194801900ee32cc6628c47156a2e8417c821880ef01541888033002a0d7400b804f00ce171c194801900ee2ea455e8cbb0662332a03bc101001604cc02a8033002e0c4c18a804f00ce0c4400a81f10b8e0aec10d8019065635242118085128e25cc4ba889b206e01fc42e405f80aa00cc00b8313062a0c4402f82bb009e310400c832b00ce352412885cd0436023c076807712ea1a72047c01900aa0cac00b8033009e019c6a48313062a0aec10d8c4102123514042c8ed11d2180c475407787e20e7c05285351096047c1ad4067862213141f9405f8b8e369403184e480ab00640278033002e01544f1806700be0eec10981eb00d9017e02f830305ea005c019804f00ce015403b808514923a9c5414085801600ac03b805f06060bd402a817b1de23c34641407780be0bd402a801900162a2c1558c9080db0eec109808502e604e2033c275038d015602a812d00aa017c17a830319e229d202fc04f06710156027800b00aa161c17a833880ab017c00c805505fa315202ac00b02ee)))) (q (q (ReplayFast.packedGroup 6 0x340854011801a040c0778917004a0044053811d0082019a008c9170e3e00dc01283cf09d6009c06b812b0322021419580c500d60df4119830303be11a42408011087e40046bc8898804f245c01280271ce60512013c025004e01062278110804f245c01b84eb1c163ae4083804106520c0c0134103a0d203ba006c0250206069c077802520d21c7c48b80d1037641fc70686df0dc633ac00686631cca047400581448377022402e84eb018a124c04b40c585f603120d3c4eb02ae04048348917024a050c0c88e8b034e0232081c1030141069e249807082070174012810d02fa069a012c003020603cc07b80ed00ba0d7427580a1037604ac05880d705523a2c205806b004a02120ddc05d020603dc05081a989de0432081c05d06ba040c25c81a9014604042858711006e062403241a986ba042c081835d00ba06a40dac189205506a6032803701ea0bf40d441059eda043406e80d50126394409440e985ea03a2081c1030266131c1ae82bf0866060c228850b097206d405381571fbe06340bc8705121a1a4c08280cc836b04cc263835d057e060c228817b05ce06d4051807103730bf41818902836b0d740c6902b0215040e09981830a16131c2758a7702b242bc173818d020640ac18180431e121224259803d003e37d40a48387071210fc05a8855093621420d4c50f01d212cc02e41058242070a074c0c503520bfc082804d031a11440748ce6835303140d48303009906a626382bf030610120d3c18f0185067e02282de818b143c25c84eb08ee067c6b580c50d8619040d381a908923e942bf41a988ee12e4287819f018a35ac36186410d7e1bf425a81a919e9069e23b850f0d42113c0d484b4833f011402e419b8aba13e2008c5391ea10036008800d1ce1064e22787090a3211b209fcfe1007d022e2b1835880f3085403c408783ae0374017818b02ee02d4003808b027a1994004864d00a1001e05a86870d1219943278087000e04fa0c8c4210b3203fc2324001800211820c3c00106dd05fe000892882eb00044e04173800226e20b8c001138505be00089be82db0004516416b80022b820b1c001165d05860008b2482bb0004589415980022c3a0abc0011441054e00089ba82a3000456a414f80022b420a6c001136505260008acc828f0004567414580022afa0a1c001158904de0008ac6826b000458e412d80022b72095c00115bd04a60008ad8824f0004572412580022b6a08ec0011435046600089b4822f000456b411380022c6a086c00115f5042e0008afc820f000456541058002289a081c001165504060008ae881fb000451440fb8002288a07ac00115d903be0008ae681d7000457540e780022872072c0011581038e0008ae281b3000459b40d780022b22065c00115a5031e0008b148183000458340bf80022cd205ec001163102c60008b168157000459440a980022c9a053c0011449028e0008b0a8143000457c409780022bfa049c0011585023e0008b2c811b0004588408980022c0a042c001164501de0008b3280e7000459c407180022c32035c001163d01a60008b3080cf000450c405f80022c2202ec001143d01560008af6809f000457a404d80022bba025c00115e101260008b3a808f0004582404380022c8201fc00115e500ce000899e803b00044de40198002271200bc001136d004e0e180e90d1d002e014808880072c04000c0130016007476e801d0016004c0018019002e07540008aaf155626ac25c8033154208cc02584711d062942019d0210025007600b80130002002c00c8003003a2abc54b8aab09260b44550401d802e004c0008019000600746678caf085a0cac249803d19822e6c0148231078e128200ec0170026002c00188b30196004c005808d08e2067c00b80010006028400e8cab0466328200ec0130016023423884cf033e028400e9069002e000c01e8093002e000400c80030926317a00ec0170002000c62382331939005e00b800b007e004c021808d08e208cc1ae8033003a067c02380a11929011e005803f0026010c452835d003a3db45fb404386ba007453940338066007401f80170026002c00c835d135201e402f4033802600fc267800a803b00fc00e80170016004c01f850f09720c9c2148043006606344528fff1cea01cc17a86fb01da03dc6778d3d0e5e2a3a021c00b00263b747b6801700160064009803f134a01e403440338066296a01fc017077610a46b180130032000c01f835d065608345038a9d00f200a41188ca6807f002c01f80128067013400940178002006463480170026000400583270972143c1ae84330066311c07b8f6d14ce2a640c6807280670d7400b800115320076009819f03c2002a00bc0130002002c00b8c47099e004c0058001008600641ae827c802f000400c8c691eda004c000800b114a2ff2009c00b00260004024814306ba31e4160843309720c9c02e850b002e2dd407980331dc5005e0008013150e0004009804906ba005c63c40138092002c00e80470286004c024842907760cac1ae801d1ac62dbc1458a80803b278c0248d6300320d7403c8b7118ea2a0c00bc4c30015004e17b8d6b037a1afa000c019000600746318001002e010c0058eb9002e00042e2865b0d22002c452819f003a004c01e84c70006305c48b851e803b004c00080171dc6) (q (ReplayFast.packedGroup 6 0x4600e800500fa004c0088e45089238dc01380e7022e00fc08080eb016a0882013c10900fa009c06e81d710d200ac42182f2805736bc448821b023610e44494027821230cc07d812d188e05dc05a80d301fe08f40f781b710e5004e00e8007000a01f429d80f88023007400384bb1a064234084800500c6004c0738117007e040407580d30021004e003801d097613847d28d03065a02bc09c80db000a01f40098189021200ac61980fb025a311c05880d3004e03fc0898229012900ae0eb80dd0312018c03f88690436046c21c8894803b00e401b802b000e066468184491dee173c25d831520e20cb400280b5005e00ec00e81b1087e0bf4282819d1d3e012c06c90ad02b20164158851d09d1007608c8111003900ee01c802f059a00ac00381991a0612ec18a832d035e04e201cc00703323bdc2e78d03065a12ec09c8f2702764064710843f0a7d00be00381991dee16f468184bb062a0cb409c8f27005e0074021838d1bc600e2017c02f0396001c0178037005641c407a80ab084a05ec21680a303061474487402f806e001c0cc8ef70b7a12ec18a832d027200146f1802f0073001c0cc8d0320e200e473b8540806f001c0cc8d0308923bdc2de85a109760c54838832d02720ecc793800501fa00cc06f81d9014e00e41c6830f09a21502015c0070332340c2248ef70b4212ec18a9071065a04e41d98f27000a391401b816520c208ac06881a50056029c0ec80fc805702d401581d9005f04ac0c88084805701dc0ac80d9062e05aa013c0df06923f843718d710cc6002a009c4bb0332065c0f88e3709c100160098007097600140a58002800b00140444013800e00141e78013028e020c01d8013000a00f40a340138396001c25d8291065a091c004801301ce019c0ab81791f32003c0864013800e0cb412384bb0522002432f82f50a9a004c08080a3016e01c2009c00702fa003c0868f990125003e196824709760a4400481830a9a04e412182a901c203bc0c5800f06ea23e2007c32d09760aec0d08627015a3cc2004c32d09763c9c0e781ac800b0014004800f015200f4065400f80120fe40078f99010600f400080a700760f3c0098ee2801f12ec19681391e4e00241fc80d7029a05940a180e502f2060c7d280231d1e05440a281090a3a03fc46d40098012003c19684bb07f2009c0a4853b038e0c547228067028a042409b814301aa0042013cf99004e03ec7cc808300560fe4084832d0976055c07e844d055214ec435843306c202bc1fb402b81f6035408e40279f320cb425d83f9004e065c00980d10056044c0758c3302ee10cc1b0818307ee0a1c22984df015e086c47f402b81a2065c041832d097603540b58125022e0aa40bb843306c2060c1fb845309be02bc47f40279dc6000a009c3f9010604247cc81970026044c0758c33025a14ec0bb80ff04ad004e050801301e6000a009c2a9065a3e64041819707f2042425d801102d6045c0bb843306c2060c1fb80af10f5004615480ff10d62324431817701dd003e1fc8005017e032c7718f99012203cc0cb8135018e0424093805502da0aa406a80ff02ee21ac46488628013024c1e782cd07f2001c041803a800f0304002c4eb002601740d1802f004e0014004800701ca003c739804a801f03942e980f709ba3f2401f8109022e034c7604009800a009c008805d00260284049802b016a174c07b84dd0112002409481092152034c0f781ab10c900267e4802a800f01740508177000a009c01784eb0346004c04980b5005603dc00380d31f9204a2003c841045e21e2002c027005e017400980a1021a00b404980ef016a03740bb818b03ae001c0438005027a0b3c004800f00ad009e008805d0026009c050402f8022017400980a1005e009e7718f9909d6068c016802700060bf4289817d1d12025c1ea83030576017c4968953084a0e5a020cd4b1bb9009e016817d1d12009a017c05d002600bc7b6802a805f01740508093005e04a400881cf1c8a13ac07c810d0552102c044842b06560204036402f8026017472280ed00570bf40018e9f0125009e15481b307aa02f2009c05d0026007e01e810a802702840858013007213ac0b980170126025c19482ff084e007c73b84570132022c19e82470006125404481910251004e811802901250046050801103320624013805d021a05dc154851308a60bf4009402780220184275805d021600ac81180970652007c17f8e7707060ce2008c19701dd003602e84c7001a04cc00880e9008200bc0134041889212240bf402f82ee00ac0c6850f1d9233d2013c011001a06340128177018600ac0138133030603a428784b9098e00bc7848489068e112467a86fb0dfe1c0438286eb1ae21a146868693039200140a081c3001204bc15782a700a2048c05983e307ba3e2c1838695204e1a7a017c17f057e0332013c011001a04cc0c1818d0a1e009425c84c701be009c0bf82bf1bda029c0bb80cc804f003401280df02660044074818d1e1212241a3844919ea1bfc6b8866300ba002e0178177016a3aec0054011801a04cc01284c709d6055c00880b503061144173817b00e2009c01c8e77003e124c1c48383011a1084427402781460afc0dc40118286004401e80a28023050c01a800d02ae004407881b500c900460ca902a801b028402e80110352) (ReplayFast.packedGroup 5 0x236444281151219001e003800300ba002c012800b0012072c06b854d0032050a005c00b0012003c19580b501be39cc21681cb067202ac0028161014605f428c8013072208fc2178ed906320e2c7c240138396003c21680a3000a05842f4832b0672214c42481fb1a96018c0098857071e063c0f9863704f202c2005c009001600a405a80df1ce60cac21681cb06720bd4181806b008a014c326867d0686028a005c4250be600241958007085a072c06b8005029e113c28b85a5130a066c4c440098012042c005801d0036051c0478e9900b9006e049809705ee3aa2005c00506060074007832d2132017400582fd1d3e0bf40168143029e1464252400b803a002404280d70146058405583b5083e0ac406f80b50b4a376a004c089003a003c02e80090036008c17f80051e120d1c0138049029e057406f80b51b760d0c07186790cf6027402d8d710016013a013c023000e0cb400282ff1e12109c2b184f9004e060c6fa847d05e20bb41c4802f020205ec015402f82fa00ae2108911109e169405a8150804f0bfc7848347013a024c6dd81288037006c08383050046037c05a8069000a3c240b18347049e01c200ec0070005006e0038003001e0284011805d0126017c01480df016a006a003c35d0216001c00e8025800a053a00ec14300ba40ec00ccf1f020d001e002810b00320f3c02e80b5003a0c0c03d802701820094003815d01c6166424b866e804f10cc8148027021202340928c4105fa03fc294401d80ba005c00c801d004e054c0ae808d04761c246d68124804f02d400b8cb90c9219b4359870900e605c42cc823b01c5007602e80c100620f3c01281632046057200cc01903ba042a00cc05d00320014023802d0e121aec3288db30141006600b8079012d004e19584111b8e1052008c005008d003e0608005001a011a004c9e3040207fc0fa8203039a07440b7800502ea043c01981850a3205f446d825b01fe108408c890f019e10e415e8dcb003214b41f34007800a00340394005800a001c25d832d02720ecc00e800f0276071c008800901f6311c08980b10842037c0ad4011800e0cb425d8139001e0f241e581c7003a3c9c78580111dee138474680631d9500460118e068013001406e8007065a12ec09c800f07920f2c0e3813b003a01f400480110202055c0c3808d02b2028c05a8fe106920322008c007065a12ec00781c700060aa400280dd000e12ec007813b0022039c01f80f5027e02d42108d3a8023042c0c08004801f007400384bb000a00440a581cb001e03ec0898e730161003e02e8005000e0074008807d0976052c07c8e4501de02840018177001d))) (q (q (ReplayFast.packedGroup 3 0xda40848009001640a418182f500ba0014685801302fe05f40cf804c8027001c02e802d001a030401e843306c2358c00a80f31bd2059c1b481091dc60fdc004800b20520bd47728035015e006400980bb08923abc16a809f0d6201bc0448129020a3842009c00701720054794801708660d8407983f70b863784098902906063b9401a8ee3201211fc009815f02a9006629a80a506b6047c090884a8027345c2d690668017001c0798ee51bd20fdc01a8ee3000a095416d85d70ac2026c010800b02aa345c6a58d5102d2372c284400b80ba05fc0c1817d110a243409088fe801301740038005122e0afc0bf818302fa) (ReplayFast.packedGroup 2 0xbd421c903900ba342c00381931e3e02f448b804c8003000c0038369086600f400280f31ac60424000807301c603fc002815d01c60174004817d18920354154886b0082218a000c0a1000e0da46b18109086603cc01e800900160004042839d0885002e003800d018200f421983611ac600540798de902ce)) (q (ReplayFast.packedGroup 1 0x11c003803500021694227851700ba1c2435c86b70832343426c818900ca034403a40038022001c01e80030215002600f800680070284000800f2132) (ReplayFast.packedGroup 0 0x24002800300be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22505 : (runProg 6 (evenMask 217) (s22505,get4 s22505 0) p22505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h70 h72 h80 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u88 := (R u104 (R u72 (R u70 Z395 70) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u70 Z1935 70) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s22505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4608 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1384 91),Z6552,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R (R Z7500 u21 21) u85 85),Z2392,Z2392⟩,Z3271⟩,⟨⟨Z472,Z5080,Z472,Z472⟩,⟨Z1546,(R (R Z6819 u68 68) u88 88),Z1546,Z1546⟩,⟨Z2636,(R Z7654 u88 88),Z2636,Z2636⟩,Z3488⟩,⟨⟨(R u16 Z733 16),(R Z5369 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u108 Z1846 108),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2843,Z3814⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5785 u120 120),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z2222,Z7248,Z2222,Z2222⟩,(R u108 Z3097 108),(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4676,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1421 91),(R (R (R Z6736 u68 68) u71 71) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u16 Z2439 16),Z7533,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3290⟩,⟨⟨Z511,Z5148,Z511,Z511⟩,⟨(R u91 Z1597 91),(R Z6850 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2658 52),Z7735,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3574⟩,⟨⟨(R u16 Z793 16),Z5420,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 Z1971 37),(R Z7131 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2924 57),Z3873⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z5974 u68 68),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2266 108),Z7285,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3158,Z4380⟩⟩,⟨⟨⟨Z88,Z4907,Z88,Z88⟩,⟨(R Z1499 u85 85),(R Z6762 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2519 121),(R (R (R Z7577 u21 21) u85 85) u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3326⟩,⟨⟨Z621,Z5175,Z621,Z621⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7039 u71 71),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),Z7785,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3645⟩,⟨⟨Z906,Z5596,Z906,Z906⟩,⟨(R u121 Z2102 121),Z7177,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2947 57),(R Z4108 u120 120)⟩,⟨⟨(R Z1226 u8 8),(R Z6158 u71 71),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2311 101),(R (R Z7330 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3195,Z4464⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z5041,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1526,(R Z6796 u68 68),Z1526,Z1526⟩,⟨Z2586,(R (R Z7620 u21 21) u85 85),Z2586,Z2586⟩,Z3413⟩,⟨⟨(R u16 Z687 16),Z5215,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1765,(R Z7062 u71 71),Z1765,Z1765⟩,(R (R Z2800 u102 102) u120 120),Z3743⟩,⟨⟨(R u27 Z954 27),Z5737,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z2156 108),(R (R (R Z7215 u21 21) u85 85) u88 88),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2979 121),Z4220⟩,⟨⟨Z1347,Z6390,Z1347,Z1347⟩,⟨(R Z2354 u38 38),Z7364,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3211,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4624,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1389 91),Z6564,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,(R Z7507 u88 88),Z2406,Z2406⟩,Z3275⟩,⟨⟨Z481,(R Z5084 u120 120),Z481,Z481⟩,⟨(R u27 Z1564 27),(R (R Z6826 u68 68) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2645 u116 116),(R Z7673 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3495⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5379,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u37 Z1881 37),(R (R (R Z7106 u21 21) u71 71) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2858,Z3823⟩,⟨⟨Z1095,(R Z5848 u120 120),Z1095,Z1095⟩,⟨(R u108 Z2253 108),Z7255,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3112 57),Z4315⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1425 91),(R (R Z6742 u68 68) u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2462 108),Z7555,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3296⟩,⟨⟨(R u91 Z544 91),Z5154,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u16 Z1620 16),(R Z6855 u68 68),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2662 52),Z7740,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3596⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5443,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7136 u71 71),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2932 121),Z3878⟩,⟨⟨Z1202,(R Z5990 u68 68),Z1202,Z1202⟩,⟨(R u108 Z2270 108),Z7292,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3174,(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4917 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1503,(R (R Z6767 u68 68) u88 88),Z1503,Z1503⟩,⟨Z2541,(R (R Z7585 u21 21) u85 85),Z2541,Z2541⟩,Z3352⟩,⟨⟨(R Z666 u69 69),Z5180,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7043 u71 71),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2764,Z7795,Z2764,Z2764⟩,Z3663⟩,⟨⟨Z922,Z5606,Z922,Z922⟩,⟨Z2135,Z7185,Z2135,Z2135⟩,(R u57 Z2951 57),Z4140⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6192,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),(R Z7337 u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3199,Z4488⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5060,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1531,(R Z6803 u68 68),Z1531,Z1531⟩,⟨(R Z2590 u116 116),(R (R Z7625 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3433⟩,⟨⟨Z704,Z5261,Z704,Z704⟩,⟨Z1791,(R (R Z7083 u71 71) u88 88),Z1791,Z1791⟩,(R (R Z2805 u102 102) u120 120),Z3749⟩,⟨⟨(R u91 Z971 91),Z5751,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2162,(R (R Z7224 u21 21) u85 85),Z2162,Z2162⟩,(R u57 (R u27 Z3003 27) 57),(R Z4240 u120 120)⟩,⟨⟨Z1354,(R Z6454 u88 88),Z1354,Z1354⟩,⟨Z2368,Z7383,Z2368,Z2368⟩,Z3245,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1393 91),Z6678,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,Z7513,Z2429,Z2429⟩,Z3279⟩,⟨⟨Z497,Z5116,Z497,Z497⟩,⟨(R u91 Z1580 91),(R Z6833 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2650 52),(R Z7680 u88 88),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3550⟩,⟨⟨(R u16 Z778 16),Z5401,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1895 101),(R (R Z7113 u71 71) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u52 Z2864 52),Z3835⟩,⟨⟨Z1113,Z5852,Z1113,Z1113⟩,⟨(R u108 Z2258 108),Z7262,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3137 121),Z4336⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1429 91),(R Z6750 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2469 104),Z7565,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3303⟩,⟨⟨Z565,(R Z5161 u120 120),Z565,Z565⟩,⟨(R u16 Z1626 16),(R Z6873 u68 68),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2666 52),Z7758,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3632⟩,⟨⟨(R u65 Z866 65),Z5472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1996 101),(R Z7144 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2938 121),Z4052⟩,⟨⟨Z1210,(R Z6012 u68 68),Z1210,Z1210⟩,⟨(R u108 Z2275 108),Z7315,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3182,Z4424⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4947,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1509,(R Z6773 u68 68),Z1509,Z1509⟩,⟨(R u52 Z2554 52),(R (R Z7592 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3359⟩,⟨⟨Z671,(R Z5187 u120 120),Z671,Z671⟩,⟨(R Z1733 u38 38),(R Z7050 u71 71),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2774 u38 38),Z7836,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3707⟩,⟨⟨Z931,Z5710,Z931,Z931⟩,⟨(R Z2143 u44 44),(R Z7203 u88 88),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z2955 57),Z4164⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6210,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2332,Z7343,Z2332,Z2332⟩,Z3203,Z4512⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5067,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1538,(R (R (R Z6807 u21 21) u68 68) u85 85),Z1538,Z1538⟩,⟨Z2594,(R (R Z7632 u21 21) u85 85),Z2594,Z2594⟩,Z3446⟩,⟨⟨(R u70 Z714 70),(R Z5273 u120 120),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1814,(R Z7089 u71 71),Z1814,Z1814⟩,Z2813,Z3756⟩,⟨⟨(R u91 Z980 91),Z5774,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2188,(R Z7229 u88 88),Z2188,Z2188⟩,(R u121 (R u91 Z3029 91) 121),Z4264⟩,⟨⟨Z1358,(R Z6476 u88 88),Z1358,Z1358⟩,⟨(R Z2377 u102 102),Z7389,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3260,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4660 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1398 27),(R (R Z6731 u68 68) u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2433,Z7526,Z2433,Z2433⟩,Z3283⟩,⟨⟨Z507,Z5139,Z507,Z507⟩,⟨(R u91 Z1590 91),(R Z6843 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2654 52),Z7695,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3566⟩,⟨⟨(R u16 Z784 16),(R Z5408 u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1901 101),(R Z7119 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u52 Z2872 52),Z3861⟩,⟨⟨(R u70 Z1141 70),(R Z5863 u120 120),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u108 Z2262 108),Z7280,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3144 121),Z4360⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4724,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1494 u85 85),(R Z6754 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R (R Z7572 u21 21) u85 85) u88 88),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u108 Z595 108),Z5169,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1655 u80 80),(R Z6881 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 Z2703 37),Z7767,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3639⟩,⟨⟨Z898,Z5550,Z898,Z898⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R Z7164 u71 71),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,(R u121 Z2942 121),Z4088⟩,⟨⟨Z1219,(R (R (R Z6120 u21 21) u71 71) u85 85),Z1219,Z1219⟩,⟨(R u37 Z2291 37),(R (R Z7322 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3188,Z4448⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4980,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1513,(R Z6778 u68 68),Z1513,Z1513⟩,⟨Z2574,(R (R Z7602 u21 21) u85 85),Z2574,Z2574⟩,Z3386⟩,⟨⟨Z677,Z5202,Z677,Z677⟩,⟨(R Z1737 u38 38),(R (R (R Z7055 u21 21) u71 71) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2779 u38 38),Z7847,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3716⟩,⟨⟨Z935,Z5733,Z935,Z935⟩,⟨Z2148,Z7210,Z2148,Z2148⟩,(R u121 Z2975 121),Z4188⟩,⟨⟨Z1329,Z6274,Z1329,Z1329⟩,⟨Z2348,Z7357,Z2348,Z2348⟩,Z3207,Z4528⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5074,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1542,(R (R (R Z6813 u21 21) u68 68) u85 85),Z1542,Z1542⟩,⟨(R u52 Z2601 52),(R Z7647 u88 88),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3470⟩,⟨⟨(R Z720 u80 80),Z5316,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1822,(R (R (R (R Z7095 u21 21) u71 71) u85 85) u88 88),Z1822,Z1822⟩,Z2827,Z3799⟩,⟨⟨(R u52 Z1002 52),(R Z5779 u120 120),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z2198 108),(R Z7236 u88 88),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3052,Z4284⟩,⟨⟨(R u91 Z1380 91),Z6533,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R Z7492 u21 21) u85 85),Z2382,Z2382⟩,Z3267,Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4612,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1385 91),Z6558,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2398,(R Z7502 u88 88),Z2398,Z2398⟩,Z3272⟩,⟨⟨Z475,Z5081,Z475,Z475⟩,⟨Z1549,(R (R Z6820 u68 68) u88 88),Z1549,Z1549⟩,⟨(R Z2641 u116 116),(R Z7655 u88 88),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3489⟩,⟨⟨Z739,Z5376,Z739,Z739⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R Z2853 u120 120),Z3816⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z5788,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2250 108),Z7251,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3100 u116 116),Z4304⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4680 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1422 91),(R (R Z6737 u68 68) u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2445 16),Z7534,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3291⟩,⟨⟨(R u27 Z518 27),Z5150,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1598 91),(R Z6851 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2659 52),Z7736,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3579⟩,⟨⟨(R u16 Z796 16),Z5431,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 Z1972 37),(R Z7132 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2929 57),Z3874⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z5976 u68 68),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2267 108),Z7286,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3160,Z4388⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4908,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1500,(R Z6763 u68 68),Z1500,Z1500⟩,⟨(R u121 Z2525 121),(R (R Z7578 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3339⟩,⟨⟨Z640,Z5176,Z640,Z640⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7040 u21 21) u71 71) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),Z7786,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3649⟩,⟨⟨Z909,Z5598,Z909,Z909⟩,⟨(R u121 Z2106 121),Z7178,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2948 57),Z4112⟩,⟨⟨(R Z1227 u8 8),(R Z6160 u71 71),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2313 101),(R (R Z7331 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3196,Z4468⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z5057,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1527,(R Z6797 u68 68),Z1527,Z1527⟩,⟨Z2587,(R (R Z7621 u21 21) u85 85),Z2587,Z2587⟩,Z3415⟩,⟨⟨Z690,Z5216,Z690,Z690⟩,⟨Z1773,(R Z7065 u71 71),Z1773,Z1773⟩,(R (R Z2802 u102 102) u120 120),Z3745⟩,⟨⟨(R u91 Z964 91),(R Z5747 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z2157 108),(R (R Z7217 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2980 121),Z4224⟩,⟨⟨Z1350,(R (R (R Z6402 u21 21) u85 85) u88 88),Z1350,Z1350⟩,⟨(R Z2355 u38 38),Z7365,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3219,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4628,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1390 91),Z6598,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,(R Z7509 u88 88),Z2418,Z2418⟩,Z3276⟩,⟨⟨Z482,Z5085,Z482,Z482⟩,⟨(R u27 Z1565 27),(R (R Z6827 u68 68) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2646,(R Z7675 u88 88),Z2646,Z2646⟩,Z3545⟩,⟨⟨(R Z773 u80 80),Z5381,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1885 37),(R (R Z7108 u71 71) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2860 52),Z3824⟩,⟨⟨Z1106,(R Z5849 u120 120),Z1106,Z1106⟩,⟨(R u108 Z2255 108),Z7256,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3118 57),Z4320⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4696 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1426 91),(R (R Z6743 u68 68) u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2463 104),Z7558,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3297⟩,⟨⟨(R u91 Z554 91),Z5155,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1621,(R Z6869 u68 68),Z1621,Z1621⟩,⟨(R u52 Z2663 52),Z7754,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3599⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5452,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z7139 u71 71),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2933 121),Z3879⟩,⟨⟨Z1203,(R Z6006 u68 68),Z1203,Z1203⟩,⟨(R u108 Z2271 108),(R Z7308 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3178,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4926,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1504,(R Z6768 u68 68),Z1504,Z1504⟩,⟨Z2548,(R (R Z7587 u21 21) u85 85),Z2548,Z2548⟩,Z3353⟩,⟨⟨(R Z668 u69 69),Z5181,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7044 u71 71),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2766,Z7796,Z2766,Z2766⟩,Z3665⟩,⟨⟨Z924,Z5616,Z924,Z924⟩,⟨(R Z2138 u44 44),Z7186,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2952 57),Z4144⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6194,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R Z7338 u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3200,Z4496⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5062,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1533,(R Z6804 u68 68),Z1533,Z1533⟩,⟨(R Z2591 u116 116),(R (R Z7626 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3441⟩,⟨⟨(R u70 Z705 70),(R Z5264 u120 120),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1801,(R Z7084 u71 71),Z1801,Z1801⟩,Z2806,Z3750⟩,⟨⟨(R u91 Z973 91),Z5760,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2168,(R (R Z7225 u21 21) u85 85),Z2168,Z2168⟩,(R u57 (R u27 Z3012 27) 57),Z4244⟩,⟨⟨Z1355,(R Z6456 u88 88),Z1355,Z1355⟩,⟨Z2371,Z7385,Z2371,Z2371⟩,Z3257,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4648,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1395 27),Z6680,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2430,Z7520,Z2430,Z2430⟩,Z3280⟩,⟨⟨Z499,Z5120,Z499,Z499⟩,⟨(R u91 Z1584 91),(R Z6837 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2651 52),(R Z7685 u88 88),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3551⟩,⟨⟨(R u16 Z780 16),Z5403,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1896 101),(R (R Z7115 u71 71) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u52 Z2866 52),Z3841⟩,⟨⟨(R u70 Z1138 70),(R Z5853 u120 120),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u108 Z2259 108),Z7263,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3138 121),Z4348⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4712 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1430 91),(R (R (R Z6751 u21 21) u68 68) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R (R Z7567 u21 21) u85 85) u88 88),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3306⟩,⟨⟨(R u16 Z570 16),Z5162,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1645,(R Z6875 u68 68),Z1645,Z1645⟩,⟨(R u52 Z2667 52),Z7761,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3633⟩,⟨⟨Z883,Z5535,Z883,Z883⟩,⟨(R u101 Z1998 101),(R Z7158 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2939 121),Z4060⟩,⟨⟨Z1212,(R Z6102 u71 71),Z1212,Z1212⟩,⟨Z2276,Z7317,Z2276,Z2276⟩,Z3183,Z4428⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4948 u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1510,(R Z6774 u68 68),Z1510,Z1510⟩,⟨(R u52 Z2557 52),(R (R Z7594 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3382⟩,⟨⟨(R u16 Z672 16),Z5190,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1734 u38 38),(R Z7051 u71 71),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2776 u38 38),Z7840,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3708⟩,⟨⟨Z932,(R Z5713 u120 120),Z932,Z932⟩,⟨(R u108 Z2144 108),Z7205,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2956 57),(R Z4176 u120 120)⟩,⟨⟨Z1307,Z6214,Z1307,Z1307⟩,⟨Z2341,Z7351,Z2341,Z2341⟩,Z3204,Z4516⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z5069 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1539,(R (R (R Z6808 u21 21) u68 68) u85 85),Z1539,Z1539⟩,⟨(R u52 Z2595 52),(R Z7633 u88 88),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3447⟩,⟨⟨(R u70 Z715 70),Z5276,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1817,(R Z7090 u71 71),Z1817,Z1817⟩,Z2815,Z3757⟩,⟨⟨(R u91 Z982 91),(R Z5775 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2193 u44 44),(R Z7232 u88 88),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4272⟩,⟨⟨(R u27 Z1377 27),Z6494,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2379 u102 102),Z7390,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3264,Z4585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4664,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1399 27),(R (R Z6732 u68 68) u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,Z7528,Z2434,Z2434⟩,Z3284⟩,⟨⟨Z508,Z5141,Z508,Z508⟩,⟨(R u91 Z1591 91),(R Z6845 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2655 52),Z7696,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3569⟩,⟨⟨(R u16 Z787 16),Z5409,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z7122 u71 71),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,Z2874,Z3863⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z5865 u120 120),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u108 Z2263 108),Z7281,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3149 121),Z4364⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4728,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1495 u85 85),(R Z6755 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),(R (R (R Z7573 u21 21) u85 85) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u108 Z607 108),Z5171,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6882 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u101 Z2729 101),Z7768,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3641⟩,⟨⟨Z901,(R Z5568 u120 120),Z901,Z901⟩,⟨(R u57 Z2067 57),(R Z7171 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2943 121),Z4096⟩,⟨⟨(R Z1222 u8 8),(R (R Z6124 u71 71) u88 88),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2304 101),(R (R Z7323 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3192,Z4452⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5003,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1515,(R (R (R Z6793 u21 21) u68 68) u85 85),Z1515,Z1515⟩,⟨Z2577,(R (R Z7603 u21 21) u85 85),Z2577,Z2577⟩,Z3388⟩,⟨⟨Z678,(R Z5204 u120 120),Z678,Z678⟩,⟨(R Z1760 u102 102),(R (R Z7056 u71 71) u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2784,Z7848,Z2784,Z2784⟩,Z3718⟩,⟨⟨Z936,(R Z5734 u120 120),Z936,Z936⟩,⟨Z2150,Z7212,Z2150,Z2150⟩,(R u121 Z2976 121),Z4192⟩,⟨⟨Z1330,Z6362,Z1330,Z1330⟩,⟨(R Z2350 u38 38),Z7359,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3208,Z4532⟩⟩,⟨⟨⟨Z455,Z5077,Z455,Z455⟩,⟨Z1543,(R (R (R Z6815 u21 21) u68 68) u85 85),Z1543,Z1543⟩,⟨(R u52 Z2604 52),(R Z7649 u88 88),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3471⟩,⟨⟨Z724,Z5321,Z724,Z724⟩,⟨(R u52 Z1828 52),(R (R (R Z7096 u21 21) u71 71) u85 85),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2829,Z3810⟩,⟨⟨(R u52 Z1005 52),Z5780,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z2200 108),Z7238,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R Z3075 u44 44),Z4288⟩,⟨⟨(R u91 Z1381 91),Z6536,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2385,(R (R Z7495 u21 21) u85 85),Z2385,Z2385⟩,Z3268,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1387 91),Z6561,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,(R Z7503 u88 88),Z2401,Z2401⟩,Z3273⟩,⟨⟨Z478,Z5082,Z478,Z478⟩,⟨Z1552,(R (R Z6823 u68 68) u88 88),Z1552,Z1552⟩,⟨(R Z2642 u116 116),(R Z7657 u88 88),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3491⟩,⟨⟨Z766,Z5377,Z766,Z766⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R Z2855 u120 120),Z3817⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),(R Z5839 u120 120),(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2251 108),Z7252,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3105,Z4308⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1423 91),(R (R Z6738 u68 68) u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2451 16),Z7536,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3293⟩,⟨⟨(R u27 Z522 27),Z5151,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1606,(R Z6853 u68 68),Z1606,Z1606⟩,⟨(R u52 Z2660 52),Z7738,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3589⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5432,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 Z1973 37),(R Z7134 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2930 121),Z3875⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z5986 u68 68),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2268 108),Z7290,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3172,Z4395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4910,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1501,(R Z6765 u68 68),Z1501,Z1501⟩,⟨(R u121 Z2529 121),(R (R Z7579 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩,⟨⟨Z647,Z5177,Z647,Z647⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7041 u71 71) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2748 u85 85),Z7789,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3651⟩,⟨⟨Z914,Z5599,Z914,Z914⟩,⟨Z2112,Z7179,Z2112,Z2112⟩,(R u57 Z2949 57),Z4116⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6166 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),(R Z7333 u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3197,Z4472⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z5058,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1528,(R Z6800 u68 68),Z1528,Z1528⟩,⟨(R Z2588 u116 116),(R (R Z7622 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3417⟩,⟨⟨(R u70 Z702 70),Z5224,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1787,(R Z7066 u71 71),Z1787,Z1787⟩,(R (R Z2803 u102 102) u120 120),Z3746⟩,⟨⟨(R u91 Z967 91),(R Z5748 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2158 108),(R (R Z7221 u21 21) u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2981 121),Z4227⟩,⟨⟨Z1351,(R (R Z6410 u21 21) u85 85),Z1351,Z1351⟩,⟨Z2365,Z7367,Z2365,Z2365⟩,Z3239,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z1391 91),Z6600,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,(R Z7510 u88 88),Z2420,Z2420⟩,Z3277⟩,⟨⟨Z485,Z5086,Z485,Z485⟩,⟨(R u27 Z1566 27),(R Z6829 u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2648 52),(R Z7676 u88 88),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3546⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z5397,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7109 u71 71) u88 88),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2861,Z3825⟩,⟨⟨Z1108,Z5850,Z1108,Z1108⟩,⟨(R u108 Z2256 108),Z7259,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3132 121),Z4324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4700,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1427 91),(R (R Z6746 u68 68) u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7559,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3300⟩,⟨⟨(R u91 Z555 91),Z5156,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u16 Z1622 16),(R Z6871 u68 68),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2664 52),Z7756,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3613⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5454,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z7140 u71 71),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2934 121),Z3881⟩,⟨⟨Z1206,(R Z6008 u68 68),Z1206,Z1206⟩,⟨(R u108 Z2272 108),Z7310,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3180,Z4416⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4930,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1505,(R Z6769 u68 68),Z1505,Z1505⟩,⟨(R u52 Z2552 52),(R (R Z7588 u21 21) u85 85),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3355⟩,⟨⟨(R Z669 u69 69),(R Z5183 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1712,(R Z7047 u71 71),Z1712,Z1712⟩,⟨Z2768,Z7834,Z2768,Z2768⟩,Z3666⟩,⟨⟨Z927,Z5661,Z927,Z927⟩,⟨(R Z2140 u44 44),Z7187,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2953 57),Z4148⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6196,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,(R Z7340 u88 88),Z2325,Z2325⟩,Z3201,(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5065,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1535,(R Z6805 u68 68),Z1535,Z1535⟩,⟨Z2592,(R (R Z7630 u21 21) u85 85),Z2592,Z2592⟩,Z3443⟩,⟨⟨(R u70 Z706 70),Z5267,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1812,(R Z7085 u71 71),Z1812,Z1812⟩,Z2808,Z3752⟩,⟨⟨(R u91 Z977 91),Z5767,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2170,(R (R Z7226 u21 21) u85 85),Z2170,Z2170⟩,(R u57 (R u27 Z3014 27) 57),Z4248⟩,⟨⟨Z1356,(R Z6460 u88 88),Z1356,Z1356⟩,⟨Z2374,Z7386,Z2374,Z2374⟩,Z3258,(R Z4576 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1396 27),Z6686,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2431,Z7522,Z2431,Z2431⟩,Z3281⟩,⟨⟨Z501,Z5131,Z501,Z501⟩,⟨(R u91 Z1585 91),(R Z6839 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2652 52),Z7688,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3563⟩,⟨⟨(R u16 Z781 16),(R Z5404 u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 Z1898 101),(R (R Z7116 u71 71) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2868,Z3854⟩,⟨⟨Z1139,Z5854,Z1139,Z1139⟩,⟨(R u108 Z2260 108),Z7264,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3142 121),Z4352⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4716 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1469 u21 21),(R (R Z6752 u68 68) u88 88),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2473 108),(R (R (R Z7568 u21 21) u85 85) u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3309⟩,⟨⟨(R u16 Z576 16),Z5165,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6876 u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u52 Z2670 52),Z7762,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3635⟩,⟨⟨Z894,(R Z5538 u120 120),Z894,Z894⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z7161 u71 71),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,(R u121 Z2940 121),Z4072⟩,⟨⟨Z1214,(R Z6106 u71 71),Z1214,Z1214⟩,⟨(R u37 Z2278 37),Z7318,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3184,Z4436⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4949,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1511,(R Z6776 u68 68),Z1511,Z1511⟩,⟨Z2560,(R (R Z7595 u21 21) u85 85),Z2560,Z2560⟩,Z3384⟩,⟨⟨(R u16 Z674 16),Z5194,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1735 u38 38),(R Z7052 u71 71),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2777 u38 38),Z7841,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3713⟩,⟨⟨Z933,Z5716,Z933,Z933⟩,⟨(R u108 Z2145 108),Z7206,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2973 121),Z4180⟩,⟨⟨Z1319,(R Z6248 u88 88),Z1319,Z1319⟩,⟨Z2342,Z7353,Z2342,Z2342⟩,Z3205,Z4520⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5070,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1540,(R (R (R Z6809 u21 21) u68 68) u85 85),Z1540,Z1540⟩,⟨(R u52 Z2597 52),(R Z7643 u88 88),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3449⟩,⟨⟨Z716,(R Z5294 u120 120),Z716,Z716⟩,⟨Z1818,(R Z7092 u71 71),Z1818,Z1818⟩,Z2821,Z3762⟩,⟨⟨Z989,Z5776,Z989,Z989⟩,⟨(R Z2194 u44 44),(R Z7233 u88 88),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4276⟩,⟨⟨(R u91 Z1378 91),Z6496,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2380 u102 102),Z7391,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3265,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1400 27),(R (R Z6734 u68 68) u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z7529,Z2435,Z2435⟩,Z3288⟩,⟨⟨Z509,Z5142,Z509,Z509⟩,⟨(R u91 Z1592 91),(R Z6846 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2656 52),Z7699,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3570⟩,⟨⟨(R u16 Z789 16),(R Z5412 u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 Z1969 37),(R Z7126 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u52 Z2877 52),Z3866⟩,⟨⟨Z1148,(R Z5870 u120 120),Z1148,Z1148⟩,⟨(R u108 Z2264 108),Z7282,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3150 121),Z4368⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1496,(R Z6758 u68 68),Z1496,Z1496⟩,⟨(R u57 Z2493 57),(R (R (R Z7575 u21 21) u85 85) u88 88),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5172,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6883 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u101 Z2732 101),Z7782,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3642⟩,⟨⟨Z904,(R Z5577 u120 120),Z904,Z904⟩,⟨(R u121 Z2093 121),Z7174,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2945 121),Z4100⟩,⟨⟨(R Z1224 u8 8),(R Z6146 u71 71),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2307 101),(R (R Z7327 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3193,(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5005,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1518,(R (R Z6794 u68 68) u88 88),Z1518,Z1518⟩,⟨Z2584,(R (R Z7604 u21 21) u85 85),Z2584,Z2584⟩,Z3390⟩,⟨⟨(R u16 Z683 16),Z5208,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1761 u102 102),(R Z7057 u71 71),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2788,Z7852,Z2788,Z2788⟩,Z3724⟩,⟨⟨(R u27 Z941 27),Z5735,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2154 108),Z7213,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2977 121),Z4199⟩,⟨⟨Z1331,Z6380,Z1331,Z1331⟩,⟨(R Z2351 u38 38),Z7360,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3209,Z4536⟩⟩,⟨⟨⟨Z459,Z5078,Z459,Z459⟩,⟨Z1544,(R (R (R Z6816 u21 21) u68 68) u85 85),Z1544,Z1544⟩,⟨Z2632,(R Z7650 u88 88),Z2632,Z2632⟩,Z3472⟩,⟨⟨(R u16 Z726 16),Z5366,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u52 Z1834 52),(R (R (R Z7097 u21 21) u71 71) u85 85),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2830,Z3811⟩,⟨⟨(R u52 Z1008 52),Z5782,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z2201 108),Z7242,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u108 Z3090 108),Z4292⟩,⟨⟨(R u91 Z1382 91),Z6545,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R (R Z7496 u21 21) u85 85),Z2388,Z2388⟩,Z3269,Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1388 91),Z6562,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,(R Z7506 u88 88),Z2404,Z2404⟩,Z3274⟩,⟨⟨Z480,Z5083,Z480,Z480⟩,⟨(R u27 Z1554 27),(R (R Z6824 u68 68) u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2644 u116 116),(R Z7658 u88 88),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3493⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z5378 u120 120),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u37 Z1879 37),(R (R (R Z7105 u21 21) u71 71) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2856 u120 120),Z3818⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),(R Z5847 u120 120),(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2252 108),Z7254,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3110 57),Z4312⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4688,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1424 91),(R (R Z6739 u68 68) u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2456 u40 40) u44 44),Z7554,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3294⟩,⟨⟨(R u27 Z531 27),Z5152,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u16 Z1614 16),(R Z6854 u68 68),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u52 Z2661 52),Z7739,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3591⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5441,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 Z1974 37),(R Z7135 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2931 121),Z3876⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5988 u68 68),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u108 Z2269 108),Z7291,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3173,Z4404⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4914,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1502,(R (R (R Z6766 u21 21) u68 68) u85 85),Z1502,Z1502⟩,⟨Z2537,(R (R Z7583 u21 21) u85 85),Z2537,Z2537⟩,Z3351⟩,⟨⟨(R Z665 u69 69),(R Z5179 u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7042 u71 71),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,Z7794,Z2753,Z2753⟩,Z3661⟩,⟨⟨Z920,Z5601,Z920,Z920⟩,⟨Z2117,Z7183,Z2117,Z2117⟩,(R u57 Z2950 57),Z4120⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6188 u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),(R Z7334 u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3198,Z4480⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5059,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1529,(R Z6801 u68 68),Z1529,Z1529⟩,⟨(R Z2589 u116 116),(R (R Z7624 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3432⟩,⟨⟨Z703,(R Z5231 u120 120),Z703,Z703⟩,⟨Z1788,(R (R (R Z7082 u21 21) u71 71) u85 85),Z1788,Z1788⟩,(R Z2804 u102 102),Z3747⟩,⟨⟨(R u91 Z970 91),(R Z5749 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z2159 108),(R (R Z7222 u21 21) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2982 121),Z4228⟩,⟨⟨Z1353,(R (R Z6442 u21 21) u85 85),Z1353,Z1353⟩,⟨Z2367,Z7369,Z2367,Z2367⟩,Z3240,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4636 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1392 91),Z6654,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,Z7512,Z2427,Z2427⟩,Z3278⟩,⟨⟨Z488,Z5104,Z488,Z488⟩,⟨(R u27 Z1570 27),(R Z6830 u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2649 52),(R Z7679 u88 88),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3547⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z5399 u120 120),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u101 Z1894 101),(R (R Z7112 u71 71) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2863,Z3833⟩,⟨⟨Z1110,Z5851,Z1110,Z1110⟩,⟨(R u108 Z2257 108),Z7260,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3136 121),Z4328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1428 91),(R (R Z6747 u68 68) u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2467 108),Z7560,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3302⟩,⟨⟨(R u91 Z557 91),Z5159,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u16 Z1623 16),(R Z6872 u68 68),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2665 52),Z7757,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3620⟩,⟨⟨(R u1 Z833 1),Z5462,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 Z1995 101),(R Z7142 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2935 121),Z3891⟩,⟨⟨Z1208,(R Z6010 u68 68),Z1208,Z1208⟩,⟨(R u108 Z2274 108),Z7311,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3181,Z4420⟩⟩,⟨⟨⟨Z161,Z4945,Z161,Z161⟩,⟨Z1507,(R Z6770 u68 68),Z1507,Z1507⟩,⟨(R u52 Z2553 52),(R (R Z7591 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3357⟩,⟨⟨(R Z670 u69 69),Z5184,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1726,(R Z7048 u71 71),Z1726,Z1726⟩,⟨Z2771,Z7835,Z2771,Z2771⟩,Z3670⟩,⟨⟨Z930,Z5671,Z930,Z930⟩,⟨(R Z2141 u44 44),(R (R Z7202 u21 21) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z2954 57),Z4156⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6198,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R Z7341 u88 88),Z2329,Z2329⟩,Z3202,Z4504⟩⟩,⟨⟨⟨Z406,Z5066,Z406,Z406⟩,⟨Z1537,(R (R (R (R Z6806 u21 21) u68 68) u85 85) u88 88),Z1537,Z1537⟩,⟨(R Z2593 u116 116),(R (R Z7631 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3445⟩,⟨⟨Z707,Z5270,Z707,Z707⟩,⟨Z1813,(R Z7086 u71 71),Z1813,Z1813⟩,Z2811,Z3754⟩,⟨⟨(R u91 Z979 91),Z5773,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2181,(R Z7228 u88 88),Z2181,Z2181⟩,(R u57 (R u27 Z3015 27) 57),Z4252⟩,⟨⟨Z1357,(R Z6472 u88 88),Z1357,Z1357⟩,⟨(R Z2376 u102 102),Z7387,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3259,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1397 27),Z6688,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2432,Z7525,Z2432,Z2432⟩,Z3282⟩,⟨⟨Z506,Z5138,Z506,Z506⟩,⟨(R u91 Z1586 91),(R Z6842 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2653 52),Z7691,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3564⟩,⟨⟨(R u16 Z783 16),Z5405,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1899 101),(R Z7118 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u52 Z2870 52),Z3859⟩,⟨⟨(R u70 Z1140 70),(R Z5857 u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u108 Z2261 108),Z7278,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3143 121),(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4720 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1483,(R Z6753 u68 68),Z1483,Z1483⟩,⟨(R u104 Z2475 104),(R (R (R Z7569 u21 21) u85 85) u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z589 u44 44),Z5166,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1654 u88 88),(R Z6877 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2700,Z7766,Z2700,Z2700⟩,Z3637⟩,⟨⟨Z896,Z5544,Z896,Z896⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z7162 u71 71),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,(R u121 Z2941 121),Z4080⟩,⟨⟨Z1216,(R (R (R Z6118 u21 21) u71 71) u85 85),Z1216,Z1216⟩,⟨(R u37 Z2285 37),(R (R (R Z7320 u21 21) u85 85) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3186,Z4444⟩⟩,⟨⟨⟨Z165,(R Z4962 u120 120),Z165,Z165⟩,⟨Z1512,(R Z6777 u68 68),Z1512,Z1512⟩,⟨Z2573,(R (R Z7596 u21 21) u85 85),Z2573,Z2573⟩,Z3385⟩,⟨⟨(R u16 Z675 16),Z5197,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1736,(R Z7054 u71 71),Z1736,Z1736⟩,⟨(R Z2778 u38 38),Z7846,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3715⟩,⟨⟨Z934,Z5732,Z934,Z934⟩,⟨(R u108 Z2147 108),Z7209,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2974 121),Z4184⟩,⟨⟨Z1324,Z6254,Z1324,Z1324⟩,⟨Z2345,Z7356,Z2345,Z2345⟩,Z3206,Z4524⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1541,(R (R (R Z6812 u21 21) u68 68) u85 85),Z1541,Z1541⟩,⟨(R u52 Z2600 52),(R Z7646 u88 88),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3469⟩,⟨⟨(R u70 Z717 70),Z5297,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u52 Z1821 52),(R Z7093 u71 71),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2824,Z3763⟩,⟨⟨Z1001,Z5778,Z1001,Z1001⟩,⟨(R u108 Z2197 108),(R Z7235 u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4280⟩,⟨⟨(R u91 Z1379 91),Z6528,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2381 u102 102),(R (R Z7491 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3266,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1403 27),(R (R (R (R Z6735 u21 21) u68 68) u71 71) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,Z7530,Z2438,Z2438⟩,Z3289⟩,⟨⟨Z510,Z5146,Z510,Z510⟩,⟨(R u91 Z1596 91),(R Z6847 u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2657 52),Z7703,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3572⟩,⟨⟨(R u16 Z790 16),(R Z5414 u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 Z1970 37),(R Z7128 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2915 57),Z3868⟩,⟨⟨Z1158,(R (R Z5958 u68 68) u71 71),Z1158,Z1158⟩,⟨(R u108 Z2265 108),Z7284,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3155,Z4379⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4904,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1498 u85 85),(R Z6759 u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),(R (R (R Z7576 u21 21) u85 85) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3316 u120 120)⟩,⟨⟨Z618,(R Z5174 u120 120),Z618,Z618⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7037 u71 71),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u101 Z2734 101),Z7784,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3644⟩,⟨⟨Z905,Z5587,Z905,Z905⟩,⟨(R u121 Z2096 121),(R Z7176 u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2946,Z4104⟩,⟨⟨(R Z1225 u8 8),(R Z6150 u71 71),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2310 101),(R (R Z7329 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3194,Z4460⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5020,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1519,(R Z6795 u68 68),Z1519,Z1519⟩,⟨Z2585,(R (R Z7618 u21 21) u85 85),Z2585,Z2585⟩,Z3412⟩,⟨⟨(R u16 Z684 16),Z5211,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R Z1763 u102 102),(R Z7058 u71 71),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2797,Z3742⟩,⟨⟨(R u27 Z945 27),Z5736,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z2155 108),Z7214,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2978 121),Z4204⟩,⟨⟨Z1345,Z6382,Z1345,Z1345⟩,⟨(R Z2353 u38 38),Z7361,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3210,(R Z4540 u120 120)⟩⟩,⟨⟨⟨Z471,Z5079,Z471,Z471⟩,⟨Z1545,(R (R (R Z6817 u21 21) u68 68) u85 85),Z1545,Z1545⟩,⟨Z2633,(R Z7651 u88 88),Z2633,Z2633⟩,Z3475⟩,⟨⟨(R u16 Z728 16),Z5367,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u104 Z1845 104),(R (R (R Z7098 u21 21) u71 71) u85 85),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2831,Z3813⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z5783 u120 120),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2214,Z7246,Z2214,Z2214⟩,(R u108 Z3094 108),Z4296⟩,⟨⟨(R u91 Z1383 91),Z6546,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R (R Z7499 u21 21) u85 85),Z2389,Z2389⟩,Z3270,Z4604⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22505 ok22505)
