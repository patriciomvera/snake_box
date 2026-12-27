import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s19129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862999537914772619308) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 127558247841886) (lf 99517413531813) (lf 99517413531813)) (lf 860231) (lf 8658067579)) (node (node (lf 1171471) (lf 12013600776) (lf 1171471) (lf 1171471)) (lf 11142328850567594819598) (lf 991257) (lf 3178761)) (node (node (lf 1253401) (lf 8560289124092278980616) (lf 1253401) (lf 1253401)) (lf 1515671) (lf 1892455) (lf 3539303)) (node (node (lf 34636696870927) (lf 122056126218266) (lf 34636696870927) (lf 34636696870927)) (lf 139100905906333) (lf 141303419363561) (lf 1117024658647875696))) (node (node (node (lf 1335443) (lf 9298167918430513791028) (lf 1335443) (lf 1335443)) (lf 15503581351) (lf 7449731143) (lf 141304358985919)) (node (node (lf 96767761850510) (lf 135800692539428) (lf 96767761850510) (lf 96767761850510)) (lf 62125695688749) (lf 140202833862871) (lf 3424537)) (node (node (lf 720660063086346376) (lf 8781541969884674048014) (lf 720660063086346376) (lf 720660063086346376)) (lf 12416622761) (lf 1908841) (lf 3473789)) (node (node (lf 122608365592719) (lf 130852622024736) (lf 122608365592719) (lf 122608365592719)) (lf 12819226783) (lf 2023635) (lf 8265096191712208519192))) (node (node (node (lf 1006706695) (lf 9298194946625347829824) (lf 1006706695) (lf 1006706695)) (lf 128105521160357) (lf 14295916693) (lf 70927023841345)) (node (node (lf 83418980732527781374738436) (lf 974928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855301943827497320616) (lf 53332689952801) (lf 3424567)) (node (node (lf 2214830107) (lf 87970862596116) (lf 2214830107) (lf 2214830107)) (lf 12819325083) (lf 1117020816129425576) (lf 1008892088102420508)) (node (node (lf 10625756967207516209176) (lf 999895880608383024) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 141300197744817) (lf 16712114389) (lf 9297933718055750565916))) (node (node (node (lf 2751668233) (lf 9298276029010826690656) (lf 2751668233) (lf 2751668233)) (lf 11678351522) (lf 5839167513) (lf 70926084087873)) (node (node (lf 7822230220957885309074) (lf 84671522357256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 93091568025198314593337380) (lf 6913040483) (lf 3260753)) (node (node (lf 499741) (lf 140747421515796) (lf 499741) (lf 499741)) (lf 68723839311925) (lf 140203773452463) (lf 837768496401563700)) (node (node (lf 2617548835) (lf 13288210502) (lf 2617548835) (lf 2617548835)) (lf 9445602264933327044768) (lf 113643749955258445950943288) (lf 9298167905236374257692)))) (node (node (node (node (lf 155655) (lf 8265006130714777223212) (lf 155655) (lf 155655)) (node (lf 8412526040113757855906) (lf 140753058660456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 663561) (lf 14020102025499227619388)) (node (node (lf 96217938927759) (lf 1112497969141694478) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 745499) (lf 3244301)) (node (node (lf 1677893641) (lf 140746616209416) (lf 1677893641) (lf 1677893641)) (lf 1466519) (lf 128108608643271) (lf 3359091)) (node (node (lf 105014166282395) (lf 90170691190816) (lf 105014166282395) (lf 105014166282395)) (lf 1564735) (lf 140753663541480) (lf 1144050654458658936))) (node (node (node (lf 1409359877) (lf 9298023806540972556346) (lf 1409359877) (lf 1409359877)) (lf 57727649128485) (lf 7449731087) (lf 140204578824415)) (node (node (lf 1812111379) (lf 135801497845808) (lf 1812111379) (lf 1812111379)) (lf 11216124826914795126824) (lf 139653010940118) (lf 3178785)) (node (node (lf 1269787) (lf 122055320911886) (lf 1269787) (lf 1269787)) (lf 12953526425) (lf 132506789404901) (lf 85771571191836)) (node (node (lf 8191210140627843104910) (lf 103365099356196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1581121) (lf 1859795) (lf 8855446045267516456984))) (node (node (node (lf 4764917767) (lf 9298276011418640646208) (lf 4764917767) (lf 4764917767)) (lf 128104984289417) (lf 6376054855) (lf 70927023743073)) (node (node (lf 86321931657363) (lf 5460875831733246869512) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827363070096) (lf 8657838161) (lf 3309885)) (node (node (lf 1946378261) (lf 792714903646765076) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 8255299691) (lf 1144000076923781148)) (node (node (lf 123705863954585) (lf 127555160834096) (lf 123705863954585) (lf 123705863954585)) (lf 141300197728441) (lf 16980549813) (lf 7084360458003596869660))) (node (node (node (lf 92919001325701) (lf 9372063014101892137072) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 991319) (lf 141303956119745)) (node (node (lf 2080579607) (lf 738665111048454152) (lf 2080579607) (lf 2080579607)) (lf 101716973625493) (lf 1876069) (lf 3178845)) (node (node (lf 103914654638229) (lf 7305649328194964455450) (lf 103914654638229) (lf 103914654638229)) (lf 33538661785629) (lf 1144046262788341934) (lf 864793392700719162)) (node (node (lf 15235063971) (lf 8781650087062056714310) (lf 15235063971) (lf 15235063971)) (lf 15302557828) (lf 9445854497302812360888) (lf 9298239962830412316700)))) (node (node (node (node (lf 548883) (lf 9298239971626505338924) (lf 548883) (lf 548883)) (lf 8412526040113757855876) (lf 876623) (lf 140754468946108)) (node (node (lf 95668115996815) (lf 891811142845382682) (lf 95668115996815) (lf 95668115996815)) (lf 16040452263) (lf 1567320846489042972) (lf 3162383)) (node (node (lf 88520954929301) (lf 87970459942926) (lf 88520954929301) (lf 88520954929301)) (lf 1368215) (lf 131407143526599) (lf 3408249)) (node (node (lf 105014166282383) (lf 891800692518862880) (lf 105014166282383) (lf 105014166282383)) (lf 4228341791) (lf 958563) (lf 8264843990133075312664))) (node (node (node (lf 2483200005) (lf 9150539929242110165056) (lf 2483200005) (lf 2483200005)) (lf 128104447402149) (lf 14295916691) (lf 9445881521099734106302)) (node (node (lf 14161191059) (lf 12617932860) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 1843297) (lf 3309861)) (node (node (lf 10404369013426501148690) (lf 140747018862606) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711622809) (lf 132506789404841) (lf 756688309945958424)) (node (node (lf 35736342749209) (lf 11006509092) (lf 35736342749209) (lf 35736342749209)) (lf 70922862567457) (lf 8121131109) (lf 8412471988117571960860))) (node (node (node (lf 13355786375) (lf 9150548947436481200212) (lf 13355786375) (lf 13355786375)) (lf 8560081976655523119240) (lf 122609976533143) (lf 70926889590881)) (node (node (lf 117110136283283) (lf 78074452492296) (lf 117110136283283) (lf 117110136283283)) (lf 1532083) (lf 6510223393) (lf 3440961)) (node (node (lf 33537319477269) (lf 108861583835156) (lf 33537319477269) (lf 33537319477269)) (lf 68723839311931) (lf 69826572574767) (lf 1080956279210246184)) (node (node (lf 123705863938201) (lf 999902477678149692) (lf 123705863938201) (lf 123705863938201)) (lf 106115288670369) (lf 1040503) (lf 8265006121918684200988))) (node (node (node (lf 756683911430455428) (lf 1112467182413004808) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094009381) (lf 8120967253) (lf 9482770506747171569856)) (node (node (lf 10268893319) (lf 96766150443016) (lf 10268893319) (lf 10268893319)) (lf 9002857885867424759972) (lf 1603345245998456868) (lf 3162463)) (node (node (lf 103364831715476) (lf 96767358402586) (lf 103364831715476) (lf 103364831715476)) (lf 95509714830349899516968988) (lf 62129856913457) (lf 1116998270368809024)) (node (node (lf 1351717) (lf 140750776959046) (lf 1351717) (lf 1351717)) (lf 15436792007) (lf 2056315) (lf 9372080982320913285148)))) (node (node (node (node (lf 1204357) (lf 8855274923874838855732) (lf 1204357) (lf 1204357)) (lf 11745435815) (lf 6376005711) (lf 70927023726687)) (node (node (lf 97317584773263) (lf 12013797408) (lf 97317584773263) (lf 97317584773263)) (lf 131403384938639) (lf 105785658228184424664186958) (lf 3326223)) (node (node (lf 101715631349909) (lf 846754800640425998) (lf 101715631349909) (lf 101715631349909)) (lf 4362543157) (lf 9076870068535266394278) (lf 3219847)) (node (node (lf 105014032031887) (lf 1153009474127659040) (lf 105014032031887) (lf 105014032031887)) (lf 12953575583) (lf 2007267) (lf 8264916047727113371672))) (node (node (node (lf 11074183301) (lf 9150593972437638709312) (lf 11074183301) (lf 11074183301)) (lf 101716705222821) (lf 696403) (lf 2105473)) (node (node (lf 1220629) (lf 16577511494) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 6510338081) (lf 3391797)) (node (node (lf 102265185861787) (lf 84672327663636) (lf 102265185861787) (lf 102265185861787)) (lf 105016045559963) (lf 136904835899561) (lf 774704907478728732)) (node (node (lf 10625612834976808796184) (lf 140748495257636) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115691421873) (lf 8389566517) (lf 6641602571436743295004))) (node (node (node (lf 13355901063) (lf 8855473100950141190230) (lf 13355901063) (lf 13355901063)) (lf 12550791341) (lf 1108007568553853078) (lf 70926889394241)) (node (node (lf 117108257235077) (lf 8191020976244990836744) (lf 117108257235077) (lf 117108257235077)) (lf 33538930286629) (lf 17181712606) (lf 3162443)) (node (node (lf 4093911069) (lf 1153002877057892372) (lf 4093911069) (lf 4093911069)) (lf 33539064438813) (lf 110621361578709332299202606) (lf 1080958478233501740)) (node (node (lf 123705863905425) (lf 130854501072956) (lf 123705863905425) (lf 123705863905425)) (lf 7121298999747529801888) (lf 2023655) (lf 9371810766343270563868))) (node (node (node (lf 17985404932) (lf 806232303356608520) (lf 17985404932) (lf 17985404932)) (lf 103915728511141) (lf 8120868889) (lf 3227907)) (node (node (lf 10671546503) (lf 108860778528776) (lf 10671546503) (lf 10671546503)) (lf 93696104730989123072213014) (lf 16443580645) (lf 3375461)) (node (node (lf 52229017165847) (lf 999883785980477466) (lf 52229017165847) (lf 52229017165847)) (lf 106115557073053) (lf 70926084153425) (lf 1080981567977685078)) (node (node (lf 88255274414894044227608580) (lf 1153043558988234832) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 126458200121478) (lf 16980598971) (lf 8855247895680004816936))))) (node (node (node (node (node (lf 155653) (lf 7084360466799689891884) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 130856782774366) (lf 95119098552453) (lf 95119098552453)) (lf 581641) (lf 8389615677)) (node (node (lf 1216014782356905990) (lf 16577003528) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 11879702695) (lf 12691900407449786155032) (lf 3227913)) (node (node (lf 18143619768341) (lf 122054918258696) (lf 18143619768341) (lf 18143619768341)) (lf 2023609) (lf 61029942616135) (lf 3285391)) (node (node (lf 52228882915343) (lf 127553684439066) (lf 52228882915343) (lf 52228882915343)) (lf 7084401006900703232156) (lf 132507192074417) (lf 1135039057157390448))) (node (node (node (lf 89070240841860) (lf 9298239976024551850036) (lf 89070240841860) (lf 89070240841860)) (lf 15503515783) (lf 5302181903) (lf 141304358887647)) (node (node (lf 96767761850504) (lf 12013830180) (lf 96767761850504) (lf 96767761850504)) (lf 62126769446957) (lf 123710025162911) (lf 3162395)) (node (node (lf 828750302635278484) (lf 999877188910710798) (lf 828750302635278484) (lf 828750302635278484)) (lf 12416622745) (lf 7584161893) (lf 3539325)) (node (node (lf 7010483411371519295630) (lf 140748226822176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 17114325167) (lf 2056419) (lf 9150539907251877609496))) (node (node (node (lf 1543626759) (lf 9150666030031676768320) (lf 1543626759) (lf 1543626759)) (lf 128104447385737) (lf 16443416725) (lf 70927023808625)) (node (node (lf 83418980840616371656237074) (lf 2023504) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 8855234388183685070992) (lf 794705) (lf 3522871)) (node (node (lf 33537319477275) (lf 7305649324896429572116) (lf 33537319477275) (lf 33537319477275)) (lf 16845889723) (lf 1117024664621465768) (lf 1080949682140479516)) (node (node (lf 88521357631633) (lf 1044931877553176624) (lf 88521357631633) (lf 88521357631633)) (lf 141300197744801) (lf 16712114357) (lf 9371720694350722990108))) (node (node (node (lf 9740061028098481635332) (lf 9372063005305799114848) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12483674284) (lf 794711) (lf 141304359002361)) (node (node (lf 7822230218758660702340) (lf 6936696422425988169736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 93091568025198314593337364) (lf 15504023779) (lf 3293521)) (node (node (lf 88521223397525) (lf 6936696432321592819738) (lf 88521223397525) (lf 88521223397525)) (lf 35738221912093) (lf 139654084813030) (lf 864790094165835828)) (node (node (lf 6644080675) (lf 1071965570347958342) (lf 6644080675) (lf 6644080675)) (lf 9445602263833815416992) (lf 141303956283625) (lf 9371954881531346681884)))) (node (node (node (node (lf 286727) (lf 9298023798844391161900) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 140753461313646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7047094281) (lf 141304224768189)) (node (node (lf 783713206245908614) (lf 12013649934) (lf 783713206245908614) (lf 783713206245908614)) (lf 131404458762415) (lf 6376087579) (lf 3260685)) (node (node (lf 3825410069) (lf 666610815545278478) (lf 3825410069) (lf 3825410069)) (lf 1564839) (lf 131407277777095) (lf 3391859)) (node (node (lf 122606352326811) (lf 792721500716531744) (lf 122606352326811) (lf 122606352326811)) (lf 4362592287) (lf 132507124957360) (lf 1144052853481914492))) (node (node (node (lf 2483101701) (lf 9298167921729048674362) (lf 2483101701) (lf 2483101701)) (lf 57727649128457) (lf 7584096337) (lf 140204578693311)) (node (node (lf 1812127763) (lf 1044933531652653104) (lf 1812127763) (lf 1812127763)) (lf 11216124835161333678124) (lf 123160269340830) (lf 3211553)) (node (node (lf 10404368998033204142098) (lf 8781650056275731136526) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711688377) (lf 136904835916005) (lf 123154966773827)) (node (node (lf 8191210140627843072142) (lf 891802891542118436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356162593) (lf 1859763) (lf 9150593950447406153752))) (node (node (node (lf 9597689991) (lf 9372062987713613070400) (lf 9597689991) (lf 9597689991)) (lf 128105521160329) (lf 52232641372183) (lf 70927023743041)) (node (node (lf 99516071190675) (lf 5682236760618164142088) (lf 99516071190675) (lf 99516071190675)) (lf 434227) (lf 6510223393) (lf 3350935)) (node (node (lf 4093878299) (lf 96766955749396) (lf 4093878299) (lf 4093878299)) (lf 35738222026805) (lf 1957999) (lf 1008893187614048286)) (node (node (lf 106113677910161) (lf 130853695766576) (lf 106113677910161) (lf 106113677910161)) (lf 106115557105825) (lf 16443547829) (lf 8264952078723155656732))) (node (node (node (lf 92919001391241) (lf 9372081028500401651824) (lf 92919001391241) (lf 92919001391241)) (lf 33538393350181) (lf 712729) (lf 141303419248833)) (node (node (lf 84023517438318590189256710) (lf 8191093033839028895752) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996881045) (lf 1603345245998456930) (lf 3195229)) (node (node (lf 87971467575444) (lf 738675006653104154) (lf 87971467575444) (lf 87971467575444)) (lf 68723570810909) (lf 139654017630382) (lf 1080966174814896186)) (node (node (lf 1368227) (lf 9445732873716808532038) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 1153058410315284664) (lf 9372026939125384740892)))) (node (node (node (node (lf 548899) (lf 8855446057362144362542) (lf 548899) (lf 548899)) (lf 3154452519) (lf 876635) (lf 139105000128700)) (node (node (lf 95668115988614) (lf 135800021450778) (lf 95668115988614) (lf 95668115988614)) (lf 12819226767) (lf 1567320846086340636) (lf 3211535)) (node (node (lf 84122774184073) (lf 7305649321597894688782) (lf 84122774184073) (lf 84122774184073)) (lf 2023591) (lf 127008828350631) (lf 3424633)) (node (node (lf 122606352326799) (lf 108862389141536) (lf 122606352326799) (lf 122606352326799)) (lf 8523341871) (lf 111830139851395718072385586) (lf 8855139800492854706200))) (node (node (node (lf 10000343173) (lf 8412724209487914467392) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 14430134419) (lf 9445881521099733975230)) (node (node (lf 10403111059) (lf 16577429564) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 794719) (lf 3440943)) (node (node (lf 102815008776339) (lf 6936669407425293664276) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 136904835915945) (lf 1008889889079164952)) (node (node (lf 53330676293663) (lf 122056797306916) (lf 53330676293663) (lf 53330676293663)) (lf 70922862469153) (lf 8121131061) (lf 8855193845887406506012))) (node (node (node (lf 10134610055) (lf 9150593983432754987092) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 1108007568553951430) (lf 70926889590849)) (node (node (lf 86321931657349) (lf 5903624711100845686792) (lf 86321931657349) (lf 86321931657349)) (lf 1466531) (lf 8657838113) (lf 3547567)) (node (node (lf 2214830101) (lf 1044916484390387732) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 69826438324271) (lf 783720902826508332)) (node (node (lf 106113677893777) (lf 12617121852) (lf 106113677893777) (lf 106113677893777)) (lf 141300197695665) (lf 974951) (lf 8855301932278463594524))) (node (node (node (lf 756688309476966532) (lf 806225706286743560) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879686309) (lf 6510256153) (lf 9482770506746634698944)) (node (node (lf 14429659287) (lf 846751502105542664) (lf 14429659287) (lf 14429659287)) (lf 9002857885867424759956) (lf 15638241507) (lf 3211615)) (node (node (lf 1302559) (lf 103364428267546) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 70926084202577) (lf 1135012668878323776)) (node (node (lf 88253503491431971867082756) (lf 1044957166320730192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14362927238) (lf 8389615723) (lf 8855193846986918133790)))) (node (node (node (node (lf 1335429) (lf 8265006135112823734324) (lf 1335429) (lf 1335429)) (lf 11342766215) (lf 7449747535) (lf 115457138711701987074490430)) (node (node (lf 97317584773257) (lf 16577200160) (lf 97317584773257) (lf 97317584773257)) (lf 131404458745999) (lf 105784551419033653416149022) (lf 3227925)) (node (node (lf 101715094446217) (lf 103363622961166) (lf 101715094446217) (lf 101715094446217)) (lf 8120639541) (lf 9076843046387410583718) (lf 3391869)) (node (node (lf 122606218076303) (lf 122056528871456) (lf 122606218076303) (lf 122606218076303)) (lf 17114341567) (lf 2007251) (lf 8855220865286147522584))) (node (node (node (lf 1220741) (lf 9298167925027583557696) (lf 1220741) (lf 1220741)) (lf 97318121808009) (lf 5704933397) (lf 70927023841401)) (node (node (lf 46731190542357) (lf 135805256138832) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 6510338129) (lf 3424565)) (node (node (lf 102265051635858) (lf 6936696429023057936404) (lf 102265051635858) (lf 102265051635858)) (lf 12685107355) (lf 136905372803241) (lf 810733704497758236)) (node (node (lf 10625756950164884652056) (lf 103365904662576) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115691421857) (lf 7852564533) (lf 6862963500321660567580))) (node (node (node (lf 13356032135) (lf 9150666047623862812768) (lf 13356032135) (lf 13356032135)) (lf 12550774947) (lf 6510272597) (lf 70926621089889)) (node (node (lf 117110136316053) (lf 81372987424776) (lf 117110136316053) (lf 117110136316053)) (lf 31339638464533) (lf 15101313184) (lf 3195211)) (node (node (lf 4093878293) (lf 122055723565076) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 140203907735783) (lf 1116987275252531244)) (node (node (lf 123708011454609) (lf 140750105870396) (lf 123708011454609) (lf 123708011454609)) (lf 9445602264933595545776) (lf 2023639) (lf 8855401011470265925660))) (node (node (node (lf 17985536004) (lf 806241099449761800) (lf 17985536004) (lf 17985536004)) (lf 103365905588388) (lf 991329) (lf 3449251)) (node (node (lf 14429708439) (lf 999873890375827464) (lf 14429708439) (lf 14429708439)) (lf 1515699) (lf 15638241445) (lf 3391845)) (node (node (lf 34636831121423) (lf 1044919782925271066) (lf 34636831121423) (lf 34636831121423)) (lf 139101174472877) (lf 70926084153393) (lf 1080987065535823968)) (node (node (lf 95119098552483) (lf 15570108496) (lf 95119098552483) (lf 95119098552483)) (lf 663623) (lf 17114816699) (lf 8855301938875533361192))))) (node (node (node (node (node (lf 286725) (lf 9297969755648862617644) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 140752387571806) (lf 125906229502117) (lf 125906229502117)) (lf 7047012361) (lf 8658067573)) (node (node (lf 1216014783430647814) (lf 806241099852414990) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819243183) (lf 778331) (lf 3178765)) (node (node (lf 18143619751945) (lf 127552476479496) (lf 18143619751945) (lf 18143619751945)) (lf 1564851) (lf 108203214782563847118798886) (lf 3309935)) (node (node (lf 88521357615255) (lf 130852219371546) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401632412) (lf 141303419363505) (lf 1144046256412147824))) (node (node (node (lf 1089541) (lf 8265006138411358617658) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 7449862223) (lf 141304358887615)) (node (node (lf 1204243) (lf 891811144321777712) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 140202833862815) (lf 3195163)) (node (node (lf 828750302635278472) (lf 9530114062) (lf 828750302635278472) (lf 828750302635278472)) (lf 16711622837) (lf 7047258153) (lf 3359103)) (node (node (lf 8191075032088930599054) (lf 792723699739787300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 17114325151) (lf 2056403) (lf 8265105198911463276568))) (node (node (node (lf 2617368583) (lf 9298239982621621616704) (lf 2617368583) (lf 2617368583)) (lf 101716705222793) (lf 134154714497172) (lf 70927023808609)) (node (node (lf 83418980840616371454885892) (lf 15570722920) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8855301943827497320592) (lf 1056865) (lf 3391803)) (node (node (lf 2214830107) (lf 738671708118220820) (lf 2214830107) (lf 2214830107)) (lf 16845856923) (lf 1117024664621449384) (lf 1116978479159509020)) (node (node (lf 88521357598865) (lf 11811815472) (lf 88521357598865) (lf 88521357598865)) (lf 106115557171377) (lf 16980549861) (lf 8855220867485170778140))) (node (node (node (lf 84122371432583) (lf 9372081019704308629600) (lf 84122371432583) (lf 84122371432583)) (lf 12483657890) (lf 8120967255) (lf 141304224751841)) (node (node (lf 7822230220957683957892) (lf 8191075019440519381000) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447589) (lf 15504007331) (lf 3342673)) (node (node (lf 103914654638235) (lf 7305631313796454940698) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311917) (lf 131957436235950) (lf 1080962876280012852)) (node (node (lf 11208532131) (lf 1153030364848586822) (lf 11208532131) (lf 11208532131)) (lf 581699) (lf 141303956185273) (lf 8855464061865049227292)))) (node (node (node (node (lf 548871) (lf 9150593961442522431532) (lf 548871) (lf 548871)) (lf 8412526037914533249156) (lf 860169) (lf 141304224719037)) (node (node (lf 86871083442310) (lf 12013699092) (lf 86871083442310) (lf 86871083442310)) (lf 131403519221903) (lf 1567320846489043028) (lf 3293453)) (node (node (lf 2214797321) (lf 81373390077966) (lf 2214797321) (lf 2214797321)) (lf 1564823) (lf 131407277777063) (lf 3424627)) (node (node (lf 88521357582479) (lf 96767761055776) (lf 88521357582479) (lf 88521357582479)) (lf 8523358271) (lf 140753663541424) (lf 6346382606463792283672))) (node (node (node (lf 172037) (lf 9298239979323086733370) (lf 172037) (lf 172037)) (lf 97318121824421) (lf 1513271053890756686) (lf 140203773386943)) (node (node (lf 10134659219) (lf 12013928496) (lf 10134659219) (lf 10134659219)) (lf 11216124835161333661736) (lf 139653010940062) (lf 3277089)) (node (node (lf 10404369013426501156891) (lf 127552879132686) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416524441) (lf 128108608659625) (lf 131951059927107)) (node (node (lf 1318945) (lf 108862657576996) (lf 1318945) (lf 1318945)) (lf 35738221944865) (lf 1728691) (lf 7084306414808068325404))) (node (node (node (lf 10134560903) (lf 9372081002112122585152) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 122609976631495) (lf 70927023611969)) (node (node (lf 117108257235091) (lf 6051171642093026263048) (lf 117108257235091) (lf 117108257235091)) (lf 483379) (lf 8657838113) (lf 3375425)) (node (node (lf 237595) (lf 103364025614356) (lf 237595) (lf 237595)) (lf 35738222026797) (lf 69826572574827) (lf 1080950781652107294)) (node (node (lf 123705863954577) (lf 140749300564016) (lf 123705863954577) (lf 123705863954577)) (lf 141300197728433) (lf 16443416757) (lf 7084387479601361141788))) (node (node (node (lf 6198790635083801870468) (lf 9372081032898448162936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 8120885273) (lf 9482770506747171700960)) (node (node (lf 10268893331) (lf 90169080578056) (lf 10268893331) (lf 10268893331)) (lf 134702859460757) (lf 13134604255219359170596) (lf 3277149)) (node (node (lf 103364831715482) (lf 90170288537626) (lf 103364831715482) (lf 103364831715482)) (lf 68723570745373) (lf 1974385) (lf 1135009370343440442)) (node (node (lf 15235080355) (lf 127556637229126) (lf 15235080355) (lf 15235080355)) (lf 98531217821735768159698950) (lf 1121531563521933496) (lf 9298275991627431346204)))) (node (node (node (node (lf 9518817198302440767492) (lf 7084387492795500675124) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 1486246157188972610) (lf 140754468896956)) (node (node (lf 88520417992841) (lf 12013748250) (lf 88520417992841) (lf 88520417992841)) (lf 16040583343) (lf 1567320846488993820) (lf 3260687)) (node (node (lf 88520954929289) (lf 90169483231246) (lf 88520954929289) (lf 88520954929289)) (lf 2023575) (lf 131407143297191) (lf 3449251)) (node (node (lf 122608365609119) (lf 999887084515360800) (lf 122608365609119) (lf 122608365609119)) (lf 12953575611) (lf 2023669) (lf 9297861658262689251352))) (node (node (node (lf 11074084997) (lf 8486511185782886891584) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 117661972979858) (lf 9445881518900173848766)) (node (node (lf 14161240211) (lf 135802974240838) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 6510338129) (lf 3211569)) (node (node (lf 837756402579759250) (lf 7305604288900155785236) (lf 837756402579759250) (lf 837756402579759250)) (lf 11585104751533025091634) (lf 136905372803301) (lf 1080947483117223960)) (node (node (lf 53330676293661) (lf 127554355527716) (lf 53330676293661) (lf 53330676293661)) (lf 96718788228421268288241712) (lf 8389566565) (lf 9297915703657241051164))) (node (node (node (lf 11208351879) (lf 8855446079352376918102) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 1108007568553951382) (lf 70926889525345)) (node (node (lf 117108525703317) (lf 6051198663690790535176) (lf 117108525703317) (lf 117108525703317)) (lf 1466515) (lf 70925010214945) (lf 3162439)) (node (node (lf 4093911069) (lf 9932767252) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 110621361578709332567834702) (lf 864785696119324716)) (node (node (lf 123705863938193) (lf 122058407919676) (lf 123705863938193) (lf 123705863938193)) (lf 141300197695649) (lf 2040055) (lf 9150449837458353291292))) (node (node (node (lf 756688309946753158) (lf 806229004821676040) (lf 756688309946753158) (lf 756688309946753158)) (lf 12685025453) (lf 991317) (lf 9482770504547611443392)) (node (node (lf 10671546515) (lf 103363220307976) (lf 10671546515) (lf 10671546515)) (lf 9002839869819446395028) (lf 128108474425509) (lf 3318163)) (node (node (lf 18144022454287) (lf 891797393983979546) (lf 18144022454287) (lf 18144022454287)) (lf 103916399599773) (lf 70926084202545) (lf 1144019868133081152)) (node (node (lf 88255274414894044227608610) (lf 14898937936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 15436669062) (lf 8389615675) (lf 9298023791147809767454)))) (node (node (node (node (lf 1204359) (lf 8855301945472603127860) (lf 1204359) (lf 1204359)) (lf 15503532199) (lf 5436465167) (lf 141304358985967)) (node (node (lf 87970662170760) (lf 806241101328810020) (lf 87970662170760) (lf 87970662170760)) (lf 8781505959783715618958) (lf 105785658228184424664121374) (lf 3277077)) (node (node (lf 101715631349897) (lf 8191246159524894654478) (lf 101715631349897) (lf 101715631349897)) (lf 4362543129) (lf 9076870068535266164902) (lf 3416479)) (node (node (lf 122608365592731) (lf 9445732852826087604256) (lf 122608365592731) (lf 122608365592731)) (lf 12819325087) (lf 2007219) (lf 9298023787849274884120))) (node (node (node (lf 1351813) (lf 9371954901322555981888) (lf 1351813) (lf 1351813)) (lf 128104984289445) (lf 958549) (lf 70927023841393)) (node (node (lf 46732801155093) (lf 655411) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 6510338081) (lf 3522869)) (node (node (lf 102265185853586) (lf 7305631310497920057364) (lf 102265185853586) (lf 102265185853586)) (lf 16845873339) (lf 9150666052579048063144) (lf 837755302262030364)) (node (node (lf 10625756967207516225564) (lf 891809488611885104) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 141300197744829) (lf 16980582645) (lf 7084324429206577840156))) (node (node (node (lf 7305658333200028598407) (lf 9298240000213807661152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550791331) (lf 712789) (lf 70926621089857)) (node (node (lf 6641530511650192507012) (lf 5903651732698609958920) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 140752589668512) (lf 3178833)) (node (node (lf 237589) (lf 127553281785876) (lf 237589) (lf 237589)) (lf 35738221977645) (lf 132507192058031) (lf 1008901983707070510)) (node (node (lf 8265006124671624773784) (lf 999907975236288582) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9445602264933595545760) (lf 2039929) (lf 8855446047466539712540))) (node (node (node (lf 17985536028) (lf 891811141637423112) (lf 17985536028) (lf 17985536028)) (lf 1433647) (lf 794649) (lf 3547567)) (node (node (lf 14429642887) (lf 1044909887320621064) (lf 14429642887) (lf 14429642887)) (lf 1564857) (lf 16443547813) (lf 3457381)) (node (node (lf 52229017165839) (lf 10335420442) (lf 52229017165839) (lf 52229017165839)) (lf 103915996946589) (lf 62129454063665) (lf 1117015862554853472)) (node (node (lf 99517145063587) (lf 15972810832) (lf 99517145063587) (lf 99517145063587)) (lf 7047094343) (lf 139654890217658) (lf 8855392010868080934952))))) (node (node (node (node (node (lf 548869) (lf 7084387488397454164012) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 130857453863016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 860241) (lf 8658067517)) (node (node (lf 1216014783430770703) (lf 891811142040076302) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 11879702671) (lf 1007707) (lf 3195149)) (node (node (lf 2214797333) (lf 130851011411976) (lf 2214797333) (lf 2214797333)) (lf 1466535) (lf 131407277777123) (lf 3482023)) (node (node (lf 88521357615247) (lf 140747824168986) (lf 88521357615247) (lf 88521357615247)) (lf 9298023808193998979228) (lf 141303419314353) (lf 1135043455203901560))) (node (node (node (lf 73733) (lf 8855301948771138011194) (lf 73733) (lf 73733)) (lf 26940786647049) (lf 6375989263) (lf 141304358756543)) (node (node (lf 1543675923) (lf 98418102501424) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681343016) (lf 140202699579551) (lf 3277083)) (node (node (lf 828750302635262088) (lf 1071934784022380558) (lf 828750302635262088) (lf 828750302635262088)) (lf 12953526441) (lf 7584161833) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 96768029491236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371810785588751483038) (lf 2056371) (lf 9150548914451132366872))) (node (node (node (lf 4764852231) (lf 9372026958916594040896) (lf 4764852231) (lf 4764852231)) (lf 128105521225897) (lf 1761367) (lf 70927023808577)) (node (node (lf 83418980840616371656237060) (lf 15973376110) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 8855301943827497287824) (lf 794657) (lf 3440955)) (node (node (lf 1946378261) (lf 90169885884436) (lf 1946378261) (lf 1946378261)) (lf 9224227824150620029082) (lf 7449960547) (lf 1134992877669023772)) (node (node (lf 106113677910169) (lf 122057602613296) (lf 106113677910169) (lf 106113677910169)) (lf 106115557171361) (lf 16980549845) (lf 6862999529118679597084))) (node (node (node (lf 92919001325703) (lf 9298276037806919712880) (lf 92919001325703) (lf 92919001325703)) (lf 12483674274) (lf 6510272537) (lf 141304224686305)) (node (node (lf 7822230220957885309060) (lf 87970057289736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447573) (lf 126459139874978) (lf 3227993)) (node (node (lf 103914386186389) (lf 87971265249306) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311901) (lf 139654084812974) (lf 1135006071808557108)) (node (node (lf 1351843) (lf 122059079008326) (lf 1351843) (lf 1351843)) (lf 1876181) (lf 1153058410315284712) (lf 9150666010240467468316)))) (node (node (node (node (lf 286739) (lf 9298167914032467279916) (lf 286739) (lf 286739)) (lf 8412526040113556504708) (lf 745551) (lf 140754468946164)) (node (node (lf 95667176464518) (lf 16577101844) (lf 95667176464518) (lf 95667176464518)) (lf 11745419407) (lf 1567305452923551772) (lf 3326221)) (node (node (lf 84626873552489231146975240) (lf 84671925010446) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 2023615) (lf 128108608413863) (lf 3252619)) (node (node (lf 122606352326807) (lf 103364830920736) (lf 122606352326807) (lf 122606352326807)) (lf 4228341807) (lf 140753663492272) (lf 7084252369413516525592))) (node (node (node (lf 303109) (lf 8265096213702441074752) (lf 303109) (lf 303109)) (lf 92919941079177) (lf 14430150867) (lf 9445881521099734106334)) (node (node (lf 10403094675) (lf 16577331248) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 139652943757470) (lf 3227941)) (node (node (lf 10404369013426366930962) (lf 130851414065166) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711622825) (lf 136905372803303) (lf 702645114417414168)) (node (node (lf 35736342749213) (lf 999889283538616356) (lf 35736342749213) (lf 35736342749213)) (lf 70922862567473) (lf 9224480056518695862450) (lf 8264898035527627112476))) (node (node (node (lf 11208302727) (lf 8265105231896812109908) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123428) (lf 118211661586583) (lf 70926889590897)) (node (node (lf 117108525670547) (lf 8559928836122088685576) (lf 117108525670547) (lf 117108525670547)) (lf 1482931) (lf 8657838161) (lf 3408193)) (node (node (lf 2214830101) (lf 891794095449096212) (lf 2214830101) (lf 2214830101)) (lf 35738222026781) (lf 62129856929839) (lf 774711504548495400)) (node (node (lf 88521223381137) (lf 108864268189756) (lf 88521223381137) (lf 88521223381137)) (lf 141300197728417) (lf 991351) (lf 8264979100320919928860))) (node (node (node (lf 684626317392527492) (lf 806222407751811080) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094042157) (lf 794709) (lf 9482770506747171700928)) (node (node (lf 10671562903) (lf 792708306576998408) (lf 10671562903) (lf 10671562903)) (lf 6936804533563976614036) (lf 1603338648727339044) (lf 3342685)) (node (node (lf 103364630364308) (lf 792718202181648410) (lf 103364630364308) (lf 103364630364308)) (lf 95509714830349899919622172) (lf 62129856913489) (lf 1080969473349779520)) (node (node (lf 1859747) (lf 130855172161606) (lf 1859747) (lf 1859747)) (lf 127008023044231) (lf 1153058410315186360) (lf 9372062967922403770396)))) (node (node (node (node (lf 1106053) (lf 8264979113515059462196) (lf 1106053) (lf 1106053)) (lf 11342766243) (lf 5436465223) (lf 2089087)) (node (node (lf 97316511015049) (lf 891811143248035872) (lf 97316511015049) (lf 97316511015049)) (lf 16040452239) (lf 1826911) (lf 3293455)) (node (node (lf 88520954912905) (lf 96766553096206) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361316282518) (lf 9076870068535266394310) (lf 3187075)) (node (node (lf 87421577519247) (lf 10738073632) (lf 87421577519247) (lf 87421577519247)) (lf 12953575599) (lf 2056437) (lf 8855193843688383250456))) (node (node (node (lf 1122437) (lf 8855446067257749012544) (lf 1122437) (lf 1122437)) (lf 128104447402121) (lf 1744981) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 13289021510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 8657838175) (lf 3309873)) (node (node (lf 86871888846994) (lf 693635711844433940) (lf 86871888846994) (lf 86871888846994)) (lf 12819341499) (lf 132506789388457) (lf 711654512695427100)) (node (node (lf 53330676293657) (lf 130852890460196) (lf 53330676293657) (lf 53330676293657)) (lf 96718788228421268288241696) (lf 8389566549) (lf 6420241642551826022428))) (node (node (node (lf 13355835527) (lf 9150593984532266614870) (lf 13355835527) (lf 13355835527)) (lf 11745468579) (lf 1108003719927611542) (lf 70926889525313)) (node (node (lf 99516071190661) (lf 666607517010395144) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 141302345490593) (lf 3211591)) (node (node (lf 270365) (lf 1071938082557263892) (lf 270365) (lf 270365)) (lf 68723570860085) (lf 110621361578709332567638062) (lf 1008900884195442732)) (node (node (lf 106113677861009) (lf 127555966140476) (lf 106113677861009) (lf 106113677861009)) (lf 141300197630113) (lf 2089207) (lf 9298023790048298139676))) (node (node (node (lf 756688309946753156) (lf 1112473779482869768) (lf 756688309946753156) (lf 756688309946753156)) (lf 12684992677) (lf 696345) (lf 9482761497348356702400)) (node (node (lf 14429642899) (lf 891787498379329544) (lf 14429642899) (lf 14429642899)) (lf 9002857884217955877012) (lf 15369789605) (lf 3342687)) (node (node (lf 52229017165851) (lf 108861986488346) (lf 52229017165851) (lf 52229017165851)) (lf 139100906021037) (lf 62129856716849) (lf 1008923973939626070)) (node (node (lf 88255274378863047984037892) (lf 1071978764487606352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 126458200121478) (lf 17114833147) (lf 8855211866882985787432)))) (node (node (node (node (lf 1335431) (lf 9298023803242437673012) (lf 1335431) (lf 1335431)) (lf 15503515811) (lf 6375989319) (lf 141304358985951)) (node (node (lf 96766755192968) (lf 891811143516471332) (lf 96766755192968) (lf 96766755192968)) (lf 1450033) (lf 105785658228184424395685918) (lf 3227927)) (node (node (lf 6789122479188201341064) (lf 108861181181966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825541145) (lf 9076870067985174806694) (lf 3441021)) (node (node (lf 122606218043535) (lf 127554087092256) (lf 122606218043535) (lf 122606218043535)) (lf 17114325179) (lf 2056439) (lf 7896161310237346398232))) (node (node (node (lf 1105927) (lf 9298185939426093072448) (lf 1105927) (lf 1105927)) (lf 101716168319113) (lf 696341) (lf 70927023841377)) (node (node (lf 83417800140907063963435012) (lf 1466448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7084346957107568115856) (lf 70925010329681) (lf 3408183)) (node (node (lf 1286173) (lf 720657309608706068) (lf 1286173) (lf 1286173)) (lf 138001394393243) (lf 1080992019110461608) (lf 864776900026302492)) (node (node (lf 10625756967207516225560) (lf 108863462883376) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 106115691323553) (lf 16712114405) (lf 8264916049926136627228))) (node (node (node (lf 1122313) (lf 9372026976508780085344) (lf 1122313) (lf 1122313)) (lf 102266259734690) (lf 8120885333) (lf 70926620958785)) (node (node (lf 7822122132367603810436) (lf 693629114774667272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93089501971846011145191444) (lf 17181712544) (lf 3211601)) (node (node (lf 4093878293) (lf 130851816718356) (lf 4093878293) (lf 4093878293)) (lf 35738221977629) (lf 140203907735727) (lf 1080959577745129518)) (node (node (lf 1335331) (lf 1044943972181082182) (lf 1335331) (lf 1335331)) (lf 9445602264933595480224) (lf 8658034793) (lf 9150593952646429409308))) (node (node (node (lf 147337511141380) (lf 1112511162878771208) (lf 147337511141380) (lf 147337511141380)) (lf 61026184060943) (lf 8120967193) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 9127460872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515687) (lf 1099005867797004452) (lf 3408231)) (node (node (lf 52231030448159) (lf 1071941381092147226) (lf 52231030448159) (lf 52231030448159)) (lf 139100905971885) (lf 70926083956785) (lf 1080989264559079524)) (node (node (lf 125905424130211) (lf 17180917840) (lf 125905424130211) (lf 125905424130211)) (lf 5436399625) (lf 2072701) (lf 8855446054063609479208))))))
set_option maxRecDepth 524288 in
private def p19129 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1e168839d068d1ad61ca8abe8a37168c28d856a8d470b441a34457852e09820a1c5db08ad02ae35a81430156105c2118919083e27440c98ab50d45050e35a8423082e050c49246b783ce09920a1c0ab0d6a107c20b870b0d6e05cc0c9818712f2050c0a5829f081e01f455986848d6f05840558ab50d6a105c47f86b5082e107c4fa86b501562a4420b870b028622fc461807d0d1a1bd435b86c9055609f4049801f00aa014c558860713fe0f0c4794a918d6a105c20f89f50d6a02ac3858417075e2b444ff48f3882e17fc4ff84d70c4619cc2c0840513f51c2e210841713f91ace21785ae817f029408080be8d47100c47940ab8d6a105c05589d2871f09ec14b8a90863f1c2c2c94281803e082a109c297159502ae35a841f082e27d435a8423082e249435a84170846265c1d68421053e02aa0dcc2971575050e134826b156e26c2055c8bd118209bc556868d0dea1adc155827d157605cc0cd897d02860eb4207826f155a1a3434286870dea1c5c38c86b70d461aac15582ad025604b40dc8213071e02ac18f82f90d660a02572c0ef14e12b8e25e8ae1821a06ea56fc48f15bb1bac36f4adb83361e8a35ac6b5139d2b6634586ad03812b5e08380c08d371c3c34d4ad583ce0832569c6a30e2e1aa2567c2970acd1aee2ed86ba8d6b1ad44f0841d08361064567891f13de181c4f889e715a3064c5474acf84de0a7c20e8993075a0554556868d0d0e1bd438c86b70d560aac13e891f157605cc2658acd875a06f2565c267003e024a4f1c2ab037a09f40b9809293bb27a44f1842513b927a620d841913d12b260f782668d6b1ad44f04ac78c5a12b2562c5990b46184a561c6230acd2b060f38206957f0ca41ec4abd896e12421edc32707b52ae60528022955313ec106468f8d961a3a35ac41d123e1ad420c8aa90326279a554caa9139d1c0e2c0861d0acd1ab638186ac9553264c1d686b502e6107420d8ab902aa01f4554868695671c5c351812d052e0ccc54ac267152a098a375c7190dd52aa638c86ab09a206f235ac41d123e1ad44e74a8f89ae2a3a35ac41915521ad44f34aa98836107455c8ab313e11ad635a84d708362a3c4f746b5883a106c55c829f13260eb455487190d6a0aac13e8abb8122024c02580a29573247c4e7826904d626b44f78ab7852e1a7255ac04b012a0232559c41d123e273c1d789cf15521c6435a82ab04fa024c00f804b11f2009c03d868d0dea1b240b08ab186de2abe199826695531a1c554807d00960554046809513252ab60aa807c9557102447c4aa98d0e23e4553c02700f52a962ed85d7095d2a8e2ed85d709512a8614781eb04c12a7e0f38022953b160c2b24a9b847e01ca54cc099051a023a54bc0a501bd29a60a08a73015229a2353c7030d4d2a560f3827a952716142b34a9183ce099a547c62309592a3601b80729517182c30685ae951308a452146cd8d9a0eda543c5810a16158a1eac27703ce082a1e1c3c307aa0c5a542c2d505a6008a541c11d00dd2906013822b14812a0614b809294ff0a5c0474a7d8dea1ada53dc187026d29e626184c5096627e253bca1707e929d6125811b00e529ce016814f00f129c6038806f065a048a537c18d03220c5a52dc03d07d1049619681248e4f03dc22a46918bae0e7c52d46338bae18ca340c6910e2e1a02392c68f0d961b92341c70f0d051b3636687270e4917a62ea832f0bd129b62458183025529ae18683e094d304ac363ca190d091aee217845683470c440d1467b8de21c5c36e43358d760cd433d86c691bb053446e4a67843a146a0d4c1a905c529962ea85390bd1298e2bf857513f929861cc83e08d7b0e8c2b2467d8cfa1af2171c2cb05c51c4e36887150e250bde16782f683531ae438841a5834a0c340d44a5f837624ce34387190d551c260a689328d431c54350467f8cfe1c242c94a5d89c6146a35cc71d0d71296e2fd863294b303fc18b4a5785a2175c2fd85ae85e30b3c17842f5859e0bd22fac5f5066b0b3419a469d83ce098230ac7030d390bbe16782ee8c2318542cb861094ab176c079842f08a9294e2ea85bf0f4129462e28613149f168c27f4a4b8baa292a526c5c70c2511c62ea847087c7176410f84e50a31049e2cb85a508890486093830102410f7e1f182fd07bd28960068001090a058420a807f144a1b62525c32f0b8217b2434c84310ce19044344a4983161e8e05781368d830f4c1e083168d671acc38a86c08bdf175419785ee84ab087428e425184a20bfc12a47a1865e17b222fc45f0f461e9c22d87aa8f3f0cc42f74471866217b222fc4650f4a117c3d0446588ca11c43cf4a478442138c28c4a458b7e179a521c02f04da290603d8a3f855228f634387190d6928ee046808f00e201bc07d83a1065a285a51cc68b0ddb1c0c3764a37822e0372358c6f50d610ce619c8189026928d613f80849467085c12740d3805e034c03d4a31850e023a517c07100de28b6196824e8dab1c5c36a4a2b847601c2514c50b07e9289e08281ba944b1c5c3424a23808e0212510c24300e1287e3428a1d8e2e1a4250dc115062d286638b86a28d5f1a9438c869281a707dc344870f0d5d032606480d30045285e2ec821d062d28561cf85fb068d284e02883f494230ca40eb8124941f087428c424781e6115211ac247046a0c5a506c4e10a09) (ReplayFast.packedGroup 6 0x2f4e0a6848902552f460ae8bbd179f28e42474bcd80a20fca20ac485083210525e0c687143a2f0403c40f981f203bc0374bcb831612aa2cfc0370b3d08ce50d8232966f122459b4bc9887e2cb25e3c72508592f1608d8bc385ce0372119c09b04652f060008082977f0cec09d802104c92ef6016815d00f12eee057833b02752ee62ae82210a312ede0288a28949714e452583e88f4319d433985bd0f41147e2d48311089e147a1dbc057011d0e361c683b687170e2c1db4bb58bee18ca55ec48515792bd601e81e709f62bd25d9c00100f12e665cc87a2961f110c5874bb1804e2ebe0ab8078975b0534244848e9493058c524453d8baa14f25d5c10901811b9634c86e49537046c54d4ba98a1e0c5a5d3ca1d1745172e00e8072840b172c102471f8e3e18225d2c01d01c52e8e02384230105081610282f09743131c0dd4b9f8936111c1f94b9d87e611445384b9b84fe021a2cfc05107ea167c1f94a35885228d22e7c31b0b9d2e661ce813a8db71b6c3044b97868a17f25cac42f08892e4e5188b650d321bba572cae500dd2e460ba8118971f03ec22c40978096025a559c23715652e3619182f28e170a3c3854b8b88c206ea5c4c19f03420c5a59ec433028528c625c8b3c812f025c5184a9f80ae2a7a21ac0b1089a10d25c3c10103752e160bb848b025506660298055062d065e0cc819695a712240ba812b15a606ea5c1c48902ea2cc40954b8182362b425bfc01f04192df62b385290ad52dee31184de96f304dc0528ad7887e2b5a5bbc46f16eb11dc0dd4b7382e6020a5b8c17d03752dbe0dd8b6d8d5a1a525b5c03500de01cc11d80a096d3044c18b4b6780b60c5a5b2c42702fa020a5b1c047084605d40a08b618106287c03c46158c2a1a2a5afc26d00f5139e0f784e681cf170c0734077813601da5aec327049d2d6e141826096b3109c0c1808683fb02bc06e81fd00452d5e2fc8346956b064c55a4299812a0a645378ab496ab02540258a7e96a70c841784b5181ba037c2e682f0969f0a5c1334681964a1a040314b4b884e2d2a5a6c1e90a12139a073c3250bd50386073801901c11bfe0c380928db310dc59644ed8dfe1b642764b4b8306020a59cc037167108ce119806c96931a1403f4b478cee19d431bc5f70c6d2d1604781c301252d0e2718518968310bc22a4b2588522c92097c0a5025d2cfe244812e967b12142474a1b823a286a596c48516592cee3478078950f188c5434b3980a201ba59bc0a9029204aa59ac31701ea03e40114b33943a020a598c6a70d2a020a597c50b07e12cb6259848e965701440114b2994aa0fca593c1df155d2c960208a348e3307a438c4b238c462c861448566963f28a400b83e8963b026c124811700e92c6e04d8249006e01c22eec5dd0202120a58cc04b162f02545764b1580ae09f40494b1383ca008a588c27d15f504b6244812c961f11042d74b0d82ba00b403f4b0b886e037a387c1630e1d2c260b187a289fb13dc27e85ae960f110c06f4b058b7e14ac27184fe9607188c3394b01822a08ca57cc03915f12bce01b8a7580a201c2506ca19091228340954a67887e123a51dca19091204bc506c0110cf127a624480a9025d277601a823b00d90f461df83d08e3b009c03c471b8a16159208cc041010504460888119062d1c6627a850709cd1c5e02080848e2b015c049470f815e037a386c07b00020212383c27f14451bf60c18a6d0df7002404146f580ae28a2122c075046708cc12283168de3015c046461b80821a1450e80848bc30144579459f809628ea28dc59f0a3511fe0198a7488cb11fc23245d18ba62832282c5d30a09173e2e785e087db174430d42df87ca0fb2165c2cb05bd0b8616582e08d97277420b89e88b271c542c946998d961a6220ac71908291b9e38386fc863f1c7418f46db8e3a1c6a36cc71d0df51b1638e86c48d931bd436440eb8e1e03aa00ac70f00291afe38786e68cf31c5c33c469f8e2e1bc22c9c70d0b25105636d84148cf31b6420a42f98d7e0be2075c69f01d5005633c80149447108c5114a658bb2299a393c4330e4d29761978a6494a7176452e479f8baa1e7a522c5d514891e862ea87a0948f176452342558bb20952317c5d70c5d18de2eb86368c63175c31845ed8baa17b22f3c5d50bcd18d62eb8634816f0b5405b45eb8baa17aa179c2cf05e5147e2ec851e8a2f176428b4a0f8bb2283a28cc5d90a3114762ec851c848f176c12344538bb6114a22ac5db08a911662ed84588a7314e4529409981320a1c0c3809095ff026457ec057146128ae028803514552bee139869c95f30c5c08c82e901b92bde28485ae95eb08f41054af3806a2a7a578c185062d2bbe04d805115db045c575c03300dd1c1637a870495d313cc27c85ae8aaf18642ab42c781360f5c2c38249058e01d4038811d050a2b421e8c3d115a301345684ae7877e0a2c1634ad1809e0c5a03bc24900eb01d400b807695970a241304241821a131c0e0421184820c5a104c2110036082214cc0550532023a0cbc197062d27764ee841f084227da559c24b062d1b4e13e82a68d870be436986c295631f040e9880a8d4b1c643524aad862e01541478092952315142a184e30a3d27460cd89d092c7055c0a689628d0f1c643434a1585a228524e8c1371233007404648f3947a0aaa385c293062d)) (q (ReplayFast.packedGroup 6 0x2bc0d348e5815a307a381cb1517fd141625a88e489db1c0c2d742e589c213b4282420f83ce09dc172820e994f175c2ec8ca1852e15aa627c485189d112e30b856a8263008405281308757046c650437d8166008a11fc2cf05a60832100c00317c506fe100832106fa0bba0bfc2eb01c5040e0198113015a037a075c04b150102ee1d5817f037a02ec0df40a7847e08bc18b4049814e0124081844b01d532960b3813a994711246484ca185d211b2645c1e719411c2e01180ad0e1503d607a8c8a994309dc5fe4c9f84ee2ada64ec5770afa281a5d4c47f17520fd264dc70b0e292c561558173162932660108206902b09dc40a49198336246409e4aaf8e4e008a098caaf026132562448c94992f16045674c95828a123a649c29b046306840494211846208420a8c151038132460bb848b09350ef61de8a8b0cdd323e057816708d9323619d838499170e7409981a6991313341d881bc990f012c01a8a84990b05c45c1816c990712240a68490870f0bac0b483cb070d32062ec85db00ae0fe263fc187027124ee0b0815d1275267625a84c9133931f62ec83f898f7055c5184c79883231de245867898eb1224242897898e70b54168813a80db08fc0364c71815e059c01c82eb01c92fa62608be898df1a1c6344c6d804204d2635c169030e3072634c6df17d5205601c82eb1029319e5e38078970702bc09e48518bb603ec18b453d8bb214f22abc4250aad154e1758208882310442a9424581360912018c03110a12b4e0a28b8283fb00e40fe470d828a2b4a363c41d0e190d660a686c6869f0d641a74c2f89ae30ba5e2c03317892fd60198bf497ef00d45fb4be184ee2f8257ac27315e931960c58a8e93d305244f440f1864603c2631c0f30d751c9e2ed872694bb16fc52e478b8f121dd4329878a98c30e5c14e4c5f9816008a62ec24300e9316e242849a8aa3154424e4553890a12d42a7855317d619ec24e4c59806602bc576811702c6026c03980dd064207f41274c5785122f92387c033022e1c3a35ec6bd0ac53156271852d141d2f0e0888bc2983b02bc60e4bfd80722ff2629c4c908592c0627d8a5a8673059419c4245848a01bc5808070848b013c0268a1b048931460c58c5084bf09d419b828504bd31460b28136989f12f4224841f0935277608b89dc948709fc5214c4d866217aa625cc170dbe31263438c2897df13445f740cb8196008a623c04116c9311624284908bcf17042f34c4387ca121420f86789883109c5cf4c0782fa109c25c8485180d30fe2138082987b10bc2294c3b84da01fa61cc0af02692c4e02d8b12986f0a2457d496382c2258a5c6c5cd01b62e325f9c53b0bdd17262e482f096671074599871c8dcb1b945ac46c789122fcc363807c986b170c61a42f3864a0bca61ac3250bd92b961d0806f00e203e4572811b04320c5a51ec2ad147a01f2619c5c108e130c6110829c985f189c0ca84ac985b1e7c2f78074980f301c24d4c2b8d321bda614c15700f9309e01a82e5047e081a612c3410271308e137816100f92d7e0178b5e984309a455b4c1f862e1c2c19b825e983b0cec09a4c1b82ce2eea60cc057004530166028266982f132c216412f866604ba120c3ad0481289e0a98a2698070ebc6014c158432094a609c0570de20fcc0b9844709353046188824c981f1a1c352807900062e125f7c10703752a6e01a8a9a8aab015c3718bef0e0a104c2aa4c0d8202070256ecadd09210a0600b82809817007c1f183f49813138c28b4c078dee1a640414c058d2215aa51fca3f00f9300e303836e980302cc0c2813697ff05645664bfd85d6081a5fdc2770d392b6e0b38ada97f305a41e7838697ef08bc0f2820697eb02b408980e297e705340954bf1978e2ef25f7c6e30dba1c1434f849d093205cc223809307f209f4280855897db024c0e6808e97d712d45f4c41908591b0e01b83e8859b0b341c886c297cf079457c4a9d851a2a725f2c33b04c52f8e244814502552e7e242869f143a12e45b2817d007e2e7a5f0c1e7067609925e7c49116772cec3774ba5979e01fa5b3c6c700f120c60ab847b979e01f202cc05916cd11be035832d023d0f6e1ed847508de20e21edc82f08f620c215ec2bd07b529b60a586fc8f971f3c3e8834b0f9520560f3820e900f015c1f943dd86520f72400c01716fd1eee0198ba500d91dde138807e8eaf11a43bb40d987ea050a066c0d9019a008a215c42b0ead0d661b1836906b220521aac7bb069e1ee41a587bc869f1eec1a7835510051eee3dd880106be201a17aca150acd03c606d82f481db03c4076802290af1074042429185220a5418b46fd9432287421386fc90a308a416e81f8909f03dc01147ab83ce00d410647a78bb2175c2b542f58b9a0bd23d2c7a5137609c44d347a584de09b44d4446b87420e74133446388c611ac3d2847b0f4d11ae240847d10ad118e231846908d61eaa391c41d010d1abe115822911d9173e2d985ce8cfb19f4391447980a22a32239c05907e911b601c80dc88cf1004203840d11ed11965ac84618d5e29b222fc45f08ca11b4233846110a511b6428847310ad119623c846508da213a5efc88b144622da5eecad100e52f6e21f8bd09667010459986849527188c5494bd98c72137a5dfc165177d127e0b98447093d2f5e0548bd108fa03025eac6fb0255) (ReplayFast.packedGroup 6 0x188c2c74887990a04e2440c6a5143a1bea43eca1d146921e602883f518aa01c2439c6850d8d21be0cd84ac9033135c581471d829a1c723e6c577083610b23e4c02700fd1f1e02580928e17058c05781fd1466008a29ac1e70e15114e229845886bb17045ca41b183620e2a1aac53514890d3e1aa834f06ba1f1c1a687c886bb0d741a987cc8ed318ec3b94763811e0e840464731806a2dfc03946c7829a01e234bc4cd19990e0e21980f7016d0c260208c3e855717042f541b580ae0fd208fc033146d01a616982d51831017668e8069111a0174456811f004a0b3c16a811701ba05a4458826f0d8d01a603481b50102047c2048881177a1a1450e8b2b17bd017602e811f1656347202ec307061201a4040811f05a60b54011805d1a1e228c45b8047083a009401786970d0a01ec134838305551b1e08f8025059e0b5408b8ccb01ba058c5f18437112a1224261847a870700bc02382d1059e0f2c1c1813f00f21a1434bca1d036a0212034c88b023e0b4c16a802300ae346c0348880855709c4458411f806e3472034c3ff116d0096183830505f60c24012829f00d2226468d80a311020aac542803d0076228c126888f023e089c0828730855701a468d888100ae100c45b406980d206d613e8cc080d300942d682691132222c20e80690aee15f446388c5036a312434941b591162f7c38b8bb7110106ce36f86dd0d0e28743634069883a01a436380870d1a1a1c53e86df055606cc21640698d261a5c50e868714fa1b7403e82ab036a10b2033c06900ce008a2d6c2d305a209922d5c7630ed20d5c3b9459d86c20d4440c40259a2e21f443c80250b5616b42ce85a710de34641fd888690df0094204886e804b1074012814107f622444398079113f00040018ad29123346445b48758dbe2f0436e4873804a05d40a08685083a2874041803f0d161ab459982d305aa008c5f7803b10e500961fd802510ea0094639813f11022ccc0b98d1e804b2244342889518e604fc03c807d004a00bc1348b2b126a227a448ca1d083a0b4416a8ba7010605cc68c88909a3f0b4416a813d1129224609e889090eb102443a4d1d881222025d3c03f1279225e5d3868490f3225c43c4d0f84e624d244bc03707f62cac44b4aa985a60b3c5544935847624d243ecd1710fa025c43cc40910f121f668b809705a60b5443e8057004600ec2048873029e29cc34584d1020e343a43ec409012e33a443e4b2b85a60b545954d1b809624f268cc0511279345e68b840910f5345e49e805107f62292557c057100e302c5574d158d5206ea652c0af067e329262fc0af18bd344e0cd8cdc8c4f19dc33985e50c4e0c5a688c68b1a1f1ab468581ba9a1b06ec62d869f0d51342e0b98cdc9a1305cc5d04d07897227e2682c2fd168d2b8e0b98ae298132bd4476425584aa30241f1820a9a0702c40724553847a13ec2a942c9846a1b041644d018336024a67fc6170cd933f60cd84aa99f7132c5f84cf98ade2412674c40307f633a2008c4c1002133a604b88fe98f30ccc09e44d589aa15cc2164be983362e0a5f2c27517c92f2619d8170961b1a3c37b4a3982ba2c344b2ca39179124f601b8a848917052c3bb4011891605dc0a0842516ce01e400886850d0e1a7c63c86df093a15345f44777805e1dda447c88f111a0c5a49ac03504bd1c260ae8ce8863f058438442db863e0b6c17c442b88561d620a3c147029e050449a414792ca051c49e47c186c21f0267bcbc700f533d60b482eb070523760ab88dc99e71d0c39f864b0e912f8e0b0814d12e51bee0ba86fb17c533c60b08157131d2a5e2478bd3086e2a5a677cc1b12ed33b618882ff024533ae19d813c99d305844a64889829a1bf209dc0af02c604ea443c887111216ba495c41b1255339e303849499cb02bc0b180dc99c705344b34ce1829a25f25c0c03300e22e0403a43dd8d820f72665c2d5199532ae0b387a2877317642ea854284bf0b3c169820684730a141dc82be845b079c12f8c8b045a079c01c8c8b04720c5c02c8caa99bf161c1e64933926601e266ec2870e290f361e682c08b13161c1e682c487af0afc1eb858895f3058c57c45a58a162cbc23985630d7a11542d2863299b70a2413a82c0959709d456543f780a20fda654c5a50c1d139e28484e68fa71f4c32987e693bb026c4ee448d890a12325fec2eb17f92be60578af897fb32a45fe455384f2154a66cc5d50bae19d265cc18b02ca0cec09c438784f20e1a651c6170ce50a2e2c3850b194611cc14582349947161c2858a290a8611cc02d85e5062e0a2e14586250ad1323e1758c8e9937051c03c4bf599721152229c4530b3610bc0818bf502d20bc25c5c173193512f625e8ca288b7116c5c54cd7828206ea622c4b9188933560258095144101b6025809500da0a62669c3cf02ca07720d3c0ad034d33460cb8714999f065c64d4b6782822d9c6644ccd87660702665c2cf01c51476110851c999305045c24cc784da26b2662c5310b15330e20c8a0299830b441698266997f15fc2be8a08944300d45104c77884a31da65ec1090292030265dc193012532e621780de996f111c0b98c5a996b050c2574cb39566286c03a4cb18222037a657c193052e1c52656ca15152930760b28c1c80db00d408e806c995702b40114ca9804211b20a8c10702a12c561cd8634834f))) (q (q (ReplayFast.packedGroup 6 0x2d7a432c55b0ce105e604d8249006e05e41224863848613ec1ea43f18bb617641f847ef943e28d23f1c5af15d2139a2acc86310ca194c41e41a9863606a21ccc30b05fa094a0d5c39903550fde30c85570ab2104c2808499088e0fda3efc5830492026c573887a8d3b0004363459f896a2fc21ffc49d04fa185c2b343fd812a167a107c407133d04a62be899e816b09b4137870b131202d4107812917c2259a094c815025200d41ea8243133e265c1fe899300a217841c183f2841f239c134826f0e1609b44c480b5041e08464c983ff132d083e34e81e71132226c35b8337007a083c1ea8059042203f41f9469d853e1a7401e820f182a0f5205ac26d1312265c3ef84fb016a267a3efc26f0e1609b44c482391132226c27e47d9991602b40534239867a1ada05ac0b504720ff44c942398bc2102c47340b5816a02c44b387e5128212244b982388fab1f7c3ea87d90c8a1f423efc7e30fde19343ef47e38c8e197c3f1484f83ce0fba2e1c3ef03be034a28ac68516bd016e02d851507e914d6076812288df2b94046438b807214d20d7c1af07150bce1d08b3485c316e41b082e0842f17046264203806e085c54641fb8b860bca035c1cf00d611bc0fd820301d903f607e884e81b310bc06c4885883615cc62940e381be038c175816c90f721ec027804d196521ee0378071046e286a386c0a90e191db611e82088b5b121425a8bce863f074c42242d38152291a168c1750e6d01ee43d807b113a0b542f088a7114a0b441fe88aa85a301ec3b6889c80f721ec68d8885006e00bc2d6826905a60b4403d8685143a099c595827d063d21ee43d8409114d231e45b88c71099186e30d8aa690fb12e462d42cf808e21f208fc2cf05aa047a4b9c68b0dda22c249fc03d047d1db612189728ecf1d9c1a5876c863f288c45240d7863e1f7c06b87dc863f0c7c3f686550fcd0c7e32d831e8b430e6c31944458b4211123f2c15719c5185601686148f6700d414080708f63055c49f4223843e088c011461582ba2ef430a80c68117012c045463b8e8e1d2431d87448a4f194431f87ee8a4b1ec429387e48a47148c29287b294cf058438547f18c8a1fc2527c7df0fc218ec3f1431f8ca21fa206bc64f01ad086e0ae831e81af1fb432d87e08197035c06542178436085a035c32d08de01ac6084a47805210fc65e49d982ea1bf468a455182fa121420e84cb0d261b7c37980870aa2305a4ebc05107e611440ce8bee93ab109c5414981943e2d92487cbb102ae2b62410c17d1665207e1448262842f085c0114711971e1c9c09e46db896e2f422e7c41b0ade305a2d9c3a1095907e62d985cf0db61c420fac02b00c500160fc800503e9202e4c0817d121d20162cb8a4e900720841a5883a87df1c9c01183ef01fa11621b6c18f032a029a1b5cc410d0a2ec21b4c04d15650d9e0b98cea85370a6c0494363819a01ca1afc35f06c60db41b4881e86c70d7c405836b10050d7e1b1836706be2012451c219114522b62b08a468c6f0b3c19083168beb0e8c31b4391872217d2389c64b10c906a62d981a90b9d0ed61da87130b9d21a645b8869115a211a4e7c057076e32ec05149bb80a201ca4d4c227045626d245bc617116d2256323889483630c740d84239805a326a0bcc275047101260bc8048933b132c4ce498f815e2e624b9c03d1551167e68d859e81ef03dc59e48bf80ba22fa4a6c05914ed1556212855492371a4c3438b5e8e171c2c4e948f5898e11ea458c4c314cd1c2e20488f5139e01443858cf1116201f41348079005e26a462b88b3806e13ec12183e904122e3454648b18e16102447a8cf1131e132c4e780510d0a1a243458687143a286434d86ad0dbe27644dd80971236107437d8973080e275c1248a8d020206ec0b9817d13aa0fcc07988b1129a05c40168b789163014445988b1033a2ea24ecc40911ea273c58b841b18e6276258bc70b131e102447a89cf182e101c2bb8bc095072e7c603868517651c2e60c89cf00a200dc54189d5096a121420c8bdb129a2bb408b8b17013601cc48d89bb187e27642bb827f085a06cc36e87a5143a2e9c54d8b590e1625ca61fcc73139d2a0e4e78c49081223d455a805112360fd420e84c3187e25345768a49022e026c4b98be300e626ec2448a8318e72edc62bc40713ad2a0e4ec8c550aee2a0c1f44c3f939e102447a805109862ad448d841d17e2101c4eb8bb713b215dc61f4c49806e306261fcb1b1375306620488f4939f0fec4e74bc197822762006c427143a19e40068b6497df01445d44bdf8d0a283634f8c12913f05342148175141a1a1444f8bae97832edc4eb419d833a0d045c14adf852e066c3e34a83885a10dc56f429980960a6404a8a82974f014412184fb151a2ca659486c295af054c56b48818dbe220436e4b9b816213f25cac5a909fd2e4e1d989da96ff15c45a0c27f151116662d4859908892cce2148b9a96070fc4239c4731681291613a8c56946f279c51c89508d6f09dc35b4a3382c21dda4b2c617093124d600f801b00e1231e4568869118b22b446248b7918e21a445688b6918f190c325863d1091231632b886c915b197432388ac916f190c31d8844915b194c43548a38742214244ac63b0c8a20ea448cbbd02ba2592447cc7b02ae2e4c37780010d1e2eba446c14f14be29ca445c56b0aca) (ReplayFast.packedGroup 6 0xec40b98c7906dd238e203890091a7234c60d88e29893128426e4c3388322d7c342869f186530fe2238498986712642238b2e87ff107450e869f07fe1c8a031c22500c530ae0208396984f00b44a14ac9899615fc5644c2589b611dc22e81c109320ea46514c198afa31bc5af4a2d976e28b260ac48911e930460178baf0d161ab437684c7181b2dd464a4bd585ba10fc083861490fb1a2c37686ad0d0a1a7c0ab817d084e21f463d46a98d561aa43528a1d17a9301e0048b60913b09b444e4c0180661f625f4cbaf18821a125e3c2a5054d12ae447817d08ba11dc255487d88b621f25e0c16118cd2ece138870a975311e4127830108a928b659c8af300b628b25d2c4071369247620c841d1239164e21e84390b252e7e13e856a973712240a68ba48ad311242b44b49805e00b44a2446188c21bf40018b4894d71aec5354b8f87f62e3a07ec0fd08b12e6613789d29727172419d8b51815e058c5a84ac7832a2b1a5c7c40311dd06f61d984cd03792e363638baf12cd21960c18864971313146414b7b8766133441b4b79880623f2564c15718521a343458a7d0d5a278e1d989e291eb055c47a47d9815e008a3e0c57b0f810c1e0b680e484bf0bec183825304bd1ece54189c88d6f053447045d589f61eca236c2eb02d211b22d1c48912e114766528b0f18e1146e08b8c8e85e70bac01c81e704ee1adc3628bfb17ee0cdc14882f315a21f6407680fd01fd145e0f38239102a2e6c011448d8c52146a1c7cc9f0e1503d604b804b006a079c0758c9f156e008c07a838e87af12d4246434786a2124a19fc45903ce03f2161cb1b003e175403b413982ca0cfc09c425587ae0b0a045c51d04aa145c04582770b462b240c3834696db09a403e4aa3954623b25b2cbe904ba1f1a14dc3a505352d8e26c877a94b3286c52c4b4d91b62d2e60d870a967b25b45248946966b07040808bdc966305c43a04b238bfe19ba3efc583117e092401b83b90fbd105620a8c68962f132c0ab8c6695cf025443d82930322022a572c687175d25962238964854b08941528c0d00e52b762bf8c528a0f09b4017857f0a0d2b4e5f889468daf058424745698dae1bcc16f84990a0215a2554c61f15d12a8e04b89149523002456b4a838ade272a53bc4cb12e51186023846094d718b40ca84ae94d3300457c4a57806a13ec52b48b1809622c252bc2430d8601cc1ea8b8d15a909060ac82408ad3185c2b448b3916627341d8870a94a70d5c0f94a47814a2b5a51ec1011519264e2208ca515d1023e025808e8b9700642e5498182e603aa061c2dd018522960ac88a491670eb45c94507899e2272157c4ed055e0a0445944ed8d8614fc22084430a0e13b24b9c3fb132523165bd84ae8bab092401b84fb04161b0c1068279171915062ec85d50a8114b62968564916300dc121807309f61b0c0f380cc911705c43a14881806e13ec1218a2118ba1b0c49a880101b60c8c29a446188c22d2a2c2c58516450e860048a34853b221430384c915b9068e1d081a305392196598812c8923121425a84908443188c1104805971206623e0c3af05591ee62bb89a08cfb059419d8c7e83d3082c10481e90b9a16ba2fac0af0076008a2b0c5610be917260b18c3881170254045437f86fe1722296c21d0a5a294a318c183084e05345b04627891229a2307c4db0ef517ee5f8840f17a1031e32086470f0d030e0638003018517de023842315a6000c5b145e38a56294a2e2c8650ced16f619d816518da099a170c36105c10e5e0ab8396810f05f404345b9808e301a170c5b905c219f430445a993f611be64e89c886230c041888252811f11bc0474513843231820d5c0ef035513fe2f185ae81f315fc07c44338c9610ca25ec41f097913d627a8b4c89ab336431344ab89723432254c3b9152110ce2b688c48863106c26a426b82b23222018c26b00610ed62de85f70c1d0e8e04781cb01250b8618c82e0872f05f45b042f78b9a0bda16ac3190769075e265888083930c0453540f98ae6272a07bc11701ee07440e48805004230941c180f9095d04763dc87c10f7903de01080f7032a12b407cc39f074503de55182d5003a045c08e80371436091407c8431039e07140eb84ab01ee0e0c21983f500b6143c09c85130b1617ec52b8631072e0fa461985c70ced0e5e1cb85c50ced10c655182d5003a045c08a811d006e01c443d894d014e03dc5e580b70b3616a421884ff07d103e655182d5023a12b425481c501f203da402c2d5003a045408e803703b201c450b8805095e284c07b4805822a0b5408e8037003a07640388a1709ae045c2eb84a11436091443d80a70432222c4588631100a0fa2458c4ab095e135c093863087470e8c1334149891205244584083883e011c0be808312772db456642218442294c2b148ab852a099c130833704f517b64c08a72872f16fc57485ec85670e5c15981d7157d1b160f38277184d17e62fc861284670bf417f82fb06060c04119439182ae24ea1bec04d06f90be617c86c5072106660cc8092914f0c9c03942cd81d20b32110c5630442159a07cc05100e203e44a64087890a10742658551082a153c2a6808718561272440c41d110210b2452c4cd19cd164627d881489e30eb40aa8a3c89df13bc2c884f08dcb1b945f5489d883a33da44dc85b10ba194c41b4899978e)) (q (ReplayFast.packedGroup 6 0x15c44fe83f300b6111c62c849b030625f2045c4b3136227ec1148b5f0d0a1a7c3468a7d084e0144242826d0552290c13e89fd07e625942b34083936200bc13688ff044e2a9c3428a1d0106249404f8427008218c41848717164a25f40b9827d13fa16f438d827b04a21d3a041c9b104da23fc553868d0d62089c242802f096622444aa803b100e06d41f781df01a607cc27482d707d2039421b813f08f501b603689970baa022c4f0840311fe020c492804b14ae05fa041c4b902ae17dc4478047010617b44be84370e1631c44aa417f82fe27ec2b889fd0baa01b404589e1080603d447f417f8baa01b404589e1132e12e401e84db08920cfc42a408b932e055c01e808b02fe2e9c02889fb0ae227f41f9844713aa03d4492417f932e12e40ab88ff01462ec4342868b143a1ab43768c4718f6249421b80570de21d8c0b98a27159a06ec4aa870b0202069c0bf408b8a5a022c050860e81172e9c07a878680db1754045822b13c2107c20188ff01fa01b427d824319aa1b0c29f8925086e11245968501008e1ba436a82de80db08ac4f0840311fe03f445f88c313f615c44fe806d124a22444aa822f05e62e62115c8bf118608ac5d3837d11fe249427a8027084e0104318897d1122255428e8b0913a605cc0b08b60845727ec2b889fd045603f402883fd00b62494448895518b225f437e868500f201f400182a108c908ae20688fe83a3100c47f419193c204ee20089fa811727fc2ea808b09f604ec5d380fd04861b0c4f08c3d089212cc42a81d10fb504ee04588ff0276100c4f0413b91fe009c27d88bf1186296c1be8925008218c44be889112aa2c0c58481630276143c1ce8a68811722fc461819104562784045892501fa22444aa8117045e09a4137870b0eea0f3c67a8785066e029a117c46100fa25f4345870f0dda1b6207ec16102ba053438589550a3625f2045c9e113f600f4461806d13fa112428181e7011603f442c422b832222fc461805107fa24944488955022e11e41178c5912fa053437e86850c8601f20c8c9fb11fe064420289e0832327ec47f822b004e22fc4618191124a027c02086310ea225f41cc83110bb6092a0c8c9fb007a22fc461805704960644321c26f0a2e1c2a0c8c05711fe22fc4618a4104fa1c541d88b4502e606440c6897d0c862ae41ac424b91222552072c7270496039228bc03d0a2d1b8e02b880708b3079c5f0866088a7116418084528ca71e24111c051006e0fcc50987270446194c21784ed0d85194e1238ba88c4b058423d44ed8b362e52233c46709d9183e26d84b30ef514b625983d489db2de44ef43d58146183a1bec8070dc606d2192c48511e9092e52a80dc846f194c3bd40ff89f6090c2a2893f0a7a00dc3d583d501ce07ec192829509d9013601b80ff00e601d42e5801f009a22ac22c8ad10bca118c0e881cd026d03fe11b824b01fe0a441e18ab30c4a203207fc037009a06141be80b301fe30f438883e904ba14b2406c189074f0d041d340fb81f603aa404c7f108f2200c52a8bcc900700dc1f48b0514251fc6028853307e91e2e51c89568ef328e448544698ef211a43c046218c4219d23c4c0510bc21c9c1f945d593ea17542038a008f0f00dc557471394aa1b0a2eac5d5138d18663938bf488e7142c2398b2e8bab27d430c85d48dc700f4427461993ea0fec4f38bb7140615dc20d8ba71366130c44c45d58812240a2abc4db0986155a2aac8ab156512fe60583ee88db045c236449f8baa1c4c41d41b383661f32209c3df116620da1fcc0570c32106425f86dd0826155434f827d0a021c5424f83f88aaf02843bd441380ae15cc25f84250c321b8c36e85550e0a1a7c280855707f2104c61f473d805e227239cc4c917810d4e39d873d06a61ce23c2c0ad08d91dd60b4811717f91dce6408cd08c9305044ec463d8caa19222eac6570c79144e12185d4882f15f4541406d990e01b20e3c417123906ae0e381aa85630ac428943f7884a0fda071c03901c513c613784f080d70ad40354203809e080a0e8c1d503a201d2189c3030626094a3b8c97313210c960fd8325022e2f72329c653133a12dc26689948c9f01442d5805b143601ca1abc3570c9e195c32e87868c9f1dc432787728cb7195432d4653933a341c4cc464b888e2752320c85f10ba190441b4647803232622cec59d0c8e197432587888c8f1e04323878486cb1cfc3a383650e710d5e3c187810ca61dba1a5c34b104e20741ab88448a4b016c42845238a461492330c3830045196e32d866110911da644d876910c2197441d47698cae195432788388c931984324884c8c7b18f432a883c818f1e2c06387690ee11d9e1ad836510491d86407880d0ca62022293ca4f0a4e1fc43f6464380422f9a2edc039015e2c4c57c45598ab222544308641107116ae2ed8c7c86a30d44401882a86a30d441b0835710490d4640b8351103516763b787710c861dd21a5c59d10460d2c41643ab8b561d9c1a883610ec108fe0b089d283cb00e411f820d0042079406e83ab16d121a65868bb08f9f188c26b8674869b1f3c3df834d0fa110ce45b88c710d210cc327884a90a3214402c83f28a0b132c2824a99874a2ed23adc4810eb51ed631c84d88f5f1ed432c87ae920305a45e146ff8c0e2e221d8c057076e1bfc051436f80ae2a62135c60704d6) (q (ReplayFast.packedGroup 6 0x1e84306847108f1082e0818c6501fe2edc028862309ae0b2c14a8037127a0fcc32784ad11460c9c3d041638552089423c40ff98ca188c26b8ab5124a27844be814d02c609a4137826d13a626c401b83cf01fe079c11087a10415058e0b18173151d0bae2b885a885b701f43428a1d124a1c1c4f042cb85ea2a52150c02f187508be20e892a83fb249c4bf888913ed058e44b807c8207002c4e28163131a0fec4df85d509821064242810311e2028c5d881290d0a283448b41038016058c4c68157138a0fec4df85d50982106445f89cd09b622444a5822f100e111c08189711922303c379410387f626fc0da8051115e17d405781fd043e13946528167178a2c3c0818cce845f26340ab89c5083212ac48b41fd87f626fc11780510bea06d410f8ba7101211fc3b9829307b200c20b1c00b138a27342ea829902c605fe20488f082c712d42428bdb12960ff448b816312e205344448685080e01e44e4802f174e269a0b1c0510076045c0398aed02c602bc6728b0703fa0c841788223176e20240bf4299938a0fec4df406d9672014401b8bb700da0fca0bfc11702fd092e0b481170a3602bc2298339178a080c5688af114b108be3c380f5044508ae14b8cad159d07ce175804b006a079c13b86c500462fdc47241e3814e193a0f0cbb7141507465db89fa8363090c4dd410f8c221e0a045c677073619b2005c10f0baa002c04581b103a222fc20c83fb13e226b425a8485198e2d7c44c86850d1615dc34f86ad0dda27bc0f0897302ae0c9462285ff184907861fd8485096a22e401b8299123e28dc44489770e1e078421b86d70e1507861fd88b9006e0a6448f888912ee1c3c0b48993090a12d41fd86c3086e123c1ff814d02e61e8c4bb41d187f627b460c89ac836306bc5808437036225cc25a83fb090a2f4444789511162247a0d8cb01086e090c27d83fb096a12145e88951022e2a34398828105d609a4312870a835f0fec0d3c40713d9043e045800b01d30fec55540bb880e043a045c5d5001603a425a808b01762edc5d38051006e069c2bb87b9136e055c5af826d090a11ec34584370d5a1b0c15284e91426170c5e641a7896a2e9c20c842d11321b7c4c484db10121bac42d847518f503a604580bb001617541fe8bb7174e014401b80e90aee282c4db892f16be09b425a88090d0a1a2c51c86ed12be045c23f8aed034e05344c28b5102ff0f3c0b4817f039a30720d3c485091e1bf421b870f130905fe33a8b47074a0772074c3fd176e034e20c84b517d6226436f86dd15a626dc48a8687143a09fc5998c230dca05cc3858c1d12d902ee329808b8176028c069800b011617541ea8419090a03a40bf8b2f1452142c223803f0e36158c13e861709321bcc37b86870d32215c4888bb111a105fe2bb84190f7224bc4838129804e30aa074c4850aee106437a8c130f7221a448340bb8176034c045800b0baa15dc2428409120e142c2398563163e185c27d8c3311d902ee005808b0baa106421686df0d0e03a400585d50832022c21686df0dd6034c1a480bb013e2264094840911d904a639684150a4200f427d877f07d213bc21b86e707ae1c842f985b50c1102ee20c889901760df447640bb9132201c02b842d0dbe1a1c38e80bb06fa31ac4b640bb81762b4a069c00b01a6022c2ea817f083210b436f868701d3308c38540d38116002c2ea80e9013e034c2ab857d025224141b5892c81a705fc20c842d01a61b7434f81a7079e1dbc0d68419090a06c40b481af0e85034e12880d30ea106be05c834903e20bac3b2831905961ae436781af071a12720d8cbf111b6102c4ae41a79412102c48440e981161754005841901d2028c1ea857d025224142428bdf176103a600580e902ff15f4087c409120903a602b8c810692022c00588bf02fe02e428b81ad04a2034c3ff875103b207340ed87970fe61fec074831d03621b443508409021d05fe00585d50832022c44c8ad3007a1b8a069c9a90d5e241205dc03d08b1022e00584bb0ba9020e2ca844480db21e4389404d8f52120442d4049900e32dc38a40318cee158433a400f885e2f32005c5d513fe01b402680830062278420f8997136200bc136848502ae12e41928baf179e10dc34285ff0d861a7c274800b044a136c2248a39189e12f42dc849912aa05cc4be89250c2e02bc655804b0ce604f435a8a8c80171214017815709722f3c5d78685188617cc34586ad0d1a1ac4344826d064a16dc20f88c1117a034c002800b001e077c0f081e3072e2d9c492897d009617d44aa843b0176012416d4083811600c64cb89b1005e09b4242815709720c945d78bcf086e1a34342868b0bfe1ac434f86ad010600dc02888030d86284c1f9844700622edc4fe842509b633fc24c403189d200bc13689fb0452034c002800f03be2d9c011897d015e255401880bd0e16070419d83a904ce22b43374083932e00bc5d7868b0d5a1a1450e815711fe028c623892515c61bc2026c06d13fe17544d8802f04da22fc461808313c2022c0bf8a3912aa045c58c892516be011c318868512fa2874026870713f905fe0418190811707444f040839362020c01b805107fa24945af8685143a022c5db89fd04fe2ccc5ac817312fa22444aa811708fe2e4a045c9b107fa2d7c342869f124a109c028848513f612cc44889550116) (ReplayFast.packedGroup 6 0x3f40ec81b387f627bc13f84c3036508fe05589d303b227f40b082da81fb0fec48f40ab81fa064402185810ada02ac38583fb13e22b743928c2281fb08fc4e98161008606440ec807d0d161bb40e88955098a10fc07e423f8322274c0218581006e0764165823f00fa1a2c37682948597045c524870f19ca30f426c80e708c50a560e886ff12f906460d78190845308a44f8422f883208ba0f1c0510b56078a0ecc26f0e1507462c089fe82b709b44d840ff84de23cc03e40fd93a608fc67340d396922d7c03c815d128902f6262848e809b2d7c0ad4043809a27140218639017a0c2408f40bd808601344e284c9017a0ff448b841d134e00bc08f8bb701f22fc46338739129605343858c1b12e102f614c804d8086013405e83fd0c72034c18481cf008602f4026857f099e107421686df0d0e034c61183190e15034e2bf83fd099e07445db80d301fa03fc48a40fd883a1cf407e842d136e02e436f86dd04fe2cf43438a1d0d3a215a0e8c3fd05ea073e203892c81a7034c39e80ff9132106c49740d381a626ca07ec41d0e7a2b4a026c04d008602f40e780fd063203fa026c043017a01340e7ca630af60742026c043098a26c405e83fd16be1a1434f868d0e0a09b44928037059601345db89fd04fe290c1fb822513ea11e465c8ce114ea073c0ec87dc809b02f44d88043098a0ff449288c300a222fc01b89fb04462a245a0827d13fa0fcc2b3805b0c5a128450d864f0416013205ec295008602f431c8309035d0a5602180bd0afe18e414a8229156a133c5b14295812a08a61fd891f0a0e26b205ec043017a15ec4fd8639061227841148037117e010c05e857b13f6230c43d830d098a26c44f08a6316aa2494211804704da00bc5af88ab0d1a1a1c0ef89350d620a5411281f705f213a44fa8a6b07d108a602184c5136218e416f870b0c2209ec3d28607075e058455840bd93c2010c31c80bd061204ea07fc0430c721c2c3088607075e03fa05ec8c3117e00dc0218639136209b416584c505be02f443d82fd077608a415585eb0b7e1b0a114c04306ae17fc31c877b0f0611a418f84a109b102f6021863913f608a42ef87810f3e039c2f785e70f761fe43cb87fd017a255216fc26d012a2d7c4928685008e108c50e86d514462e8c383827d02e627f42de897d19c212242b2847b0a02117416f42cb8c721c2c30382ca863f1d641bd859c8633014401b87890bc22cac65c85ab07e6145c1c14309848613ec580854501ce085c39842f9890a15a2105c03704150b2e13d82ca85230a445fd42f58a0e2e92165c611102103fe07f87828553008405685550b9503fe18f87e8808b15f44f640438086040c02282a9139a01ec457894b07f626fc0288a1301fe0fcc617845101821ecc0b141498d161bb40a442a9808a010c08188bf05e2014416589610552058a165c05107e6114450985ab156a03fc6178c310182327460582cb02c62432165cc9d09ae00dc16582f3880e281a178c3fb006e2ad44f889511172247c26b802d083a058c2bb857d13de27b43118c2f095a057443d8173031e07145b08ab3007e2a32165c27f1026008c23e80f70f35058e21f84c30bf503062878ab3143611e2022c043020601144e684d700f6045c0608169079e077466c818f032a0fec4df8bef023f101c4e440c1808a01ec4e681031492045c019804314ce22bc4b883fb091226fc0288a1308f203041f98c55098611441f48437185e11ec05387a4808b010c0818163023e0fec5248ab51262261c4f8841d029a01442618045055315dc2be8a0b14522822022c051022e00cc44c8045036226e2151c3c707760c5a08fc11709ae05a41e781dd032a063c0b98cd9023e292455a82a907f625dc48f814d083a130c0f087dd05461f42154c05108f22fbc1f984a70f4107860a683590006301a0b1c04302c6276c1fd89f118461a1c36f84c3080e1f340f08a0882c7010c08188bf0e16135c524811717c609bc1548051142611e41f985ab043a114407f83c3185e2acc64e8a0f158a058a154c3fb12ee1224261840708f627b421b8477160209ec3cc422187e6302c33041818a1213fa0b1c6730cee285461a834a82b705344b5404380862712085c4d718a2062c07b8cd281ff135c060805b158e286a060cbb70c46014426b847907e6016c3d084510785010e02189fe808b045c0b480730f2617bc24087e68087040c07f815b008601140ae8954808b2924670404393a60f3c4fe822113c22ad449284d702c6255401689d3118222f45de843f0d0a1a243458a1d14321a6c3768cb9146a2ccc4be8009008a010c0c089e909120304249810b05f1058e55a892513fa09fc46188bf022e05a40ee818f032a2fbc4fd85710f8a30c4509415b82c6052c0ad897d149225520b1c9fd044227841378ab5124a27f413f807d0d1a1a143448a7d143a1a6c51a800100120aa44aa843f018a030416e8101136200d40d889fb0ae2058a154c9fd156a2494137807d0d0a287451a80090d161bb450c868d14fa09fc0198117149225f42448b3f142611e462a822507d20a9c21b834684432ad4492870708021a4c4fd86870442274c1548bbd01fa05345af8b3c855300dc03e826d10c626c2110cab5124a1c1c34986871845082e3f88a4a83c700d40f140ff8206188c26b80ff176e082c1e787cf1032))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c140848512050a2e20d89b5038e2352140c02f179e057446d424f849e056c13cc8d11836096648188e111da22240178872849f306c11fc41b047e232c43884c3119e0534116856f18ce00bc466423f920a15bc11f824b10fe08b4475424b97d61b7444488e0847f15bc20d802f030a062625a8902830b10b436f86870d8e2382043c1750c4d01e603c80870293236c4708149177904ee0b188da810f01e4043809d072205c4473813b11b5060e4738cfb11b504ee09081070e5d021e03c888311b62ef434386df110a24240b1856f120a04ec448890280f301e404e808702da258c385841b030a234447388e1113e06240ba81830a9a1cdc2528748810f01e404e823e800f106c0be8be910ea001c0438bea847f1c2c20d8161030a23444738883099606242b9856f121224140fe868b0d5a1bb410d80af007608fc21b84950bfe0f9c2738b0f0c3e2e5a11fc3e915d2187c1a285fd027a17fc0b98b75092907f63bb8c088313132c0b0842d18ce1b74000802f143a06220c2c1610836141426d872b11a2239c481817d010e21d45f54079830a106c468870b11c22f8c244829d121201e448184d70307106c03c890309120a7448484c30176060c21b847b04e230220c1c883160207f4476817304e2078203cca6d03061a1437481e100f21244000835b10c906264768b1101090616524841b11a21c2c441890302c22c240b981850312176c476802f146609c45b08685144a287411ec4110e4508de33d818084530e44445422383de098210dc441086907f601d83e9086a2aa4256413b831604ea0f1c1651919074614282c4838f15bc5f841b38dea02ea0cac4b508321a1434f8048831f0a1c5f24181883212d462d415b89ea13ec11e8541160209e42a9876d0502049c1f985cd0d6504ee26b8587179630bc2568451089a08d430f8ae90a8a060429f4131821602ea08bca451305042e08b83f10215045e2c18b2f0a160fc4228844d0ac61af4314823515d214fa085c58305161692006c485001903f62f284a881a709f41418857007e0fcc22882c88183163c26e82368157012c0cd8b651801020e0cd888704b21f1a026c159097205f449d88208087010c09880c10531010e09880ab006e218c0418131015601340608043117e034c2c680fd0c720bc207ec10b09ae0f3c1fd8cc7156a045c0b481dd02e6086c5af86870dbe06cc49080e789861f32069c1310182020c1fd804d156a010c2c082288107020c09880c113c1020e09880ab006e218c0268ab5124a020c0698685143a1c1c4fe8083009a010c09880ab03a22554262843f17a232e4244897c8107013404180ab02d2045c0988037008622fc2c688c3079e135c0ee818f032a2acc5ee85cb1789020e0268a49015605a408b813102b600dc02188bf03a2230c670897d098a122423d82a91615013609880ab006e218c09880c1008615b404180e70d96013414c80fd07f6130c44c891281fb0fec66381b2809b010c0988083009a2712041c037117e02540258082809b04c40ad80e701822784026813b01a61a1416780fc82771de449140fd8f1627da026c1310156039c06088bf124a056c461824b01fa1a14026807c81fb287438381fc81cf04c45aa80c101fa071c05580430b02136401b82990ada039c09d40fd808604c42c08b55018202ac4e28a7903c624944f080fd18ea2f6c4aa41e389b200dc073c11702d2114c2318bf301ce172c06e413b83c60fec26484b513d504c6021858b027602ac18c8130827702ac021858f026201442d5813a826306bc098421b87f6244c4b4841d03c1078e1fd889917e2250a09dca130a22156c02883f3079e00dc45f822309ae11342568a8b158e14942e2832f0c9d04c6021858b16aa2714021858b026204ec055804317f6157450989e0826302ac0f189f50086163c31184d702760f3c01b88bf0262228410d89aa8263078c4fa8925047e010c2c78c65027615b4544827d0f4e2a3c0ca817316be1a1450c80430ada2a2413e80ab02b622fc127840f13c225f45168525166e04c40e18bc512a9093e0f0897c847f010c2c7862309ae04ec05583cf006e22fc4ef88bb043701441f98a13089a14445638a8b047e193a0f1c13b092e088c4f04115829a1a143458a190dda2a5a07ec0d30d0a28745d18a2302e609f42de40ab8156012c04a8037008622fc07e8083963201c429b83e901062b9a07ec0430b162d54055c0ab01fa03065db80c081fb010c2c580430b1e02ac38588bf1426156c1658a130ab61c2c45f824e81570a6405580fd018300dc02188bf0b1616340f18479022a284c2ec852901820fa45e68c2f14a903f60558043117e2edc2c78a130ab6157416d829501fa18e402885ab07e6016c5db854b035a28b411187a504f6125c26b8c6508a212b410d816f078607143e187b70f7a1e341c983ed063a1b3214ac29500a2045c546820b00b62edc62c8a1304462d7426b84ad0b8a2d5c54a42db849e0b2e07e8a1300a216ac1f9805b176e00dc111827b09ae319422884ad02de30bc1e1864f0c6e082c1a78b570b89093e12782958f12014408b8a8d0b56135c1b684ac849f014408b8a8d0416016c5db8c5915da284c111827b16ba093c26b84ad0b8a0c840e18b57069d08fe105867083c714c450940fd8f1201441f98451185e078a055c0ab047e) (ReplayFast.packedGroup 6 0x302c4da8b43005e0bfc5d781230d0a300450e8a1903c61bec4c1411580220144509841b03ae15bc0bf8c55151a15cc1f9844d08a209e401285ab006e13e4574852b07ce05ec08d89d717de0d0c142811504ce09d41028021060d05ee0088051151a04042b684cb07e6114413c802502460ca4191817b0c3e04ec337816b0bfe182c2fc870b069e09a4614868b0dda320c4b68bd5127105ee2658011012e0a7c0fe84df137225845ea888d087e18541ed817b05aa214a0bfc1d70ada132c0ab8011012e09e40128051006e03c40f181c7181600bc0118baf014a1a143448a1d14321a6c37d8ad713061f644ae40f18d8601441f9844d08a2284c2d582490a1e151454685c106620d742f580f102fe0c5c06a861f06860a1413185fd04ea19940d9870a83af132c008805107e61144509809704f200942168cfb162e1b7c01786eb05023154546828718162d0c17f81231802075a143c01100a216ac4a389d703af24540eb896c850301442d580370d8610dc4a38c9512da275c62f4279802201442d5803700862c6c45f809b048a2bb4579830b14262d0c50785990d850306060801084132dac103c27303d308ec028803703ce2b0407680cb8646032a0d8c3e316b62d0a0d0c051006e284c25f83f283130144594413b80a22a342d583f3089a11444eb81230bca151457483450c3e17f433a860b0946221a04ec0a1013904c613980e8822b01441f9844d08a2284c2d58c55151a098413181eb07c614a457482c1067a0d0c1ee40e9802201441f984511426009401b823b16d603a427184fb1816146410382ff0197032c09140e980a20fcc22685ab006e1b0c0f4820901b6049a073c037048613ec58081b10a8a10dc2ee40c180da0302066c011036a201c028858b198a14a43898a8c817706841498714813b004401b802500a20fcc2288a130b562ce4579887914e2046c1058cc50d861dfc05c8a170f02033406d80d5071206742d881ef0eca1d0c587831b12c605842f8833d05c60cd43b5407980f2040a02ec58102050046074840901ce23b405d8907081204c4008809d081223445148b2f0e32142c580803f088e0174481824f022901762048a29007e220c02e850b013a234420e8011150e24242bf8add02761b745878a1d0c522e7c42b40bb8812039c4768011013a220c02e80bb177a308c46d870b047220545f084fb09fa086c0c440e7881202744688011053e141c5af89090176241c098850b0b0208f408140bb8d0e1b7c0738010813b0174204828712061064008824f04f2079c02b8c8101760a0404e428780220174204829f139e0a5c483857704f2079c02b8c81017604ec140c6df0a2e17d434381d90d6e01f213cc40911da00445af86870dbe02ee008840900ae130c3e68907145202ea12cc2510fed04562428114849f0a7c2b6857f0015092e00e803f16e604da11fc3ad0e0505265148b2f0a1600fc0a4423d8c4616042b1423582ea2dbc5c8422d8836330a100c41b0ae6319a0fec92f0ae624c20f1c92f0ade24b20e3c9b70ade26d20d9c74105721f2a0bfc53d15ee14fa008c01102fd063e218857307f1063602b83b70e2a2d140c681c5031d06561e78a8b070903062c581030c7203020c7c03b0c31061612e85f4822b107425a8beb022a1b720a4c447022b287434f8085093209f422540f98ada03e408140798f6a1dea008c409002201e2006ca1d001901e61fd88f88023102400881b300f1034e34386a504022eba008c40901a6052445f8079120e045400884c319020a1c66e8275045a06840cf81850ae633e4484823519bd004608a8aff0102240c47088e702ee0044001802f17a62a8c35385530dc2173c4824115822a05220c1c48917b5045657f8183120e130c4b1816d00760a1c57e8cdd15f605cc0cf81850ada15cc67c890911c21c2c47681fd091200bc0da8807022a2f3c28784a3142217fc26a418395fe241c04088e11206239c0088287005e2bec55140d3881201e4069818f00f1056e0cd8a47026d034e68980d3050e240c46d81951779034e68980570bea0a1c0f3870b120623b40ca8a3280f322fc03c80d28263101c48240d38262241a04ec8db0b3e240a004c009010900360be823d001901e645f80790306071c04e80d303c6056c261818511a2239c47088ed02ea227c017854f171a287c39141e380f2060c0e3809d01a633e426188dd08360614633842d00021b7450e88d11622215a069c4c3047e056c60d8349083623440f1856d0ae624241f8834904ea2d342c48bbd050a1a1450e80d283c72fc40f188d4847f130c67c841b17e2306c46d41e3805e2c5c5f888d2838f060c03c81c7098632e41f8815b079606142b6857311c223b44848489029a00bc13a84d717b62f3c46d85ff04362fe433982ed0c3e1f8a0e3c18300f232e467c81c70986106c5f888da838f33e4261841b085a061436f83870dd617fc64188770459061620d8185005e23b20c1c07903c6060c0e3855304f1071e48188d111b62ef4343855111cd06264688905120615bc1254183830601e411f81888307078c03c8c1b083624142b781828313062420d81c7120a15bc5f8824b11b1071e20d88c9038e233a0f1c07903c6056c468825904ea2efa0f1c4c300f2093c20d88e303c624142b78bf1049623220f1c4c3079609d40f185ff17c2)) (q (ReplayFast.packedGroup 6 0x27c2042c68b0d5a1a1434f815702fa223c22d81808063004445f8001006e1f7c04d80bf00a216ac5158af3167209141198aed077e021417787090e1600c41d58341073e05bc59082b706c902fe1fd801100021f7c0d340b982ea335a003c97307f6000456581eb003e02145228c37002222fc124858307722a3466d84d102020ea41e283170226051c003893303810276198847881170914042c275066e207a027cc37000100c652886110b0a0622003c02f184d00061fd8001000e27ba000c3fb000e004400080970062013c20d804312e6312c0ec89be809f0fec00380110002025c68d80310836004404b804312e62c5c017804f117207cc4d6404f8022010c53b8bf112a100c62bb89be801b0a141224001800e0fec4f783fb000e00044b980110086247c1fd84c31172106c008809b117e00dc00689ad058608ec4f6856f085a2fc436f86dd12a21a1c50e89dd003a00fc1e8846d010a1c2c13e816116da0afa006c3fb083600bc45c8011001a1c2c0b08c67040215bc4f882c713d900361fd88b90022026c1e58275001a1a1c36f842d0ada0744122400d977a1b1c67789508003001c1fd89ef07f600342658007137e247c3e686df0dba1a1c50e8a3500022eba006c00d000e0fec4f7400d806215bc2b9856d083606b401284cb000e004401b83fb123e27c44f688b902ae092457a89ad005e2ebc34286890d16287450c869b0d5a1bec4bb800d0092022c160804f02e62d840dd803f1479013e45c8037110e096c1a0809d0fb2013c07e8ad0813b1c2c017817112a2092c09b82dd017e2a32045c01104920094003803704fa0a0c14288570e4612a401f81730bca2a34443831704ba03b2024c3a907820f4c59a400d802209241fd827518360f3400689508063001c1fd891f0836132c21686dd143a0fec58b8001005e021413e8afb1359003613e8a9110ad001e0188279000e0034012801100a216ac4cd822d131a268407c84b517e21f3444c80c112821b744c480a115361a7c1c580488063132c13c8007001a009400880510b5608b407c8b1717e2030460b8003005e028436f80cd0dd61a94081863909ba104c0188c7b1992063c21b8985136e31c44af4031936607cc4ad400d802209e4003800d131a26842bb80b50986058c3e689410dbe1a1c03e87e501560272006c00d05e609e40038011004a01441f9845102ae003401880bb1396132c50985ab0a1e2acc5f78317151a257c1948163087e2f442b68a630912282c09d89848063272c2658011006e284c01280510b5602844978b3915e621e4538841d0236082c66286c30172253406d80d5131e1cec3a18745130a298c20b81a9091205d43548bfe801b055c265801100a20fcc228803704f2001c01285ab0836003405d808b181600c40118c1719f6312c58b86df04d200bc37580e7014e191c0658a8c81cf284c1408aa11685022e008805107e6114450980250b56143c5598bef062e2a341948323011613ec3d5408b8836132c008802501d215b42bb85731296273421f8bd10276168a018c56f08dd0036008805107e6114401b8a13004a16ac0508b3915e621e4538811b198a1b0c4a680d5131e1d0c3a085770946245c1688970800f039c13c80071342004404b815700a224bc501864b07e5001e0038011012e039c117827900a224444cd84b5001a267c2b78bf1085a250436e888912ce302c600400d933612d4008802500a216ac01b8ba704922624546802f031200342b989a30116250423f811309b62024509850f0061022e448899a801b2fc46338941027e33c45dd87e4800f004404b80e7045e09e40288007001a078c6258b1704d200bc48a81e916d500360088097045e0144104800d0ade071c500802f15ca1542003c1570996004404b80e7045e09e4028805f174e09245468101000e24a4551802f175e2c5c2d6868b0ada07f42ff86ad0dda070451883a9086e200c26d8676800f0044073805104922a340c48101174e132c04b822f04f200942d5803701e211fc08984db1012284c287800d0ae6001c0188a050c92261a018c3170a5213e427986c1011600c431082c106fe2c3c57486130702340a003c011012e08bc5d3800d0ae6014423f85ab04922a340898a130a1e0c5c0c485291012055c0578341027a0e940d580070cea2812006cc17162e1b74017800d136503c613c8011012e039c1178ba701d215cc2b6805104922a3426d88090a86143c0788247179903c60ab8025002201442d583f3000e113c50286c11a0a048a074c4cb162e00bc56940e781e209e44d084cb04f203c4008805107e6111c04b8115145603a413482bb18521a2435f80e705e50456008809704f203c4497841d02ae132c02883f3089a111c01285ab03ae26dc0178baf080e1a14344868b140e05fc50e8a190d7e1ab4376824915d21bec54685f1130a04044eb81c112be2f5421f86150906125432e81f881e3004404b82790262106c13c811502f615b42b9856f133e004402883f3089a114450980250b56092428789891346130c01786c102761f944b380f109122ba42958bcf0c3e2c8a0bdc01100a209e40bd8c0b002226242618163005e25046338c010fc905ee012801100a216ac4c484c302c600bc4a08c6713ae1f9208ac41b002201441f984511426025c13c81d70ade05fc62a8a8d022a) (ReplayFast.packedGroup 6 0x71c13f861b102a0762031c027008210fc0848bbd0c2a1a240f382d70d06018c106408b881a07f2006c02b15ea022c45f802b001a02f601281fc801b026c51580e70019022e0158af507d622fc015800108020454006c54b0476026c01e8273001a0952015c1d103f200ac02180110116071a033c233002100ae0fc802b01ee04ec0bc8c1b117e05ec020802f085207f410281630912053431886c716c2078c34581730436032c376806703ae10dc05e417b95de00420bccaef117e1c2c0088161085201040178b6102e62c241028161085201040178b6102e628cc34586ed03fa058c31886ff03c6032c0eb413b95de009207bc17d03d203dc08fc403002103de58e81fc8197086c26b84ad0c3e0316574804e80cf09d401d816907d22ba419e826304ca0a0c14280211961013e01d84e7161e0fa2015c1d10056010c033804f031e06a4045c91b1649019e021822f02ba10fc5de88910d0a1a2450e869b00ce022c0628891177a1a2434d843f02ba010c07b848917ad031659282d3030232e4097408b8e16030c16e8109018a0e840654067813a2c94045402b839e22fc01581f900ce01dc0088bbd11221a240f1869b19720b4c0b140f7835632e409d4077887e03dc344869b01860424008406780ce08140bc4067887e03dc344869b0186040403b402b80ce010c01289b503fe048c015811e81ef299c3bb870a80cf07e4033840d03fe10fc0848bbd11221854344811705ba1a6c38582d3197205ea033c54b0322004404d80668187299c061870a80cf2bcc59c8c0b034203dc033402b821200aa0bec40103d103e620080f8805700ac02082270d01051e0be8146826305d40984237880203c2119c40303d103a65c780e880030004233422f80022d22116c00118e9087600087b0841f0004460420b800227f2104c0011125081600088c28403000445e41ff8002254a0fec00113f507e600089b083d300044f041e3800227d20ebc00113fd07460008996839f00044aa41c7800227120d9c001115106be00089f88357000447d41a98002235a0d3c00112b1063e0008948830300044e0417f8002262a0bdc00112f505de000893682c700044be4155800225aa0a3c00112f104ee00088de826300044ba412f800225ba091c0011385047e00088fc822f00044f94115800222ea07cc001129d03ce00088f681e300044d540ed8002277a074c0011379039e00088b4819b00044f240cb800223ba05fc001135d027600089a481170004474404f80022512022c001124900962068011800223fa007c0010086262a004c265025e008a003c3f5043a28ba000c0010022001c0218009004a03d40088009008a0004012800e808b00040128045049e002400383fb0022010c53b89e70832226407a89ac808b0044004804b000e0fec0128001137e271c5db83f31392111c0228025000e15b42bc81028013001c1fd8025001200440218037122e244448f804f014224a4127805107e62bcc59c8419088e062404581ff19f605dc40587d9121901164c0808a804b00440038043004a0004065805100b60fcc2d5844d08a2011404e8c93017d0276065801100022edc00481ce808b101c02280cd02ae132c00880cb00022edc0038043004a01441f984510b56016c1fd804f19260c5c04e8a130a2200dc4da8b5f04da1a343458ac914fa1ab4504862301821c2c1d68acd047e05cc15286d30e2903062268a8b079219c433784a30181011600880450195033600080cb00222edc0038043041d032e066868b0dda032c00880010012001c1fd891f0096010c53b8973080e27b45808243086e2a3464a8c63010a25da066c0cb0002002400383fb123e26fc611838e8197000400383fb0022002448f804b008625cc4df8cc7159227c43118407192e27b2027c009009e247a045c23717d5003e02883f3176e003c045409d806e292c04e40bf862e2a6c05f40c197721c5205fc5e115be02da045c0fb08a9003e276800f0d8502160cd88c519f90026008800900a216ac0038043004a0204027800107e62dac07980a115e6029c080808b010a284c2888bb709a2082c05f856d049e32fc226862d01820ef438540c182ae0eb456c8c22817f00440048007008601440408001004a013c05083f316d603cc0458af3065a089404285ab09e20a44385408b8022001c021800100122edc107408580220024022c001000e2edc08f400980020044003804312e60fec04080a1137e1074042856d049e15fc02289f1110226b4663802f16be1a14344868b143a286434d86ad01161bec4bb8c1b158600244a8408b89a2001c385827b02aa0eb42158755038219a43ad40858022001c021897309a20fec04080a1137e1cf44d68881034d002613e800915ad013e0008011000e010c0508a2c800f00040038011012e0fec48f8bb7039d00c601b808a800f013c01880850022001c0008bb7083a101c4da802f175e1a1450e8a190df6045a018c011000e00045db8031041d02160038001006233c4385801100a20fcc2238bb7083a083c4ea8407136a28043bb827117aa1a34342868b12ba1b2450e8a190d5a1bec4c180af04d616145044007800230dc01881af000e0fec4d6870b04e200041fd841d006225cc0178baf0d0a287450c86fb12ee1a2c356868d0d92055c5ea8951015e02144f3858504d6))) (q (q (ReplayFast.packedGroup 6 0x122c34586ed0d1a1ac4342814b005e09c421284b3022a320c21c843d0c06016463b8a3b0026294a02cc6b114fa151c02c867f06c21be4275800480b715d426289e280b30a9c2a782ac80631d0c1c08782805704141d9890e801b09b40fc4007800e003410540258c720172006c02b001a020401280310086027c008802700ca058c36386890d360b4c0e782330d8e1a2c376814d091222fc1028a290a16016c11e81d7098a1bfc5e7848f0e1617fc21b816900b22c7c31686bd06aa18ea032ca4918ca073c0eb840302ba10fc5de84c503d21a2c51486ed003a125462880518c0e1c2a018c025117e00343ef810b00cd009600681fd0062010c012403183fa00ac006840d002205f40fe88bf040a026c577805100621614616870b14ce18440b781d70c0e019203cc4030199016600b801d1202016203ac59b195101962ef87ec80a3062c55288bf006e091414483bf0c5a0e9a015c02b046601440f18427117e042c23981c71602121425981f902921452028c08b0057003400880430fbe064404d802a808f103408b400d801a0742015c05114562ce41f9818909da091a006c00d008e1c2c1d6802b00e9011e01584c700f2011a026c591009900ae032800d053e020405084c702c600ac2fb8101167207a2032c065001a0a7c04080a100f21c2c1d6826f098e056410288bf18521a2c43e86ad03c607040808b3903d210040ce8b8115d60da40fe40799836019203ac0c30021011e0b18047002101b611381f480cb073c083800d098e1c340b18049887e054c263810717b618545de8049090e1a2c0f886ad0dda1a5c0e082e10929018e26d84c70e65013e2698768808f05040868027126602e2020ca5f00f90036003800d0416071c61b81cf0092021c0b1400d800e003410581c7186e01040b18175028230440fc404183f201041388b4a808307e40178baf0d161ab434686c90d0a07f4003820b02fa02bc62082891836078c549870b00c6075a015c17501a61aac05c400d801a22fc003820b038e08142c182490056154c44084fb055e0c22015cbb703d217dc0b180af02ae011c211858303f200bc5d7839716c21a34342868b03c605cc3648a1d0d5a32ac511870b04fa09c40318ac303ad003605e88bf038e0044003820b021608ca003c00d03a2001c020806500f6004401b854b01020034050802b0b160314114806d009e079c36285350e6a041c07c81fe80db00dc50980e715e500ae03d804100ca004401b84c701921c2c0068081014200ac0368075009202d203ac2770a2501b60288b9c80570104032807b0022131c01b854b01020034050800b09b602cc03680790b1a035419d8711005614ec2f28075126a14d206aca671661032613f826f016230a401f87ee8163055c1d6826f01fe30a4346868b14fa1ab45e3404f809e03b44da870702ae287c150404f96fe08da026c03b17c209dc64588150472097c188831309ee13f40928b0f0162038a003c07b008201940088081001a028413f854b000e01342c580c50ebe013c0d1874d02ea058a062c54b05d5013e05785e10321013627d8b010486288462e80db1001001e263804100ca004401d8081001a028413f854b009a02d40288af3009e001a05ac157016a1a4c34a86ad0dd61a1c26380c502ea3032062c2a102a902d63838131166502ce04084db034a1d2c0ba8146809f00ec028806d15e62ce4595847f0b56044c4a6887907d2013c06a80db068618ac2fe80b30e16182c26f85b30eb902ce1a4815904f60d4a026c04101020034050806500222d2c13f854b01020d24026826f075a09ec0f18205117e1d4c3aa819d05622e0203dc041038d0196020800d085201940bf827f016a186a032c0650082073c5de8685143a2c940e34065881a043402f80410852055c2638bb10252047408c868502e62874592807b036603a40918181016604ba020c04100ca0042020c08b15ea0102061c10d098e243a024c0c303f10106020808b0091010645f813b009210a40fc8205021a009c0208157098e04a408e8b610806078c0b1817303d2030c059c0af027a086c1a280c480cb017c0248af5001a064411d820708f1012600880b303f200bc12488bf027610a42a5820502ae131c5d786850d16287450c86ad0df6058c061804908f2275c0808b7103c501260178baf0d0a287450c86fb02c602bc34586ad0d1a1b240ab8205006e092445f81e9008e288c5d1839704fa05cc0f18b83026e067419d8b810e1609c403181d70b0e012407e82c100ca096c06440c3805e2ebc34586ad0d121a6c2638157039e041c21f8ad70376051406140fd806e080c07e8bdc829f053c10e40b3816607f20a2c0a506cd02ce059813b001a05f401d85210852152c0088051181617d40fc87e502c600bc0ba84890d8e0784342826914320022073ca0f18aa0512059c5210a96004401b80b302fa01441fa80e7036214640a2c59907d102ce01b8521001a152c13a8391080207a40288c0b02e2008c1fa8221016629c415a82bb151a148c6768b42827700340e8411996de046208ec1450469045659d8b2c801715b4531800a8053057c014400d835a0032060c5d9018100a60148baa82130d7c08e40f7990e07ca005c29f0015039e0f58b5a80c70564135402b8eae1df2006c02b001a010c008803d0852022c27d8063039e) (ReplayFast.packedGroup 6 0x2c385800304d21104221804d052e098c19e8ca70081000e263804d00220114002843700161c2c0018adb000e08242448830800f000c0088005035a0114220804b00662a1404b800b0e16001c5878629011e003c17f811b08fe01cc5258021011215ac2468567100e03042c74021860212bc65a84ad01b2030426f400f808a0a5c0028045009600cc5428b0f0c52324c04b8abb0ad62014292850d14ca087c1b1400780161c2c0088045009600cc0018adb03de008c00380ea8007004400281ad008a012c0198a85086e002c385800f0006059c0578c01194a2f140108ca7032e07b4587402180963004049825d1871003e005838f0089002e008800b001e00840228097013a001421b826f064a02fc0558c1502a900860078033008a012c0f38023015a001406780d1150a013465380eb08d6029c1f381e4801f0114025800f14fe0132007c045012e003c13781c6801f0d240d6804502e2025c010800b03f230a434586ed001e01140258a57000a10dc0228097035a03d4452803c801f0564614868d14fa0eb41a481ad02e2002c0fc802f006a011400787bc805f01140258005009a049c64981e701061a8c5a7400f8096025c0078073056608c455f400f844a0c9c153800f07b1002e008805b035a00bc26d8045012e07c41a48159001609ec0b884c70f7d016e01781ad008a013468d8005086e025c0f883490886110413d8ca7052e098c0208345000500be02681ad00b6137c311804500ca00bc3338ace805f07c40228097069209ec005804b035a00dc002802f088602ac0b6810901b62d4c03940658c4619ac567405b809a01140258c93035a00dc04b834900b60f6455f88a680b706b4022804d012e00140f8834900ca18442e38a4d0c3a17e4093886f12c6002c13d816d069a1ef402d834e80cb06b40228097000a00bc0558349035a258c0f8800b04f605b408487bd0f7e016e06d81b70f1900be0228097000a07c41a482f702e2002c13d8108801f09f4118400b86922eca002c045009a001401b80970086012c07a8ab703ce03ac56f82690046001e0b980a506b2058a002c0070016011404b804303a207e4007803707d213b42638045009600bc5d7868b0dda1ab434686b102ae00dc1f484e901d605cc14b805b03760404039822500ca31ec64a806704da2ffc0fb80050e16077c16b802304ce115c099837501c202da033c045012e06040cd812e80cb01140ab802f175e1a2c35680eb02e62dda007c05b006e0fa40fc80451a3600dc04b804b005e01940d9800f02ae2ebc34586ad009a0a5c0758b7d02e60a6c0338ab3139a01cc2628b8680cb001c5af868b0d5a002c02280970086012c14b80eb194e2df40b983a5156601cc080806503a1019e311802480cb055c5d0405b800e01140058065000e01140058067006e025c02184db01f6117c02d8007008a002c18a830d0602346c01b8bdd00cf03bc0754065833e03aa02ec1fd0af6071a02dc53907d1011600380448007131c1168157091e1ba43778a190d1e2e34001802f02aa2e1405f4059812e004420180391a1607a201ccbb10d161ab401c404d800e002a024c01f169d010611185ae807b162c0814015815227a4593801480170114004c009001600ee119803a8017002400584c702ae00f404b80108017002c0e8403d821a34445d8403b812e33a40794039898e2b82016c15d029a05da005c09715fe019a004c1c7001200b400581d10092073a016c00b03a2131c0e7818302c5002e105802d0016074460d8157098e346c0258349040a083c100816301ee12240fc8b5f005e09b434686850d162e6c5e78a7d0d5a10dc21e803903d20f9421086790a8e15242c9805b0e3d00e6019804b14260fa462a80730202044c08d8b8b008100b600581d1009a055c051802d0022131c5d886890d161a0c3568403037605cc378808d01e200fc036402d821a0042014c375123205aa005c70b02c2002c0e3870b03b2074426383ad00fa1a2c3568151039d002e0e381d90e1601f434586ad03a2131c1208bff02e60044019804b098e002c3e34021831e00b42638a7311222f6c344818109121a6c0ad812e801709f405840098016010c00480110cfa004e0b180270d8e1a2434d82d3039d0026021801118d608cc013801302c6201c01d80691902015c0b480430912053436386850d1628643768029139e02ec228828f062e044417380dd00420022014c807036a00ec0348c8102d22abc07283ef031a1c9c287850905ce09741498a6f155a044428f80df032a10dc53c8bac8027201c01d8069190205a40218269154e1a2c37680130326273c05d8451051e0c5c08882a305ce03840ee843709622eb40b14013900e06d401d83ef04ae0632005c0130416071c005870b008607640088aa70d121a6c0e7803d087e100c01481e9014a2a7a005c1c700860044119870b03b2002c02c81628017015c55388bf040a1a2c3768685143200e40b084890dfe075c0f38023014a04ac0b9871504fa0e2c174800b147e290411281fd09f62b52005c00b01960312009c0130086073c03b81f880271c2c3d2827b0416010c00881c702c2009c03f868b0dda010c0fc8227080607a402c81630dfe075c00985210ae2162c12c40138402083c45f820503fa004c0f181930195016602b8043030e0ec40c285c88027)) (q (ReplayFast.packedGroup 6 0x5c03d8015002600440038065003a00a4016800a803318e400b807b00fa010c1d98013002210cc1978a5d0556074452d806700c9005e31c807d00860ecc00a8013002e01e429881d1003210dc02780070c7200f200cc01300fa010c1d980170a6e0744003863900f214c41f4801b009e157c60240178c7201f402183b30026004401c832f14ba14cc0e8800700ca011452d83e900d2006400b8219011200ec2b28037011600c2022c013065e18e4155403d803a08b405186db03c500e601c803c8087004c1128639008a15b403c807d01462ef43468a7d055a0036021800c807318e401c40458c7200e4024883700fa2dec25b8044809318e4009803d14ba0cbc03e805d0af614cc10080a3041e05745de868b0dda012432a86010c0a20d441984e109d61be4155867f087620ba024c83b157a1334022c1e3000e074201cc4df000e136200ac015000201f438583af14ce05bc30387d6802b00e43da8014807300540038bd8802b005401f4037861608642b2863480530cbc2f4806d0b2e0c2c3194015802618e4003805700521a4401c8bf3002900a6533870b00fa00a4137801100ca01f41d780010026089431c87c90d1a29f436487c1054e0ab402e85750cb619542998a5d156220a43fa87d7108220fc1b8806b0ba608542e885bb05ca0b643ce82cd0e0100a603e870b075e299c00080130fa220ec1a88767037e07ec3b04013802218e4014803f000e019402684d9006e00e4348801300ae020a00ec057000e059400e40138002004a00ec0a9003900de008803f03a6072c0268037007e001c31c8a7909b2299c02887e0803b1a443178633026a007404f400b8016075401e403b827e028401640378132007c0244029802218e401b803b039600a201dc011006e00fc03281c5039a070c02b802d007601843d787ac80771e543c786590f2100de31c803700761a44041804c807f004402f80048077001c0268077012500de31c804d006b0214027852f00f500c631c80ab00f21f743f4863f0fd500ae02f801080530cac053402783ce09dc0464015815e15b431e803480230044026803b003e0242008c269006e00c43e4868514321a240088729004e01f431c80450e8602ac048807700520214051803f00b61a44015801500a50116134803700621f2434586ad0d0a286434686c900fa18e403c807b012201dc014801f00b60ccc0b98c03025a06f4385805306e60ddc60286910a5e031a018c15d014500ae266802a80230004008803102de05c402b807700b500c600883750053011404840118c7204fc03c80310bfe01441bc8029002100c631c8079015604fc018863900f202ac0874037809602440264029805217fc1c080310e7e33cc32e80ad0e8900a600087b500521d0c39f86570e8d004631c803d011e00dc038801114ba085c1f44029800e00a2047c0b101560174047823281631dbc01886590ef501ce181830f00e502be05780350cb2193443540af806a211c31f884480670194019409b843201b2010c09b0041020617d830500e5017e02f808080df017c090406d80be01b2034c05f00d1019e02f8066802301bc008407180e2004201bc0370021019603280108097012c0084029805205c2043c077010d02b633183b4805b000401640ab94c601f2037c04b00dd01c602580708153015c09c40a5800207fa051c001039d016600081a680a7001c02c8966809300ec1b980a28067004402580908003000401981e8805f015c2de40018002023c0264001800200cc01780ed0ee21034001402f8002014c026802f00be0204048402f8002001600181d080030014000804d00ee001c052802e806700cc0e88403000500ce002811e804300cc010400b8066002a022c0490089003e0078044805300a4022402580660092053c03314c102960c6804481472d3c022405d80660172050ca7b0089027e14d8044813b0e8c022409b993e011204cca810089025e01981c8812b06640224093808a00cc55d409194fe0112047c6f50089023660f804481172fb40224089968a0112043c0331529021656780448107084c02240818066028a03fc0930089015602a804480fb00cc0e3407b8066163a03cc0330b1901de14b804480eb00cc1ef407380660f82036c03304a501a6019824c8097012c022406780660942032c0950089016e048804480b3066c0224057830e0112029c0570089013e650804480873084022404180660bfc18583e08077115c02240398ab200e432886450cbe213201cc0390c9a19644364039909218fc4254033809a011401981630076015c04b8011051a0dbc04981d102e6050401c403b80760112019c04501320114019870b02c201640e8403d8ed2196c01e86590ca2210a01ec65b108a197c4334035893e1902019ca45009900be40380448047001c0b58045000e24645e489d0801301140048007033606e2004c0450046015c04b8001008a008c0298057000e0024042814303360a3404886bb00aa007c00b80970022160c1f48b7d153a2a4c62485e300ea098415c8211009e01e2011c0451a020a34026402184560112007c45706ee2d3a003c045009a2ad400380108017163c02e87d30fd1001e6578232800b010c04b804480070044001804d039e06b40a78bbd0d161ab40838d0901d60112001c011008a012c0198a85000a) (q (ReplayFast.packedGroup 3 0x1431c800f00ee007c04e802f00fe022c044802d153200d43ea40118022019401f400b800e00aa002c0110026002c193800500ca072c00a806900aa086403f4015800a004400581cb00ca004c193801500da026c02a807e802b0014008800b002a074c0ed80170032149c5f0802c803300140058015077600440e981db0396001c00983270c72175c58a85a1003a169c01680950abe035a00bc639000a001c0098015001614ec2998017162a007401040178ac6013200ac639000a004400581d303b6004c15e8a67072a0e6c0438030800b18e40058073008201d40098327012e0204002802700d1002e01f80190c72) (ReplayFast.packedGroup 2 0x281ad0006017c0028003000206b4026810d00de001c0118009005a1cba003c005035a0004001806f021a018a002c00503a2001c005804d004a016444881ae801701340e8803303a2001c023804d0016003403e400b9472103405240058016001431c861080170134008800b007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19129 : (runProg 6 (evenMask 217) (s19129,get4 s19129 0) p19129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h36 h38 h44 h46 h54 h85 h98 h102 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s19129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5431,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R (R Z7843 u54 54) u118 118),Z920,Z920⟩,(R u44 (R u36 Z1826 36) 44),(R u46 Z3161 46)⟩,⟨⟨Z300,(R (R Z6018 u54 54) u118 118),Z300,Z300⟩,(R Z1174 u21 21),(R u44 (R u36 Z2243 36) 44),Z3351⟩,⟨⟨Z565,Z6874,Z565,Z565⟩,(R u91 Z1381 91),Z2594,Z3792⟩,⟨⟨Z738,(R (R Z7389 u54 54) u118 118),Z738,Z738⟩,Z1546,Z2890,(R Z4898 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5636,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z980 91),(R u37 Z1970 37),Z3241⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z6372 u104 104),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,Z1205,Z2414,Z3434⟩,⟨⟨(R Z613 u108 108),Z7143,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u91 Z1422 91),Z2647,Z3877⟩,⟨⟨Z770,(R (R Z7486 u54 54) u118 118),Z770,Z770⟩,(R u91 Z1596 91),(R u121 Z2937 121),Z5022⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5745,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1030,(R u98 Z2152 98),Z3268⟩,⟨⟨Z481,(R (R (R Z6619 u54 54) u104 104) u118 118),Z481,Z481⟩,Z1249,Z2444,Z3575⟩,⟨⟨(R u6 Z673 6),(R (R Z7199 u54 54) u118 118),(R u6 Z673 6),(R u6 Z673 6)⟩,(R u85 Z1487 85),(R Z2697 u100 100),(R Z4761 u8 8)⟩,⟨⟨(R Z803 u8 8),(R Z7662 u104 104),(R Z803 u8 8),(R Z803 u8 8)⟩,Z1641,(R u121 Z2975 121),Z5100⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5850,(R u36 Z161 36),(R u36 Z161 36)⟩,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u44 Z2227 44),Z3284⟩,⟨⟨Z508,(R (R Z6776 u54 54) u118 118),Z508,Z508⟩,Z1329,(R u57 Z2490 57),Z3692⟩,⟨⟨(R u46 (R u6 Z691 6) 46),(R (R Z7291 u54 54) u118 118),(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,Z1513,Z2850,(R Z4826 u8 8)⟩,⟨⟨(R u1 Z833 1),(R (R (R Z7773 u54 54) u104 104) u118 118),(R u1 Z833 1),(R u1 Z833 1)⟩,Z1657,Z3074,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5457,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,(R (R Z7850 u54 54) u118 118),Z931,Z931⟩,(R u44 (R u36 Z1836 36) 44),(R Z3180 u54 54)⟩,⟨⟨Z334,Z6136,Z334,Z334⟩,(R u85 Z1178 85),(R u46 (R u37 Z2285 37) 46),Z3375⟩,⟨⟨(R u44 Z580 44),(R (R Z6882 u54 54) u118 118),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u91 Z1385 91),Z2623,Z3833⟩,⟨⟨Z753,(R (R Z7408 u54 54) u118 118),Z753,Z753⟩,Z1553,(R (R Z2906 u104 104) u118 118),(R Z4902 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5661,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1002,(R u37 Z1974 37),Z3251⟩,⟨⟨(R u1 Z411 1),(R Z6464 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1224 u8 8),(R (R Z2429 u103 103) u109 109),Z3469⟩,⟨⟨Z618,(R (R Z7164 u54 54) u118 118),Z618,Z618⟩,(R u91 Z1426 91),Z2674,(R Z3979 u8 8)⟩,⟨⟨Z774,(R (R Z7519 u54 54) u118 118),Z774,Z774⟩,Z1606,(R u121 Z2942 121),Z5038⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5750,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1034,(R u44 Z2175 44),Z3272⟩,⟨⟨Z486,Z6731,Z486,Z486⟩,Z1253,(R u46 Z2449 46),Z3603⟩,⟨⟨(R u46 Z678 46),(R Z7230 u104 104),(R u46 Z678 46),(R u46 Z678 46)⟩,Z1500,(R u37 Z2714 37),(R Z4767 u8 8)⟩,⟨⟨Z810,(R (R Z7682 u54 54) u118 118),Z810,Z810⟩,Z1645,(R u121 Z2979 121),Z5116⟩⟩,⟨⟨⟨Z181,Z5870,Z181,Z181⟩,Z1095,(R u44 (R u36 Z2231 36) 44),Z3309⟩,⟨⟨(R u27 Z518 27),(R Z6798 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1347,Z2541,Z3742⟩,⟨⟨Z709,Z7311,Z709,Z709⟩,Z1517,(R Z2857 u103 103),(R Z4838 u8 8)⟩,⟨⟨(R u65 Z866 65),Z7789,(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),Z3100,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5504,(R u1 Z16 1),(R u1 Z16 1)⟩,Z935,(R u37 Z1880 37),(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z6258,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,(R u85 Z1187 85),(R u46 (R Z2353 u38 38) 46),Z3382⟩,⟨⟨Z592,(R (R Z7079 u54 54) u118 118),Z592,Z592⟩,(R u91 Z1390 91),Z2632,Z3859⟩,⟨⟨Z758,(R Z7453 u104 104),Z758,Z758⟩,(R u27 Z1565 27),(R u57 Z2916 57),Z4914⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5722,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R u121 Z2100 121),Z3259⟩,⟨⟨(R u65 Z441 65),(R (R Z6522 u54 54) u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1232,Z2435,Z3495⟩,⟨⟨(R Z644 u5 5),(R (R Z7171 u54 54) u118 118),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u91 Z1430 91),Z2680,(R Z4735 u8 8)⟩,⟨⟨Z783,(R (R (R Z7543 u54 54) u104 104) u118 118),Z783,Z783⟩,Z1622,(R u57 Z2948 57),Z5082⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5793,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,Z2214,Z3276⟩,⟨⟨Z495,(R (R Z6745 u54 54) u118 118),Z495,Z495⟩,(R u121 (R u91 Z1293 91) 121),(R u44 Z2453 44),Z3616⟩,⟨⟨Z683,(R (R Z7262 u54 54) u118 118),Z683,Z683⟩,Z1504,Z2815,(R Z4795 u8 8)⟩,⟨⟨Z816,(R Z7707 u104 104),Z816,Z816⟩,Z1649,(R u57 (R u27 Z3012 27) 57),Z5141⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5960,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1112 6),(R u44 Z2235 44),Z3313⟩,⟨⟨(R u91 Z546 91),(R (R Z6826 u54 54) u118 118),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1355,(R (R Z2567 u34 34) u54 54),Z3750⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z7340 u54 54) u118 118),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,Z1526,Z2866,(R Z4856 u8 8)⟩,⟨⟨Z883,(R (R Z7795 u54 54) u118 118),Z883,Z883⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3105,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5594,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z967 91),(R u37 Z1960 37),Z3219⟩,⟨⟨Z387,(R (R Z6338 u54 54) u118 118),Z387,Z387⟩,Z1193,Z2403,Z3390⟩,⟨⟨Z603,(R Z7120 u104 104),Z603,Z603⟩,(R u27 Z1395 27),Z2642,Z3868⟩,⟨⟨Z764,(R Z7467 u104 104),Z764,Z764⟩,(R u91 Z1585 91),(R u121 Z2932 121),Z4959⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5735,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1026,(R u46 (R u44 Z2118 44) 46),Z3264⟩,⟨⟨Z459,(R (R Z6592 u54 54) u118 118),Z459,Z459⟩,Z1241,(R u46 Z2439 46),Z3564⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7185 u54 54) u118 118),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1476,Z2688,(R Z4753 u8 8)⟩,⟨⟨(R Z798 u8 8),(R (R Z7565 u54 54) u118 118),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1634,(R u57 Z2953 57),Z5089⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5828,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1070 85),(R Z2221 u108 108),Z3280⟩,⟨⟨Z500,Z6759,Z500,Z500⟩,Z1318,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3661⟩,⟨⟨(R u46 Z687 46),(R Z7271 u104 104),(R u46 Z687 46),(R u46 Z687 46)⟩,Z1508,Z2831,(R Z4809 u8 8)⟩,⟨⟨Z821,(R (R Z7730 u54 54) u118 118),Z821,Z821⟩,Z1653,(R u121 (R u91 Z3040 91) 121),Z5147⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z5970,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,Z1132,(R u44 Z2239 44),Z3321⟩,⟨⟨(R u91 Z555 91),(R (R Z6853 u54 54) u118 118),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1377 27),(R u98 Z2581 98),Z3775⟩,⟨⟨Z731,(R Z7372 u104 104),Z731,Z731⟩,Z1540,Z2876,(R Z4879 u8 8)⟩,⟨⟨Z909,(R Z7811 u104 104),Z909,Z909⟩,(R (R Z1817 u97 97) u103 103),(R u121 Z3138 121),Z5348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,(R (R Z7846 u54 54) u118 118),Z921,Z921⟩,(R u44 (R u36 Z1827 36) 44),(R u46 Z3168 46)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6020 u54 54) u118 118),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u85 Z1175 85),(R u44 Z2246 44),Z3353⟩,⟨⟨Z566,(R (R Z6875 u54 54) u118 118),Z566,Z566⟩,(R u91 Z1382 91),Z2600,Z3823⟩,⟨⟨Z739,(R (R Z7392 u54 54) u118 118),Z739,Z739⟩,Z1547,Z2892,(R Z4899 u8 8)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5648,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z982 91),(R u37 Z1971 37),Z3245⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R (R Z6390 u54 54) u118 118),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,Z1216,Z2415,Z3441⟩,⟨⟨(R Z614 u108 108),(R Z7147 u104 104),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u91 Z1423 91),(R u36 Z2659 36),Z3879⟩,⟨⟨Z771,(R (R Z7487 u54 54) u118 118),Z771,Z771⟩,(R u91 Z1597 91),(R u121 Z2939 121),Z5026⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5747,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1031,(R u98 Z2163 98),Z3269⟩,⟨⟨Z482,(R (R (R Z6620 u54 54) u104 104) u118 118),Z482,Z482⟩,Z1250,(R u46 (R u44 Z2446 44) 46),Z3579⟩,⟨⟨Z674,Z7206,Z674,Z674⟩,(R u85 Z1488 85),(R Z2698 u100 100),(R Z4764 u8 8)⟩,⟨⟨Z805,(R Z7663 u104 104),Z805,Z805⟩,Z1642,(R u121 Z2976 121),Z5101⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5851,(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R u44 (R u36 Z2228 36) 44),Z3291⟩,⟨⟨Z509,Z6782,Z509,Z509⟩,Z1330,(R u121 Z2516 121),Z3694⟩,⟨⟨Z698,Z7296,Z698,Z698⟩,Z1514,(R (R Z2853 u103 103) u117 117),(R Z4827 u8 8)⟩,⟨⟨(R u1 Z840 1),(R Z7774 u104 104),(R u1 Z840 1),(R u1 Z840 1)⟩,Z1658,Z3089,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5462,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,(R (R Z7852 u54 54) u118 118),Z932,Z932⟩,(R u36 Z1837 36),Z3188⟩,⟨⟨(R Z347 u69 69),(R (R Z6158 u54 54) u118 118),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1183,(R u37 Z2291 37),Z3376⟩,⟨⟨(R u44 Z581 44),(R Z7045 u104 104),(R u44 Z581 44),(R u44 Z581 44)⟩,(R u91 Z1387 91),Z2626,Z3835⟩,⟨⟨Z754,(R Z7426 u104 104),Z754,Z754⟩,(R u27 Z1559 27),(R (R Z2908 u104 104) u118 118),(R Z4903 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5691,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1008,(R u36 Z2028 36),Z3253⟩,⟨⟨(R u1 Z417 1),Z6478,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1225 u8 8),(R (R Z2430 u103 103) u109 109),Z3470⟩,⟨⟨(R Z640 u5 5),Z7165,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u91 Z1427 91),Z2675,(R Z4023 u8 8)⟩,⟨⟨Z775,(R Z7531 u104 104),Z775,Z775⟩,Z1614,(R u121 Z2943 121),Z5039⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5751,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1035,Z2188,Z3273⟩,⟨⟨Z488,Z6732,Z488,Z488⟩,(R u57 (R u27 Z1258 27) 57),(R u46 Z2450 46),Z3613⟩,⟨⟨(R u6 Z679 6),(R (R Z7235 u54 54) u118 118),(R u6 Z679 6),(R u6 Z679 6)⟩,Z1501,Z2806,(R Z4777 u8 8)⟩,⟨⟨Z811,(R (R Z7685 u54 54) u118 118),Z811,Z811⟩,Z1646,(R u121 Z2981 121),Z5120⟩⟩,⟨⟨⟨Z184,Z5871,Z184,Z184⟩,Z1106,(R u44 (R u36 Z2232 36) 44),Z3310⟩,⟨⟨Z534,Z6801,Z534,Z534⟩,Z1350,(R (R Z2562 u34 34) u54 54),Z3743⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z7312 u104 104),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,Z1519,(R (R Z2858 u103 103) u117 117),(R Z4845 u8 8)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z7790,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1765,(R Z3101 u108 108),Z5189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5568,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z941 27),(R u37 Z1885 37),(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z6264 u104 104),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u85 Z1188 85),(R u46 (R Z2354 u38 38) 46),Z3384⟩,⟨⟨Z593,Z7086,Z593,Z593⟩,(R u91 Z1391 91),Z2636,Z3860⟩,⟨⟨Z759,(R (R Z7458 u54 54) u118 118),Z759,Z759⟩,(R u27 Z1571 27),(R u57 Z2929 57),Z4917⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5732,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1021,(R u121 Z2106 121),Z3260⟩,⟨⟨(R u65 Z443 65),(R (R Z6524 u54 54) u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u46 (R u44 Z2436 44) 46),Z3539⟩,⟨⟨Z656,Z7177,Z656,Z656⟩,Z1447,Z2682,(R Z4744 u8 8)⟩,⟨⟨Z787,(R (R Z7558 u54 54) u118 118),Z787,Z787⟩,Z1626,(R u57 Z2950 57),Z5084⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5799,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1040,(R Z2217 u108 108),Z3277⟩,⟨⟨Z496,Z6749,Z496,Z496⟩,(R u121 (R u91 Z1295 91) 121),(R u44 Z2454 44),Z3620⟩,⟨⟨(R u46 Z684 46),(R Z7268 u104 104),(R u46 Z684 46),(R u46 Z684 46)⟩,Z1505,Z2821,(R Z4799 u8 8)⟩,⟨⟨Z817,(R (R (R Z7709 u54 54) u104 104) u118 118),Z817,Z817⟩,Z1650,(R u57 (R u27 Z3014 27) 57),Z5144⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5962,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1122 85),(R u44 Z2236 44),Z3314⟩,⟨⟨(R u91 Z548 91),(R Z6831 u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1356,(R u98 Z2570 98),Z3752⟩,⟨⟨Z724,(R (R Z7350 u54 54) u118 118),Z724,Z724⟩,Z1528,Z2867,(R Z4857 u8 8)⟩,⟨⟨Z904,(R Z7808 u104 104),Z904,Z904⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),(R u57 Z3110 57),Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5601,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z970 91),(R u37 Z1961 37),Z3236⟩,⟨⟨Z396,(R (R Z6340 u54 54) u118 118),Z396,Z396⟩,Z1194,Z2404,Z3415⟩,⟨⟨Z605,(R (R Z7125 u54 54) u118 118),Z605,Z605⟩,(R u27 Z1398 27),Z2644,Z3874⟩,⟨⟨Z765,(R (R Z7480 u54 54) u118 118),Z765,Z765⟩,(R u91 Z1586 91),(R u121 Z2933 121),Z4975⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5736,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1027,(R u46 Z2124 46),Z3265⟩,⟨⟨Z472,(R Z6616 u104 104),Z472,Z472⟩,Z1243,(R u44 Z2440 44),Z3566⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7191,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u85 Z1481 85),Z2691,(R Z4755 u8 8)⟩,⟨⟨(R Z799 u8 8),(R (R Z7640 u54 54) u118 118),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1635,(R u57 Z2955 57),Z5090⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5847,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u44 Z2224 44),Z3281⟩,⟨⟨Z501,(R (R Z6761 u54 54) u118 118),Z501,Z501⟩,Z1321,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3663⟩,⟨⟨(R u6 Z688 6),(R (R Z7284 u54 54) u118 118),(R u6 Z688 6),(R u6 Z688 6)⟩,Z1509,Z2837,(R Z4810 u8 8)⟩,⟨⟨Z823,(R (R Z7731 u54 54) u118 118),Z823,Z823⟩,Z1654,(R u121 (R u91 Z3041 91) 121),Z5168⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z5982,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,(R (R Z1147 u70 70) u118 118),(R u44 (R u36 Z2240 36) 44),Z3333⟩,⟨⟨(R u91 Z557 91),(R Z6858 u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1378 91),(R u98 Z2583 98),Z3776⟩,⟨⟨Z732,(R Z7373 u104 104),Z732,Z732⟩,Z1541,Z2877,(R Z4885 u8 8)⟩,⟨⟨Z910,(R (R (R Z7812 u54 54) u104 104) u118 118),Z910,Z910⟩,(R u44 (R u36 Z1823 36) 44),(R u121 Z3144 121),Z5369⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5441,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,(R (R Z7847 u54 54) u118 118),Z927,Z927⟩,(R u36 Z1828 36),(R u46 Z3170 46)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6122,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u85 Z1176 85),(R u46 (R u37 Z2278 37) 46),Z3372⟩,⟨⟨Z576,(R (R Z6878 u54 54) u118 118),Z576,Z576⟩,(R u91 Z1383 91),Z2616,Z3824⟩,⟨⟨Z751,(R (R Z7395 u54 54) u118 118),Z751,Z751⟩,Z1550,Z2894,(R Z4900 u8 8)⟩⟩,⟨⟨⟨Z35,Z5656,Z35,Z35⟩,Z989,(R u37 Z1972 37),Z3246⟩,⟨⟨Z406,Z6458,Z406,Z406⟩,Z1219,Z2418,Z3443⟩,⟨⟨(R Z616 u108 108),(R (R (R Z7149 u54 54) u104 104) u118 118),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u91 Z1424 91),(R u36 Z2663 36),Z3880⟩,⟨⟨Z772,(R Z7504 u104 104),Z772,Z772⟩,(R u91 Z1598 91),(R u121 Z2940 121),Z5029⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5748,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,(R (R Z2166 u108 108) u110 110),Z3270⟩,⟨⟨Z484,(R (R Z6690 u54 54) u118 118),Z484,Z484⟩,Z1251,(R u46 (R u44 Z2447 44) 46),Z3591⟩,⟨⟨(R u46 Z675 46),(R Z7207 u104 104),(R u46 Z675 46),(R u46 Z675 46)⟩,(R u85 Z1493 85),(R Z2699 u100 100),(R Z4765 u8 8)⟩,⟨⟨Z808,(R (R (R Z7664 u54 54) u104 104) u118 118),Z808,Z808⟩,Z1643,(R u121 Z2977 121),Z5111⟩⟩,⟨⟨⟨Z172,Z5852,Z172,Z172⟩,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u44 Z2229 44),Z3302⟩,⟨⟨Z510,Z6788,Z510,Z510⟩,Z1344,(R u121 Z2529 121),Z3696⟩,⟨⟨Z700,Z7298,Z700,Z700⟩,Z1515,(R (R Z2855 u103 103) u117 117),(R Z4834 u8 8)⟩,⟨⟨(R u65 Z859 65),(R Z7775 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 (R u1 Z1672 1) 37),Z3096,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5491,(R u1 Z11 1),(R u1 Z11 1)⟩,Z933,(R u44 (R u36 Z1838 36) 44),Z3197⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R (R Z6222 u54 54) u118 118),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,Z1184,(R u46 (R Z2350 u38 38) 46),Z3378⟩,⟨⟨(R u44 Z583 44),(R (R Z7050 u54 54) u118 118),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u91 Z1388 91),Z2627,Z3837⟩,⟨⟨Z755,(R (R Z7431 u54 54) u118 118),Z755,Z755⟩,(R u27 Z1560 27),(R (R Z2909 u104 104) u118 118),Z4906⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z5703,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1016,(R (R Z2035 u8 8) u38 38),Z3257⟩,⟨⟨(R u65 Z434 65),(R (R Z6482 u54 54) u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1227 u8 8),(R (R Z2432 u103 103) u109 109),Z3472⟩,⟨⟨(R Z642 u5 5),(R (R Z7167 u54 54) u118 118),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u91 Z1428 91),Z2677,(R Z4035 u8 8)⟩,⟨⟨Z777,(R (R Z7536 u54 54) u118 118),Z777,Z777⟩,Z1620,(R u121 Z2944 121),Z5077⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5752,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,Z2207,Z3274⟩,⟨⟨Z489,Z6734,Z489,Z489⟩,(R u57 (R u27 Z1267 27) 57),(R u46 Z2451 46),Z3614⟩,⟨⟨(R u46 (R u6 Z680 6) 46),(R (R Z7245 u54 54) u118 118),(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,Z1502,Z2808,(R Z4780 u8 8)⟩,⟨⟨Z812,(R (R Z7686 u54 54) u118 118),Z812,Z812⟩,Z1647,(R u121 Z2982 121),Z5127⟩⟩,⟨⟨⟨Z188,Z5872,Z188,Z188⟩,(R u6 Z1107 6),(R u44 Z2233 44),Z3311⟩,⟨⟨(R u91 Z541 91),(R (R Z6803 u54 54) u118 118),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1352,(R Z2563 u54 54),Z3746⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z7317 u54 54) u118 118),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,Z1520,Z2859,(R Z4847 u8 8)⟩,⟨⟨(R u65 Z872 65),(R (R Z7791 u54 54) u118 118),(R u65 Z872 65),(R u65 Z872 65)⟩,Z1791,(R Z3102 u108 108),Z5190⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5587,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z384,(R (R Z6282 u54 54) u118 118),Z384,Z384⟩,(R u85 Z1189 85),(R u46 (R Z2355 u38 38) 46),Z3386⟩,⟨⟨Z596,(R (R Z7092 u54 54) u118 118),Z596,Z596⟩,(R u91 Z1392 91),Z2639,Z3861⟩,⟨⟨Z760,(R Z7463 u104 104),Z760,Z760⟩,(R u91 Z1580 91),(R u121 Z2930 121),Z4919⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5733,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,(R (R Z2112 u97 97) u109 109),Z3262⟩,⟨⟨(R u65 Z450 65),(R Z6572 u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1239,(R u46 Z2437 46),Z3546⟩,⟨⟨(R Z665 u69 69),Z7179,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1469 u21 21),Z2684,(R Z4747 u8 8)⟩,⟨⟨Z793,(R (R Z7561 u54 54) u118 118),Z793,Z793⟩,Z1628,(R u57 Z2951 57),Z5086⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5819,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,(R Z2219 u108 108),Z3278⟩,⟨⟨Z498,Z6750,Z498,Z498⟩,(R u121 (R u91 Z1296 91) 121),Z2455,Z3642⟩,⟨⟨(R u6 Z685 6),(R (R (R Z7269 u54 54) u104 104) u118 118),(R u6 Z685 6),(R u6 Z685 6)⟩,Z1506,Z2827,(R Z4802 u8 8)⟩,⟨⟨Z818,(R (R Z7724 u54 54) u118 118),Z818,Z818⟩,Z1651,(R u121 (R u91 Z3029 91) 121),Z5145⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5966,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1123 85),(R u44 (R u36 Z2237 36) 44),Z3315⟩,⟨⟨(R u91 Z550 91),(R (R Z6836 u54 54) u118 118),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1357,Z2571,Z3756⟩,⟨⟨Z726,(R Z7362 u104 104),Z726,Z726⟩,Z1534,Z2868,(R Z4858 u8 8)⟩,⟨⟨Z905,(R (R (R Z7809 u54 54) u104 104) u118 118),Z905,Z905⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),(R u57 Z3112 57),Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5604,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z971 91),(R u37 Z1962 37),Z3239⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6354,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,Z1199,Z2406,Z3417⟩,⟨⟨Z608,Z7140,Z608,Z608⟩,(R u27 Z1400 27),Z2645,Z3875⟩,⟨⟨Z766,Z7482,Z766,Z766⟩,(R u91 Z1591 91),(R u121 Z2934 121),Z5010⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5737,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1028,(R u46 (R u44 Z2129 44) 46),Z3266⟩,⟨⟨Z475,(R (R (R Z6617 u54 54) u104 104) u118 118),Z475,Z475⟩,Z1244,(R u44 Z2442 44),Z3570⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7193,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u85 Z1482 85),Z2695,(R Z4756 u8 8)⟩,⟨⟨(R Z801 u8 8),(R Z7652 u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1636,(R u121 Z2973 121),Z5091⟩⟩,⟨⟨⟨Z139,Z5848,Z139,Z139⟩,(R u85 Z1079 85),(R u44 (R u36 Z2225 36) 44),Z3282⟩,⟨⟨Z506,Z6764,Z506,Z506⟩,Z1324,(R (R Z2485 u104 104) u110 110),Z3689⟩,⟨⟨(R u46 (R u6 Z689 6) 46),(R (R Z7287 u54 54) u118 118),(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,Z1511,Z2839,(R Z4819 u8 8)⟩,⟨⟨Z826,(R Z7771 u104 104),Z826,Z826⟩,Z1655,Z3052,Z5174⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z5994,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,Z1148,(R u44 (R u36 Z2241 36) 44),Z3339⟩,⟨⟨(R u91 Z558 91),(R Z6859 u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1379 91),(R u98 Z2587 98),Z3780⟩,⟨⟨Z733,(R (R (R Z7374 u54 54) u104 104) u118 118),Z733,Z733⟩,Z1543,Z2878,(R Z4886 u8 8)⟩,⟨⟨Z911,(R (R (R Z7815 u54 54) u104 104) u118 118),Z911,Z911⟩,(R u36 Z1824 36),(R (R Z3155 u109 109) u117 117),Z5386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5443,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z930,(R (R Z7849 u54 54) u118 118),Z930,Z930⟩,(R u44 (R u36 Z1835 36) 44),(R u46 Z3174 46)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6134,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u85 Z1177 85),(R u46 (R u37 Z2284 37) 46),Z3373⟩,⟨⟨(R u44 Z578 44),(R (R Z6881 u54 54) u118 118),(R u44 Z578 44),(R u44 Z578 44)⟩,(R u91 Z1384 91),Z2621,Z3830⟩,⟨⟨Z752,(R (R Z7396 u54 54) u118 118),Z752,Z752⟩,Z1552,Z2903,(R Z4901 u8 8)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z5659,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1001,(R u37 Z1973 37),Z3247⟩,⟨⟨(R u1 Z408 1),(R Z6462 u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1222 u8 8),Z2427,Z3446⟩,⟨⟨(R Z617 u108 108),(R Z7150 u104 104),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u91 Z1425 91),(R u36 Z2666 36),Z3881⟩,⟨⟨Z773,(R (R Z7509 u54 54) u118 118),Z773,Z773⟩,Z1603,(R u121 Z2941 121),Z5033⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5749,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1033,Z2170,Z3271⟩,⟨⟨Z485,(R (R Z6702 u54 54) u118 118),Z485,Z485⟩,Z1252,(R u46 (R u44 Z2448 44) 46),Z3593⟩,⟨⟨(R u6 Z676 6),(R (R Z7212 u54 54) u118 118),(R u6 Z676 6),(R u6 Z676 6)⟩,Z1496,(R u37 Z2712 37),(R Z4766 u8 8)⟩,⟨⟨Z809,(R (R Z7679 u54 54) u118 118),Z809,Z809⟩,Z1644,(R u121 Z2978 121),Z5115⟩⟩,⟨⟨⟨Z175,Z5869,Z175,Z175⟩,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R u44 Z2230 44),Z3304⟩,⟨⟨Z511,(R (R Z6790 u54 54) u118 118),Z511,Z511⟩,Z1345,(R (R Z2537 u97 97) u117 117),Z3727⟩,⟨⟨Z703,(R (R Z7304 u54 54) u118 118),Z703,Z703⟩,Z1516,(R (R Z2856 u103 103) u117 117),(R Z4836 u8 8)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z7788 u54 54) u118 118),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u102 (R u98 Z1755 98) 102),(R Z3099 u108 108),Z5187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5492,(R u1 Z15 1),(R u1 Z15 1)⟩,Z934,(R u37 Z1879 37),(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R (R Z6224 u54 54) u118 118),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,(R u85 Z1186 85),(R u46 (R Z2351 u38 38) 46),Z3380⟩,⟨⟨Z586,(R (R Z7065 u54 54) u118 118),Z586,Z586⟩,(R u91 Z1389 91),Z2630,Z3854⟩,⟨⟨Z757,(R (R Z7441 u54 54) u118 118),Z757,Z757⟩,(R u27 Z1564 27),(R (R Z2911 u104 104) u118 118),Z4910⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z5718,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1018,(R u121 Z2093 121),Z3258⟩,⟨⟨(R u65 Z437 65),(R (R Z6484 u54 54) u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1230,(R (R Z2434 u103 103) u109 109),Z3491⟩,⟨⟨(R Z643 u5 5),(R (R Z7170 u54 54) u118 118),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1429 91),Z2678,(R Z4733 u8 8)⟩,⟨⟨Z780,(R Z7541 u104 104),Z780,Z780⟩,Z1621,(R u121 Z2945 121),Z5081⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5789,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,Z2211,Z3275⟩,⟨⟨Z492,Z6744,Z492,Z492⟩,(R u121 (R u91 Z1284 91) 121),(R u44 Z2452 44),Z3615⟩,⟨⟨(R u6 Z682 6),(R Z7257 u104 104),(R u6 Z682 6),(R u6 Z682 6)⟩,Z1503,Z2810,(R Z4784 u8 8)⟩,⟨⟨Z814,(R (R Z7702 u54 54) u118 118),Z814,Z814⟩,Z1648,(R u57 (R u27 Z3003 27) 57),Z5131⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5958,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1109 6),(R u44 (R u36 Z2234 36) 44),Z3312⟩,⟨⟨(R u91 Z544 91),(R Z6821 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1354,(R (R Z2564 u34 34) u54 54),Z3749⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z7335 u104 104),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,Z1524,Z2865,(R Z4855 u8 8)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7794 u54 54) u118 118),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1811,(R Z3103 u108 108),Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5591,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z964 91),(R u37 Z1959 37),Z3211⟩,⟨⟨Z385,Z6314,Z385,Z385⟩,(R u85 Z1190 85),Z2382,Z3388⟩,⟨⟨Z602,(R (R Z7115 u54 54) u118 118),Z602,Z602⟩,(R u91 Z1393 91),Z2641,Z3866⟩,⟨⟨Z761,(R (R (R Z7465 u54 54) u104 104) u118 118),Z761,Z761⟩,(R u91 Z1584 91),(R u121 Z2931 121),Z4948⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5734,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1025,Z2117,Z3263⟩,⟨⟨Z455,(R (R Z6590 u54 54) u118 118),Z455,Z455⟩,Z1240,(R u46 Z2438 46),Z3550⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7180 u104 104),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u85 Z1475 85),Z2686,(R Z4751 u8 8)⟩,⟨⟨Z796,(R (R Z7564 u54 54) u118 118),Z796,Z796⟩,Z1629,(R u57 Z2952 57),Z5088⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5820,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),(R Z2220 u108 108),Z3279⟩,⟨⟨Z499,(R Z6756 u104 104),Z499,Z499⟩,Z1307,Z2471,Z3644⟩,⟨⟨(R u46 (R u6 Z686 6) 46),(R Z7270 u104 104),(R u46 (R u6 Z686 6) 46),(R u46 (R u6 Z686 6) 46)⟩,Z1507,Z2830,(R Z4806 u8 8)⟩,⟨⟨Z820,(R (R Z7727 u54 54) u118 118),Z820,Z820⟩,Z1652,(R u121 (R u91 Z3038 91) 121),Z5146⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5968,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1126 85),(R u44 (R u36 Z2238 36) 44),Z3316⟩,⟨⟨(R u91 Z554 91),(R Z6848 u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1358,(R u98 Z2577 98),Z3757⟩,⟨⟨Z728,(R (R Z7367 u54 54) u118 118),Z728,Z728⟩,Z1535,Z2869,(R Z4876 u8 8)⟩,⟨⟨Z906,(R Z7810 u104 104),Z906,Z906⟩,(R (R Z1815 u97 97) u100 100),(R u121 Z3132 121),Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5606,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z977 91),(R u37 Z1969 37),Z3240⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z6366,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,Z1201,Z2407,Z3425⟩,⟨⟨Z612,(R (R Z7142 u54 54) u118 118),Z612,Z612⟩,(R u27 Z1402 27),Z2646,Z3876⟩,⟨⟨Z768,(R (R Z7483 u54 54) u118 118),Z768,Z768⟩,(R u91 Z1592 91),(R u121 Z2935 121),Z5021⟩⟩,⟨⟨⟨Z88,Z5741,Z88,Z88⟩,Z1029,(R u46 (R u44 Z2130 44) 46),Z3267⟩,⟨⟨Z480,(R (R (R Z6618 u54 54) u104 104) u118 118),Z480,Z480⟩,Z1248,Z2443,Z3574⟩,⟨⟨Z671,(R Z7194 u104 104),Z671,Z671⟩,Z1483,(R Z2696 u100 100),(R Z4757 u8 8)⟩,⟨⟨(R Z802 u8 8),(R (R Z7657 u54 54) u118 118),(R Z802 u8 8),(R Z802 u8 8)⟩,Z1640,(R u121 Z2974 121),Z5095⟩⟩,⟨⟨⟨Z141,Z5849,Z141,Z141⟩,(R u85 (R Z1089 u69 69) 85),(R u44 Z2226 44),Z3283⟩,⟨⟨Z507,(R Z6771 u104 104),Z507,Z507⟩,Z1328,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3690⟩,⟨⟨(R u46 Z690 46),(R (R Z7290 u54 54) u118 118),(R u46 Z690 46),(R u46 Z690 46)⟩,Z1512,Z2841,(R Z4822 u8 8)⟩,⟨⟨Z830,(R Z7772 u104 104),Z830,Z830⟩,Z1656,(R u44 Z3069 44),Z5175⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z6012,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,Z1158,(R u44 Z2242 44),Z3341⟩,⟨⟨Z560,(R (R (R Z6860 u54 54) u104 104) u118 118),Z560,Z560⟩,(R u91 Z1380 91),(R Z2589 u118 118),Z3786⟩,⟨⟨Z734,(R Z7375 u104 104),Z734,Z734⟩,Z1544,Z2879,(R Z4890 u8 8)⟩,⟨⟨Z913,(R (R (R Z7816 u54 54) u104 104) u118 118),Z913,Z913⟩,(R u36 Z1825 36),Z3158,Z5399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19129 ok19129)
