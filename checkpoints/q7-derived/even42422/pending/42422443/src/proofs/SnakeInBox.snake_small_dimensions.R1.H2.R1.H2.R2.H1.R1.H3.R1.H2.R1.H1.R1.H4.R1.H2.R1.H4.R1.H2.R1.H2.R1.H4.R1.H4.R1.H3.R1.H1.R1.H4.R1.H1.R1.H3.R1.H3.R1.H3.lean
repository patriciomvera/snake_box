import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s44888 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2040055) (lf 120956614574106) (lf 155653)) (node (lf 55528894308389) (lf 3375461) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 954865384912748602) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68725987057749) (lf 7895981175048344272936) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 927837191354310794) (lf 9445872510601273245884) (lf 122059079008326) (lf 927837191354310794)) (node (lf 59926672416805) (lf 878297595049787416) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 1144030862913814612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025212065) (lf 9298276000423524368428) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10805780631) (lf 3178761) (lf 8117414150532183326740) (lf 10805780631)) (node (lf 1466531) (lf 878300893987373086) (lf 1466531) (lf 1466531)) (node (lf 14027432133) (lf 7379409283991684235292) (lf 14027432133) (lf 14027432133)) (node (lf 9076870067985174806694) (lf 9298276022413756923988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 122606352326811) (lf 3522871) (lf 7231970443788607258660) (lf 122606352326811)) (node (lf 33539064422427) (lf 963864887586111532) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510330671253) (lf 9150485866255372320796) (lf 121510330671253) (lf 121510330671253)) (node (lf 1958065) (lf 1112496870032703508) (lf 1958065) (lf 1958065)))) (node (node (node (lf 1597575) (lf 8523833403) (lf 140748226822176) (lf 1597575)) (node (lf 125906229436549) (lf 3162479) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 900825487919087680) (lf 17114341567) (lf 17114341567)) (node (lf 9298167940976811344076) (lf 9298023796645367906344) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 10134659219) (lf 9445881521099734106302) (lf 130857722298476) (lf 10134659219)) (node (lf 26941189316623) (lf 1026927927625547800) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 1117015862219309152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005126304) (lf 9371954894725486215220) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 8043492070650799079562) (lf 3408153) (lf 7674566195271317061658) (lf 8043492070650799079562)) (node (lf 134702322458773) (lf 1116999920575774750) (lf 134702322458773) (lf 134702322458773)) (node (lf 6375989263) (lf 8486258964412544385052) (lf 6375989263) (lf 6375989263)) (node (lf 8255283307) (lf 16577052686) (lf 8255283307) (lf 8255283307))) (node (node (lf 8191210140077751713934) (lf 3522881) (lf 1071964470836232234) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 878304193596047406) (lf 35738222026805) (lf 35738222026805)) (node (lf 14430150857) (lf 9150611967044938924060) (lf 14430150857) (lf 14430150857)) (node (lf 958563) (lf 882808885621522483) (lf 958563) (lf 958563)))) (node (node (node (lf 13221666949) (lf 70926889558109) (lf 13959299114) (lf 13221666949)) (node (lf 11745419427) (lf 3449251) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288176160) (lf 1144019867797536832) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 105785658228184424664186958) (lf 9297969755648862617644) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 99516071190675) (lf 14167680482238152835136) (lf 7674566188674247294990) (lf 99516071190675)) (node (lf 1071961176731410598) (lf 810733704162213916) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 647245) (lf 1135033559263707238) (lf 647245) (lf 647245)) (node (lf 13134568224772871192612) (lf 9371954898024021098554) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 85837127663781805736280084) (lf 3490079) (lf 8117504225823265783834) (lf 85837127663781805736280084)) (node (lf 1564851) (lf 900812293779554344) (lf 1564851) (lf 1564851)) (node (lf 15101206729) (lf 6862972507520915324956) (lf 15101206729) (lf 15101206729)) (node (lf 110016824868412175078228012) (lf 16577331248) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 53330676293661) (lf 3293515) (lf 8781541995173441486908) (lf 53330676293661)) (node (lf 33538661785629) (lf 1135002771931029550) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101141145) (lf 8264916051025648255006) (lf 15101141145) (lf 15101141145)) (node (lf 2056403) (lf 96766553096206) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598057) (lf 139105067049149) (lf 108864268189756) (lf 598057)) (node (lf 12416589993) (lf 3441023) (lf 12416589993) (lf 12416589993)) (node (lf 7121298999747529801888) (lf 1135017066589290568) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332690051153) (lf 9298059827641410191404) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 5838725143) (lf 17249018081) (lf 7674539170375017906196) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 1035913685531148316) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1794255) (lf 9371702677753190219800) (lf 1794255) (lf 1794255)) (node (lf 134706081079461) (lf 8412670170690432434248) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 990895282651873428) (lf 3326251) (lf 7305757417884556427296) (lf 990895282651873428)) (node (lf 4362543129) (lf 1135014319756378152) (lf 4362543129) (lf 4362543129)) (node (lf 12544308438262509879316) (lf 8264979100320919928860) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13503584176538181550126) (lf 14899634270) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 864779649745649816) (lf 3195229) (lf 8781713137456840015942) (lf 864779649745649816)) (node (lf 139100906021037) (lf 1008905281906409524) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376087579) (lf 8265096195010743402526) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 107762072190996) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 286739) (lf 2039929) (lf 140747824168986) (lf 286739)) (node (lf 88255274378863047984037892) (lf 3539301) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 1008908580441292858) (lf 4362592303) (lf 4362592303)) (node (lf 105181121531399715726983244) (lf 9371720700947792756776) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 663567) (lf 69826438225983) (lf 120960238452816) (lf 663567)) (node (lf 130304007577765) (lf 878304192119652376) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 1026938372113596502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490641) (lf 9297996778346138517550) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 12416458905) (lf 3244303) (lf 8707745989688981749780) (lf 12416458905)) (node (lf 33538661720085) (lf 878307491057238046) (lf 33538661720085) (lf 33538661720085)) (node (lf 15906480325) (lf 8412426952121298173980) (lf 15906480325) (lf 15906480325)) (node (lf 1892521) (lf 9150621006130030886998) (lf 1892521) (lf 1892521))) (node (node (lf 122606352326799) (lf 3473723) (lf 7674728330355460833316) (lf 122606352326799)) (node (lf 94902964506261946789871642) (lf 1026915282369413164) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 52232641372183) (lf 8412670146501176623132) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 792721498770374688) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1335443) (lf 16980598971) (lf 107763145932836) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3309935) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 963875882702389312) (lf 12819226783) (lf 12819226783)) (node (lf 9298154428528259072156) (lf 9298113868637915480104) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 14161240211) (lf 2105473) (lf 5903624714399380570126) (lf 14161240211)) (node (lf 61026049810447) (lf 1134990678310223896) (lf 61026049810447) (lf 61026049810447)) (node (lf 4899528773) (lf 1144037459110920203) (lf 4899528773) (lf 4899528773)) (node (lf 15369789603) (lf 9371846811632964010042) (lf 15369789603) (lf 15369789603))) (node (node (lf 1286173) (lf 3162395) (lf 1071941381091835930) (lf 1286173)) (node (lf 9002839869819446395028) (lf 1144001176099864606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040730831) (lf 6420241642551826022428) (lf 16040730831) (lf 16040730831)) (node (lf 7449960491) (lf 16577151002) (lf 7449960491) (lf 7449960491))) (node (node (lf 35736342749213) (lf 3227973) (lf 7305757426680649449520) (lf 35736342749213)) (node (lf 33539064504365) (lf 900827139535339566) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711950551) (lf 9372062967922403770396) (lf 16711950551) (lf 16711950551)) (node (lf 811091) (lf 891816092325429308) (lf 811091) (lf 811091)))) (node (node (node (lf 1543626759) (lf 68726792364093) (lf 15972810794) (lf 1543626759)) (node (lf 15503515783) (lf 3187075) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421857) (lf 954873085252239432) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195735) (lf 8264979109117012951084) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 117110136316053) (lf 141304359002305) (lf 882783596853936142) (lf 117110136316053)) (node (lf 1071961176664227982) (lf 864776899690758172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 876623) (lf 1135043454868357240) (lf 876623) (lf 876623)) (node (lf 15369789637) (lf 9372062984415078187066) (lf 15369789637) (lf 15369789637))) (node (node (lf 103914654638235) (lf 3309861) (lf 6493992592248802672672) (lf 103914654638235)) (node (lf 1564823) (lf 963862688562855976) (lf 1564823) (lf 1564823)) (node (lf 14430150867) (lf 8264925057125391384604) (lf 14430150867) (lf 14430150867)) (node (lf 16980484325) (lf 16577429564) (lf 16980484325) (lf 16980484325))) (node (node (lf 6510092321) (lf 3244369) (lf 8781541999571487998020) (lf 6510092321)) (node (lf 95507501207548606221221916) (lf 1144021519413788718) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1008923978503880856) (lf 9371720695450234617886) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1728691) (lf 114358739402766) (lf 1728691) (lf 1728691)))) (node (node (node (lf 122891) (lf 141304224653533) (lf 129754989428796) (lf 122891)) (node (lf 90068884478223274941366282) (lf 3277185) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9445602264933327044768) (lf 1144024269602144328) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332689952801) (lf 9150539918246993887276) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14429659287) (lf 3162371) (lf 6936696429023057936404) (lf 14429659287)) (node (lf 12953460911) (lf 1134992876326060043) (lf 12953460911) (lf 12953460911)) (node (lf 1925315) (lf 9150359763266782461976) (lf 1925315) (lf 1925315)) (node (lf 1892455) (lf 9150593976835685220424) (lf 1892455) (lf 1892455))) (node (node (lf 34636831121435) (lf 3178801) (lf 8191246169420499304480) (lf 34636831121435)) (node (lf 12953526453) (lf 878297596391964716) (lf 12953526453) (lf 12953526453)) (node (lf 14295916741) (lf 9371783744745506291740) (lf 14295916741) (lf 14295916741)) (node (lf 16040911023) (lf 16577822828) (lf 16040911023) (lf 16040911023))) (node (node (lf 1008911880453079192) (lf 3162463) (lf 8781650092559614853200) (lf 1008911880453079192)) (node (lf 139101174472885) (lf 1035926879670681652) (lf 139101174472885) (lf 139101174472885)) (node (lf 14832853203) (lf 8412724190796216795166) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 122055723565076) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 1106053) (lf 1693419988264583224) (lf 103364830920736) (lf 1106053)) (node (lf 99517413499043) (lf 3457383) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341791) (lf 1035930178205564986) (lf 4228341791) (lf 4228341791)) (node (lf 105181121517887267174711324) (lf 8412499016312405999656) (lf 105181121517887267174711324) (lf 105181121517887267174711324))) (node (node (lf 401441) (lf 115457101795695841518534718) (lf 140751448047696) (lf 401441)) (node (lf 1062952877965025444) (lf 900827138058944536) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 56630687899719) (lf 1135024763170685014) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248821469) (lf 8265096203806836424750) (lf 17248821469) (lf 17248821469))) (node (node (lf 50031738707987) (lf 3391763) (lf 8707800032884510294036) (lf 50031738707987)) (node (lf 93091568007182266614972436) (lf 954870333990141982) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5436465223) (lf 6346436651858344083484) (lf 5436465223) (lf 5436465223)) (node (lf 1876137) (lf 9298276029010826690656) (lf 1876137) (lf 1876137))) (node (node (lf 122606218076303) (lf 3195197) (lf 7674737337554715590692) (lf 122606218076303)) (node (lf 105016045559963) (lf 1116999921515298860) (lf 105016045559963) (lf 105016045559963)) (node (lf 12618104422856248573974) (lf 8265105201110486532124) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248919729) (lf 1153057305031344160) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 1089541) (lf 16846250171) (lf 122056797306916) (lf 1089541)) (node (lf 3154452519) (lf 3391859) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 1026926277485690944) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332690034719) (lf 9298167911833444024360) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 46731190542357) (lf 70927023808609) (lf 6493947546356924235790) (lf 46731190542357)) (node (lf 91277957943850287122137102) (lf 711654512359882780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512069) (lf 1035953271707844708) (lf 13490512069) (lf 13490512069)) (node (lf 59930162520133) (lf 9371900854828492554298) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 33537051025429) (lf 3293467) (lf 8781442897289941483546) (lf 33537051025429)) (node (lf 466967) (lf 783718703467708456) (lf 466967) (lf 466967)) (node (lf 13893165199) (lf 7379472334386467536924) (lf 13893165199) (lf 13893165199)) (node (lf 16846282987) (lf 16577200160) (lf 16846282987) (lf 16846282987))) (node (node (lf 4362346527) (lf 3162439) (lf 8117450194722365145136) (lf 4362346527)) (node (lf 68723570860077) (lf 1008901983371526190) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711868569) (lf 7822176178857304195102) (lf 16711868569) (lf 16711868569)) (node (lf 2056437) (lf 936857586157355078) (lf 2056437) (lf 2056437)))) (node (node (node (lf 11208351879) (lf 114852675792889672121417788) (lf 108863462883376) (lf 11208351879)) (node (lf 3825606697) (lf 3416479) (lf 3825606697) (lf 3825606697)) (node (lf 106115557171377) (lf 1008916277022687304) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699579551) (lf 9150449846254446313516) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7822230220957885309074) (lf 17249067233) (lf 8117414147233648443406) (lf 7822230220957885309074)) (node (lf 3288719405) (lf 954848892238331932) (lf 3288719405) (lf 3288719405)) (node (lf 876635) (lf 1144052853146370172) (lf 876635) (lf 876635)) (node (lf 125909316706469) (lf 9150593972437638709312) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 121508719730843) (lf 3424553) (lf 999887084515049504) (lf 121508719730843)) (node (lf 2023575) (lf 1026913083346157608) (lf 2023575) (lf 2023575)) (node (lf 8043744303020015894674) (lf 9297942725255005323292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906480301) (lf 16577511494) (lf 15906480301) (lf 15906480301))) (node (node (lf 123705863954589) (lf 3473749) (lf 8707800059272789360708) (lf 123705863954589)) (node (lf 106115557187765) (lf 864790093830291508) (lf 106115557187765) (lf 106115557187765)) (node (lf 1117015867118911640) (lf 7896044219945569435678) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131109) (lf 130851414065166) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1269899) (lf 139104664527037) (lf 114362363281476) (lf 1269899)) (node (lf 1417261) (lf 878287699444989976) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 1008922877850550356) (lf 1614019) (lf 1614019)) (node (lf 70925010313249) (lf 9150548925446248644652) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 14429708439) (lf 3318163) (lf 8707583860102396117012) (lf 14429708439)) (node (lf 12953460905) (lf 1144021518205829148) (lf 12953460905) (lf 12953460905)) (node (lf 8634058124478226382986) (lf 9371756720948718764056) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13208400238163494748198) (lf 9371972920119112007752) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 52229017165839) (lf 3473717) (lf 8781641058972081029152) (lf 52229017165839)) (node (lf 12953526441) (lf 837764093187670060) (lf 12953526441) (lf 12953526441)) (node (lf 117112149942421) (lf 8265006121918684200988) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 17180917879) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6644129827) (lf 3318163) (lf 8781713150650979549278) (lf 6644129827)) (node (lf 103915996946589) (lf 1135014320561684532) (lf 103915996946589) (lf 103915996946589)) (node (lf 16846151899) (lf 9298275992726942973982) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 87971265249306) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1597573) (lf 2039993) (lf 120957017227296) (lf 1597573)) (node (lf 99517145063557) (lf 3244397) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 1135009370007896122) (lf 8523341855) (lf 8523341855)) (node (lf 123709890928797) (lf 9150422822457658785832) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 1204243) (lf 140204578824415) (lf 140752253354076) (lf 1204243)) (node (lf 1062952877965025444) (lf 963877532842246168) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 127008023044231) (lf 1026943869671735392) (lf 127008023044231) (lf 127008023044231)) (node (lf 17248821457) (lf 7084387492795500675124) (lf 17248821457) (lf 17248821457))) (node (node (lf 85232590957988797898440714) (lf 3227925) (lf 6493974574551758274586) (lf 85232590957988797898440714)) (node (lf 134702591025301) (lf 1026907585788018718) (lf 134702591025301) (lf 134702591025301)) (node (lf 6375989319) (lf 7822176177757792567324) (lf 6375989319) (lf 6375989319)) (node (lf 1646761) (lf 1466487) (lf 1646761) (lf 1646761))) (node (node (lf 8191075032088930599054) (lf 3375425) (lf 882808885621522474) (lf 8191075032088930599054)) (node (lf 9224227824150620029082) (lf 1144021519279570988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967038103) (lf 8486511165991677591580) (lf 14967038103) (lf 14967038103)) (node (lf 1712305) (lf 891811143516471332) (lf 1712305) (lf 1712305)))) (node (node (node (lf 2483200005) (lf 70926889607277) (lf 11811553322) (lf 2483200005)) (node (lf 11342766243) (lf 3252619) (lf 11342766243) (lf 11342766243)) (node (lf 70922862469153) (lf 1116998270033264704) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332689936415) (lf 9150368781461153497132) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 83418980732527781374738436) (lf 70926889590849) (lf 6493974567954688507918) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 774704907143184412) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399365) (lf 1135032463510175844) (lf 14027399365) (lf 14027399365)) (node (lf 59930162274341) (lf 8412724206189379584058) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 51129505521685) (lf 3522845) (lf 7674728324857902694426) (lf 51129505521685)) (node (lf 1564857) (lf 837761898996252712) (lf 1564857) (lf 1564857)) (node (lf 6510223433) (lf 8412490002516081475612) (lf 6510223433) (lf 6510223433)) (node (lf 13429788191944845590604) (lf 2023466) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 35736342732825) (lf 3162443) (lf 7305793462074738245692) (lf 35736342732825)) (node (lf 68723839311925) (lf 1035923581135798318) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711852233) (lf 9297915704756752678942) (lf 16711852233) (lf 16711852233)) (node (lf 2056439) (lf 84671925010446) (lf 2056439) (lf 2056439)))) (node (node (node (lf 891803995751956615) (lf 141304224768221) (lf 129754184122416) (lf 891803995751956615)) (node (lf 11879653543) (lf 3539325) (lf 11879653543) (lf 11879653543)) (node (lf 106115288670369) (lf 1035937878545055816) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161129118) (lf 7896107278036934131756) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1237015) (lf 141304224751809) (lf 8781650056275731136526) (lf 1237015)) (node (lf 35737416605737) (lf 1008892087766876188) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794253) (lf 7084252369413516525592) (lf 1794253) (lf 1794253)) (node (lf 16443547845) (lf 9298276011418640646208) (lf 16443547845) (lf 16443547845))) (node (node (lf 121508719730837) (lf 3195179) (lf 7674638256163890004000) (lf 121508719730837)) (node (lf 3825639465) (lf 1116985075893731368) (lf 3825639465) (lf 3825639465)) (node (lf 51132995510293) (lf 9297969746852769595420) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438291503) (lf 16577593424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 106113677893785) (lf 3408215) (lf 8781587036667273412678) (lf 106113677893785)) (node (lf 103916399665325) (lf 954862086377865268) (lf 103916399665325) (lf 103916399665325)) (node (lf 8255152219) (lf 9371783745845017919518) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 90169885884436) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 113811198697607) (lf 9445872513900345131196) (lf 130855037943876) (lf 113811198697607)) (node (lf 33538124898341) (lf 878294296514854936) (lf 33538124898341) (lf 33538124898341)) (node (lf 1613893) (lf 1117009265149542484) (lf 1613893) (lf 1613893)) (node (lf 12987084341976316379168) (lf 9150593961442522431532) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 2214797333) (lf 3482023) (lf 8191093040436098662420) (lf 2214797333)) (node (lf 483379) (lf 878296495940796446) (lf 483379) (lf 483379)) (node (lf 7315529805) (lf 6198817663272125448220) (lf 7315529805) (lf 7315529805)) (node (lf 15504007335) (lf 8412724220483030745172) (lf 15504007335) (lf 15504007335))) (node (node (lf 86441664369572614550798358) (lf 3408183) (lf 882795691481841700) (lf 86441664369572614550798358)) (node (lf 16711622825) (lf 900814492802809900) (lf 16711622825) (lf 16711622825)) (node (lf 16443416773) (lf 7822320292945868685340) (lf 16443416773) (lf 16443416773)) (node (lf 16040960209) (lf 1112479277846396948) (lf 16040960209) (lf 16040960209))) (node (node (lf 1351717) (lf 3440993) (lf 1351717) (lf 1351717)) (node (lf 7084401006900703232156) (lf 864793392365174842) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9224371956933029675162) (lf 6862963506918730334248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 103364428267546) (lf 991351) (lf 991351)))))) (node (node (node (node (node (lf 286725) (lf 2089207) (lf 122056126218266) (lf 286725)) (node (lf 55528894341157) (lf 3391845) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 954870335869190202) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555767837) (lf 8264916056523206393896) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 7600842271574514024582) (lf 2089087) (lf 129755660517446) (lf 7600842271574514024582)) (node (lf 59927477755949) (lf 810731505138958360) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 1144030866671910996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321425) (lf 9372062976718496792620) (lf 15101321425) (lf 15101321425))) (node (node (lf 101715631349909) (lf 3227913) (lf 7305793440084505690132) (lf 101715631349909)) (node (lf 1466515) (lf 837756401438113822) (lf 1466515) (lf 1466515)) (node (lf 14832771277) (lf 7822131141761518780444) (lf 14832771277) (lf 14832771277)) (node (lf 1892581) (lf 9372081013107238862932) (lf 1892581) (lf 1892581))) (node (node (lf 88521357582479) (lf 3359035) (lf 7674692301558441803812) (lf 88521357582479)) (node (lf 67624059232299) (lf 963877534184423468) (lf 67624059232299) (lf 67624059232299)) (node (lf 9003002017000365523092) (lf 9298059818845317169180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248936145) (lf 1062947928283119636) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 1204363) (lf 17114833147) (lf 11006197796) (lf 1204363)) (node (lf 6641602578041397330052) (lf 3211631) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 900827140743299136) (lf 12819325103) (lf 12819325103)) (node (lf 8265136760400524181660) (lf 9371810772940340330536) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 10403094675) (lf 9445881521099733975230) (lf 140753327095916) (lf 10403094675)) (node (lf 61026184060943) (lf 1035911486507892760) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486466157489704943750) (lf 1117015865977405536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 8265042167208377647162) (lf 1859683) (lf 1859683))) (node (node (lf 8043618172539944263818) (lf 3424537) (lf 8117288053041151606810) (lf 8043618172539944263818)) (node (lf 6936804533563976614036) (lf 1134993976845107230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7449731087) (lf 9150341751067296202780) (lf 7449731087) (lf 7449731087)) (node (lf 7315742763) (lf 12013699092) (lf 7315742763) (lf 7315742763))) (node (node (lf 1318945) (lf 3547567) (lf 936857579513495594) (lf 1318945)) (node (lf 35738222026797) (lf 864786795295408174) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711868629) (lf 9298185919634883772444) (lf 16711868629) (lf 16711868629)) (node (lf 958547) (lf 882808893070671932) (lf 958547) (lf 958547)))) (node (node (node (lf 13221798021) (lf 70926889492573) (lf 14764703786) (lf 13221798021)) (node (lf 15503515811) (lf 3473785) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268019740704) (lf 1144019866924638272) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 105784551419033653416149022) (lf 7084387488397454164012) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 99516339658901) (lf 141304359002361) (lf 8117288046444081840142) (lf 99516339658901)) (node (lf 1071953480082833550) (lf 878300893853155356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 745549) (lf 1135033563021803622) (lf 745549) (lf 745549)) (node (lf 13134604253569890156580) (lf 9298185936127558189114) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10478164998020239958042) (lf 3522847) (lf 8191291202118238208026) (lf 10478164998020239958042)) (node (lf 1466535) (lf 900827139132686376) (lf 1466535) (lf 1466535)) (node (lf 1008921229322191048) (lf 7379481341585722294300) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13429788191944442740780) (lf 12616958003) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 4362346521) (lf 3342667) (lf 7674737355146901635140) (lf 4362346521)) (node (lf 68723570810925) (lf 1135014320159031342) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711950489) (lf 8412490003615593103390) (lf 16711950489) (lf 16711950489)) (node (lf 2056371) (lf 103363622961166) (lf 2056371) (lf 2056371)))) (node (node (node (lf 4899282969) (lf 141304224719085) (lf 114361826410556) (lf 4899282969)) (node (lf 828759099802173604) (lf 3506559) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9445602264933595545776) (lf 1135017070347386952) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70925010329693) (lf 9371846803936382615596) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 10268893331) (lf 17249018049) (lf 8117261028144852451348) (lf 10268893331)) (node (lf 11879702701) (lf 1035935127148740636) (lf 11879702701) (lf 11879702701)) (node (lf 1925327) (lf 7084324427007554584600) (lf 1925327) (lf 1925327)) (node (lf 130307497435301) (lf 9298113886230101524552) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 990895282853224596) (lf 3359023) (lf 7674692299359418548256) (lf 990895282853224596)) (node (lf 8120705081) (lf 1144006673658003496) (lf 8120705081) (lf 8120705081)) (node (lf 12544308434414017740820) (lf 8412553052910864777244) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114718443) (lf 14899142750) (lf 17114718443) (lf 17114718443))) (node (node (lf 1008894837821505688) (lf 3244381) (lf 8191345275000580702288) (lf 1008894837821505688)) (node (lf 139100906021021) (lf 1008913530995081268) (lf 139100906021021) (lf 139100906021021)) (node (lf 6107586587) (lf 9150539910550412492830) (lf 6107586587) (lf 6107586587)) (node (lf 16980582645) (lf 108861583835156) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 548883) (lf 1693423836756623476) (lf 90170691190816) (lf 548883)) (node (lf 88255274414894044026257412) (lf 3359079) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 1008913531397734458) (lf 4362592287) (lf 4362592287)) (node (lf 105180088500219139439820828) (lf 7379481348182792060968) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 3288604687) (lf 115457138711704186634747998) (lf 122059750096976) (lf 3288604687)) (node (lf 130304812916909) (lf 864774700667502616) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412670172895966150788) (lf 1026938375871692886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025113761) (lf 7379562416274619760686) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 828750302635278484) (lf 3260687) (lf 7674737328758622568468) (lf 828750302635278484)) (node (lf 64324987297813) (lf 900806796221415454) (lf 64324987297813) (lf 64324987297813)) (node (lf 15906611405) (lf 9150296715071022415900) (lf 15906611405) (lf 15906611405)) (node (lf 16711999689) (lf 9298276023513268551766) (lf 16711999689) (lf 16711999689))) (node (node (lf 122608365609119) (lf 3506491) (lf 8117450188125295378468) (lf 122608365609119)) (node (lf 94905178124558541550665770) (lf 1026927928967725100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12618104422856248672326) (lf 9150539909450900865052) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1941713) (lf 936847139521822752) (lf 1941713) (lf 1941713)))) (node (node (node (lf 1597587) (lf 17114816747) (lf 108862657576996) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3342703) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 963877535526600768) (lf 17114325167) (lf 17114325167)) (node (lf 9298167940976408625308) (lf 8265105207707556298792) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7748434236364146507923) (lf 70927023841401) (lf 6051198666989325418510) (lf 7748434236364146507923)) (node (lf 61026049777679) (lf 1135014318682636312) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416071) (lf 1144037459983581280) (lf 5436416071) (lf 5436416071)) (node (lf 15772442787) (lf 8265096210403906191418) (lf 15772442787) (lf 15772442787))) (node (node (lf 18143888236565) (lf 3195163) (lf 7231916395095520575514) (lf 18143888236565)) (node (lf 9002857884217955877012) (lf 1144021518340046878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027448463) (lf 6641602571436743295004) (lf 14027448463) (lf 14027448463)) (node (lf 15906726115) (lf 10737836064) (lf 15906726115) (lf 15906726115))) (node (node (lf 2214846489) (lf 3260741) (lf 8191201142220318539824) (lf 2214846489)) (node (lf 33539064504349) (lf 954858787842981934) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101255833) (lf 9372080982320913285148) (lf 15101255833) (lf 15101255833)) (node (lf 811059) (lf 891820490371940420) (lf 811059) (lf 811059)))) (node (node (node (lf 2617368583) (lf 114852675792889672658419804) (lf 17180917802) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 963880280748900424) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862871) (lf 9297996777246626889772) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 117110136348821) (lf 17249067257) (lf 7231916388498450808846) (lf 117110136348821)) (node (lf 1450033) (lf 878307490923020316) (lf 1450033) (lf 1450033)) (node (lf 647179) (lf 1135043458626453624) (lf 647179) (lf 647179)) (node (lf 15369789605) (lf 9372080998813587701818) (lf 15369789605) (lf 15369789605))) (node (node (lf 121506840682651) (lf 3326245) (lf 7231862355198526914592) (lf 121506840682651)) (node (lf 2023615) (lf 963877533915988008) (lf 2023615) (lf 2023615)) (node (lf 14698586323) (lf 8412499009715336232988) (lf 14698586323) (lf 14698586323)) (node (lf 15906676941) (lf 13154803780) (lf 15906676941) (lf 15906676941))) (node (node (lf 87046201075363972919820312) (lf 3293521) (lf 9445624786226239815748) (lf 87046201075363972919820312)) (node (lf 95509714830349899919622172) (lf 837768496066019380) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1117015867253227672) (lf 9297942726354516951070) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9224480056518695862450) (lf 120955809267726) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 221195) (lf 141304224653501) (lf 130854501072956) (lf 221195)) (node (lf 90068884532267570048622602) (lf 3309953) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9445602263833815416992) (lf 963886877818667092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70925010329633) (lf 9298113870836938735660) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 10671546515) (lf 3195139) (lf 7231844334202947633172) (lf 10671546515)) (node (lf 106114751766697) (lf 1134992877333479452) (lf 106114751766697) (lf 106114751766697)) (node (lf 1925339) (lf 9297933715856727310360) (lf 1925339) (lf 1925339)) (node (lf 61029808365639) (lf 9298167929425630068808) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 52229017165851) (lf 3375413) (lf 8117504229121800667168) (lf 52229017165851)) (node (lf 12416622761) (lf 810742500255236140) (lf 12416622761) (lf 12416622761)) (node (lf 14295916693) (lf 7379562406379015110684) (lf 14295916693) (lf 14295916693)) (node (lf 17114718415) (lf 15973376110) (lf 17114718415) (lf 17114718415))) (node (node (lf 1008911880453062808) (lf 3211615) (lf 8781713142954398154832) (lf 1008911880453062808)) (node (lf 106115557073053) (lf 1116991672963498036) (lf 106115557073053) (lf 106115557073053)) (node (lf 16846135515) (lf 9298167906335885885470) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 129752305074196) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1138821) (lf 1693423836756623416) (lf 107762877497376) (lf 1138821)) (node (lf 125906229436579) (lf 3539303) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341883) (lf 1035935129162006586) (lf 8523341883) (lf 8523341883)) (node (lf 105181121531399715324264476) (lf 7084360464600666636328) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 663585) (lf 141304358985951) (lf 122060555403356) (lf 663585)) (node (lf 129754184655012) (lf 954846693215076376) (lf 129754184655012) (lf 129754184655012)) (node (lf 98530627489893313900199942) (lf 1135024766928781398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101304993) (lf 9298113871936450363438) (lf 15101304993) (lf 15101304993))) (node (node (lf 85231410240267290920763402) (lf 3424531) (lf 9445669795834234535956) (lf 85231410240267290920763402)) (node (lf 103916265447589) (lf 963857191004717086) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376005711) (lf 6420223628153316507676) (lf 6376005711) (lf 6376005711)) (node (lf 16711983273) (lf 9372063005305799114848) (lf 16711983273) (lf 16711983273))) (node (node (lf 122606218043535) (lf 3277117) (lf 8707800041680603316260) (lf 122606218043535)) (node (lf 138001394393243) (lf 1135001673426501676) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967038163) (lf 9150548916650155622428) (lf 14967038163) (lf 14967038163)) (node (lf 15906513073) (lf 846775147242684452) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 172037) (lf 16846119099) (lf 129753378816036) (lf 172037)) (node (lf 6912548903) (lf 3473779) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567473) (lf 1026927930309902400) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332690001999) (lf 9371954888128416448552) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 46732801155093) (lf 70927023808577) (lf 6936669404126758780942) (lf 46732801155093)) (node (lf 91277957943849737030778894) (lf 878288799225069596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399367) (lf 1117018061242564708) (lf 14027399367) (lf 14027399367)) (node (lf 59930162520101) (lf 8265105217603160948794) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 51129237069845) (lf 3326235) (lf 7231970438291049119770) (lf 51129237069845)) (node (lf 516135) (lf 878297596123529256) (lf 516135) (lf 516135)) (node (lf 14966972559) (lf 7822194192156302082076) (lf 14966972559) (lf 14966972559)) (node (lf 1126030764565946594) (lf 12013830180) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 6509830175) (lf 3211591) (lf 8781532981377116962864) (lf 6509830175)) (node (lf 68723570860061) (lf 1008913530592428078) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101239497) (lf 8264898036627138740254) (lf 15101239497) (lf 15101239497)) (node (lf 2007267) (lf 1112511167039520838) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13355835527) (lf 114852565098911132447113276) (lf 114361021104176) (lf 13355835527)) (node (lf 10920724719606218145828) (lf 3441021) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557171361) (lf 1008916280780783688) (lf 106115557171361) (lf 106115557171361)) (node (lf 9371954918371161194702) (lf 9298023798844391161900) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7822230218758660702340) (lf 17249067201) (lf 7305793436785970806798) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 954870333855924252) (lf 35737416622121) (lf 35737416622121)) (node (lf 99740291233317385855844362) (lf 1144052856904466556) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16443613413) (lf 9298167925027583557696) (lf 16443613413) (lf 16443613413))) (node (node (lf 103914654638229) (lf 3457321) (lf 1062937480237760544) (lf 103914654638229)) (node (lf 9076653869361316282518) (lf 1026927928699289640) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1744981) (lf 9371729701549977747484) (lf 1744981) (lf 1744981)) (node (lf 139104127590573) (lf 13959299123) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 106113677910169) (lf 3490133) (lf 8781587035567761784900) (lf 106113677910169)) (node (lf 106115557187757) (lf 878307492533633076) (lf 106115557187757) (lf 106115557187757)) (node (lf 1794139) (lf 8264979101420431556638) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 140747018862606) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1171471) (lf 139104664395965) (lf 120959433146436) (lf 1171471)) (node (lf 26941055131685) (lf 711652313336627224) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630403) (lf 1026937272601968724) (lf 1630403) (lf 1630403)) (node (lf 70925010214945) (lf 9298122878036193493036) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 14429642887) (lf 3326211) (lf 6493992585651732906004) (lf 14429642887)) (node (lf 864788446912544936) (lf 756691608145297438) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1679437) (lf 7379562404179991855128) (lf 1679437) (lf 1679437)) (node (lf 13208400242012120989734) (lf 9298276015816687157320) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 52228882915351) (lf 3506485) (lf 9445723845626832846880) (lf 52228882915351)) (node (lf 12953526425) (lf 878304193461829676) (lf 12953526425) (lf 12953526425)) (node (lf 14832804037) (lf 9150449837458353291292) (lf 14832804037) (lf 14832804037)) (node (lf 9372022478413690945710) (lf 17181892736) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11208532131) (lf 3342687) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 1144013270727770164) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967070875) (lf 9372062969021915398174) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 90170288537626) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 122056528871456) (lf 1138823)) (node (lf 125906229469349) (lf 3260781) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575611) (lf 1135014320964337722) (lf 12953575611) (lf 12953575611)) (node (lf 139103322218653) (lf 9297996775047603634216) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 1812111379) (lf 140204578693311) (lf 129757271130206) (lf 1812111379)) (node (lf 1433647) (lf 1008889888743620632) (lf 1433647) (lf 1433647)) (node (lf 8486466157489772093634) (lf 1026943873429831776) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15101206689) (lf 7379535397975390371892) (lf 15101206689) (lf 15101206689))) (node (node (lf 85232590957989897410068490) (lf 3277077) (lf 6936696432321592819738) (lf 85232590957989897410068490)) (node (lf 103915996881045) (lf 1026927928028200990) (lf 103915996881045) (lf 103915996881045)) (node (lf 7449731143) (lf 7895963154052764991516) (lf 7449731143) (lf 7449731143)) (node (lf 1117019166727536808) (lf 9529876494) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 8191210140627843104918) (lf 3408193) (lf 891820483057057834) (lf 8191210140627843104918)) (node (lf 1126003273486450842) (lf 810743599766863918) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14430036119) (lf 9150593952646429409308) (lf 14430036119) (lf 14430036119)) (node (lf 17248690353) (lf 103366105989162) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 4630683653) (lf 68727732019261) (lf 12616957994) (lf 4630683653)) (node (lf 11745435815) (lf 3375481) (lf 11745435815) (lf 11745435815)) (node (lf 96716463925156082222497824) (lf 1116999922857476160) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 69825498701855) (lf 6862999537914772619308) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 83418980840616371656237074) (lf 70926889394241) (lf 6936696425724523053070) (lf 83418980840616371656237074)) (node (lf 131403384938639) (lf 878296495806578716) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399365) (lf 1144039659006836836) (lf 14027399365) (lf 14027399365)) (node (lf 64328208785445) (lf 8486511182484352008250) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 51131384602653) (lf 3359007) (lf 8117450182627737239578) (lf 51131384602653)) (node (lf 1515687) (lf 878304193193394216) (lf 1515687) (lf 1515687)) (node (lf 12396644407632502292552) (lf 9150359765465805717532) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13429788191944845590572) (lf 11811577904) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 53328528777241) (lf 3195211) (lf 8117450201319434911804) (lf 53328528777241)) (node (lf 35738221912093) (lf 1116988374428614702) (lf 35738221912093) (lf 35738221912093)) (node (lf 14295834777) (lf 7379472335485979164702) (lf 14295834777) (lf 14295834777)) (node (lf 2023651) (lf 87970459942926) (lf 2023651) (lf 2023651)))) (node (node (node (lf 598023) (lf 141304224768189) (lf 130853695766576) (lf 598023)) (node (lf 101716705222821) (lf 3359103) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695665) (lf 1117002668079775816) (lf 141300197695665) (lf 141300197695665)) (node (lf 9371954918370892693662) (lf 8265042159511796252716) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 2080579607) (lf 17249050849) (lf 5903651739295679725588) (lf 2080579607)) (node (lf 3288703017) (lf 1008913529384468508) (lf 3288703017) (lf 3288703017)) (node (lf 1925325) (lf 7379400274593406222360) (lf 1925325) (lf 1925325)) (node (lf 16443547813) (lf 9372062987713613070400) (lf 16443547813) (lf 16443547813))) (node (node (lf 846764701413228692) (lf 3244331) (lf 8117360113933724549152) (lf 846764701413228692)) (node (lf 3825639449) (lf 1116999921246863400) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 7084387479601361141788) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584176538450182222) (lf 14765416540) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 123705863938201) (lf 3424599) (lf 9445669823322025230406) (lf 123705863938201)) (node (lf 103916399665309) (lf 954870335466537012) (lf 103916399665309) (lf 103916399665309)) (node (lf 6241869851) (lf 8412616104405159706654) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 9932455956) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 783713206178758790) (lf 9445872513900345000124) (lf 140750642741316) (lf 783713206178758790)) (node (lf 59926403964965) (lf 774702708119928856) (lf 59926403964965) (lf 59926403964965)) (node (lf 55531042054213) (lf 1117009268907638868) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 9298167914032467279916) (lf 15101321437) (lf 15101321437))) (node (node (lf 10330428900450345598996) (lf 3514795) (lf 7231916391796985692180) (lf 10330428900450345598996)) (node (lf 417811) (lf 783713205909569566) (lf 417811) (lf 417811)) (node (lf 6241755205) (lf 6346391615862070296604) (lf 6241755205) (lf 6241755205)) (node (lf 16040911047) (lf 9150593983432754987092) (lf 16040911047) (lf 16040911047))) (node (node (lf 86441664369572614550765582) (lf 3424567) (lf 990882084149346340) (lf 86441664369572614550765582)) (node (lf 16711622809) (lf 900827139401121836) (lf 16711622809) (lf 16711622809)) (node (lf 14295802005) (lf 7896107269240841109532) (lf 14295802005) (lf 14295802005)) (node (lf 16040960177) (lf 98416223141908) (lf 16040960177) (lf 16040960177))) (node (node (lf 29139809902627) (lf 3490145) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298023808194401697964) (lf 878307492936286266) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1810525) (lf 7084324435803647606824) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 107762474844186) (lf 1040503) (lf 1040503)))))) (node (node (node (node (node (lf 548871) (lf 2023655) (lf 129752707727386) (lf 548871)) (node (lf 88253503491431971867082756) (lf 3457381) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 963872584167505978) (lf 1564735) (lf 1564735)) (node (lf 68725987057693) (lf 9150359772062875484200) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 270351) (lf 70927023726687) (lf 130855172161606) (lf 270351)) (node (lf 59927477723173) (lf 878300893584719896) (lf 59927477723173) (lf 59927477723173)) (node (lf 7822338331541218279556) (lf 1008923973604081750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821471) (lf 8264979110216524578862) (lf 17248821471) (lf 17248821471))) (node (node (lf 10805780629) (lf 3326217) (lf 7674728321559367811092) (lf 10805780629)) (node (lf 1482805) (lf 878304192522305566) (lf 1482805) (lf 1482805)) (node (lf 15906513101) (lf 7895918118056491204636) (lf 15906513101) (lf 15906513101)) (node (lf 2040039) (lf 9298167937122211463254) (lf 2040039) (lf 2040039))) (node (node (lf 122606352326807) (lf 3391803) (lf 8191201135623248773156) (lf 122606352326807)) (node (lf 34638576050203) (lf 1008900883859898412) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761367) (lf 9371846795140289593372) (lf 1761367) (lf 1761367)) (node (lf 17248936113) (lf 1112518860265586708) (lf 17248936113) (lf 17248936113)))) (node (node (node (lf 1335435) (lf 16980599019) (lf 96768029491236) (lf 1335435)) (node (lf 8412526040113757855906) (lf 3260783) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325087) (lf 954868683447631936) (lf 12819325087) (lf 12819325087)) (node (lf 9298167940976811344028) (lf 9371846801737359360040) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 14161191059) (lf 9445881518900173848766) (lf 140753461313646) (lf 14161191059)) (node (lf 25841409253391) (lf 1116976279800709144) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 1135030260728823904) (lf 1646665) (lf 1646665)) (node (lf 6913040483) (lf 9150485882748046737466) (lf 6913040483) (lf 6913040483))) (node (node (lf 8043618171440365453450) (lf 3490073) (lf 8191075029336124031002) (lf 8043618171440365453450)) (node (lf 9002857885867424759972) (lf 1135014319085289502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448519) (lf 9297915703657241051164) (lf 14027448519) (lf 14027448519)) (node (lf 7449960547) (lf 16577101844) (lf 7449960547) (lf 7449960547))) (node (node (lf 18144022470681) (lf 3178821) (lf 1062963868517138474) (lf 18144022470681)) (node (lf 35738222026781) (lf 878307492130979886) (lf 35738222026781) (lf 35738222026781)) (node (lf 14430150809) (lf 9371972895929856196636) (lf 14430150809) (lf 14430150809)) (node (lf 958515) (lf 882808889044140092) (lf 958515) (lf 958515)))) (node (node (node (lf 122887) (lf 70926889492541) (lf 14898937898) (lf 122887)) (node (lf 11745419399) (lf 3506553) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228420168508112928) (lf 1144021520621748288) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 105785658228184424664121374) (lf 7379535393577343860780) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 117108525703317) (lf 17249067261) (lf 7231862345302922264590) (lf 117108525703317)) (node (lf 1071961176731410574) (lf 837755301926486044) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 876621) (lf 1144040758518464614) (lf 876621) (lf 876621)) (node (lf 13134604257418382180388) (lf 9298194943326812946490) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 10478164998020239958036) (lf 3277089) (lf 8707800036183045177370) (lf 10478164998020239958036)) (node (lf 1466519) (lf 954855489308098600) (lf 1466519) (lf 1466519)) (node (lf 5839167571) (lf 7822203199355556839452) (lf 5839167571) (lf 5839167571)) (node (lf 15906726117) (lf 12617932860) (lf 15906726117) (lf 15906726117))) (node (node (lf 6509830169) (lf 3178833) (lf 8117459212916736180292) (lf 6509830169)) (node (lf 68723570810909) (lf 1144009972192886830) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711753881) (lf 9150359766565317345310) (lf 16711753881) (lf 16711753881)) (node (lf 1859795) (lf 107761669537806) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9740205152083657146372) (lf 141304224719069) (lf 120958896275516) (lf 9740205152083657146372)) (node (lf 32438747504683) (lf 3539327) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933595545760) (lf 1144024264971190283) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690051105) (lf 7896161321232462676012) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 10671562903) (lf 17248821441) (lf 6051252713483388846100) (lf 10671562903)) (node (lf 106114751783081) (lf 1116978478823964700) (lf 106114751783081) (lf 106114751783081)) (node (lf 1695883) (lf 7379472332187444281368) (lf 1695883) (lf 1695883)) (node (lf 134705543946405) (lf 9371900862525073948744) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1302559) (lf 3440943) (lf 8191201133424225517600) (lf 1302559)) (node (lf 8120639529) (lf 1144021519011135528) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262509764628) (lf 9150422815860589019164) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16040943791) (lf 16577708126) (lf 16040943791) (lf 16040943791))) (node (node (lf 8265006124671624773784) (lf 3277149) (lf 9445723872015111913552) (lf 8265006124671624773784)) (node (lf 106115557138605) (lf 1026919680415924276) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255135771) (lf 9298113863140357341214) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 114359142055956) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 548899) (lf 13872528070710259515448) (lf 10737762336) (lf 548899)) (node (lf 88255274414894044227608580) (lf 3408231) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523358271) (lf 1026922978950807610) (lf 8523358271) (lf 8523358271)) (node (lf 105181121531399715726983196) (lf 7822203205952626606120) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 5436088335) (lf 115457138711704186634747966) (lf 129756331606096) (lf 5436088335)) (node (lf 130304812884133) (lf 878307490654584856) (lf 130304812884133) (lf 130304812884133)) (node (lf 1630279) (lf 1117010364661170262) (lf 1630279) (lf 1630279)) (node (lf 141302345490593) (lf 9298059828740921819182) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1269787) (lf 3293455) (lf 8117504222524730900500) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 900827138461597726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062970472298815684) (lf 9297870667660967264284) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2040037) (lf 9372081014206750490710) (lf 2040037) (lf 2040037))) (node (node (lf 87421577519247) (lf 3522875) (lf 8191237164420267802660) (lf 87421577519247)) (node (lf 94905178124558541550665754) (lf 1035922481624170540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12618104422856248672278) (lf 9298113862040845713436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1941681) (lf 1112511164489383968) (lf 1941681) (lf 1941681)))) (node (node (node (lf 1597603) (lf 17114816731) (lf 114360215797796) (lf 1597603)) (node (lf 8412526040113757855876) (lf 3482023) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325151) (lf 1008911878976176192) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 9150548923247225389096) (lf 1826911) (lf 1826911))) (node (node (lf 1220629) (lf 70927023841377) (lf 6936642382528994508814) (lf 1220629)) (node (lf 91276186993368266130636814) (lf 1143997877564981272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416069) (lf 1144037459110920259) (lf 5436416069) (lf 5436416069)) (node (lf 8634112179769926238370) (lf 9150539925943575281722) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 33537319477275) (lf 3244315) (lf 8117360110635189665818) (lf 33537319477275)) (node (lf 516153) (lf 774711504212951080) (lf 516153) (lf 516153)) (node (lf 14966972615) (lf 6862963500321660567580) (lf 14966972615) (lf 14966972615)) (node (lf 16846266603) (lf 12013797408) (lf 16846266603) (lf 16846266603))) (node (node (lf 35736342749209) (lf 3293509) (lf 7305793455477668479024) (lf 35736342749209)) (node (lf 68723570860085) (lf 954870335063883822) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711868617) (lf 6346436652957855711262) (lf 16711868617) (lf 16711868617)) (node (lf 111830139851395718072385586) (lf 1112497972765573188) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 4764852231) (lf 114852675792889672658419772) (lf 103365904662576) (lf 4764852231)) (node (lf 1384489) (lf 3375485) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 963880284506996808) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162911) (lf 7379562415175108132908) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 6641530511650192507012) (lf 141304358969569) (lf 7231970431693979353102) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 900805696709787676) (lf 26941189365801) (lf 26941189365801)) (node (lf 745539) (lf 1144050654123114616) (lf 745539) (lf 745539)) (node (lf 130307497681093) (lf 8265042170506912530496) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 103914386186389) (lf 3375401) (lf 846764694902751264) (lf 103914386186389)) (node (lf 1368215) (lf 1008898684836642856) (lf 1368215) (lf 1368215)) (node (lf 14295916691) (lf 8486285986010308657180) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 16577495108) (lf 15906676909) (lf 15906676909))) (node (node (lf 88521357631641) (lf 3375445) (lf 8117504248913009967172) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 837768491234181172) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1117010369560772760) (lf 7379535385880762466334) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2007157) (lf 122055320911886) (lf 2007157) (lf 2007157)))) (node (node (node (lf 352267) (lf 141304224522429) (lf 140750105870396) (lf 352267)) (node (lf 90068884532266470469812234) (lf 125353654517827) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 565315) (lf 963886881576763476) (lf 565315) (lf 565315)) (node (lf 70925010313297) (lf 9371900847131911159852) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 14429642899) (lf 3227907) (lf 8117288049742616723476) (lf 14429642899)) (node (lf 11879686313) (lf 1135014318951071772) (lf 11879686313) (lf 11879686313)) (node (lf 1794187) (lf 9371720692151699734552) (lf 1794187) (lf 1794187)) (node (lf 61029808136231) (lf 9371954905720602493000) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 18144022421519) (lf 3391797) (lf 9445669802431304302624) (lf 18144022421519)) (node (lf 12416622745) (lf 878300894926897196) (lf 12416622745) (lf 12416622745)) (node (lf 121510330785989) (lf 7822284264148849655836) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114718383) (lf 16577839214) (lf 17114718383) (lf 17114718383))) (node (node (lf 2885984291) (lf 3277151) (lf 9445732885811436437596) (lf 2885984291)) (node (lf 139101174472877) (lf 1116999922052169780) (lf 139101174472877) (lf 139101174472877)) (node (lf 14832853147) (lf 9298185920734395400222) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 130851816718356) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1204357) (lf 2040053) (lf 108862389141536) (lf 1204357)) (node (lf 99517413531813) (lf 3178861) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 1116994971498381370) (lf 4228243487) (lf 4228243487)) (node (lf 139103053766813) (lf 7822257249148155150376) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 663601) (lf 141304358887647) (lf 129757136912476) (lf 663601)) (node (lf 129754989985965) (lf 954870333587488792) (lf 129754989985965) (lf 129754989985965)) (node (lf 98531217785703672605851654) (lf 1144031962425442390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 9298122879135705120814) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 85232590831888008332066826) (lf 3490067) (lf 8191345242015231868948) (lf 85232590831888008332066826)) (node (lf 103916265447573) (lf 1008893187278503966) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449747535) (lf 6862945485923151052828) (lf 7449747535) (lf 7449747535)) (node (lf 2040009) (lf 9372081019704308629600) (lf 2040009) (lf 2040009))) (node (node (lf 122608365592719) (lf 3326269) (lf 882802288551657514) (lf 122608365592719)) (node (lf 855787295844221082) (lf 1135014320024813612) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430134471) (lf 9371909845535072895004) (lf 14430134471) (lf 14430134471)) (node (lf 2105553) (lf 882803944261713956) (lf 2105553) (lf 2105553)))) (node (node (node (lf 303109) (lf 9372081034554964132026) (lf 130852890460196) (lf 303109)) (node (lf 6912532515) (lf 3506547) (lf 6912532515) (lf 6912532515)) (node (lf 70922862567457) (lf 1035933476740448320) (lf 70922862567457) (lf 70922862567457)) (node (lf 69825498701911) (lf 9372080988917983051816) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 46732801187861) (lf 70927023611969) (lf 8117261024846317568014) (lf 46732801187861)) (node (lf 97318524477583) (lf 756690508633669660) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399367) (lf 1117018065000661092) (lf 14027399367) (lf 14027399367)) (node (lf 55531981545509) (lf 9298122885732774887482) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 51131384569883) (lf 3391773) (lf 8117414153830718210074) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 810740301231980584) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16040714383) (lf 7895981168451274506268) (lf 16040714383) (lf 16040714383)) (node (lf 1941613) (lf 16577232932) (lf 1941613) (lf 1941613))) (node (node (lf 53330676293663) (lf 3227975) (lf 8191291214212866113584) (lf 53330676293663)) (node (lf 35738221977645) (lf 1026916381881040942) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711950549) (lf 8412471989217083588638) (lf 16711950549) (lf 16711950549)) (node (lf 2007251) (lf 1062963873282097232) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13355901063) (lf 114852675792886373586534460) (lf 120958090969136) (lf 13355901063)) (node (lf 97318121824421) (lf 3473789) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557105825) (lf 1026930675532202056) (lf 106115557105825) (lf 106115557105825)) (node (lf 8265145767599913156766) (lf 9371810775139363586092) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7822230220957683957892) (lf 141304358772929) (lf 8117450176030667472910) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 963856091493089308) (lf 3288719401) (lf 3288719401)) (node (lf 1695949) (lf 6198808653873847435288) (lf 1695949) (lf 1695949)) (node (lf 15906676933) (lf 9371954901322555981888) (lf 15906676933) (lf 15906676933))) (node (node (lf 121506840682645) (lf 3522857) (lf 1071944679626719264) (lf 121506840682645)) (node (lf 1515577) (lf 1035920282600914984) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 6862999529118679597084) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298226494919463764140) (lf 13960110160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 123705863954585) (lf 3539285) (lf 8707854102468317904964) (lf 123705863954585)) (node (lf 106115557187741) (lf 900818890849321012) (lf 106115557187741) (lf 106115557187741)) (node (lf 6376104027) (lf 9150422816960100646942) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 84672327663636) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 3154370575) (lf 139104127525053) (lf 122058944790596) (lf 3154370575)) (node (lf 33538393350187) (lf 878288798956634136) (lf 33538393350187) (lf 33538393350187)) (node (lf 1728707) (lf 1026937276360065108) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 9371909854331165917228) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 6936714443421567451156) (lf 7895918115861830975622)) (node (lf 1466419) (lf 878294296917508126) (lf 1466419) (lf 1466419)) (node (lf 5436448837) (lf 7822284261949826400280) (lf 5436448837) (lf 5436448837)) (node (lf 16040911075) (lf 9372062992111659581512) (lf 16040911075) (lf 16040911075))) (node (node (lf 52228882915343) (lf 3522869) (lf 792723697592254500) (lf 52228882915343)) (node (lf 16711688377) (lf 864785695783780396) (lf 16711688377) (lf 16711688377)) (node (lf 16443482325) (lf 9298023790048298139676) (lf 16443482325) (lf 16443482325)) (node (lf 1958125) (lf 720654009127665678) (lf 1958125) (lf 1958125))) (node (node (lf 15235063971) (lf 3375457) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 1144013269854871604) (lf 139100905971869) (lf 139100905971869)) (node (lf 14698569883) (lf 9372080983420424912926) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 10335109146) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1204359) (lf 8523849851) (lf 129753110380576) (lf 1204359)) (node (lf 99517413499013) (lf 3309933) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 1144016569262653498) (lf 12953575599) (lf 12953575599)) (node (lf 139103053717661) (lf 9371783751342576058408) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1812127763) (lf 140203773386943) (lf 130856782774366) (lf 1812127763)) (node (lf 26941189349391) (lf 1008913529116033048) (lf 26941189349391) (lf 26941189349391)) (node (lf 7896134315035445444742) (lf 1035951068926492768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248821409) (lf 7822284277342989189172) (lf 17248821409) (lf 17248821409))) (node (node (lf 102815008792731) (lf 3326229) (lf 7231844337501482516506) (lf 102815008792731)) (node (lf 134702859460773) (lf 1035914785042776094) (lf 134702859460773) (lf 134702859460773)) (node (lf 5302181903) (lf 8264898035527627112476) (lf 5302181903) (lf 5302181903)) (node (lf 1925227) (lf 12013649934) (lf 1925227) (lf 1925227))) (node (node (lf 8191210140627843104910) (lf 3440961) (lf 936856480001851434) (lf 8191210140627843104910)) (node (lf 1126004372998078618) (lf 878300895061114926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798001593970114710) (lf 9298167905236374257692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153052362329948336) (lf 1112496871911751728) (lf 1153052362329948336) (lf 1153052362329948336)))) (node (node (node (lf 4630814725) (lf 68727731888189) (lf 13153894442) (lf 4630814725)) (node (lf 11342766215) (lf 3408249) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288241712) (lf 1135012668542779456) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 52232909938719) (lf 7084360466799689891884) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 83418980840616371454885892) (lf 70926620958785) (lf 7231844330904412749838) (lf 83418980840616371454885892)) (node (lf 131404458745999) (lf 783712106397941788) (lf 131404458745999) (lf 131404458745999)) (node (lf 1646789) (lf 1144039662764933220) (lf 1646789) (lf 1646789)) (node (lf 13134604257418382426180) (lf 9150593969139103825978) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 51131384569877) (lf 3408159) (lf 8191237158922709663770) (lf 51131384569877)) (node (lf 1515671) (lf 864783496760524840) (lf 1515671) (lf 1515671)) (node (lf 14027432137) (lf 9297933718055750565916) (lf 14027432137) (lf 14027432137)) (node (lf 13429720636300764741676) (lf 12013928496) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 4362346525) (lf 3244363) (lf 9445615774628938547260) (lf 4362346525)) (node (lf 68723839311917) (lf 1116999921649516590) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711852185) (lf 7822194193255813709854) (lf 16711852185) (lf 16711852185)) (node (lf 2023635) (lf 90169483231246) (lf 2023635) (lf 2023635)))) (node (node (node (lf 335897) (lf 139105067180253) (lf 140749300564016) (lf 335897)) (node (lf 11879653541) (lf 3383707) (lf 11879653541) (lf 11879653541)) (node (lf 141300197695649) (lf 1117002671837872200) (lf 141300197695649) (lf 141300197695649)) (node (lf 9371950412022486253726) (lf 8412616112101741101100) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 5838675991) (lf 17249050817) (lf 6493947549655459119124) (lf 5838675991)) (node (lf 4362477613) (lf 1026906486276390940) (lf 4362477613) (lf 4362477613)) (node (lf 1679499) (lf 6346436649659320827928) (lf 1679499) (lf 1679499)) (node (lf 15369543845) (lf 9372081002112122585152) (lf 15369543845) (lf 15369543845))) (node (node (lf 990879889489084564) (lf 3260715) (lf 8191147090228696973344) (lf 990879889489084564)) (node (lf 8120639541) (lf 1134999473395925003) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262509879364) (lf 7379535384781250838556) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13503516619794991923246) (lf 16577691740) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 123708011454621) (lf 3490135) (lf 8781641079862801956934) (lf 123708011454621)) (node (lf 139100906021045) (lf 963869285632622644) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376087635) (lf 9298059819944828796958) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 96766955749396) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 927828394254614662) (lf 9445872513899808129212) (lf 114362497499206) (lf 927828394254614662)) (node (lf 59927477723179) (lf 878296495538143256) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926090784102505085681668) (lf 1135023663659057236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 9371954890327439704108) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 88520954929301) (lf 3547567) (lf 8117360107336654782484) (lf 88520954929301)) (node (lf 1482931) (lf 878297595452440606) (lf 1482931) (lf 1482931)) (node (lf 7315497029) (lf 6420178592157042720796) (lf 7315497029) (lf 7315497029)) (node (lf 16040911015) (lf 9298167936022699835476) (lf 16040911015) (lf 16040911015))) (node (node (lf 88521357615247) (lf 3473719) (lf 7231916400593078714404) (lf 88521357615247)) (node (lf 9150449853405299277976) (lf 954857688331354156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16443416725) (lf 8265042150715703230492) (lf 16443416725) (lf 16443416725)) (node (lf 2105583) (lf 1112485874916261908) (lf 2105583) (lf 2105583))) (node (node (lf 29140078370853) (lf 3514795) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 900822189384204346) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68725987057755) (lf 7379472340983537303592) (lf 68725987057755) (lf 68725987057755)) (node (lf 974951) (lf 108861986488346) (lf 974951) (lf 974951)))))) (node (node (node (node (node (lf 155659) (lf 2023639) (lf 130852219371546) (lf 155659)) (node (lf 88255274414894044227608610) (lf 3506533) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592315) (lf 963877535123947578) (lf 4362592315) (lf 4362592315)) (node (lf 68725718556701) (lf 9297933724652820332584) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 401423) (lf 69827243663455) (lf 140750776959046) (lf 401423)) (node (lf 103915728511141) (lf 837753102903230488) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 1008923977362178134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321377) (lf 9150422825756193669166) (lf 15101321377) (lf 15101321377))) (node (node (lf 12416393365) (lf 3211535) (lf 8117450179329202356244) (lf 12416393365)) (node (lf 33538930286613) (lf 864777999202385950) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832738501) (lf 8264852999531353325596) (lf 14832738501) (lf 14832738501)) (node (lf 1892553) (lf 9298185951520720978006) (lf 1892553) (lf 1892553))) (node (node (lf 105014166282383) (lf 3440955) (lf 7305793448880598712356) (lf 105014166282383)) (node (lf 67623924883483) (lf 1008913530458210348) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232641470535) (lf 8265096193911231774748) (lf 52232641470535) (lf 52232641470535)) (node (lf 16040730801) (lf 87964353118240) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 1597579) (lf 16980599003) (lf 103365099356196) (lf 1597579)) (node (lf 8412490009117514285188) (lf 3285391) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 954870336271843392) (lf 17114325179) (lf 17114325179)) (node (lf 9298167940976811278492) (lf 8265096200508301541416) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 10403111059) (lf 9408965512754617893054) (lf 5682263785514463297550) (lf 10403111059)) (node (lf 61027123585067) (lf 1116999920173121560) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535120453701) (lf 1135030264486920288) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023779) (lf 9298059835337991585850) (lf 15504023779) (lf 15504023779))) (node (node (lf 8043618172539877081226) (lf 3522841) (lf 846761396367867930) (lf 8043618172539877081226)) (node (lf 9002857885867424759956) (lf 1144001175226662923) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966989007) (lf 9371702679952213475356) (lf 14966989007) (lf 14966989007)) (node (lf 8255299691) (lf 12013748250) (lf 8255299691) (lf 8255299691))) (node (node (lf 2214846493) (lf 3195205) (lf 7231970450385677025328) (lf 2214846493)) (node (lf 68723839311931) (lf 900815592314437678) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101255881) (lf 9298275991627431346204) (lf 15101255881) (lf 15101255881)) (node (lf 1007699) (lf 1112496872717058108) (lf 1007699) (lf 1007699)))) (node (node (node (lf 581639) (lf 70926889361469) (lf 15838576682) (lf 581639)) (node (lf 15503581351) (lf 3539321) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421873) (lf 954873081494143048) (lf 106115691421873) (lf 106115691421873)) (node (lf 105785658228184424395685918) (lf 7822257251347178405932) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 99516071190661) (lf 141304359002337) (lf 792711602964348942) (lf 99516071190661)) (node (lf 8781505959783715618958) (lf 878304192388087836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 745551) (lf 1144040762276560998) (lf 745551) (lf 745551)) (node (lf 15906676963) (lf 9298276008120105762874) (lf 15906676963) (lf 15906676963))) (node (node (lf 88521223397525) (lf 3227941) (lf 738678302637850656) (lf 88521223397525)) (node (lf 1564839) (lf 954870334661230632) (lf 1564839) (lf 1564839)) (node (lf 6107619411) (lf 7895990175650529263644) (lf 6107619411) (lf 6107619411)) (node (lf 16980484331) (lf 12617441340) (lf 16980484331) (lf 16980484331))) (node (node (lf 53330676293657) (lf 3211601) (lf 8707755023276515573828) (lf 53330676293657)) (node (lf 68723570745373) (lf 1144009971319988270) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117015867253227720) (lf 9297933719155262193694) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1859763) (lf 108861181181966) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1138699) (lf 141304224719037) (lf 122058407919676) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 3178881) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9445602264933595480224) (lf 1144024265844047944) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 70925010329681) (lf 8265096202707324796972) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 10268893319) (lf 9482770506747171569856) (lf 6493974571253223391252) (lf 10268893319)) (node (lf 11879702697) (lf 1116999920441557020) (lf 11879702697) (lf 11879702697)) (node (lf 1794243) (lf 8264916047727113371672) (lf 1794243) (lf 1794243)) (node (lf 9003074083391570215076) (lf 9371909869724328706120) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 18144022454295) (lf 3457327) (lf 8191237162221244547104) (lf 18144022454295)) (node (lf 8120639513) (lf 783720902490964012) (lf 8120639513) (lf 8120639513)) (node (lf 14832804051) (lf 9297996768450533867548) (lf 14832804051) (lf 14832804051)) (node (lf 17114718439) (lf 15839158380) (lf 17114718439) (lf 17114718439))) (node (node (lf 1008911880453079196) (lf 3293533) (lf 8707863116264642429008) (lf 1008911880453079196)) (node (lf 106115557138589) (lf 1026927929504596020) (lf 106115557138589) (lf 106115557138589)) (node (lf 14967087323) (lf 9298122870339612098590) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 120956211920916) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872528070710259515448) (lf 96767761055776) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 3424615) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 1026927929907249210) (lf 4228341807) (lf 4228341807)) (node (lf 105181121531399715726917660) (lf 8264925063722461151272) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 5436219407) (lf 115457138711704186634616894) (lf 130855843250256) (lf 5436219407)) (node (lf 103365905588388) (lf 900803497686532120) (lf 103365905588388) (lf 103365905588388)) (node (lf 47834058006599) (lf 1117010368419266646) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305041) (lf 9371846805035894243374) (lf 15101305041) (lf 15101305041))) (node (node (lf 32437673631771) (lf 3326223) (lf 8191291198819703324692) (lf 32437673631771)) (node (lf 93091568025198314593337364) (lf 954849991749959710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1695823) (lf 9371657643955939688476) (lf 1695823) (lf 1695823)) (node (lf 1876169) (lf 9298185957018279116896) (lf 1876169) (lf 1876169))) (node (node (lf 105014032031887) (lf 3178813) (lf 8781532974780047196196) (lf 105014032031887)) (node (lf 94905178124557991190806554) (lf 1116987274916986924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12618104419007622332438) (lf 9371900838335818137628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248919761) (lf 1071944679626792992) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 7158066364012550996100) (lf 17114816699) (lf 120957285662756) (lf 7158066364012550996100)) (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1008913531800387648) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 9298122875837170237480) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 29139004497941) (lf 70927023841345) (lf 8117234003248553295886) (lf 29139004497941)) (node (lf 91277957943850287122169894) (lf 1144021517937393688) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13490512069) (lf 1144037463741677664) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 9298113878533520130106) (lf 1876069) (lf 1876069))) (node (node (lf 51129505521691) (lf 3277083) (lf 8191147086930162090010) (lf 51129505521691)) (node (lf 466983) (lf 878296496611885096) (lf 466983) (lf 466983)) (node (lf 16040714439) (lf 7084324429206577840156) (lf 16040714439) (lf 16040714439)) (node (lf 16040943843) (lf 10738393120) (lf 16040943843) (lf 16040943843))) (node (node (lf 53328528793625) (lf 3342661) (lf 7674728336952530599984) (lf 53328528793625)) (node (lf 33539064438813) (lf 963865987097739310) (lf 33539064438813) (lf 33539064438813)) (node (lf 14430052505) (lf 6862945487022662680606) (lf 14430052505) (lf 14430052505)) (node (lf 2023669) (lf 936856486645727300) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10134610055) (lf 114852675792889672658288700) (lf 107763951239216) (lf 10134610055)) (node (lf 3288670245) (lf 3391869) (lf 3288670245) (lf 3288670245)) (node (lf 141300197744801) (lf 1008916274136809483) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202833862815) (lf 8265006130714777223212) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 7822122132367603810436) (lf 141304358969537) (lf 7305757407988951777294) (lf 7822122132367603810436)) (node (lf 35737416622125) (lf 900827138327379996) (lf 35737416622125) (lf 35737416622125)) (node (lf 876611) (lf 1144050657881211000) (lf 876611) (lf 876611)) (node (lf 130307497681061) (lf 9371846814931498893376) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 121506572230805) (lf 3408169) (lf 990879885126090784) (lf 121506572230805)) (node (lf 2023591) (lf 1008913530189774888) (lf 2023591) (lf 2023591)) (node (lf 14430134419) (lf 9150368772665060474908) (lf 14430134419) (lf 14430134419)) (node (lf 16980484269) (lf 13289021510) (lf 16980484269) (lf 16980484269))) (node (node (lf 106113677910173) (lf 3391829) (lf 8191291225207982391364) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 878304193998700596) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1117015867253129368) (lf 7822257243650597011486) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389599349) (lf 129751902421006) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1171595) (lf 139104664527069) (lf 108864805060676) (lf 1171595)) (node (lf 90068884532267569981440010) (lf 702645114081869848) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 581699) (lf 1008922874092453972) (lf 581699) (lf 581699)) (node (lf 53332555735073) (lf 8265105209906579554348) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10671546503) (lf 3293443) (lf 8191075026037589147668) (lf 10671546503)) (node (lf 12953460909) (lf 1144000076588236828) (lf 12953460909) (lf 12953460909)) (node (lf 1925259) (lf 7084360455804573614104) (lf 1925259) (lf 1925259)) (node (lf 13208400242012121219110) (lf 9298185943824139583560) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 52229017165847) (lf 3424565) (lf 8191345248612301635616) (lf 52229017165847)) (node (lf 16711622837) (lf 837764098019508268) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785941) (lf 7896071240443822080028) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040714415) (lf 17181335680) (lf 16040714415) (lf 16040714415))) (node (node (lf 2886000675) (lf 3293535) (lf 9445804943405474496604) (lf 2886000675)) (node (lf 139101174472861) (lf 1135006071473012788) (lf 139101174472861) (lf 139101174472861)) (node (lf 14967070931) (lf 9298194927933650157598) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 140747421515796) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1335429) (lf 2105593) (lf 114359947362336) (lf 1335429)) (node (lf 125905692598437) (lf 3195245) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 1116999922454822970) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218709) (lf 8264979106917989695528) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 5436219425) (lf 141304358756543) (lf 130856648556636) (lf 5436219425)) (node (lf 129754989961380) (lf 963853892469833752) (lf 129754989961380) (lf 129754989961380)) (node (lf 127008023060679) (lf 1144031966183538774) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345474209) (lf 9298167915131978907694) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 85232590957989897477251082) (lf 3195157) (lf 720660605593452570) (lf 85232590957989897477251082)) (node (lf 101716973625493) (lf 1008913529518686238) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436465167) (lf 7379454319987958022172) (lf 5436465167) (lf 5436465167)) (node (lf 2039977) (lf 9372081032898448162936) (lf 2039977) (lf 2039977))) (node (node (lf 7010483411371519295630) (lf 3350935) (lf 999895880608120874) (lf 7010483411371519295630)) (node (lf 1126004373065261234) (lf 1144008872681259052) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967038151) (lf 8412724189696705167388) (lf 14967038151) (lf 14967038151)) (node (lf 2105521) (lf 1112496871106445348) (lf 2105521) (lf 2105521)))) (node (node (node (lf 565253) (lf 2072701) (lf 140748495257636) (lf 565253)) (node (lf 6912598055) (lf 3539315) (lf 6912598055) (lf 6912598055)) (node (lf 70922862534689) (lf 1035935129564659776) (lf 70922862534689) (lf 70922862534689)) (node (lf 53332690001951) (lf 8264925065921484406828) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 83417800140907063963435012) (lf 70926889590881) (lf 8781343811501069385742) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 878294296783290396) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646791) (lf 1135032459752079460) (lf 1646791) (lf 1646791)) (node (lf 64328745918533) (lf 9371909862027747311674) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 33537319477269) (lf 3490077) (lf 8191201130125690634266) (lf 33537319477269)) (node (lf 1515699) (lf 878300894658461736) (lf 1515699) (lf 1515699)) (node (lf 1712209) (lf 8264916049926136627228) (lf 1712209) (lf 1712209)) (node (lf 68726792429613) (lf 1466410) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2214830105) (lf 3293511) (lf 8781587024572645507120) (lf 2214830105)) (node (lf 35738221977629) (lf 1026927929101942830) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101239449) (lf 9150341752166807830558) (lf 15101239449) (lf 15101239449)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13356032135) (lf 141304224768237) (lf 122057602613296) (lf 13356032135)) (node (lf 11342766245) (lf 3506557) (lf 11342766245) (lf 11342766245)) (node (lf 141300197728417) (lf 1026930679290298440) (lf 141300197728417) (lf 141300197728417)) (node (lf 9371954918371161194654) (lf 7822320301741961707564) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7822230220957885309060) (lf 17249050873) (lf 8781532962685419290638) (lf 7822230220957885309060)) (node (lf 4362477615) (lf 963877533110681628) (lf 4362477615) (lf 4362477615)) (node (lf 1679555) (lf 6346382606463792283672) (lf 1679555) (lf 1679555)) (node (lf 15906676901) (lf 9298185939426093072448) (lf 15906676901) (lf 15906676901))) (node (node (lf 121508719763613) (lf 3162411) (lf 7231916398394055458848) (lf 121508719763613)) (node (lf 4362543157) (lf 1035935127954047016) (lf 4362543157) (lf 4362543157)) (node (lf 46734814781461) (lf 7084360458003596869660) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 13959618640) (lf 1957999) (lf 1957999))) (node (node (lf 123708011454623) (lf 3359063) (lf 8191291226307494019142) (lf 123708011454623)) (node (lf 139101174472891) (lf 900827139937992756) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241869907) (lf 9297996769550045495326) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 87970862596116) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 81605370723245044522893318) (lf 9445872513900345131228) (lf 129755526299716) (lf 81605370723245044522893318)) (node (lf 59926672416811) (lf 756688309610414104) (lf 59926672416811) (lf 59926672416811)) (node (lf 1859779) (lf 1035944475614822484) (lf 1859779) (lf 1859779)) (node (lf 12987084341976450596896) (lf 8412724198492798189612) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 1253401) (lf 3449251) (lf 7231862348601457147924) (lf 1253401)) (node (lf 434227) (lf 774706006654812190) (lf 434227) (lf 434227)) (node (lf 6241787981) (lf 9371846792941266337816) (lf 6241787981) (lf 6241787981)) (node (lf 15504007367) (lf 9372081006510169096264) (lf 15504007367) (lf 15504007367))) (node (node (lf 86440483642843358226989070) (lf 3359031) (lf 846766893926006820) (lf 86440483642843358226989070)) (node (lf 12416524441) (lf 878307491996762156) (lf 12416524441) (lf 12416524441)) (node (lf 14832803989) (lf 9371810766343270563868) (lf 14832803989) (lf 14832803989)) (node (lf 17248936173) (lf 806234503185203220) (lf 17248936173) (lf 17248936173))) (node (node (lf 1017911383462019235) (lf 3408225) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905906333) (lf 1144021519816441908) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846119067) (lf 6420241649148895789096) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 96767358402586) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 1335431) (lf 8389615675) (lf 130852622024736) (lf 1335431)) (node (lf 125906229502117) (lf 3342701) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 1144021520219095098) (lf 12953575583) (lf 12953575583)) (node (lf 139103053652125) (lf 8265006128515753967656) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 82814444134824463330082835) (lf 9445881521099734106334) (lf 140752387571806) (lf 82814444134824463330082835)) (node (lf 61026184060971) (lf 1026904287253135384) (lf 61026184060971) (lf 61026184060971)) (node (lf 8486430125394151096454) (lf 1035951072684589152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345375905) (lf 9371846808334429126708) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 6862900449933387776138) (lf 3375385) (lf 7305631313796454940698) (lf 6862900449933387776138)) (node (lf 134702859460757) (lf 1116979578335592478) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449862223) (lf 8412471988117571960860) (lf 7449862223) (lf 7449862223)) (node (lf 7449976939) (lf 9530433550) (lf 7449976939) (lf 7449976939))) (node (node (lf 8191210140627843072142) (lf 3506497) (lf 990899676335603754) (lf 8191210140627843072142)) (node (lf 1548349) (lf 837765197531136046) (lf 1548349) (lf 1548349)) (node (lf 15101255893) (lf 9371954881531346681884) (lf 15101255893) (lf 15101255893)) (node (lf 1007733) (lf 1112510066051481648) (lf 1007733) (lf 1007733)))) (node (node (node (lf 11074183301) (lf 70926889558125) (lf 13288128554) (lf 11074183301)) (node (lf 15503532199) (lf 3424633) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241696) (lf 1135014321366990912) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69825364418591) (lf 7379508371979579588652) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 83418980840616371656237060) (lf 14167680482238421270592) (lf 7305631307199385174030) (lf 83418980840616371656237060)) (node (lf 855780697969049742) (lf 878297595318222876) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712329) (lf 1117019164512288870) (lf 1712329) (lf 1712329)) (node (lf 13134604257418382426148) (lf 9298167921729048674362) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 10478020867438799962132) (lf 3440927) (lf 8191246166121964421146) (lf 10478020867438799962132)) (node (lf 2023609) (lf 878307491728326696) (lf 2023609) (lf 2023609)) (node (lf 15101206733) (lf 9371720694350722990108) (lf 15101206733) (lf 15101206733)) (node (lf 13429788191944845393964) (lf 11812134960) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 6509830173) (lf 3260747) (lf 8191246184813662093372) (lf 6509830173)) (node (lf 68723839311901) (lf 1135002772938129454) (lf 68723839311901) (lf 68723839311901)) (node (lf 16711950537) (lf 7895981169550786134046) (lf 16711950537) (lf 16711950537)) (node (lf 2056419) (lf 9529802766) (lf 2056419) (lf 2056419)))) (node (node (node (lf 598041) (lf 139105067180221) (lf 107764756545596) (lf 598041)) (node (lf 12416524453) (lf 3408255) (lf 12416524453) (lf 12416524453)) (node (lf 141300197630113) (lf 1135017065582231563) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 9150485875051465343020) (lf 1843297) (lf 1843297))) (node (node (lf 5838659603) (lf 141304224555201) (lf 7231817312605183361044) (lf 5838659603)) (node (lf 4362477609) (lf 1026927927893983260) (lf 4362477609) (lf 4362477609)) (node (lf 1695939) (lf 7084306412609045069848) (lf 1695939) (lf 1695939)) (node (lf 134706081079493) (lf 8265096218100487585864) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 990895282853224602) (lf 3309867) (lf 7231970441589584003104) (lf 990895282853224602)) (node (lf 4362543145) (lf 1134999474403246120) (lf 4362543145) (lf 4362543145)) (node (lf 12544200348022960848916) (lf 7822257242551085383708) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13503584176538449985582) (lf 14898937907) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 123708011454617) (lf 3178845) (lf 8781650087062056714310) (lf 123708011454617)) (node (lf 103916399599773) (lf 963877534721294388) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255168603) (lf 9371846796239801221150) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 103364025614356) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 927837190347636870) (lf 9335178535360133824700) (lf 120959567364166) (lf 927837190347636870)) (node (lf 33538393350181) (lf 783709907374686232) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681079912863791333380) (lf 1135023667417153620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490653) (lf 9150611975841031946284) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 10268893333) (lf 3383707) (lf 7231970434992514236436) (lf 10268893333)) (node (lf 1532083) (lf 810734803673841694) (lf 1532083) (lf 1532083)) (node (lf 7315628109) (lf 6862900449926877265948) (lf 7315628109) (lf 7315628109)) (node (lf 15503777959) (lf 9298185950421209350228) (lf 15503777959) (lf 15503777959))) (node (node (lf 105014166282395) (lf 3506487) (lf 8117360116132747804708) (lf 105014166282395)) (node (lf 1531963) (lf 954870334929666092) (lf 1531963) (lf 1531963)) (node (lf 134705007206597) (lf 8412616103305648078876) (lf 134705007206597) (lf 134705007206597)) (node (lf 1958097) (lf 882803943187972116) (lf 1958097) (lf 1958097))) (node (node (lf 55528357437477) (lf 3539297) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 900827140340645946) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332555816989) (lf 7822194198753371848744) (lf 53332555816989) (lf 53332555816989)) (node (lf 974935) (lf 114359544709146) (lf 974935) (lf 974935)))))))
set_option maxRecDepth 524288 in
private def p44888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c490842d032e036407d52eb87d20fcc972cb75117a2e124a8c365073e09c497282fd07d20f749758a9b181230b456c88b30372101c16c8cab0876200c4ce87cb11ee2544977914f24de0ce4978c78111414bbe1b28025002607e411386a7193a08cc12952eb85fa09c40128013116222f46208a8b17f22b2440181bb0f964bac976d14f0d96089a975c80300e201bc19c833d1142065c3b68b071746043c974c265222d4b961cf92e7117a4b6c5e883d725c94b9e96d8be0a5cb22c496d8a8317962b045f981bb10061084450876d1736099480652e3873e13b426e862725aa0fac96892e107ce4b7a970cb4d116e2d7a96fd2db25bb2f8445b8beea5b70d943fc82f70faa07f496cc811061a4b5e9568a3ca5ab4b4c65288b918594b4e45b88bd18794b465c288b717254b3e0fe90e4a59b10b40cb52cb85de119a0cec57701a906660cc834903394b2680c92c782663fc2927c071249d4a164019284a58b1efc43b5271885a49c2892d12507024542961c7ef10f5268647e89a0a5833f947eb808d1f6d493e9278fd4a57f13b426e807102ba056c1fa86209247290449152bd88360e52938c07100de03c493852bb86d21fd417e802500260fa419283270aee22043a4874f044d4ae605680faa56f28b450852b5a56203ea517c8ff145e1eb2959c4ed09ba055c31152b1a55a2482957c99b255b29444b652ab867a0ce4038806f032e1a1c0d052a9905e228a953c8ff12ee0cd2952ca4112a14a8e52e8a0aa543018c633529f80c63152928c02500362284451876d0ece1664928529d81f64a6e19a9213123d4a664918a4113394a162108823250a228a94bc05f16814a5602e8aaca5270184633529180e22bbc5948bc5172e4a3460e528f87de057a946c10f075e449e1329126a5171f0c1a941858046006c2cc818501e94a260308c60a50f321464e849118a14a1627684e500e201bc01380250036004c32a80e303a6065a941c7f3229d4a06038802300260f9c069815ca4ff02bc87a527d80ba2aa293dc05d151549864118877051621ea92cc0f506a549461258352a49f3f5c0978fe6999312443794b59a4c21e64930924f19921e045ac50d391f62492664cbbb0e2a2e9c0308b3096b34984869925118b61c3c5ac925905de332402e8aa4a4e319440d04cc98b5e1704664525999662d6403780250026089c92c8b8e9993328427684e5187248bc45d88031992208c44f88a1085a19528e4c2ff100620bc3e550d389ca137403780270036004c38687050e2a121c24f91c916aa2d445a092710b6216f45a490d3168949c69388b40a4f312b4255906ea3934724930525b80de30d46188c2921a630928e4c7150e0a009c27780250e1a1ab440a880109da008c02e8a8f0b6216f42e1855100c231448e48c2105de496a8e4c8bb116a318463388231142466e1a087caa1a7124423d91c921a60aa48cd5275a4ea07fc0fe8be4a4eb2e241008b6aa4e730c40ff8b74858b1ff435282c4951f0184547517185fa0c928a7c2fd0651430e03790c3229e0aa48b85261a4ba12fc93084bf09ca13742a185c324e649d45a0527380c249ca93bc02500260fcc1f4822724de2dd293ac05d151d49ce2e1927180be29da937d02524db40e4935c27b20b149a6207826524cf207c1c5c2f90715499614983e5045149760379238a49f01bc927925d0efe48e691c92638112021c829526196b2018462d525f9416297448f525d8f02493e92e924f0e0a494292ec06f0586009400982e30f32496c5ac8c5b171e1c3c659822724b1496e037802500261c3438a8c55044e2d045bc925983fe494e7de80892059493e03782c324a6493a92bca5d13ad495641188a0a4a71c34928c06116b1493e00d84e5094a127c38d8799249e01845aa524f8026129426e8027090e01845a8805f14ee16c42de85c316922d145a6849108f614e48e142c589221bc2161c2c3068e0b12926c693020a05540f5524b83e6092a924c9ab1237289c48d52478bda0482191c2fd0645220644087b110f9491617f88290735384e1b1835d1c25490e17f8394a4833eec0498fc888d71024221833524262662233c46b0672119a91fc1550b02188a91ec0a30241235672788b31cf9116e46a84211145113622d844d06a548ee2cb849ca4733f2404a8fc0a46f28644d4ca39135148d61a384628b231ffc2c842b1856248ce19a8965246329044bd449f88e6127a917cccd194222d461c522d86e20ddc0f4522b9f8202447dd4967945a259a071c0e501c61954276802ea45301bc03f52278d16196a134c06d04d148965248956a4470da42325221944e279290fc46d0d7211fa4afc46d09fa1ae401e847e91e323c44af494993e225224acca4b12b1483e9078958a43b1ca414f8268a4370dcc23452198f5a276490bca51146126c652489b0a42b1c8c39e521394ba25da901c42d1046480a908ca491251483e5258906928f28e44a3520d8a5601fa905c4db09c6150a904c6010fb2213a4fdc9fd13f5481e20382f904ca0e8c1c552058a8a1632901c8030c9e231c451423f900a08fc1a95201884e20bc1cc51ff881606d422151fd90061dc48fdc2470e0147e62ce80e90ba147de1ab82f704060ed4186425984c209641a94f098ffa1ffc7844e87880e102474351f586ae0e8421e51f38d4a1bba405c7f91015) (q (ReplayFast.packedGroup 6 0x22ac6525325916e22c466841bba5c24c2c45b8aa9183206ec9908bbf04ca4c3c991c45520194c8603782e91ef54c3e166826520714c36012801b0ece1db412542afa5c22e4c1cf92de830b2d644a88b93073e09c4012801307de0fa41eb8223030a4c3415792db17954c360098023019a2fa498688b115364c0c5f0530d955a2fcc981c0af03fa3f625f4cad911622bba157c8030842208c45092db0eae0d943fc87670eda2fa45cd8233059a099420782af12c6259447f88f71476283c893c8110f421bba0c2c01300462d644a88b9307de0fa406683d714ee2d3455a8b35116202bc5b1924f0842208c2298184972709c4038802500264af498588b71162449c5af8b3916c622044118b930e9221ec0b0822716a21fbc55a8b35075e4a561019026a24f4c2c45b88b1257a449c60c8c1d08424a52893d30b116e22c4893927f084249f494ac8031102208c987527f84e200940098aef19a20ebc4408749044e32ec0ff9026a24f4a54038816124fa2e4e0118013104621ec3f687ef01a52d9e58a8bb1021e449a4a8cb59101213b426e80230026254431186210b962d9c0ac815501a61fbc5c9927f06d21194210930b11624c5a93fc271004a004c98a927f117a2cf45458c41104649c443c8b070e9206bc1139273201549fe98a8271004a004c5a68a9b185a32ac411927110f22c543a481ad044e32640ff900a9727137427686210fde2e4c98a92bf170a49fc6554b9388ce0da4232842126162e3645882ef172d2d9e5ac880912a2172c40384dd09da188431187f900e22e4c872815b248a4c340e7930b11624c0c5968a7b16de2e5c57b836505f2208c21088a101b610443ab87670eda2e345b3823305aa4c7e03a82b0a6070bbc14a886f26024c0a986d315257e32ac972d27103d14afe0128013117a4b4c5ba87ef0fd621bc1148296a1cb0fbc1fb92e497272d6440489510b96137427686210c4601c4012801304e22e4c0ad92bf073e0fbc1119315261a22f45e88c25167a2a2c62081fd016649c4872931d835e2c1a5c9cb9311624c2a5c9c4dd09da18849598b9326154c668698a44972722f45c98823262f4a545b14b9380e24914138802500264c6443793170e92089c5c9832b85fa0caa98bc071248a09c401280132602088c98d805d16722cd45a283a90e9202cc98b8b50a63301c492288790fde1fac98c931b94ee2a0c97f8a86a63309c401280130446017459c8b35168a2d441d480b3262f080c87a52ff87524b6a5c9c271004a004c1118c25167a2a2c5fc8bd124e602cc1d490f492a32d642b385770aea25445c9815725c6218443a92ff03d54c5645888b318594bfe1cf8b590ff2009400983e907da0f5c22a844908a6088c97f8ab916d629ec05782f706ba4c463ea92fca5ff2d6497f88b1261b4b9c5a652ffa4de01bc0c282cd25b62fcc5cd8f7b8eda0b0a0c2c025003629dc59c8b3516c62ad440188a3015e22840c287670eda092c598835304ca3dea5c9c02500262e4c138930d2602088c95e9311116e22c497f8b5f166a2d8c98a882310f2409c3a4820316a14bfe13880250026088c98b92ff262a409a98bcbef25bd4af603882ff25794c56038861d248a4bdc98a8ac097df01c45f78cd1075210849218c18a62b0ebc5e552ff84e207f493a92ff17e54c4e4118878a62309c4012801304462d3454d8c0917c207f41d490f525be02bc30e8ad8a61b01c496a861d248a07949888c2d261a22cc6558803104610b443c877b11414c4645888bd1882200c411842d10f24c3e3ba88a0a61b2d346168c0905b20e8c8264b9397264c2e54d805d16994c164a98a2d14852e4e27684dd116e22c49699301172604a4313930505de4c1c984c05d16594c160389245004a004c874882310f24c0c5968a7b16de2dac11180af07561d2493a90f4a6070094009828f0ea608a2874d2f5172d2e4e8748b92a6030bf41b48326a5a74c049694b939726187455c92f58e9e0a525c9c02500262e4c147829523071d3411450e9a61218741778b9292a313b426e807112a2056c313924521d2460c981930108ce4c1498392f526130bbc55c530785de29ea982c2ef16d54c0e038815b17c22a6c56c8c09015e0eac7ef518380e249140ad806f05fa0c9c19c833d06d2065c9808a9b15b230246168b1503720e948c15301916222f46208b7524ff208c3a78878a1d301c426e84ed02b6189c922806f004a004c13890e905fa0cac193822706720cf41b4819724fe22c445e8c4125ff208c979c74910f149fe0388a9b15b230246168b15077606e48c1c10f223543a6138807109ba13b40ad8627248a0094009822321d22d345f08a9b15b207f497b927ea1d309c40128013044601c4922815b116222f487492f323062f4454592f515914bce4118bf325ee4b6a8c1c46700e249140ad887925e607f4805867325ee1e4c8c152f787820ea456252f397e61dec4018421114143a6038815b14ee2ad459a81bb078202bc8744951a5c61874430887512a229dc5a68ab5117a06ec59e83e925e62cd24a8c39f0ff20d944a892eb25ee2f8454d8ad905ee1f5405792fd861e4bee4b692f991ea28f440852f786ca22c445e92ef07da2ae453d8b6b25eb06ec979c0af1fad4bbe1cf807100de2f445ba8c4115162b2417b87d507c202bc0dd8bf9061e436c4b6810f11ea) (ReplayFast.packedGroup 6 0x21dc3a48b51153e31cc2d9929e85574d2c411880300e2008c009867b0c36185c45180cf18e630945498b0f15a22f6419c8341084e10ac0d6832918022eac10f810f25d22df2152c2b32696208c40180710046004c152867b0c36185c451889f019e1014213842b055625dc5458a7314fe2a1c53782d3021e06a43c0911892ef25dc5838afb161e2ac416981b901621e04873497792ee06b40d28ac892ef036c3d58a1105f225dc4b280b11849284656280b1180125de06d807105f225941d2810f016202bc88d911717562f641f9826516f925961b287f9157a08c499e47ab80e201bc85490ef02ea436a155c0230026033c0388a77167a2ce45798ab5168a06b408780b121b50a96159934b1046200c40487f90f561014213842b1422227c316864b12ca29dc59e8b3916622bcc1b3930b05f206b499d893b12ee05ec19a82a5055645524b2c823100620243d58a11113e192c2158427080a0acc9a587f906ca25944088a3b11fe25dc02e8a7314fe2a5c11880e1066928461a488231006139400d889d0ece1a842a08779093e21dc3da87ed0b3a17324b2c06f05ee0be45fc8a87173e2c0c5e582d3035a1fbc7c48f871eea21dc154877b1f1d1eae159934b1046200c3fc93451142228c3ab87670eda18b432587ab06ce4c2c4b28bb905ee0be45cd8bf9173e2c0c3f782d3035a21dc3bd8f8892cb2cf459c8b3115e62d5417c8407035a08dc19a897b11ee24fc03a817a85674d2c411883710061fe4210845b26424d14450862d0cf6192c3ab87670f560d9c9858a11180a2cb459c8b3115e62d5413282f9081e08dc19a897b11ee259403a82b2980b200c22d864b264210849a2862d11421d9c3d5930b06ce1d5c5dc82f505ee49641b48b9a97731fe46028bb9182208c4207933c980b1fe41198811147623fc4bb89d714160cd437787a90b1a30142088b1297371fe45cd8bcb0462103c17c933c951f297451d4a118f9a1f443ea887b10ee0fa43a48be48f571fe453b8a7314fe2a1c54b83650462103c17c80e1066a25dc4bf88ff11f628ec4ee88110f461632379c803030a2d643fc927d08422a3c9a286930cf64d2c22d88a50f821d5c990876714221f3c3d58a7714e629fc5518a8706ca08c420782f9102228ec47f897714160cd437980d901c212342ce8a968f571fe43d58af315f62c745818cc10462103c17c88ff224e282c06c930b0de612342ce47ab8ff2036c9958b39173e30446608231082a23fc8938a0b0f561bba995c0db06ce1fe417c8411224e2cc45aa82372679449e1b387f9198223fc4bb8335046608c45dc4cc186ce2efe3fc933894231fe45af8aa926562efc60c8b2319820d9417c8411066a25dc4be88ff11f228ec5089126a5334a6407d4bbf80de08bc119823119822efc984c76708560b2293ecb5924fa22e493dd27b16794aae5168952a4fb49f45af528180de0b8c7bd4a8f951e4aac984928125564c8402e8b30a5034aac9408184a52f02c49275281a66a10849a2807126924d1c0af9349268e4a042d9805d252d4d2e038806f0c9e06629a4c1b7201a099402e8b38a68f017455a52599006008c00d88a111464944986864f24b14d16038933f85fe20bc1ce53358842200c343869b114a1e0492e52ab951e10840c28b5900de2aa453d932114fe4aac0ee81d7266629bc5398455078e01d47e152ab94f601c49558a8306d211941e883e7150e29bc1329331a01a410c0978ff4a55729dc53d83c325b52a3e0c28023002609c499883e507d603349558a77150629bc9839333249e02d454985b3151d4aae998818516b2004c01183e507d603341e9842100e24c841779335266611a4955933f17962bfc5609343834a4d060878ff0a67f0d9c3fc82f70faa4cdc55e8ac5156208c420780db267b0cd44bb933b91fe4ce651d8810a66f02bc92753358026008c0668b35156a02bc92793338d364972998c42105de2dac992c36908c54c2e06e80db16252dae1778295004a004c177874d04520a3a0c2c185261525461b4822883cb32946559331262906160c2895116b222dc45881e5165a2dac5c69325172e0fb48744b2d96be2cb4998c3ed265f1d3c4404b6b96b222dc5b5927ca65b0bfc1e98394a657037406d8c9124e22c8a5b5c1e50842200c41188a112a22d644048b6b0b961fb43ba887696d707942108803104622840c2895116b249c49958b6b0fda21dc3bd877924b94cae210880305fa0da49284b6b8046004c0698b6b264f1dd44404b6b80e243941eb83ed16fa2ae45b78af716d64bbe05a8603021e438a0f2cb59117a22c40c289511012008c00992d516ea2cf4620874f06ca208c43e887707ee4bac3f680cd0b964bbc93881e4830b2d640c29315264e4ca662088bd19554c9e5ac818525aa254441182af169a2a6c61682d906ca1fe45c98be10fde21ec43b839f07ba0fd43a48c0915b2326420381b90fa210ec40892df933a49ce5208a3e97270ed496d42af96b24b541388071117a2cf41578bd125b60e7c1d4924517f10abe1b2882310061fe427684e505fa1fbc43b87350e9249cc61887d1102228f447a8a030d7e1a8c35287cb186a1d9c450889f037710b42c98654830b25445ac8b93030a329496f88b7055e0f9c1e881bb15d54b7e5ac818525c225445c9839f25be32941f383d103762b62652d3251956))) (q (ReplayFast.packedGroup 6 0x1014213842b0eae2eac5aa8b4117fa30845cd8ba697571fe45a28c2518022eac5cdc36505be0be4118931e96ab03843fc807100de1f4c2a28561139a23fc4eb858f16aa2e6c88e84a72241332607087f921561f4c2a28561139a273c47f88f513ae28f4902863f16c60d944084c3d82ca1fbc01384e50036127427686830cf61974411887b07ba069c00984dd004e12140388aa926822ff2608c18516b216dc2e085ab182242a461e864f2156332461488b3192942ae64088b3184942a65798b3d0c9e3e3e4598b62999318b461e864f19923e266338cd191663082664c3650a8a1f4c3fc8811147628f447f88f513ae273c648c58b18c312a42b14c3d80c22c2a608c7f900e201bc0cc8af3161e2c2c5898b0706ca1f4c4598811165228ec401882311fe228c44f8a0b08561d5c3b38afb163a08c46644a118ff201c40378a10980b294451e4baf854a06142d585b716b21fe4038806f175e284692785fb0cf60664602836514222c3c3e98811147a29445898545139e15820b8c07100de05c40b590a6980b01c4037924f0cf606645088af2975f06141b98a970b6e004c26e80270b8212142d584e5003612742768071004603541f492bd08ca108420f865d175e2d045a48b3916c62bcc087863f227a12a489f4baf8046004c0c285b701aa0bf41b987ef07d20c940fc8465083a107c210846705960a942e085ab16b230142fd8baf00c2311a5d7c3650ff21f4c4088a3d148623d447c89cf12a61584129854504622eba602c4ed09ca197444087930d412a5e15281850b8216dc5ac84ed09ba008c0098629249e03fc08380d505fa2a5c6088c7d117222ac6128c05190130465ac81850b6e493c07f810705fa2a5c1b285ab0b821fe43e98c11187a22e43038f75185130f63e983650ff231846488c3d0a8a22cc4088cd1147628f49a588ff11ea2c8c4eb89cf01c23e1e2b184a90b1d30465ac81850b6e493c07f810705fa2a5c2d585c118223344455928899a31f4c1b287f919a232543038f758a8a20442b08a3d198329444e74c1196b206142db80ff020e0bf454b85c1180b200c210835308d21084174934b100601bc012801b04961d9c452868300c249045858075174d2a5e5a28b5f117222ac3038b3d16c61084990880326960d4c5988af3261a069c86142a5854a2a5c55a42a5830a170454b82a4979715143fc8b2d09222b844028bb915620384902862d0c7e2bbc4118767113d2ee6038806f03320394327819715de107c4598ac8973703840ba920496ab430425390bc965b01c4037858f0b160384316819915612aa680a9013094e405a54bc96503561a3c54b807100de3fc40428fb8952f01bc0958fbb0112405a4b2c06f0d261a6c4b28a83a11229fe0448fca92cb01c4037813310fb3ee40448ffe8653018461042ab95d622e456442a580c22b320d5c071259201c454b418596b2061415282ab065206ac4b2832916c6334445c8c4110fa320453f80b301622fcc53b8aee94ff2d8c038806f004a004c53f81dd02ba056c53b867b07d62fcc0cc8223172e2ca40fe87ab215605c487c4a7f9902334427684dd00e201bc3148aef0c0e493c87190af0d0e075c88a8175165129de03881dd07ce056a0d5cb59054a0aac19481850046004c53b8b6319a222e46208a7f06d221f406781dd07ce4af42338465183a0bbc174841f172e2f1459483b104ca06ac8a64a7f80e2008c00980cd01a62fcc30c81dd02be0e7c1f58a7ba5b62e5a53bcb59054a0aac1948965915601745af4329955222ac55642ab830a2d64011801312ca116c155832916aa0332508c1a70f550ca64bb8329150629dc508839f07da4b6c53d4a11a57a119c98d930686534ccc22a9307257a4c6a155c18512ca116c41b8a1112ee0aac349869b0652017492e8ab508aa02bc59683c11fbd0aae4b28a1112ee061422d807100de4d1c155867b03320ca40578a7f00ba2bca194c05d16690aae0c2896508b64d1c508897706524cdc155432992ca28444bb818508b6154c2d9832900c62f5499b8acc942306144b2845b0046004c50880cc88b7186c0ee845a942325940c28023002628440ee8b54942325940c28023002628445aad2bb019d2a5e0958139200129fe0d287aa9423186c22d497785fa0fa41b487ef064d116e038928e865325940c280710046004c5a2861708b64aec0af832892cb49ec1528b5911664c5a43ec5b325411bce03880230026033c06983f502bd0ace038815d11662ab457781b905650a960c28b59054a1bca22dca770046004c1f783e906532ad459a80cd266d0ace964924e85572f6494b8ac0854b208c40180250046004c15281a30d261a1c34d845b1146227c2028427085a10ac3ab8767056621f415583290fde1fac5798b0716062c3c57f80d3163208a41d080b31726080457b90f507ee078243ec7f914ee2a2c53f8a9315460d9411882d30fa6204451d8a3f11fe23dc505899d23e610ec54f839f0ddf1d2444043298d261a6c159875703461fe4011801306ce036c15587ef0fd6034c1948b31168a2d545a88b35016608dc35280fb24be1bba194c0250fde004c3f582290f9a0d9c5cd832910fa07841fb82f324b90ca617b87eb0fde1f34038874f10e249d40b08965015e3f62159c7ed055721dc3bd925c854b208c15982a50f9a1f443e987d50556) (q (ReplayFast.packedGroup 6 0x2d640c282a515d62d3447c895306e613b426e802500260bf43f7897725760fa40618467064a188c0f286ef8dde089a59ccb4d17c22ce495e8b6b18124bfc5c24b39873e0fb496d8b8492a70dcc2108465073e0fb41f492e7170923e65ac8171169a0d9415281850ff22d14616880310462de45c08b39102228fc52188f711f226744a9825316922f845c98201170a3264940874f0fd62ec443c839f07ee2b640de8b7d881210ea5a4c1f909da137417e87ef06da2eac19280c301924bac31181ff10ee1d2464c4b3986ca1fe43d087cd0fa21f4c3ea8c9918de2f843a485a50b760bf41b680c9175621dc0fc856704a61f2c4a686a711fe32749438a0b0de12bae1528171030a2d645758b4516922d346168b3916f92ebe19a921312992e0616982d917624a045c24b7d85be2de41b2810502121fe44088a3d147e290c03088f511ee23e462889cf133a254c2dd85af04a631bc64281f90a8a2df45d58be117262e045c2874f05252eae3f7914e97032e4c1008b8519321fac9304b7d83f231bc0d180710bf64acc2b08323248a2f846048309080e10ea59ccb4902e22d645a681850fa631bc2dd8b3896f301bc1178233046232749848bb096930a945ac817115d62d140c288bd167a2d242d7832896bf05e419a9231127d2d264118803169249745af842d25e12d7e27684e50caa2a5a5a4c4e509ba2d025a2d31526512bae0b884e509ba2bac22a925d168312fc2a14b358a864972579d25d0b5e150a575c18503a6076408482a502e22d6427684dd15d62fa49428421104616943d5862310f52bae0c281d9054a04144bb817116b213b426e8af3250a2bac31185bb166a2d344588b62966b2cd459cc06118a12cd6458929295d7220459a8aeb16c52cd64588aeb16992bce95e818503a60764152810512ee05c427684dd0b4a188c5a08071169a2d1459a8af325de2ce25a0c2a509ba06140ec817109da16943118881020a25dc57541e584e22e340f24aeb80e2009400987490e9e08a493a90271fb229de098813d20010a960b8818516b213b427284dd25aa4b8465283731006220c21082a514ee2bac5af8b7903a62d241a982fd0f864b7445186550b5e150c5c08b6b25a22d041e38bee969305c45ac8ca5030a4b541b9842116f2074c3d581052642200c97083650ff213b427284dd004a006c117824b261a229432a85a50b5e2d242a187031022290c47c895316fa2e042318b6b059649d41294b8188aa49725bec02500264c048a783e5044d2de60c282a516b205c453b8aeb16be4b546528421268a4c8440192e106ca0dcc3fc84ed09ca01c40378025003611942348b31032e0b2c17792d108020bf40648353169208bc125930d114a19542d787031022290c47c895304a607fc0308c5496bf040407f8b3095d72b6445b8aea966306ac9274a77854a2d640b892d5030a4b8403881d902be0e7c1f383eb25ba4b6c96847ab900613b427287b10f6e228c9288654854b2d640b892d5194a10840c2837309da137431381d925c611920b8c18516b201c403785c102e2076c15281990f560574347861b166229dc5af4b498f9e1f4c63e4b3196622cd40308bd4966349745af806f00e2056c1cf83eb05d22d045798b3100ea49025a0d2db00c22de2508c42726891eae03881db00de0a940cc85ab0b8216dc05680c30f561f4c3ea8bd88f571eac3fc8a11168a2d2459a854525f22cb617b807112da273c1878561073e17ec0af4a118f561fe45088aff17b22f545ee80e10a8a204451d8a3d11fe23d44eb89cf1f0d28463fc82f7165a28441cf92fc94230bdc3fc807102be17ec50892fb062128463fc81f903fa08047ba8b8114223222596c2f70ff2204451e88f512da0c3c188839f03f207f41008b7d18e628463a68296854b076c2d585c10b6e1fe4038867b02be05741cf80ad018603fc3d582a517b20bdc98842a58f561fe43e98a11102228ec47f89d7054a0aac5ee4a118fa61eac4bac7f925f523f647e89748f570d941ae8b3485570bdc18742a58a8a18b43fc807100de48142c5833101c20a94585864f032e319c20f8cd0854b1f4c3fc8811147a23d44e78c6082e306142d585b716b21fe45088ab515a22b541b287d3102228ec47f89d702e218b434392051772038455841718f560a940c285b714222b442d58ad50a8a2d643e98ab506ca1fe42e08acd102228f447a89cf0ac628ec47f89d702e204145e58b2d15d60aac24888ab15c22bbc4028767084222920b8c5ab15aa16dc568817116811eae5ac8a11156a0d940c285b715a21f4c3fc85c1159a204451d88ff13ae16ac56a810906e62f2c155417181b204040729205156205c43d54b418b822b342d584e50036009c24e84a9095a042c34d910a942306142e08b5914221a1c34d81df16822d7e5af88b906522cf25afd28916bd2d0692e8a97168201847c44b419f1e2cf254bc78117f9284615281850b5617042db8b590046004c54b8baf142203546088c3d16821a3c5d54bfd9006208c44f4bab8fde004c26e8027090a01bc5aa87990f161dfc440887705860c6c1ee83f30f7e1b9c5d588b316c62e5c60e930f17892eae1f98b7524ee0b445d14b9b985222cc64a8b559006208c44f877910ed2d0635085fb034e2d045a4806118952d0600984dd004e12143fc80e11992200c41188a3113e) (ReplayFast.packedGroup 6 0x22cc62d4b7596ea22cc5c74c119822319a630c99b08753156011801318a304140674c3d821e3f525afc41d16bd307632e86a098232de45cb4c0188ca0d240854bef8d8e1f2a2c7c0e10a8a163a5f4d2d705552f56038867b0d0e1bcc5988bd497c3200c32588a306921672187c35718f201c464685cd0a8a0c3c4b6897311ea23ec4cd89d3087615742b181a3027202b45eac15d15c90c3e1ab807123ee0c3c5c780b515ca076c1fb815e971b02bc5c0d2b505552de693c9071211a12a48c8827b23452d7e11d82e5057d2d365a68468963f0994168903895e70be4208810f0ff20d9c06d8b5e95b3290449f4a7b8b2e195247cc5a10a851eae3e587490d590c962b387ca855f1fac3a4887683cb09948a841bb84760afa0c2c1710e2e061427280230036004c3848719093e06ec3d787b10f6a1fb443987ef0ba2171c8fc81e507de035415784ed09ca196453d81d316610abe17884210f5622820f2c8f902e21c6438b81bb0fda171c0f2927100de0a943d787b500361394384849f23f217441bb87ef030a21cc3e687b10e220e7c012801311420d1c213832505f22bcc56c83f70456098c3cc82ae95e70794213832505f21c642e3927100de0a942e88711073e2bcc176825d0f32079c157cb79163e439415788bd1862080c5e84b1f80de2fac5c78cb30406494a579c10503ca109c19282f9068e0ddc038826315e607e41578beb194231e458f92ef15c90abe1578b6b8ff20d7496c41bb82e21c6438b81bb10062daa0ddc1710e321c5c0dd8b6b83ca0bc459ac4e509ba2cd25b3c105019929ee5f48ae48377009c277802502e21c4438486ad11f2208c45081bb233523e63c087ab8efe49720ddc82309da13945fe81bb11410a96215876d04760b220c2c1710e2e05c40c282fd06d61fbc19382a5104623e443d857714f50c9660a8bf9117a3022152c18502e20bf41b587ef064a08541938071248a0794178846708c6041420f841d054a032c53d42a589ca13b432c807125221eac1528be911622e1458a928d17611eae60a88b118110a960388b8f19422c7c57283af0f5506160b8871700e249140b8802500260a944118b3d030a0b9c1768b6304562dac5c088bd18122f8464c8b8516ce2ec25c0c013004a08ac5fc8bd1174630c45ba826504060ea48bb4b7980260094115802709ba122c0378be1162a32645c28bb118de314423d820300ea43125b5c013004a08ac60a8beb177630e46598b8f16cf09941d0820322ed2d8e3f592f2830b05c40128013030a0d1c97a833904c62d16388822a95b313b426e80230026188c06a8ad8830b0a944118803030a13b426e88a1168a188c9934ad996622b6456488bd15c92d1615288231006228c0b88b3d030a2d8c5a28af389da139426e81cd15e52d8e27684e509ba01c403780230026056c06980ff032e2bce5798654968b4b942e54b3d86e210841788462854b06140b881e505e2119c15281d914f71c642e842a583ca01c492284ed09ba188c53d82a5110107965a2922e830b05c4038802500261fb40c2861d10f622040af8823167a07945a283710e921d3c178822b16b3118c5a6c34704c52cf638b817083cb01c492284ed09ca00940098ca1182a2fac666922f039e2c7c32c87490e9e18ec6598b8f0456080c1d49184830b1fb4038924502e2009400981e5167a208c43c8717182a2fac57283ab0e921d3c6598185171d2cf60b88b3d0e2e48ba59ec1710e2e29ee1b884ed09ca01c46508c1517d62b9466683ab05e2118c20f8b1f0cb21eae31d810f226d07963f681e502e21eac43d888110460a923d5c1710fda07941b88071248a1eac411885d17d229ec59e8c0907560bc42318295083e10745b38b84967b0dc445882f108c60a5420f841d25211eae3f681e502e221e43d582a597d20a9453dcbe111622fca152c071248a009400982a51162307417887490e9e0eac874822b252a32ea152c071248a00940098c0907560a923d5c17106e2200c21088a10ef6118a0f2c1e5055f2f8445e8bd083cb2d14411887900e24914012801303ca302461683a1054b1d243a7822b19324a545c241e580e249140128013117a4b4c13892f70e9230c40c2c22b252905c60388b590ff206140b882a515d6079445e87ab168a2cf44118365055e49145fc88f917a21f544088a3d11ea25b45a68ac914f60eac3f692db25a52d363ea88bd00e249145fc82f9167a0d940ad815f015a4afc0fe831094f730945e884ed09ba008c0098ac90c4603541d58603016a440247cc4ed09ba0bf43f7836d064e21ec06183298192188a157c2a516b205c43d58b451046200c0f288bd167a2bac0c284ed09ba0094009832917a20bf43f7836d07ea4bac1f982af0c46159c2bb92ed0f950ca61cf83650ff213b426e87d525b620448728a3d159223d44b682ab0356188c2dd83288f572d640f288b115d60a9441b8171030a13b426e80710f562d8c47c897725760fa4061924508ce188c60e927f171923e64588b6311f22fcc1cf83ed14f52d263fc87d3240a204459cca8f13ad1eae1b984210f560fbc23247ab86e613b426e8803250a108441185a524e2228423487ab0c46254e3bd887691f301c492288b1004a004c1b9846708ca108420e8b6317e630745c68bc516d60ea40fe8265044645da0f2c2a502e22d6447c8b3902e2)))) (q (q (ReplayFast.packedGroup 6 0x15041528c2108b60bc40dd8acc854b01c4037819916161c5c62d88b30362319c1528bfd174e1e1c03a82d7217107960d581b702e21c5c0c287ab03ca23d415986f30b8206c461048f580e201bc0cc86a10c3623da379c0710cf60acc379816502ba23da3d5c4ef09da139422d837105e211a447a8421083e1a840dd865d0b4e2b320f2c171035606dc38b818503ca18b415987ab1842316c62388b306c6319c3258c4b01c22d223d5c1650cf618b427684e500e201bc2e085a70de62f5432e815d16621fe41528ad1159229bc56a8abd0816036c03a920502f62b644ed42b38cf601c43d585c10de6057415947ab9842316c58588b32406319a159c67b0de62f545988ac91562480c15941e580de06ac0db818500e20664350861b03ca2c2c2e080230026033c5588b0f14e602c47eb41ab836e06140b884ef09ca1374038806f004e004c252848503561a4c347867b0c36066447a88f7202606140d5861b00e21a4c037867b033205c434784e509de23d447b81b70f5523de47b8ac903622ac247ac37105e211a42338421083a21d43ce87090ee51eae038806f03320794587847b0e222c62187c2ed05250796038806f20363fc40ba8fba835706dc00984dd004e129424281710e2e061438881ab18f232cc23d81e518721eac1878ae5037a404a187cc790fba01c40af815d073e0fd41fb83e30de62fac5c78c150b560bdc20382dd061d1eae00984dd004e129424287ab03b6017c55247ab95ca31544b28fe083cb1c5c22d82f115ca4ccc0ddc0230026119c59883e901a906ae0b881b700261c440c2802303560d541b3836306ba06ec0f2845b05e2119c1f480d516622b020f2c01309ba009c252848509ca006c5458c250b5612746148c3108f61c2461a849120dd06ee34d81bb15162f4408287ef229e097492e41bb83be06ea0d5c05f030a06ac2d58807036e12940b884e500362a4c3e981bb151622cc55688230c96228c5fe83490ece127c551859d15e61ed451e88770e2223d439a8a9f140611ec35286bc8377008c009845b05e2033c5379333166106ae25281b702e21c5c0c284ed09ca008c00985cd06ee06ac0d181bb03ca1eac32e88fb05e211a4233841d08360fa41f680d516622b545778ab1157a2b1455c863f04ca0b448cb47ab804e008c27685510026200c44188230e122bcc51d87ab11fe03544eb8b3115a22f2c56a47ab89de009c01282fd0fde1eac43b48fb91ee2b244598aee91ef069c0de8b068b1701c41ee924483cb05c40c281b70e2e12942e681a309ca006c013849d0026137424284ef00e201bc90180e5032e2ee420f8429037a2e8c38487110ee6496a0ddc171030a06dc38b84a50b9a06ac0d1807100de116c0af815d073e0fd41fb83e3015a03fc0dd858b2406065c855840508521f4c47b8c950a8a079247bc8b316ea2f445fc8ba305562084132896f071623dc4c341e58fa601c40ae80ad02be0fd457981e517e506ee0d181bb03620384038815d015a057c1fa87f9184a2f443e98545165a23d44ec8a3d240a18fc57941bb836230a20d5c4a509ca006c013849d036e05c438b85cd00261374242818500e206ac22d81db02be05741cf83f5015a23ec2c581bb185231ac5ee88b30fa60aac96b8af28b17162c58948fb80e201bc0cc86831551162e038815d015a057c1fa8b07161e2bfc45987d30a8a2bcc0f2cc05165906ee25284e50036009c24e801309ba1214276816501c207940dd865d11062bcc51e8b4911ea2f644b687d505550796038806f03ca12a488f8175217d0796038806f217a05d488e41bba2ce12a48b441ab82e206dc38b84a50b9a0ddc0c284ed09ca008c00981ab05e2077c23484670842107c20e841b07d20fb432e80d516622b545778ab1157a2b1455c863f03c906ae25281b702e21c5c2e687f9030a06ac6148c250fa61c2461a88110922291447d89dd0a8a01c4037858f0b162c1c31681d5033106ae25281b702e21c5c2e687f9030a01c403788b315e628ec51e88ff11ea275c50589cf12a606ec6408c9515de2ca43e9854503aa06640d5862d192106ee013802309da15443fc806f10460a94901870915f62ac458981bb163a21dc24882370fd61bc43528b1892a7275c3fc895315a22b542c7870909222b82579c7f915e6208c40887cd0fa21f4c43b874918e52bce3fc8c810fa620424a9c7f913ae254c6408c950b1e12443848cc492a7009c01184ed0aa2004c4118a110e1206ec43b88810fde03541fc8b3105da4cca0ddc8231006004c01384ef004a008c3a486ad0eea2ff492a868706822cc43e587ef01a906de0c281b70d3649740c285b302e21fb430b81b70d0e16dc38b82f118fa208c4a98bfc836f06142cf85b30c2e16dc3f6817103761a843cc86a10e2e30440db878b110106de3508b55036e116c63788b316f106de3508b55002601c403781990046323459880cd06d60fa41f9831b07ba2e6c131822f04761e2c0db8c41178a2e5c167926e836f22cc5458b0717f206dc31f8af2837706142cf85b30c2e1fb40b8868303761e3492e4c8d94de017c5664c7d96f230444598c6f955a017c6334c11954a017c62d4b799516017c61041bb89ba004c01384e509de006c24e8711090e1c5c276806f10ee208c32e870916f21e743b9842903752de617882ed04ba30445ba8b791842) (q (ReplayFast.packedGroup 6 0xa5415e8283184a10c40d7815f0be62bcc60c4c25827642220d7cd2f19f634dc23081af06e6335a5ecc6330a321444845867b17b130560968ffe97b318cc5ec8c14984309d48d24c158a3a144460a8fc90a22179c80b908d1833144426484c1050630640b2819121222114608c73f142a29244948c109833143c5f586590eda2f7260ac5190a22422a608c4cb098e3ffc0968117070241025eec51b0a22423a5eccbd90c6519fe33f8191161d2f6628d85110efa423a319c63320c1296e34a85030bce296c3104b9b804213c25b7c60b13c2271a50bca171496271a33fc06f161e065433f472f8a0e1cba48bca4b122d18ce3198bdd16de420a397c4710e5e18825b7c63317b22dbc4228b9b0f06421a5cdcb9b21091cbe2bf856d0e5d2dbe5b7863317b2420c42290870f0642142918fc6923328e448c49f9a4e627e2602c92917f329244d249db9482276a5f9c5a10ca92dbe2878bd90c6620dc33e85030bce18845b78a5b8bce19f40c486550b422eea44ac5e714b51cbe39784f08cff179c33f88950c42194c40385490b4615d44738461066e1cbc27884770f96490c41a472f8e621cbc3e54bb183122ec25f5c06f01012f76841884920fd2f6604a907c97ab0c5c1a94bd1852a34ba5e5cbc523b2147c8eb4bc58a2a144c8ef46338c66021c7e34bbb8a061a542a14bb9805613c25d8c68d15e52e9e44e86588ecb1d9427846158c2a13c25d1c507247d2de6414839696ab13c4591c4770f9526465258990931f0e0459183cb12ae29244c74b2d8cc6183a319d061012a2dbc31981892102147c842877f20f918e62c080ce8c6718cc0948b5500de143c26484c100fa020400e8f4f21061cfc50a8a4912ae18e47fe8121023e17dc21183968c73143c0378b2d010118ce5b78b550996132426384c10c6605940be90831ffa1cfc50a8a491252045c1c0903e8c672dbc5aa806f012a0b2c28784cb0992131c260807d01020074027829b16f241f47a890831ffa1cfc50a8a1b1492289c4ab89e51746420414a903f04d60dfc09385ed0bea41fc2ce860f0c7218cc6df4ba39e9e1a2c2f98659024e10ac5cfc82f072d2e6e28f908096f3143c0378b7901012c8e26584c916452e5e21582c0971f2b140f44b7996aa132426090830e7e2cb45bad22514292dbe04890149327289c4c94b558506420a598c5730c452516513894492d3255c524896893c3292c4f04b2d8996132414d903f16470e041354b1d8bce1962587c5e7112a19fc32c4b0b80e2028c9234b07814617cc0904b03900e200c32e4aff89b2135457dc8071006194a57bc15703d524be513892e95e7225432c4aef90b6219c3e54aeb820a15ec0674ae1850e0bca56cc1050af6028c02080ce95ab1cfc564ca9b13cd2b16227845d06a52b061818301005d28764f88a1d0e7d2ae637d84b1093d2ac60c48654955b0104283858109092a960c1818706a52a8e11991f2953727c450e465b8086122232bc65b09c2195a3b5c4e309d619523b1c76b0ec613c254bc803084e4aa2451c80311452a4e1f0882910f12a3e17e80c306da0c9a545c071072b0bfc1ca4a8789da13742bb862894e71a4c3134a6f867a0ce40d04a5b8d02189a4e1c9c309a528fe22d89c6872b10941ca49d7a35644bc1c0919692df108423149258e2e2baa34fc69f24b9240e0378b5e901f28e4481469f901e1a7c82e89d700e2004c011806f1fee3f0481c892503ba1a2c34a81df03ae415c82a8175108e210c558904d20b204cc7ee80cd07a20f945818af704ca1de41618afa924b40e40378fc100e23fdc407869f20ba275c26e84e50a8624940e7896f20aa055c95e904d108a0e0482c8b030ef201d41618b9e92df40e40378fc100e23fdc27684e5108641643bc82c320b60aa457d8bb102ea22dc82b8bbb0b5a1952492d03900de3f0427684dd0c4e415442190590ef20b0c82d82a91762181455e480f89ba13945a0806f1f8201c47fb89d70d16075c82b817516451a7e4eb8457209a4af434f8c1900e240e41c08ff68d3f275c22b92bd0d3e073c4b782950f1e497234fc9d7101e1a7c92e480f93ae203c22b92bd09da13743138925147e04d482a4a3f95622b141c08a5a92df25bc56283b1157125be1d983c716dd24960388ff6901f115c03881dd03b23fdc95e892514b60e0440788e31829203e95e89250f9e203a492cb03070240e2407c7f9257a22a44b7807100de296c1c08c09150e036c1b3880f147e291452089fd13f2249407d80ad2472058429b85fb0cf1296e27684e500de431c0ba91971417234c32c49d792de403a4e7ca8f14b5269e5258a1693074abc155496f834601bc042922a836f07f48ba41ab836e30b40d58a9a836f25bc0db8a8a92df071c98e496d8aee056a4b2c42111a611a21c6c2f9021e0e324a9c2f9071923fe038806f067a0ce40cb48fb933223de52e8a5a91eb17840ba81148f570d2423446f3976209945c2446b83ba119a22dca4b134d0ace06e846a81c7068c0388027004a004c00d84e500de0acc0cc8651085a065c07181c303922a6a159c1b103922c52152ca4112dd079605982aa837729744c141b7836a29ca0d5c1ad038e2c520c2c171030a06ac0db81bb0d361a1c38b81e518b6497461088b3152e319a0f2c71902e106ee34d82f124b906de0d581b7030a05c40f2868f0d06) (ReplayFast.packedGroup 6 0x229e40188a69143200c450412180e204822a8c4750aa112162388484914b200c45240ab860602aa193c2fd064d35ae40291fa8e0320143804cd18fbe47da250c47309411276239849c8d5b11dc356448388e2120a245c471091512262388488890f11c424341f7860207da03ec06f00f93336037920c8b3b201c2ce4ca188e2328215dc53505752ab62388aac830b22a40c24171915205c2664c7f91e1133163af8645194b28944f6ca2713d9328602185070afe1b942454c9d8d262cc25fcc5eb17f1324623984af15592cc62838b3080ff01bc349924d020a15dc22c81e3154a014415a807f191b1354270862299030ad49254c7d80de05f492381e7003a029c225845900f631e615a8352945327c45144c6f8d921b643e54c6b8a0e11c42b9848a98cf22143af4ab18a66179c3408ab083f707ec05b4c5b807e089a625c71f0ebd310691b873c920b265c4824c398fd621e261ac4710a0e15cc0218484985b21243074c29897e173a116c3350f5a485c4bc422584be0d4a00bc22d002e089215dc06f00a20aec03f4c2586d20dcc0664c15831a0d4a5fcc5e90f952f2e5e585190a3647a25eecac90e812f461b9836901a52bfe60a9016941723c44984981866a268c4c0492b902e1742319ca4b125506be238850109090206319851d010206bc7e1492980de17cc0c88a0a8cff40447fc812f20c906be0408633035e146483344c788ea13c20d7c081035e18cc165850f0cfe131c57f467f8cfe02040d7863305962bfc808906520d22c1c3c18467110241b421c884312512e9e2388043090d2e7e8dd8843237919fe28781af0cfe02040489010960f09dc81d4aff8a3641aa579caf3026a04f48534af3a15e04c485a4a5b80e22c1a4f2c2ff240113066178c45116230ea218c9e5144e26aa040c6330a3a146c0d780810efe3f42040c431035e18cc28d85190596143c26081290102296a505caf302411326849813520050206037868b031202040f181e7083a2ec4505854311a61322505c68b09b2282a260c1af0c66130457f4b0f905a228a581c8490e7d2bfe28c851b14b71dfc84e495797f2255a264c5af244d130628781af08620b2c26084c78d1601bc0c48081057a1e0c5d8867f00fa004400e8c190eda13642f992270a8605842d0810503d24c9406944c18c66146c8508a5b0a1e06bc218867f00de062403e804f00a2020434586330a36132426384c105062f7439f8a1b144e279484b86110aa62d0434584d915fe14f432c842b11421f0c1a981091032174252dc795035d23e606981608cff01bc0c480810d16179c52d8659160630642158b0e886318cc21880910cfd0e6617f8425073119fe28c901a886306bc319851b0a3a143c21886830cfe23e45cf8fbb02763f2a5cfc129173e283e507812d027640025cfc5f3032201bc09081230cb22e9c1818b9e941f406409a8ff091f3407c09d90968cff04a428185e70c4e188c33f87ed0f0621e444c88f90ca525b65978b7705a62da233fc129203e04b409b8fd10bce01bc8038fed032248f22d6c5ad0ca5132e3b68658886318cc28e84cb08623f3a247c6710c1d10c633f84cb141e40742188649035e18cc165848f0322057c3c1846717a1123e165850f0f06119c4b6848f0a7e1d96037807d010200843b2496d85961e0c2338c35187217cc0af8bd08cff132c319851d1f9e132c32482cb0a1e06bc50784cb0cfe31043c18467032201bc218867d0bce140c4b68c29214630b461284f0988f0bfc1cc4c418996407233fc1af0cfa179c28184cb141e18cc28e850f0cb219fc7e7464984ea411a247c5f30c92057c6b7848f0a8235aa61cc67f0cb130d603784d91833306432c44cb8122132a616c731052a21e47278e550fc622c47284c298ec6309614a8b7692db179c313896d0c4130862bb86208cff01bc3b6808300421d8a1cbc2ff072d132e50781af09961e0c14182cb08ce220433f9021086624a614a8e528cff211442491728997283c0d786330a3a30947dd81650a06064414182cb0996132426384c10cfe1cfc50a8ff1149224a408b8381201919fe28788370cfe3082612c67d0bce14742878659184a3eea610c84520412f76422884923dd2c3e4629254941f18cc28d8091203d06be319851120c618cc28e8511035e3f224c7ca41141d06be0d786330a3214444c781892115263e31981af17ba01bc28c8511131e2c3c8458129211204d409e8fff160e3f92587d08b02520b2c28786810bce2c3c5d38bb183ce078c1b98462931f18cc2888519211618cc288908d0c6606bc5d88c290a223084037850f09961324260807d0102422400e829b1092410439f898f142a3ffc52485f3024e255c1bf826a9853144428c908b17ba143c34085e70cb23096037850f18331db40404bb18c66144428c908b0c662f7460c8433085e06bc31985110a1e42443468bb10be607a40f3810502c130861418c2098331464288908b086614442878b0f212106be31981af0a2202448b14a3194621eb2608c0e50852065a5ecc01f044d2bce00e807c835f18cc28c8511211618cc28e85111f9218cc288908d0c6614445ec90170992130414181af02ca06448448849182106be319851117b2405c141843105960a540d7868508ce22047298845109247924a0c9fd128106be16585110a36405c847850f17d6))) (q (ReplayFast.packedGroup 6 0x6245355175831245d290fca6b05722a9422c825b05e5255e01e8957243d4be62f9819ea43f13f490f52f78aa611f252dc19114b54b863f992e0814302841a950aba15625f2979d17702314bc64148c46a51b0a0494652eb8af612f4242528d8e3e4bac94651f78a3647da977cc790327064c03e52ed8e4609dc39e92eb953625f2974c5f109e14b9e01e86b909014b96391897aa5c7166c24e52e1843e45c296ec72312fd4a4e2bd9292a5b31c8c13b8268a5ab1c8c13452d389f615648d5843122d14b461ae880ca5930d3416052bf89fa11f295dc6270c461fb441287caa56b12dc29752b388e612dc51b5271813649c2954c82f084e22828d5c03b23554a86154912ea4f306442f9807d17d613c400e82b724f2049a94fc6cd0dbe1f2a94bd22109a52436514890ca52b15cc949c4af09094a4636e8228a51f147c3ae528d8d7248aa944c67b0c412d5642e920516a94a1e28f897a98f301f463c9228a50b0db4193528188460e5a93fc193032a0d4a63cc42918f145a63329168a4fb0a6c914527b829e028c092527990620e5a93bc485090e1b242b45275842600ba938c16b24d7178408a52618d2218820fdc1fb11d1497e3948268a4bb14d403e525b809e01441a945f5808613642fb85f50dca122a60ac18f182949660518bc50c524956092818f13f949462f185e50ac2274c4de49d1940a2742927c5450b1a158466089d8a48f109c4178396a47f010491ec5090af6121291dc01f045103fe08380ff06a529760a78a5ca463015c1a9522f8b261542915c71f0e79489e3718b788df708ec160452f8a5e1bea90ec6630c110e161c283870459128637f84a0a42f03343fa80cea42720a41cc520f8aee0342906c6970c4d2dae29a8b6aa40b1cb439587caa403033406787f522e147ee3c8887aa1b71ca40f690daa3f32fe43e5872d09e147de394897ea3eb1abc23f51f392fe27aa8f7c4710a1213c262dc50918b547a6014822698b71b8c5d340d798b60c9a068c0d7002a03428f2c10903d5477e0be8082898f21bc42e8bf9098e1f2a871c17d21c5476601f82270052033a8ebc42313f92bae0208aeaa35713ec8d551bd8a6248a28ddc559017146ae2ac847c8e17172c38585c8a347010c371848a97df12f424348a7884e20bc45346d38da62fba8cdc6bf140a26ea8c8c07d009e0d4a8c2c57b091545de49784d2a2eb14cc32c51738bc215e64e18933022915a62b485790f9545a62ea860aa2c7124c23e9151936226928a6ca9b11dd44fe082892b8d3a24aa89ec09b02660452077c0eb01de00ba89bc09b022929ce4fe8a72a25f01dc9078268a24f13fc4218742a24307b4134511f934a176c4bd511d89fe210c39f51178b2e126a479c72303da23cc4e15115895211f2885c01100f9440687a8268a1f31a740f350f592c2270a877c4b7093d43a634e85cea1cf117c0f450e5944e2832871c1471789436e1548268a18b13844198beb056e0e5a861c5d5138542fe0f9802ea17b176c08b50b990861842532c98d14c942d60a38a5c8dcb1b4437287caa15f156424050ab94521d727c7d2110bb63e3c08a50a9a422176c08c8f8f801625ea7c4c5db1f0f026c08c4c19892a2fce3ae8bcb945226da5e2c0a302412de628380410b02122a5b5c2b924512ae607e810306a52a8e37a86ac94d70ae429a8bea94d314c4029808294bb028c06746fb8df6127a4cbc053132d2946298805300f9293e29a8c18949714cc5f947658a6a1d92524c7d516d5249645489248b1f1ffc2c748f580d623d2520c7fd154528e6139926a946f14b491d426780da099a136c06d04d928d63fe91f28de31ff4378447d88da11f2137c06d04dd09ae036826a946701b490e448188da120223fc46d08fd0e3e17c838e87130be41c4458d8ffe1632518c7ff2409204e3fc8812901b1fe440648118ff22042447c7fb111d222e3fd888a91231fec448488d8ff6223208dc06b0235044e0358112823301ac08c411780d6045a24ac46f092904560358114861b0bdc186431185ee0c4203bc06900ed124e2378492945b101c8fa49fd85fe2de24d1c9a3179524a62998928934714445e249978a5e2ae24c6c9a3131925564d189549287268c4a14939934624e2493c9a3124d24565208914813f290404f48f3932e23ca4cac997132925864cb89609297265c4a54933932e24ca48ec9971239243e4cb890e92ff292c4bf400f9496003a488c9fd122127764fe89dc93a727f44e9493793fa24da502ca2d1409289e5288a3091d729444754a2194a2293a501ca51140526165288984926b294449a496394ba258a49dca5d127527c64f88a6a93d3289c53448ed947223b24daca39136925ee524897a91d3292447449c1949228824dfca4913d11eb651b87ac937b28d43d649bb94661eb2269c9bf09a526e64de84d292ff26ec269497d9382134a4bdc9b909a50cd64bf833492f325f419a491592f60cd2489c9790669027e489809e9223245404f48eb9222027a007c8eb001d23ce479800e91df23bc00748ed91da003a474c8e9001d3dd6038806f03313c2640192548cb711c432d4b3d91a62cf2709c071248d35be1b28e12824701c4091411f80e2047a092c0710249049e0388126894711cc251449b88e6126a03dc06f00f5020e0378082913f200c44f439d85fe0e721cdc2ff0735) (q (ReplayFast.packedGroup 6 0x191432081650b0a020c251829b0dd21d82a09c51509ea46ac51f9336a8230be42088980a33708cc378c6a50de12ee603885f707262ee25d3c501174d1c9e38f87272335503e035872304fa0e04269897d125e23c408c800926f54f7e34193dea81b176c0978114985b04ec33285d509fe30b29bec037095a4df2872c4bd0ae64f5a390c6a50e42439451a539d8b0a4e72a05c2b7056a4c9455281e8a813142c27587470c51501e292868f27ed12560238494a80b20dc39c54038cfa150a218c47d08621822a00c07d03d2013c0288ac4a7ff4c940f453fd935a2a6c39c53fb82fa29429fcc4d90a854fde2598542a7eb062452853f388e612bc51b52ff8bce142c97f456589622e9a2afc5650f46157a9a4c35b26914fc60708a30a7df18043ec85648943015c25050e9902e43a2918c05524614fb6442875aa7d7291c4084e9d8bce14b43294cef896633ba249c51b092535b61298cf5a60a2042677c5970b8d15862a2856099b335b466c80b1015e3a7266cccd919de02d467a53e98d4a08b29f3c0530a6212729f2c63f01c2493a9f1c37308c94f864088a0314792ee65dc8124a477004491d53df8a4e150a600c37318014f7696b83108917141c24553db805208a29ecc51d271935b666c8d57016635b29ebc50709054f56295807ca7a71f4c40653d18c9e4f3e21688a49d331fe41b380db122938ee3728043091534be1dd83c1075e3a62695ce3b1c7a34ac1d08d2e9c7b38ec1d283ab1c794f3627e84f521194f2e7fa827d2009390e17e8303033938ee6968e3b076e390a9e4d04d04fa40e2725ce411c9640cc13c90469c973904142827d204539069e48e531c820e8472553c9a792390c1d68e3ca7930e9c1dc8e3aa5db01b497653b781924eda3a1c16503cd1cee11b82b0898b1cec2628742a78f05542c0804101a94f163b4849ea787055c9e0c86d0c494efe838808f1f894ef640388010b954eee7dc809b1f6d4ee6076802ea76f1fd48a753b584fe40ca9d9cbf910ca15d431253b18112025486553af8aea2fe29d6c635146127d647b89f4a757013428e8076a7530a041419026a74f1f5496853a5837629329d1c03f0199028601f80d1019e0bf405053a18b3a125c2e8539f8e3e14544bd464782ca1614323539d82ca19529cdc053146d4e662ed860ea5bb1754289897e8c5701b496e46258c4a1364315539790520e6293cc19124f2008403e5395824a17fc09053938a56150a9c8c8850c894e3e0a58e12a71b0134249538b8be6060432a40bd9f1202f41d68610a7132124308513d8bb644f29c3c18b03d14e161c089c312c209aa9c1c47d0862182a9c0c05115494dfe295817d00f94df627a847ca6f71c8c1365379808e124a9bbc5e1226d26ee95589baa6eb1c3411353738fa2202a9b8c0dd06b603ec48f892124ae4ab42c687a305552b062f98122904f00bc560824106a52096412882709e148f602084af24794dbe20b888ca6db004400f822a857b0af40c38beaa6d70a7c135536988e2141c27848c79046231c43b53678faa20429b2c82112a5311e20d8c46a6c71f64303884ea6c307741f38464a37b014c8de535f81c218dc2c8535d903a22329adc8c508561db478453598fa603ec98c880ca6af22bc9aac40d087d4d4e3b388a4a6a3102c21f534f87ea2a3a993c7d311664c9c406534d8fde2a3a9a5c0db269302cc07d4399823a0e629a3c8b906c6203496f843ea68b205c34e85caa677208c4514b2d8baa2cb299ccbf910ba1882635c04318d54c56330853a80ff418c03f9314a66f19b429d52ff8d224bfa99ac8370c4117f629d85fd0e71442e299818922154cce4bd931f942a1cfa8d4c4e322c31dac329842d114101fe049807e9e874aac4b8494f84a6253c35f45ff884a27f203fd04d22c201fc8304579831207a203fc4f508da1294023807f01123f0c81d901120ca01b42bc8fdf020a17fc29d89c71e8647dc3c0906a9e87176c2ea8ff9263e419a2ffc65f0cc219b4833906d0312439a2bcc4f508da46ac4d289a9136227242498585266601b4391897b0a76174c2ea85ff0cbe419c8d492fc80ff15e40448fc31e923d14808815500fd15e6023803709ea11b425280891f863d247a2903b20223f7c349857908b611fc23e87dd0aae4cd47a18ff918fb052c63e533589ea116c23e855300da11b4391897f0ba6188c3108129029646a47fc8a6b0bc2419c299865917d623142158f088af326cc4e384930af24cce3c690688af31614349806d09ea1c8c2bc853b2666062483386670f2e41b2999d32b03ce419c22f866720d915e62c284f508da04a40a591a91ff2026c29d932b20ce18dc3178578a657179c97e4f47829617b43114f43a0d23d1c7a1806d0136003c0f681f10d7e1dec500906b145e17948fb494f9406253a994c4eb0c454c9e96f843ca64b04240808352a63f051c52d531d89a64884304531b828e06045e253178a66062403e5315897a417a93cc53324f14c4602186dd09154c3e14d8beaa61b117c0f5530b8e5a1cac2bf856d0f954c264bd89c4a60f026c2ed88f29297252c50f52ff90d21882635c6e318d5458628b9160841307b4104521fa43e2daa97ec5330ca9487e028921ea383176c4bf51bf8d0e19528d4c165031205f48338ff922e7026c8b951618a22144c28a9161238246a486791bf25f7) (ReplayFast.packedGroup 6 0x2f920d5c049073620dc4738c99197630c4206881d115206ac639869f087a47fc20b469f99760e6c618840d103a01244548999133623dc5109475241218ec20bc39f074e2c645458c0c8357326465d8c31081a012445484ed09ca168c2de8c890ca606ac31a844311f6223a159c39b186232ec3fd8049115213b42728b5105a608c41af84170f4a1f3c3ec8cb318e6168c2de85b51912194c54f81ab0565105e1cd8c3116a20d7c1698cbb081a0124454888b15ba105c0d1869d088632644cc88f728ea18ec58c81cd2901105e4458add073630c4169835f082e32cc65d840d106e0124454807100de1a7c1cf843d133223dca3a862d11c2066464c863b1631222e1cd8c3105a60d7c20b8cb31976103440e804911520efc21e899b1442213c30288e119311a7e27684dd00e2057c0ad86911841105e65d839b1862103441b8049115201c4404880d11ce291c34e8691134210f41cf83bf02be2b721cdc41707362ed220bccbb103a0124454807100de240c20e8b5111c60ba465982c3057e1f3c1b28757069a203451d88f7111a222c20c862d28c90e6e65d8417103a20dc02488a900e201bc47288e3193232cc3e7839b16a20d944068a3b11ee223c316863b0c6a2c64644841f01e206821cdc04911c632cc45482f10d3e0e6c9b788ff94c249cc405439b80de0a7c1518fbe809301240b88185196e23fc1cd8cba91ff23fc0248185196e05c45088c0d14da0dc42108f710d3e11a4a368b8907ca0fac853892519653dc6024817105e229b60248185196e29b40b848ff8092061465b817111fe29b661888b9070d23fe47f8cbb00922cf40b848ff8092061465b8171073722ac1c3c71719650c2ea248c0c809301bc7e9804900cf021c82e404980ce525c5c48049050e41b2033d4971712012414382cb00e2526c10a8b5100ce3034a3492bd24860e6c5458cb718620ce420287b116320efc1af832715ba02b40618a9f01b606b494c4067a0960e040334049a096525c5c4807100920e7c1858c31290a2f941c38c0d070240221c3c07128990c2ea4b82ef17110126a4b8b8900920bbc61840498092101c20693208093525c5c4804917ca0c2c56e83f120d90c2e033804917ca412ca4b8b89061626744cd8923144241b41f983d9196e30341c3810f16324d8c63987f511fe4d1c659836f0b7a168c8a78a9f191202b41b0949e91ff068c0dc88ff29290c2e16581bd0881019e0389008809301c480482cb06ae10f44cd8a21133a49cc15282f72096525c5c48a6d00ce01bc8368fd31ee240dc145804921460c2c56e83df07ee303465b83870fb6213c15584ff013600e48a6430b82520c2c15592d1016a02bc6598c730b7a2a7a185c3050026008c3ea87e1061632cc6398fef294316f4066549f81ba03eaa4dc02500262f94114948505d630c2a4cc1bb12d5525e82594972932526ca4ec78d20b951ae3ea946aa93709cc81b549984e213bc26e94970eaa0094009822b044e162c6068265176a240c1738c3105ba4172a4bd497206e428c012801304e2089c13b825d20b9525e13d90a2a90b0e84a425487971251fca435495a76e2a7aa49c23104a552463ed82aaa91f01c40af8add074a19fa990cc0d142232ea853cbe515ba01c4009802300de22ac45b8cbb19324c844b281d7176a077c58c8a9f019a01d408780af214d52363ea830ca9170da4a44c7ef22e1521e01280130456402aa42c3b9181a51a465b54838186056aa40c05d153d51fe806947d84f64072608c07100de3042a3dc0891f85453639181ed229a1cf2a24c071289151e640f8952a8ef10ac4525475915e51ce40e888ea8e301745a8546f88460e72957c43b255e0c32a36c2d105ba0b6c5da8c3112062d42a35d2df25a151a603883e12489519e47b888ca8cb068458c530780724c1a133d225242209ac13384d100120462a31c80d109e51865108a3ca68f1f3c9a3545f88564cea31cc013004618e2a2ec34d0591516e410888ea8b301c41fa861b02bd515e1b587f30436453a025c8210c76223a024c04900962452a2ac41f08c94a6694c84428357068c7ba81aaa8a70dbc193545186de1fa48b8544f842a0bb4147544da4860e6c19c87b122e1512e3fa80cb26014af61e892bca893108c921544780e2056c0ed8161018613b426e836d02ae0c9c9a687f50c412c4e31a863b162551161ba88cf12dd510e44b818b0cb11d863b08ca50c81510648789f2a87f0fac2334a3383da28caa1ec8730f9550ee0be8149023e2fac1c882c0813b027406d8114a873014c01754378626097c111543589d21dca9cdc47327354dae394936aa86714c40298a51093a05942c28642a8631a6c2a1542f8d16150aa16c36d0645505602989cb282a28a4268875aa85714b488b52dd8b2e3a72854c4f725b9264603583810e5242a21e4c09b122e18cc4c880b7022606b41e4542989d200baa13c2b923794c26984853aa84b1fa45475423877610ea662c51f110a17546624bd980222f625f9c51b17e61252a0ec75d1457258451553f78a4a4fda57bc5850eb61ba424d44cf88aa2bda266c4cd0016133ca0e8381284324c4a0fc8f104d950761c081350231506e1b58322a8330c6c111452f80a614baa0bc15308ae100a9f6c72927d91b8637086cf0f95331603e922902ca0a6c66254158a62272c4e28a29137e))))) (q (q (q (ReplayFast.packedGroup 6 0x193c32885caa9032014251525f83da497a8fcc50b23f151d628a853aa4ab146c9bc4bc5814649545e254718a2651b62f0897aa50f17543949286a893096ca2451dd8a2a14448ee51438bb617548a141178bc205ac08b546986060bfc092546580fa063463c545d8a66064403e545b829605f47099459803a01f2a27c0a3029a00fc18d80d4a89b14cc0c48beaa89700640168222a8930c4c00b54478146049aa21c4d509c61d52a17c7f322e146465529190a833201c0788352a80f142c43a81571129319e28f8c66a7db039463c539f8636005a54fc4b3153d264609a8990a4ef12f493b4a4f80de293a7c7c06b1f1d222e5fe888a9c7b147c9f64d2f9a5e38f29acc4f9273d4d2e1b39358a66f0d6c9a551f780da47da56ec515266d147628e8adc91f70d7447d40e38fae038a9b0c68d2885133600684cca15f1f444084cef8d0633ba17dc36926c1027e17d809e92230bec48848eb85f623aa524c03b215d20c617b8a488d571aac4184925883e24929e1c35d29194ede209945aa75b1a5c9e152eb80824baa973c4fd25cd4d9e1ae9366a6cb104c9b242bd8a6a0af2917c5ef245d4a4e02092929f1304cc7c44c4189fa310423f538d8a6606542158082a6af0f9ca25534f87d2522a9a6c36d276d4d1e3f7934ea64f288c3af53218e5209b206bc0d7002d4c6e2f6814b0c4d4bce20e82c6a5af28543a052d38baa190a418c8310e654b463319390946f11cc51b52bd8d02188a95ac03f28314a6636e865a9617053c58552958a2212ac24a52898a061a3c9c952718bce4a22922c5ed02a218a251fca3f0a7547fe09c92d2a3af05241c8817f023d468e0c085f3029204828c2c503280d459621482c0a2371b5c1135117a4e6261a87cc4a712bd42fe34d9392a14f147c8554f75818200ba7b8c59715612f5602992b49197232c5ea4d6f8baa183a65dca2f149a213a65bc053256532ce2788b2388ea2c8a64cc12b24e1322602993f298e712ec36e8ba6986311bc2ea851912f5308632788a298231abc2414c0d808246125f2c5f326352ed636a90e4971317b40a58c9c96a314248d14b198a0e4a5256ec4a927192a7e38191169517165c2e44a6d8baa4a1a508c527285d24960e993e292070f848eb488d882620841c58a65111923eea4692d7274d238603583810e524bca466c0a3023d232e2398057217d222e4528a9708420ffa3d2d11b02ea4592342c81f109d19fe3ef82aa804b1f5c012458b941e19fa20bc63727e10e1e3fa80c925090c2e061944685671f440d5c3651019038e1e182030619009639b881f07622132009c07101c632dc009839f248a30340128b8907460c2c618404986ce4f4a012c0e3196e012401288dd186100960718cb700260e7c0389245181a0e845f283a515ba4d3454f944f28e1004e0718cb70092105c02480e3196e06ac435885b061630c40388013181a51a42c583e3073a2b742128b19035243e4a434013861630c4206804901c632dc0d5886b115201c40378025104226640dd88f726ca516c446862d0eae0acc5da8013070e2c64214945d03410e1e0718cb7009218ec087816b19322b7434e9459290d004e1598bb505c6004a159c821009222a41858c31081a06ac012899903760e2c4ce92730026038c65b82651712235c17683f319662f946b787d51019004e02481ab061630c4454806f002630342038025133206ec47b8685197620841c5888d0eae0b0c5da82a9053e3f020d5c0e3196e012420b807101c632dc9228c0d104206ac1858c31080e0124454806f25ea2e241c382b3059e26645da88f705861d5c4464387a09a06ae1858c3100e2038c65b9245181a101c02488a900de0b2c0d58999037623dc1c3869d19321a1465d882128b60e2c446862d0c7618d458c8c8901e206842148bb505523f0a342c0e3196e23140244387933223dc03880e3196e491460684070092523c3488c99070e105e4628cba873715dc1934387809222a4a2d862d0c763dd458c430b8092038c46e8cb685670acc64c80e3196e012445482cf176a0c2c1cd4025880e0acc64c80e3196e01244548387004a0e6e21f836311ae32ca012c0e3196e07041858add176a0fdc1678b888027038c65b804900e2009400994690b164914414839d171208ac435842324de0b3c5da438781c632dc02488a9080e28b4159844117ca32641fa81c115b906ae03880e3196e491460680491152101c21e835f06c60e1c5a8404b8826012a071c0490356038c4698c3081c706ac02488cb01c50c2e0d181c7036a2a7c6088b1881c70c2c0d58a11181a101c1d38cb301c64d1a185c1ab142230341d38049115223343d282b3196626743e79273101906ae1cd8c3103562ed420b839f074e0c2a20bc39b106e012420b881711cd105e0d58bb519760e6c618840d103a0124454806f0d3a1a143d28f7516320acc4cc88f7111a51d43ab863f05863224165859f0b5231cc9938cb285670124342869d1eea2c643d288a903624d420d5ccbb073630c402482b3082e06ac34e86851eea2c643d2888b03624d5a445c0491152267493988e119661f3c40647a586c60d8465985c3153d105e1de8417171106ae024839b106e239c64c8c311976207445481ab06620d8454f85bd0b6231cc6449209275a1a7e92b8a4c83570e6c61882d70355105e1cf83b9289e) (q (ReplayFast.packedGroup 6 0x89a1c2d4b1057a04547ac85351eaa0aec8c8932520a642349e681890d0e51340f4922d0536114c5939041052a088c5ba902c82370af47ac85351eaa0aec8c88355006e3d4c7ab846d262e01f4914908b208205940be829b0a3201b439182771ffe1784a36862b2202270c4d289b3001207c40f7893308fe4de408d86b70b0e0e12a99c15320c5132e34381890a6a179c2655531848e0b02a97c71f0eb9546ea8d860eaa5b2b2426254ff934a257a9c0c4d5154a01f2972c585136a49522fec9c90bf92e3e34e8b8ea52b0c5c0684f71900e200c32b4b2785760af429a82fd06d246424a8c8370aa618923b8c29f0e5207b48804721862a0df208ac4ad0229155e4bf8a22822b025482c94b1022a41542ab850f0a2a1444289905b20a2415c02987708aaf13d423685570baa54b22abcf3d1e8213d423690570a660624343855720b61c7c3908add20ba4c5c0c98051158a07a408293251fba4d848d590390ba626a403689b88e4311b44e389c508b6537c8d58ff717ca3f722abd0570d0e06242998f3d1e8213d40c993f5057a0aec8c89051264a25440f4853b158a19b482e41158aae04522ccc06d25c9155e288851320a23dc482b4115a0b213d4236859920ae045482d871f0aae41440298531237a516c14d8ff70ab701ac2f090ab0dd243ba2abd059022a416c38f859920ae1a4c27a846d0aae14ec2ad89a5136251b49bc8ff70c6a18dc317817d029617b4a45897b114e2c9a2adc59920ae13d4349871f0aae14ec333905d08da4df42a993ad209a156c646812902963fdc2f0940f2071156e38f8f3d1e82516c7fb806b0bc226e44be89b514524de42c2863529fe312c084829b17d64e04914455789ea11b44e389c508b651b49be8ff70aa608d60a58c8d28b5045608a8bd520a1045629a875720b2166482b8693006e3cfc79e8f3b1e8213d4236804728b60af415d8ff7264a464403585e1067a254429d866720ba2b1492681e903d63f740b2812901360454496892f135226d447684d326fa11fc94a82350aae156c3904951938e271422d89b126fa4de42a985851032172a2ccc693006e3cf47a084f50a66062455885e70b0a165c2cc865920a24de44d9845b12be11fc81286af262e5134008801f00a210ac9928353044a25440f4552da62a271c3159038aa5705540675529820a549e0a9831b01a1313e627869d0f391dc62cb81890d0e195c25187710105549650286bea1df14c487755238aa616149a25521870234b298ac5132629547e4648f08aa3b05f49c7551b906e239aa8cc3130529545e1418a1e870b16241c25515870e0c9c3f786249f13107423149ff883a0b024a1c4fd08fe48dc3a0460b8e3e29b204ed1ab1356488448d89a52422156427e81330136176c6028f890172182c308809d0822210c0bd8677128627faa89c1370171544632f8654aa1f00a49d1550d8e3e146c4bd550b8e3e146c4bf5249a35649248dd550991ca119aa76c2831092287aa58d4ed2961541e21088a4a9fb15aca7e48cb807e232a90ac72304fa4852a82c5930f95540e0968381022d54060988f86a9ff205c34885caa9fb029491754fb83ea1ab2a7cc72304ee1cfa943c06d250d537e03594dea9ef10e444288bea9eb014c2cb84a2a9cf0d94a738810a9e71c7c39f54f1845200a406a54ef812a3d02a76c0950126403aa75d2b7148551c60359470941b289c5068a40a9d3116c9be54e7945e28eaa72c71f29ad255e4ab94cea9c701ac2f091f30c8553861f88228a9bf176c9ac54c1a98214ea964c349259144de391913718822854001922525b145ce0359172a9bb107c1f5846091c3178447054db8d72532aa6cc33b0581535e01e86b905023102191c21506d60fc419151e18a2a14448f0540d8c665032a6ac42f07fd534e0a68124a9a303941a954cf8e4609ec89054cd982a2c2aa65c71f188153262ed8135281d531e2ed94ba8cd3144c334853aa98b108c16054ab8e5252aa465c06f029e2c2c05180d5031a063c465548d8a6252328ddc12f006e03e404d91baa9870a0c58154598a660644a2c8126a42b211439f513784ee48524a5c12b226d0826391820912961d02999c29f0ebd287e38f9332932b265450f54afa48e1962976c5e125d9001e4ef89e314da246400380b8a78312a483e4b7585021c8c5ba528d8d5e0a54a574cbb88da4a322efc1510d224f022eec5ed053e1c8c13b806d08da0e7c0a8812306fe4dac478922512b225f450a8a230bba177c39e873f18ce1adc65d54c1a6b22712112c257044952be8f48227024e00b4211882696eb2dd4a5754bf8bda18a237ec6fd24952dd65ba91208c8705ac2f08642a97b01ac2f09177193152ee096940ea97326144895169827245a2a5bc0a3029a4e8a8b4c55922d152d62f68122a9671a449d754b1a02e0244829546d80d651b2a23c5f3288d52be35c82810e7945965289165237952b614d91bca9570a7c3ae54a993822852439d3af0c4621cc5fc53af8c4e4ebc312527b8bda49ea93ac22124e947a600a91e8a94f096c18b8016a94b058ca23815e8327013c0c954a3803a049aa4dc31b02a6525e22a8402a92b014463c548f80a629440c18c78a91b201440380530945522e0be8122a813142ca04875494e705f42f6814b1c26048c00e8a73290f0adc0c3807a980b46ac602913ca90b) (ReplayFast.packedGroup 6 0x50862f08131070207b4394827928423e1a105c3090415064e2998192ab2b1c8c824559392ae4122a6dc03d29b5564613d9040ab1f3ca47938352ab1b3ce479b8352ab17410413c9062ab1318cc4f58644ab0f3cdc13c8f44ab0b406c2ea90188cdf19bc330901aa3ff405c7f2908b23fe4222ac1c4f509f64222ac0c5150a264272339c729220119a629d95810cd219cc84f5581a042552c80d555382fa554aabfc201106150f6430943caa87200440287af0f76550aabec3d702494a2e3dc928aaaf70a5c17955799a6e33ec31b8d34aaef049c0b0557582a60c6c1fc55738ade02940675571aad247a297cd2f9024955be1f880d2aadb159c2a8552b802e47a4a95556b8bce52d2ab4c25b04aa0d4aab3c827048a0d4a545c33b151555960a8888b1b092a2e19c82c8823312dc54540098232002413652bd8bce055495e556382a611540f55561908e2cb2545c6871515557e2758628a1b3145486c4a7b8d06149453d53918dae4e7a41dc8750a161d521e5c5230bc205d49c8438390760e0c1e54bf386062fcaa57c191295e51629f6d3ed00f94e2621686528bff2c2c93d85ff2711221e17e8886937726ec129555d850e05448f48e12aab71abc6205559807e14cc914801f00a208a418b927eaaaf0e049bd8009022555564228435079d476e25684a923b5554e0a481e099b7345c02e8cdaaaa32114a795449850e51222bcd44d056e1a1c0c48f71262e01442998578aa9f08cc6b6c3651ad9502e22a8ae1099e0424a054579a64a464422c8578aa9b48dca974ae188aa2b82aa5c6670a7555260c094b498c34ab46305547908653caaa2c9ab123602faaa1c6e70e3555069108610aa7f062c32a553d94da4c7450a953b88f654baa9cc7c110ed447e88f91aaaa6f055491655358d2a140c31355338baa1822a97c71f0e71543e18d950eaa570f7409255198d261c9aa87d50f2569535e2de85bb0e354e7e143939ea96f52dc0f554bfa46228daa5bc0e503cd526e143949aa96b165c2968654864b15d4192543b80a61272247c843091d4f0618d94b6a4b3053c2f69258a7432054190857d0fed4e260a794bea6d74d342014d6f8cca35ba9a2c38104cd4bb60a78a5aa4a3176c92844cb89965132946c14b296949f62ac85d52711492e2bb8691274148b634985770c4947c60f389fd88360f5c4fe5137829617b4a4550a790320df265dc1050aee54aa628c51928d9301623b81f5005d2fce17e80d296eb179490c49f58fd61b9a4dbc88f120327d433a48898a2a54ba393c1570c491c963928726910f0da41a945dd8a2647c22c4c8190b9d156e03585e1214d097e0298531093e46f4123916484a3017c05c4115862a034203cc079022a52c49e6908d04a2423c12f8fff02fa29449e0425fa782014c2988cb7211649f42ad4251822a01e45ea93c0830f147ca36411b87024daa03cc115296211b49e6908d20a601e400a81870536097c2ee811b211e1c7ca6b902d007e3f941288fff271e162484445dda962045403c8011262e422a1c2d4af024d097e0c3829b031205f48458fff02360944847411b80222f5408d907c830f004403d8011013a422c018846d02ca05f47ff806b0bc246f4914907d0a1e14d48478cbb2a1a40b44d2803f08fa3f942a98c05136e422204ec5330312020a03cc1151eb23d54829908d279a52c412f908f0e3e02740c3829b04a23ffc0be85dd003a013c0288079271e50ec844906329860e1450a8fe5138204146338b8f2121177608a94b1211a414c12f908f279a02740c3829b04a23ffc0be8a5108da01f42ee84e12112438c7f28589a3562694943904084a3147c38f80371ea63d5c236806b0bc251b42ad89b912fe42ac48089a520fa26d451186ed0dd611f423f804724aa312c63385530d6e16142c385891112221c84887ad268a260407b825100c9061ea588115279a4234829825f211e027401b818717d601ec270801d17e63ffc871938f02423f94844814916e92fce28f871f08da01ac2f0946d142a269423e8553136e4224a6191ab20c63f940a98c50936f138426a8693191a18840ab88372a2e418a0c3c11520a64234a58803704be423c9e6809d0a3e46f483e871f29ae40b47ac8f5508da061c0c1817d044a3ffc03585e128da542c4d289b308fa495424a85530b0a1ba44db8051249526de0c39325268a1e7204ec71f006e068c2368073211614cc0c4868727ea4c5ca26907d003a0a6c28d89b7211248b47ff806b013a176c7f2897b020a28540f194c32a65156e28f80530e3e11b42ad45dd822a097c847907d211a1c7c82994b105362fcc375851b29ae40b47ac8f5500de54740a585ed014e522c21182250bda17ec14d908d20a6423c38f94d7205a3d647a98f57279a41041608277226e177419d928c936f146c55885e70b0a196492a8883136e28a4625522d97ca468c7f28b75a0c60e1638f91ab246e530a12fcbd5022a52c48469053057a3d6429a8f55057646449e6907d0236007c1c2829b208209dc89b8b750d5e40b412f922c870b045483e94b1279a4234829811b003e0e1484585190a6a11b45f5817d1ffe546481686b925da4102a8cc115296214d45f5817d1ffe41f49e6908d20a6046c00f83852116146415e8f591eaa0aec8c8803704be42349e6846d20821c8ca3689a508fe1abc916c2292a32))) (q (ReplayFast.packedGroup 6 0x8b43e5904100da07c4a8690630c5e18f40a8943d072653540e5422d815255b20f8c47f135a2a6c13e922a83df11fc4d68a9b04e248aa0b4c6691662278c7099071095209747f2901701f23d547ac875702d204a409b812b20c63ffc1439449190255743cb8191031a4244445908b0216221467b41698eae2cc44f1878d0cd2384c83893cd095242347f28033008e405c07c8f571ea6146c237838304e20a1c8319041070a14cc2f3867b13d23ffc0ad94bb070217942f18169136649542c287970ca64cac848842d13ca21147848d6682d30e0404d806d122e18cc1e4800f2a26044c3f0830703de07c40b48167045927a629994ae870b19a45988383050e418c13889e30f1a384c83893cd211a405c8458797212219ac4428435108a554445f89e914350e0e1c18b3113c61e343348e1320e24f34846825d1fca405c07c801723d2339429985e70cf641048ff906304fa51940ad81910709519666b924986da54528ffc25d17b23d547ac944925dd339612e8017060a1e34846871f1fca3d547ac851b08de422ca5e8fff20823204831827d0f2e565c8484c8184ba2f6456e870719010e0e59889e30f1a19a47099071279a12a48468fe50066011c80b80f91eae3d4c0fc851b05961e5c8488ce504e20a1ca65906320821adc35884352aa2285450c8a1b1362203c4d48993092a4954032847d2aaa0e0c376854513770d644dd4ce58cd22cc412e87972122278c3c68e1320e24f34254908d0e3e3f9480b80f91eaa3d645ec801720823394831944925de424428d846f0eae422ca5e88852aca3ffa672c27d108a34c467293471cc1278e598825d0cd23f9480b908913c641c425491ff24923ffc2f9892928ba51640b18011003e0f6c1ef822293c719a48448b310f1a423480b8fe5097a278a98ed45d1ffd278e82086dd04ba278c97ec7972121278e02184890aa613fc394806d027200cc07c851b08de210c33895a90c264c7484589e30bb6246497e8ffea66b19642cf865ca5fb010c32d8553017e0c1497e516189c619ec2c99160a5fb08a400f945c95bb512460a955c8cd3024c56e80371662097425384f50a363cb47eb8f3125fa1e3480e871f266a1abc36586db299611fc5fc8271135a26944d48a9b145226c44e4873924aa14ec2c2865f0f2e408433488ad108a14cc0c98655189640440ca829b24520bcc028845106a54d66808827d20194cd612e900d00da3cc479684a709ea146c237879720424cd45ec801728ca404413e9551142a286454d89b126b226a44e592550ba64df429d86690b0a154c32f853325de194c32a881906da5212a32cbd9201a1c7c7988f2d094e13d428d846f28924bbc80d8669138e271422d862b030e4df42e98ff10aa651940a884d52a5618a2977c53325dd4cd6810806d0a3611bc13882872022554450a8a9b242248944d89359139649542e9853b0cd2161432f85330caa05940c88ff10262555a97ecfd715ba129c27a851b08de40648d589a5135226c44e492550b0a1e3480e94df0a763fc432f866f0be6064497e4add81262b74598448b8a0e3284021848b0d5e1b4439c8bf926692b76809878d203a13e4806872900da1b7412e84ab0086146c23784bd1c26122480c85530f2e408464c8add108619b413889c5263a2f64a6f958528ba3fc2709c6dd21c92cc67098b3108f251fcada55bf923602daa3fc093166251fc25394db2b7b1e3480e4b319662384e816809320152cc64de8b310126384ca3fc78d28fd384e04984ab1c25562627b8adc9c273cc479684710a3601bc25e878d203a13e43cb902119324064283857321ca121435786d90d9200549158a9b139619a4299922f24e220943e54c9989f22b7450b95469663405c4de851b1fca03e448890890f1a4234ac8878d211a13fc09c87972122551c4218a1514364894910848f1ade174c2ed908b1ffe14cc0c88ce12081244625e8fe51eaa3d643ab85070ae64394ac584850d5e1b64364908d002a2fe43cb9091132a418cade908b110a19ac64c8fff02a249140928e13166250f45fe839107c20f740c6855104b216ac4884c9982d632642f09588932b04dc1848285108a2652aded271245e50f2ac5c509097a528e36a848299e32fe42a84ce183da533c9bd829b06fe528c0414a5b8126404a4ded013012641c2488cced19c207f467848eb81360e04476895b264120f691293208aab418c8449583202e02b428d846f2082562c0368729132226942aa85db0702270c4b093208aab12a401e847d0aaa11fc35a86bb03da1ca40368f571ea6146c2378fff107a256c4dc93210ba61754845837f28b120f6036813b008e11bc4da88ed24aa037c475891113b226f42c6883d2b512646820872900da562c83190890a3611bc912928712f62644990908b0ba63ffc1bf8191294a296aadad5b50f1a4232adbc0a329a5551e27f9546ab6b56d43cc95b6ab77210ca9755b98f2a412aadbd02d09525644a6d55b58f3241c24cad555132a1312ad9c28520bd56c625f9288ab5f0a6c880530789fe01b498355ad86ca094aad5c27d2aa156a694395a793be35baad2c98712a520ee902883aab470c241c08d54ab431384093559f94163e1aacec4f920e127ce49989f2a83b1ca4a0e925eab335664814559b96da08045c5559984f640f2acbd551132a5552990c1ed2641) (q (ReplayFast.packedGroup 6 0x206481680d124961ae418a88870632424483186e70f9610d442288291dad155693f807c87070e0c0fb43c987024672189c4b11869001e049800681f30c4c31340079fca001c2388735001e1d5c0378f591eaa41f4258853100a650ec24f86f701f204a409c812b21123ffc28385ed26d21ccc3e0882525760c4e2cf862881f3001c007907d00a603e49f9800f20fa14c400384b100a6127c374908b062642241e492fc8627422c28f83128793175428f84ff0e3e2214247875b06fb27044ef43139c262444816422d8cd64bf2003c093000d05a609c9072800f003c83e816900a60e1438f8fe520e240b407c80330d7208b48448a49000e26ac845891b23764c72116d02d20e20e1411690630d7211b4029871f21de32dc374908b0a3e52f47ff83132b221cf2189c51f0e3e285450c89c113521d6c97388850aa6177c848422da0e240b435c899525f905a60b483850e3e003c7f2907120fa03e4019822d2112001c1e4422d88da014c2988f551eb209743ab90ef096e32dc37f943b0f2e422c2c2859b2122147c33594e31ffe08b40ce85a30b4a0c4c228837c845b52340298531093e1bfc12e81510bda51a456e86db0dee0a1c65b8797045a222ca1e87cb248a0e4c26d8834800f156409c846d000e45a21e4ccb7211505a60b4838589fa56720b4d06302d209f4820422d8b2a08b20b4d063001e41f425b8168833b30541a982b7010505a60298531093e1ba48208cb721161e5c8489551295238f2007c00f202e12ac0ce8169201a125480e83850706099c805901904f60f2224ac50925d50e16808900d00da12ac28d846f09f24d641c29019109253cc50a8a9b1362537c943950d139649547f8901b0ba614ec2c281910a6654421c2d35920224034394858116f2141c92c86af0dba3fc439e900b070220f450a419d833a003cade419d870a003c0b4819d0aaa12ac24a84f90e3e146c2379013201a406401b806d04f6402c12e939f0d5e11fc4d689a513522a6c2fe950c8aab4d642559019079332643cb9020833b0e14255800f02d20f2424a8159201a09ec0ce900a892b1c7c809803729b6310480586af04ba4e7a1e4c00f26b2003c1c29013202205a4056900d07923fc403684ab0e3e00dc62086b10d6e3cac79784f908de1e5c8109551142a2864a8689a924a24df21e4c4ab2026536c8059011014649ec0a792ed0bda491c5e2803f0956406c3cb85772042033c3128845110a170477b4385801e405a153ca172aa1003e049800e841301042bd84bd091107be13c9120822f00fc143825d06360f22007d0410f1a003a06fc4e10c51027e37185091819003e08b816903de0e14ada908d205a099c84484ff04f600d4020800f094a01842bd84890d5e082442192fc801f011c01a827b09fe003c4d981ed073e1ca403680ad0a3611bc92a8495244a25ec474925f2642175c2ec85db01be027c15395a4892b09ec50a954725f9003e0f6806d08de25648fb800f2642174c2ed809906fe534c7ff43c981aa00a495a4385a0e20e0e12e86dd273d07be0b481ef2b6a01048318729211a40b413e8383094a2ab4844857b109213fc24489910d5e4b5a1c1d06304fa05a428d846f0706422409d884909fe56a4a63908b1ffe14cc0c885f3288e3384923895b25ca19721c1c16904cf12f455641ef822e05a40f7803f20c6146c2379071211a422427f827d298e212409d8fff2b52422c29981910be6511c923865d0b0a099c4d99255094a1b742bd848884cf13fc39489a70e7d07be83886dd16f1045e04990410126045c23c81692b6a07bc133825d2721099e9e69089211a00dc254825d0f2e4e7c84886af08fe48dcadd41ef82b2067618d8287007e097495a80290339045e0b4811703de024c133418d84f213d4394806d006e0632133c555205907be049906302d2045c0f7878d211204ecac1803f0e5200dc25484790a3611bc3ab806f211a143413e8849298e56a44a18fff04ba422c35781910be614cc1139447005a1aac27841efa0c6422409d958308f2146c237806f0512423428688492b52422c29994c724f23ffa08bc093022d06361c0932112b623c44d4897d26fa07bc23f4117822e11e4ada4117822e1e349e6411784ce418c0b4818d15fe0634831872900da146c237806f211a3d647aa8fff0702045c84585330bce142c2bb94fd24e221bc5aa4267a0c609f413341178bc245dc08b426789fa12a4394803702d2146c2378f591eaa418c12e818d1ffe2bfca5d85e1211614cc133829b17d6556caac4267870213f41338a152aa24bf20c6cf551eb200fc0518b0b029e06342bb85ff01aa135418b949529990c1e4d291f483e313dc85489c7262907be35d86b524a1072e0f6806d11d505a63348fe50066011c80b80f91eaa3d5c7a98f591662146c4f1878d211a384c83884a9279a05a435786cb0db611fc5fc89ad134a26bc54d89f11362241424a925500ca1bac2c281cb025204ac0de81bf1ffe1e5c494822d2122422c3e588852a5e23042c3881b107e539a0e5c4a9006611fc4d289b124aa161428d84950dd61bb407c8047135e241403289ab123648447ab8f5303f20b2c0e5908b0cf64cac0b281911ffe026c4a580b7017217942f187e11375072e07c80330952146c23f89a5136207bc92a8585135625147ac8f5517f21c7c23794bd1ffe) (ReplayFast.packedGroup 6 0x9ec86d4c958aea49c2642c4d917d311c497492768e63136c3984b298a9a152c09249af8caa195c2f889e890ab4e944a9485186d652223cfc23b135d1116428879f10a90e6e1b7839a88831114196844093070d5c4c19354962b1f545f493a696272c4c6558c850c7e2c52589cb13192a18dc5944dbf9b7e39bc6e0863f1cf936fe73a8dbf0c6a372273ac6370c7639d2795d069204e09ec81d4f27a0d24ea482648c18a0e23025e2c69d1789265645989949223142c4884f1989fe56ea76bc6db274131462378c509da713e49154e9b89f253ca37ec2570df938f627b93149c1f073ca6e45d9a91a17626bac46f23ed28ce1398a3286231f8418845df8826177a3bdc5030ef5356e02990ee949313ec5244d2f8bfe3e2a695c05b1f693396036914c83f700e40fd48f380da23ca670c06d22011d8628f87609903147ca0a4c2d905613c2344c689272515c62b88c6e981b0104082857b21692fce31b906697bb136432a4bcd8a6a0aec15e9190978b11748f24bab8e3e4a3a5b5c46f2a192d56259939a966318cc89e47318e6249da585c4ad29b5250e29589428da31b442b44add8a02250a552c843109241b2535c2fd06d62a9250bcbab07fd283626c84d527564e749ec49f1a9c2089a4f4c76d085622824f1c7eb258a1b9a4ddc41d085207a24d7c4292831265645588b11da5264617283711f11252e83b904f050240a24a2c4fb22d1250e25c94309267114c0f5419d8bee0672488c869241924162ce85ca91d749340aa84d3269e48b2353c6a7093d232e98593689183160495e483da8ba064412d8051298a2faa3e4c71f09fe530a3bdc52728051dc60c0938e8ea70fdc4404721a7e6004458c471d83221962376c2730ee11bae06d941127d50c461ad80b306211ad63fe86a514191aae6958d2f0d5635541d18d568d570ed41d48d5a81cf0394073807c8ce741947ef81331ff119a63348e0305a2383a334c2d505b638da2fcd229085201f22efc82107151766298948e81db153c07680aa801324cc4b080088baf17fc7d742f5883620d2145c05b0e6a17fc3e187b705fe0bf422a86ab050e055c43b83fa8513010c12e85d684db137c914418d80a614c424f405b831a016c7a580370c86022478e8f670bfe0bf41368f4f008e0a2479985df051509b602d8f4b1ece022478e864306820cdc1a283432b1a01b427a846d0bfe014c9fa91bd16d63d8414d8f6b2b021bac394897d1452319c3c88f6e831b17fc0448f1d0c8609b47b092fb1ed6145479186ed1e4e3d9c3348f4506820cdc1a283432b1a016c7a584ad1e3211b417a82fd031a0a24799426d8bfe3c8c17e84d304da19847ad426d8bfe022478e86eb0a263c8c3768f271ece190c3348f4506820cdc1a283432b1a016c7a58037095a3c6427a846d05ea0bf408284d31eb604d49c1826d0aa605945f98a6b007e3dac0c68f3289a70554082920e84db1bb4793838100da11b409a9383217a154c49784d3020a1ca45f98f6b00222daa02dc05b01123d9c79185ff0f860d0c1a083370f920d1417e8303278e01047ad8f1d0c8613dc35a86690bb23d3cac68f452b0e07b4237851100da1bb479385db070219cc2fc871d21ea09b238ec06f0e3a1ca48f785351ed519ce036944d25f60a6c3398f6a8ddb0bfc181817d028e047a334c1530dd9016e7b386430112016a321c0951e79016e78e805b0bb2010c799405b8bfe00cc1a08337068a0d0cac682ff05fa0a2c0c786431e4e3d1418483810bbe011c02d8f4f09623a6a2efc6431e8a0c2417f82fd06820cdc1a283432b1a063c7938381179a561c0e5877b1ed50a2e1a08337068a0d0cac681ed00da17fc17f83031eb613dc14586690cba05f47b0958714d6294409385130dd63dac7a784e10e5211bcad78bea85173d6c27b8341066e0d141a1958d00da17fc17f82fd1e4e176c099872108aa0a2c1fd85df0ef620dc7b78f6b0cda1454394860f13be25ec7c7846f02ca29447a747219eb63c9c09980ad05fe0bf47a281612b451bb617f82fd08aa0a2c1fc46438516190a334c5f305fe0c0c33446eb86860d0419b834505fe17542f08f5b226e563a144c28904ba1b5c00b46e390ea1c9a35dc28d0c851ad60378301060611cca1c418f8296063a355c2ff05fa115414383f88bb3176479945df85fe0bf414585de8cd30604093465d85fe0c0c0be8149023d190e17f82fd10ea055c200463d8ea61b9a2ffc0931e5917f60f6820b8072082a2ecc2890bb1177e43583fa8bb30c0417e86e30455175e18082fd2521155612e82288707142425894a2863312b42558faa84b717cca2c42559aea0eb46ad418f8bda51a2083d5b32051001e049800f20fa001c0c78106845b014c298948d04aa096c2aa418f8082014c29884730e3e01bc9498c9127e615ec25784f32112422c244943b093e147c35786a70b0a08b47ff80a3005e090c36e8383205a063c831422d8cca05aca718643001650344f5419d81460e4ca69418f985a21241428bdc820f001c838846d070a3d540298531291a1c7c95990ef096e422c37f943b0a3e16142cd822d1ffe06740c7810704c22064844831920c611443904319a0e211b41c2813b109256a4820422d845a538a0c7c5770a6212dca1d85950b36014c87786f70dfe4acc8388f55291a1cd40a78b0b24f65334465818f020e)))) (q (q (ReplayFast.packedGroup 6 0x16bc6c98635070e362c08280ad27c622a49db8a5f1982158430088dd1b4d1a7e3798d95170a01c42e28d6515ce2b941c38d8b0b5e364c2e08d9b020a0304056834703e64f8c7ba88a900a24df468580e1082e18dc4ee8a63276e36a44648da70fb21804927445f970a1bcc03882cb1b2a0e1c1b682fd285a0c9c4bb81f90f5e1f343f487f30b82042c22581d308be16bc9929569045e0bbc5688dbf1b4e342c6c98d3b1b42366c6b28737103e105c1d886010d3e214a6dfcd6d1a2a34946888d1d076222dc8364ad19b0e362c68c8d8d116e4a3a55ecad115ca2ad467a8abc970b282c541c1d92905282e6ca8a0b018636044664a0b86da042c1b683270fe61ebca168d9505fa112c0e981d92ad20bbc541487d825249240fb46f385de04a40388d950de61c3c3cb8925150621f45c2810502520bbc6ca86f300e21c3c3cb8925150621f43c682e9070e4f8c21081070c4a32343f7887917d617ac32c85af14164b649828dbf200604b480d5305a79609f4096900c970b17049244a83919a047c8f4942c90fb0db46ca8797124a2e143cc80710e1e1e043c686f305de162c0fb844b018e221c93892ed094a21f4836906520d2418c8358f2b193121f6541813510f94bb60f98226970b04a43d78327119a0d3c1a58f5d2b1e04d47a44a7789ae139c31146f3825201c46ca838706da0bf412e8851285a45c42e087af0c4a4c1412c44e5820a07da185c0c10215041e2e08071820e0c2c0388acd05e2018455a4071820e0c2c27684dd09ca36541c382ef05d24e0c0ef845f0c46150c0388c09170a1bcc976407180e2418c836866d20c901c6038858b020a29da9c8c2311ad933d611895ad06ca1f4c67a4107820e4e0a3c2c7850f221e6c994538385d21e643c6878126534c548de931d01264c548468007211d4c7680f800f20294c569208e9d8112021480b408d811a4102083c36d020e4b9a72bc0891f7d36063cb892494171e6495e43219a4a01846c141078fde1fa43f981071416031c17780c3070e122419082f11b2a1e5c3c68925119a04142c593a095ff233409281d327224df2505c2f105d20bbc6ca838706da50b498a93290cb647a408f810b03be117c0fb931d14164e0c9e693c50f1a4b5a505d06d0ce64f143c690690e6e018469246739afa360445b8d8283ef29dc339410786da4e7c3f9838727ae17ec3f487ef0f661f3417882e905de365405680c3064249eca04862503be239449293e3068e10840fb93a10f321e0438d8aff0e0211cc8de8f751d3a126472b8107141612b404490cc9417494c04684ad20ee404c7fd8a0b20e9041e25681069caf395c79583af078e3a9a9d0d3a1278a041c9e68f2a89b7136caaf53cd849211ec9d44107820e41da9e2c0611a214ea66998d5f0762363257fcaff20c5396631f93f09caf36ec72b8e6327ca39629d0d3831e5634c29cfd3152492077c085539da73e0ec46b28d41273a34529cfcd111a5234ec9cec231251d47568ea8b9f20d14756423884523a935e66bc8d830c0235f29c8c4e129294e0e6c18d5d076234c29bec41f032d307632b8d0520cd2ab60d78485155a135426c8c1c80b32fac24d8058a6df154441a87caa6b3200c2108886a6570994976532983a6483a98ecd631a72352c124826520754c560ec810aa3db22dc8f652b3883a20141238886832f4acc0cb5305883e112c466858aa5fb018469152f986da0764061810aa5db0ebc81d52e98f5e4b9e0828326a5cb06cc89252d9a00a04b480e52d7a0ee417c13e903c811b40340468fbe94ef29dc7ea81351fcd4b369668d151a4a0ec468852cd8cae13246df83c7075e386a962c6571a0a34ec6b283b120cd4af6a3d9062a5770c9c3da80aaa56b35846b288b11ad14ace97c811e941f283c124cda31ac60ec469c424384860922950c3b11e554a4e3c79238a523181c3028c70849309247ba528fab5a1f3c9474d9586da106c6ca84610f2e4f8a947d30510154a1e7988f69000e3db292fcf311eba04ec7a44d95820a497a687c0871f7134166828d0f1b2218fc6cf4d0f8c7618dc6ca4d059a0e341431a8d0ea4f301449ea527180a20ad403d4c479052311a92fc36d08360c9c3d88396a4b341540478fcaa4a3413c0438fc4a4974efc82752458a8648e2919d0570506426a916cd371a7a1804699522b8b5e127c2ce520f86da042a7bac0c71ee908e611e8238a41b20840dd88f70bbe0a7c9b751ff89f253028fbd24903c547d64e48e3ca3df210c59651778cce4c2251bc597146e52d40c59176a3cb22143318eeca377014c29293c5237945de250923122d34c942c4514d92b218ac14f800d25b144de10a8850847308e401751019056227a87ac46d09f64a1a877c23b058d21a691982ac8d2f1a5c43486249d3b19ec2f38597146e52d474e8055259942f644b84290cb1083626d9328840f186c1f788808007083400182069f6b1a649fb4a0b8702540c0f68a0b26f53ebe39492a08d531aa40fb4f8faa82286a7c5c52b17d53d5e1b3949e8f7f1ec43df86e699670394327819a973714ac5cd8ccc8f4b1e9485d485d868e0ce413141198b2e14b4082868729fa12dc95981192856173c2be86f710321f2c91885f12a7d1d1e42e874710de32ca7a9c525096a2eea797c41f08c539d634385f32a9127ce89e89f325a5372625c93de9957) (q (ReplayFast.packedGroup 6 0x180453189fb036619d2425c80b139e28ec6b388f728e512666d48d8f1ad236ac4058601103e28f4510884b0e6a0a520b7c3870c4a44b468285af093208c4507863b1b52363c6b487f910160d9430082f914764a9c0b781732245283e1c38d031a163404300880b08f6290c51e8a0519824fbc2ae80ad0f5250b40fc86c28933349c31d8cf8843b0e1c6ca807126b2041c202841f14163074541824911fe11341b692e11a3e238c6968a0f089e041482e942d064e087410882150f6a34fc24c8ab49a7f0b5468a44999a0a12642d7871a956b0b5469389cf1a4512663168d050b3a0b542398499156a00ba696cd871b3636746cf87dd1016434451d8d0511ee16bc9ae8d7d0eb2366438480611a390e3e6c5838f1a3134a66d5912d1b3a273c6d348e386da01c44714d1f9a8a33f46a08d531aa2352c6a487dd0c7622b4a3989cf14c2353c4ed84170b62351a47fc07121590e3e40f82f90ff208c41b281ab147606ec47b92a728e64d740b7817322320a7c1c74249983a2a0c5058107083e11349ac80711b2a092469488ff215a0e1c9d487dd257618946df8d1f0c02415268fcd671b5644b469e89cf04ca369c8cb85b10cad23fe6ca844d14163074541807126b234a495d82d111fd273e45889ce91ff09241c38d9514163074541807126b2113469493a90fba041c20f840519f6347c96288ff215a34da47fcd3d1a7e22ac31d88fe9a530e1c82692d925ca34f46998d3f1a5a34a469d881f115641b49068a4d24124b32972d2e90f1242b497252e9a09a2c1c83452e5a09a41b41688d531a9e22c46a452d986da238e3f4832711c6497608284669a3f34a416a87171a21092660e8a83141611349ac80711b2a0924826925d0e1a352c69c82cd0e2e347a92ed04d070e0db492e8d4b05a234e292ed42f0436497458386d720d1497669e8d331a7e34b46948d3b1a221f64455920d147606aa124cc1d1506282c6ca836d04921fcc193810506da50bc10d807108ce205c038846703f20e1c6ca8a0b183a2a0c9d48107083e10142269359251e4972962cd651b4e0ec469d525d91524aec92e92c51b4e349492c8d3ca58b22a49ce92c519f634fc31d92cd91ca34da962c3b1059a345295dcd411aa20ec4694525d91fe49746a083b11aa14a3e3e987d91b4d497647f925d1aca0ec46d3525d9016496451d8d151a4e23dc9db48ff9a7a34fc69d88ff28e549661669390a4930d949e951ed916e22b46d451dfa0c612ac8dc512d9b3a343431d8daaa21b363c6c2847b1b4936fe6b08dbf1b39438668580751a9d3076083841f1b2a307426c92f902451926834864920b142ce831904d012e42ca60ed2f9183943762ac8efc983b041c20f844d00e2365408f8123003a13840418c1d215a4912868cd9b1ac2367c4e7c80b139e4eda60ecd95020e107c091836d119a0c9c3f485ed12ee2b0450593590b5e042c20f81df089e30746829093213e211c6d38ae51b39282e0388a0b215b077ca8440df89aa037a505c129020e107c0388d95070e282c23390ad119a162c46e86249df33be430186051dfd3be677c86071e1d42ee0d381bf1bc2181c6f550b3a09a418c04790baa15b282c9074f8ba4b242225c2c12924922b040fb4a0b820e107c22680711b2a04145054af3970a3e2c8598af3215a023c88650b3a1a2023c83150ad95e604c404791409f17413487e813122592e165c28f8b011e413409e813521b93e2e57990ad026642ca5c2d063027a04d48704a0b8252492443e811f0246007427091df170a3e2c0438a0b027a3eda7c5d04d027a3f725c2d055010e02547e58f8b2111282e04380951f863e2c83147859c4e181c71846f389aa136432c44c98992419a286d06d20ce199c831410786da01c4083444d80e20db420e810788c24ba4443407f857e4974160407185d201c41a3878480e301fc26c80710b5e041c26a8d95170a282c507850d08be19542e286f305fa4d64226450d80fe143426a82e92451143603885c50b5e041c03f84d909aa2e1450586f31b2a0bf4286805126b2194c892844d9a0a113460e512583a6107c0cd450d80e22e14083807f070e12fc25e850d12ee364e08293148a1b18943c6850c9b0310741228886941f0db406092ba924b1ed4193445f83a64df203fc2f105d20bbc1b6807f22e21f349a79451285e117c5c28a0b0de601c41658d95070e1e5c2e08625124a16bc08293e30842307450793a9259a364c6c08d611b7f0ec469b4d939b4e34f46a881ff2721360632b8d05258a18048f64ae5916236aa568cd9b1b3a2af64558d9e8d3f2afc1188ab680ff3604572845f00e216bc2e0869f101207e45c28a0b0de60b2c6ca838705fa097456884bf096e01fc1748abd1eea07cc9ac8d050cae113680190451eca0e0422692b5213d2b961788ae505de2f62572c70f00e11e1622f81050f0a4f8a568cab715a62b443e992b31ada08cc5714ad1957e2adc67a8ad28d3f117c5c28a0b0de601c46ca83870b8216bc08285c51b161a7c9ac8ad10fb2369c57288dd27c52b966cd8d931b5218d46b2841f1a16307432b92e495a32e1437980710b8a17046cd85af1b261a7c9ac8da90c6a36546b283871b1604140568a0b15a2107c6858c1d0cae038420b9125249e27743388a63276d2b463798d95170a01c42e28d650d3e4d646d485c11b36) (ReplayFast.packedGroup 6 0x16dc26d844d07a20db417e810b0b82030418d831f0b8616ac348868f041e090c234834b08421be438d86f50f391be65fc936e84870bf41b680710356077c1f483e70b6e170408580c106362de42e185ab0d222a1c33d83d1041e0c7c26d844d088e1c6caa19353110e090c37c84e726dd083e1788b4c835701c41f383d107d20db417e8625269a032408585670b7611540e98449251a02ac505820f043208fc0d5888704833d0404a80871eb256c479041ab869e06ac12086ad275d282e1f28bd908aa0f9c1f48a0b0c4e54d426a8a0f80fa48e2505c4e100fa2eec91c40ed81da02ac2a685c690973cc47a080971eb11136226807107d20f94a21884b08aa074c22488871e8202540438f591e421de41608bea90970db403883e907ca510c3c687890f1611a420f841d109511363c6844c939f0d3ca4a49b780a2125a4c6c8b712730b6c82e4925a13204cc7f74497868e0d3c24b487d89ae13a43aa449780de209c914444d80e20f941f4944306da0d1c3c4846903a605cc1d7c05100f9022e0458fca84af077c472846882e71e2c91c41079b4636243008d9680e30db40388107068e11840b9810504ae50b2120c4dd09ae08e20d5c4ef09d208e20b9c36d00e2041c1a38461139e0db40388107068e1184505836d00e2041c1a3846103b2077c1c3862502e6118c45481d3034636540d583af04823afc7638dd71c36180c9248a3b148a495c4fd84170cea19e431d8496848305cc1b68071020e0d1c23188a908c2074c0ef81a31b2a181c1208ebd1baa234c2268ec8848305cc303836d00e2041c1a38463115211840e981df034636541208e171b5e11344698e1c889b207431d8419136d0906303836d00e2041c1a38463115211840e981df034608bc6ca844d10fa302c604905505b60b547248e8525c2234c959824504823ae47608ebb1eea0acc20c832714761ed495188f7170a1bc4a39848d0c7e1674759487d9b2a01c41b68107068e118c23081a303be074c303844d1152492451d8a4524ae27ec20b86790cea18ec1b68071020e0d1c2318d95092f14e44698ea90b5e3ada226c8a91ba6492452289fb0cf219d429c8dcd11a6376431a85af1ba10ebe0d5836d00e2041c1a3846103be05cc23188a903a60ebc30387d90766207c42a904d14a6293452c8a5724e606ec49c89fb089a0c9c3f9838d10fa125c6d982b31bd121f6038817306da041c1a3846103a6077c23188d310fa37cc480c10d26c90e36208838c892f068c04a8678889b068c0568144875f0be41b68071020e0d1c23188a908c2074c0ef822f075e3c447188deb082204141b287f906da0c9c3f98f0f056628ec95380e11e0a01842d78eea875f05cc0d5860306da01c4083834708c622a423081d303460ebc6f88db90fa6492452289fb089a19e429c8ddd11a637d431a85af1bcd0ebe0b981ab00e20db4083834708c204146ca807106da041c1a3846103a607640ef83870c4a118c43e8603023e048c560801d09c2136403e90931f1618ec31b85430b5e234c78641ab82e60db40388107068e118c454846103a6077c6ca838703563bf47808eaf1bca38a40878497075e39ac9708eff056628ec47b804b11a63c0a24bc8a911a63c0c0258a6526c906ae1b68071020e0d1c23081d903be0e1c312817308c622a40e98d950356389c77d8de11d561f3c208810f0766207c4a9904d130e263416d927314b2399c159885525c23be20d5c17306da01c4083834708c622a423081d903a636541c386050356378c7568411021e0ecc40f8953226a26344668a59064e1f3442a41ab82e618141b68071020e0d1c23188a908c2074c6ca83870f9e125c3e786051152074c0d58a3b147a23dc51088551b9e234c75888e38c761064a39485587661a1224bcdb11c2a104408783b3103e2154342417386da01c4083834708c622a423081d903a6077c6ca838711c6283c0b98d5f1a06361c6c58d190f9e06ac51d88f70096234c6c7417386da01c4083834708c207640ef8a0f11c6118c0e9822f1b2a234c0b9444d901608764fc867482e720dc94788a902e633fc6b48d611aca10642264173906e4a3c0d1838706da0be440f89011a0e366c6cf8d1d08221fe41b281ab14764a8c0dd88f7254e223c0b98d0526ca36fc970821d124a12348cd8d99092e01846be49259a0a18b41b6859d020a2492480c6011506342c6d4863b1202012a541c601106e4a3c4058a4513f619d433c8d050a722a0c2d78d849507341431d85af1a01283e471836d00e2041c1a3846103b2074c0ef84631b2a0e1c46e8d671b1a4a3c4698d2894171fa497349cf820a25da47fc9f90ced212e5f5923880272b7c009802e89332b34567802e82df137ca1a4107820e23740b74249a01e025480b416f80e2041c92e8976820f30745418a0b020e107c9ac8d95070e0db412492e111fe238c0b7821c889b18ec425421d9ac634246d28d891b42365c31d928f139d05be47188ff183a2a0c5058107083e4d646ca8387043a05bc95a8d2923da2af46cd438f9b0e22dc6c5416f870e282c60e8a8311c605bc10ec7d10fba362a0b7c3871b2a01c49ac8107080a107c5058c1d1506092447f844d06da4b8468f88e31a5a0874233816f042a1e2414c416f870e05bc24c838f1096342a1c7c387141e357c1c78d8c941f212c6b28da70096))) (q (q (ReplayFast.packedGroup 6 0x106616d82d107130e2445b91ed1a46353c11d93588713369c6928d51116208ec9ac8daa86634174851827720950cb61f383e50fea18b4682888b11464d6415d87c124722e9c2c1423faaf234dc69c8d3d1a6234ec45b853911fe4dca10cc1a3047e1814196822f043237047248e6f1cf2043c20882f9103e1ffc070838d130e262c48a894106ca05dc7018075047638da10cc6050fea0cc45d382190b061f042a588a30a4e195210cc2390cae086460a4239a0ba210c82c421996261fd416d8331174e160c23a854d0666086411c43339b6638ac31f8e3286630d3c91c8b270f390cb63fa88870f7a160c5d382c5a9de3d6211fc2fd047e39ec7878deb1e0a3c443e882c526b2221c32b8f150c7e3d92162c1f9069e08bc1628d6d044a38c2162c2db05a238c411d8e96847f0b1411f8133124a3f74792866d010e221c7f292791f6d0b1619682c50822106420a8ea71d8e3ad47618ecb1d1242bc9ac92b3147608ec76292a31c3612448cd42c586660cb46f68df11bba375c6f390af081e28ec6e592a325660b146f7423f85fa125c6f68df11b8e37746eb8de7047e261c9b28953071237d440d826511421db46e5423fa4e6276c857937306620d943318db90b2208fc2488dee892f0bf424b8ea71d8e3ad476180e10c6e05e449f927313b642bc9af83650922386c11f8ec4892f09647398f0b1e0e125c4c3898b24e6250485793730662198c0bc4497871a4d941c4881b1e1a0994450876d1d290966070863704b10e3e31b810f0822038412cc179127e24f44ed89850b1a1e9c1c6423d80e2009406481ab06da41547ae810b03a6112455e41079a0635e2012c259020e00941c780c7047a12242268aff092e413c04b9070892f4c5457f807884b3041c012838f018e01c41f38259047a122418d844d07d2404c24b9017095a35fc77086071ddd041e082838e804b0e3c0638071047a122418d844d020e00940828497a03a404c121c6b9201500962268071071e0c6c11e80c709120f941f38107136e09641e883e906da068c24b80250d320db403883e907a20f9c1f2844d047a0e3c18d80c70912096408389b70346125c01282fd01821be42e18799034611a4210841d048640a47fd907720f6413c0978281108634f2121c1a304861a2409790050d723fca344d10d0d1234c423d8d328d13347c16887371a9e22ac8514243a0b21ae48124025834613b485d87950f3211a44a5841d004a1c5c121449785fa0db403883d107ce031c06086f9083e117c2958887224a282c0288469092e135c34449b79ed23cd435c8f4c820f0e3c063807107ce0964060844d07a20fa41b682fd020e077c3418699136e342420f879908d134264668d09200a40244218ded034e368a684c12f1b4634240b58c15a136210c84f49b7a03a3cc481086f9108644947f88ded1b46043c7614259847a0e3c0638071063603040d5844d07ca0f9c1e8836d05fa352c08290191abe3d7412c86f9919a56dc22f8c1509c2139c4db42599eba400412c912508be49fc9ef852700a2135c24b42599eba34fc6948683212605ac6e18ddb0df2018482a8db5088e09626afd089012640626a5c23d071e031c2448071063606ac2268d49a12a41cc35c902e871f0db41c7810a9a7f06cc0df8d089a53365c0d38de89a3f0b447498e8d1aa2372c23d81a720252ad655a92c71fad2ad609c812f1fa90e3e55a823d089a01c41f283e707d20db417e81df08aa112468f838f1a5134b60998ff69a5313b408387370dea34a48278fdd1e8215647718225170934a613b82db05a23f6c81e958d09de156411d8e928deb49bc14086f49a3f01c422481d308aa06ac68ccacd20a92ad60d5844d00e20f941f383e9241e077c22a838f156a13b484a4ab5889211541f383e91569340e68186070c063baa681cee30c0a3b7a55acf69212a41dc7f59059110e156416d82d109de08ec55a8d4499ff28ec0dd85de804b35e423d8024983b077c9074c09947a20424fcd37313f219e21c7c23d06da12242418011018e1354280810b2472074c03e40259b1a357c6c5838f004a51849b94b8580c213ba5bcc45502151ea65218a3d140a330436187a90ab92d3640f838d274a2152271c4e109c64dba11ec23d097e2bfe038845506da042c060844707ce0f4417e93151416221c79880931eb1282e1a78aff141649c2532d09504f6410a505c45f033614cc4e7423d941606ac226807107ca0f9c1f4836d05fa29940e98449047a2b367ae8abd910e2a1e04380951f9649e4844423d8b8213b416d84ef150e08f255acab51d2e180c7494ab58c0e18147484a87897a12fc1128a83a47201e47a6423d84c612fc11d823d00f648e2532ca0b0b8206ac03883e507ce0fa452c84ed05b61c642774a5981224062505c5c1035611340388a0b20aa29641b6810b0636409252cc07107ce0f941f4926d09d9282e226807106da0bf422b84bf14ae12f45054a5780f248e2505cf9d235e4ec45e6879c820f3be408344eda45a282c2768e7a9417181c3028e6689df282c27786050c023462505ce291c62180c6924785916e22b474146f9a12a0a0481746f584ee408a277c7851a3913b63018e6a89b713bca14402f89da139c0174243a4de0b4416d894b1c22383423d8e0a841f51f480540ab8bda17a405541ab80e20fa41f381ab03be) (ReplayFast.packedGroup 6 0x3492120c3050d5e090416d8fdd20aa0cb436e904e848313b469b8d3b088e34f2110d4572506115c224845507ca0f9c1e883e90442090482e909905b613b2120c2fd04820b6c2768acc84833d047ee905502663fdc08f8ac1024602a482b85f70bea198c370904f04724372110c4ef1a31084e012836d020a4a0c110945700e2115c22481d308aa068c01780590a961fcc1f283e707a20fa41cf82fd0b762cd41098241071e0c2c087825906662d3c26c812301da3fdc79483890cd10c2e6d98db9061636da199c39f082209647158b4f1c62038440f838d131625040bc862d06662c3c3b1888a84b3104412c8e2f061638b2223c8b721310e3e223838f06ca113426d8dc7021e125a26dc81f116e1f3c6e08811222e0e32226c2db1e823f7482a81331fee2ca409185830bee1b421c7c38f05b641540308ee90c0a3bca1c7ce791ce20e3c6e24447a0ba249416d8497088e39e4738844d1b89111e1b28446892f39ec739844d1b8d111e40f87cf101a28ec51e81bb14420e3442a86051b810906120844705b6018472244479c2e386470d830b916e181484c4241a0ba09040308e171c3222dc70d42419d463a9445b8ea68427084c6868d0b1a0e33e44c68cfa8427084c6988d170ce624e2109c32125fa084c68d8d91131a34d2109c7cf00c2347429c88b70c6e23fc405402f80b2152c01287f300e20f9c1e883e906da18949a680c90426088408585bb08aa074c224928d01da090401780df061509062239535048111362088258888f13845dd82418482221c02892388617189c26e9274835f413c13b903c81bf11d423884d70c4e160a063c22104261fcc17e927509b600bc060c8351645016601287110b8206bc1b6807107d2077c2db88e50f7a307406380df063603041e880250e8a1fcc17e830b08d225941a3841f0d521b1c38185ab26de138c02c802e8617307406f81df035e0db403883e701820f4417e84470f26221c5059314835f0db403881df0b6e239460e80c70636009406f874b0fe60d2c3dd84690b8212142b140df83be0db408580c700e20f9c1b681df0636030406f830b0a9a0f4417e81af0df211320d7c36d0b82077c472834b069e06bc23440df86da077c47287bd0b6e01c41f383d107d2037c60e927b0cf61a3c8928496889b1134998820f025e3fcc13d900488bf1e6498a41af80e2111c2d580c707ce077c2db88e50636030401287f307a24d6444387bb0f02158c556923f035e4a1c22f45638f1a1b9a1c5c79915fd0c2e47281df06da1ef42a6807107ce0c2c689838b0b82350a1c5c07107d20f9c6a883d11a82207c2a58d4f0f9e077c472839f06da24f451d8a3d037628842b182cb08d21014210838b1aa609dc455884c8ac7077c2db807107ce35142a58d4f07d235443e7893d147a28846608a43255628ec92b83650ff20f446a0881f05f2239401287f3073e0db434c825303f2042c2d580ad1a8e151451785630d4611e425486e70b1e1cd467e884d0f4e22ac6a9469987d20f9c6a8822f04664d646a68d53100a22ac443844720b90c2e2a681df0a9601c41f383d107d20e7c1b682d10d32369c6b28d23081e099493482311312259c156807321c20c2c22f46998a9a01c41f483d107ce152c2db8869111a17041cf88270d32018451d8d831aba06ec934488d90d201c41f483e70a9a0f44012839f1a4a34546938265115622343ac87031a4121a603883e907ce15341b683d111ca0b441cf93590b561e9c11785c110d2349468a8cf9081e099493480751312259c15648698ff20d9403082d11aba34046bd82f9081e099403a80e110d1209e4138d671b1a36ac132928f19fe24f2413c7cf115635a449e911724d1153603883e707ca15349e285c11a611ef620e82e908d1153603883e507d2153470385c100c239822a6c54b00e20f942a68e050a9601c41f285c100c2397a2a6c07107ca0f442a68df900c21704722454d904e1f6430388e500e20f941e8839f06da207c46789b71c1222ac3de9363149a06ec47b854c936f077c1cf85ab0f4e25947008dad05d203840878411071a37dc4c581a700ea25040bb48cf903e1f64038839f119e0e344c39273127b0d9440848cf80e20f941cf89b7119e24f24dbc8e500e20f941b687a700c217046dd493d8b82018473148cf903e22ac4679362904f23940ef85b70a9601c41f283d1073e37fc7348e4706ca207c4db8e6d115624f44139365025e4082413c827130d26de2db807107a20f9472382f90a9639a43fc88e5073e0db49ac85ab0f4e08bc7328dbd08220e3407094b8927b16dc03883d107ca391c2a58e690f9e2154467ca53104f49cc34c47bd9bf22d346d647a78842077c32788a3224a0674085469986ca204a344c265081e0e2a2a6d365276e043431691248a971c34012449797d64c52226ca65205d0e2620e8d81104d0cc621088cf08d10cb601d8a490ab255120b4d01302d23f8211fcab520023f9c0959018847b42242569072843314cc1d741ab9ff641cc0998fe0804b00942de8025019201c41b68b79004a4d3406481ab089a01c41f283e707a20fa41cf836d047a042c2db85bb0b4a068c0e9844908ae086411f832d06620e246cb8d9d1b361cdc4558d9f26b2426c24b82450eda106698b82c2871319cc20c806107120a6c82b8497a89a48e49ef852717b9)) (q (ReplayFast.packedGroup 6 0x2dbe4348b4d9d52240c74747a3859a524a2c6c36711620374a4f891f124e495c523858d0f4620320a0d479028224dc4c54b358ffe0cd44ee859082f3043c0bc4b29a4b6020a58ec35b29212c5605a80b1150904ae7f0901302563fea589c7fd1625087610e880c962708dc02c4b03924e4faa57fc7d517191a6645b86050d312b3606d941095834d9c98c80fa957b0da41f2846281fb03f40124ab5900a091c1a94aad917a0b7c77a87171c492a1e09c813b1fbd1e862e885c9102a5412362c4b90a024e4a360c6c10f421b1251cc29d0546468237ac6f5208e28e48194a658e2e173a52cc4e127f1292e0c48a4a949b21ac18d828d282d185611d861490770a3441d4a278bd62094314405b820a15ec02d49338ae65462439d191264a24ca2b3d3af10e6159ca1e4a0b900e201424d457f98de439224fc5070bd217ac63784830afe127a4e1c6930bce28da356c6e91ab5127e27084eb17f21bdc356801f093d26de7898f1511723b524d5c0b5055526364c68e53115639424c6c8b3115e3a024c4d56f019d25a6182800292cf217c146887c92730d7458a485790ae218c591492589d2139c41a8c45164622ac3f48c3a90bf217c4388b2292371754421921c91ff270462548d98fde0c9a05ec09b0bb615648d589a51356484448d92210179233e11b875914692236061942c81d303a491541798822254c0bc8941131521a611882d304a52156a8e817d003a01ea427c5010905209e1719228901713fc421952d23dd1f1e02393068f77154c60847b7850241323d3c81f07191d8e1b8874b8476098a32dc2490126414a107c20f201915be36e84bd0cb50296052803f02b20c6c2b780d48e8b17e416046f98df235cc6bb88b11ae11be637c8da9116a366a37cc8b3117a367a370c5f903351b4627b8b6f0a7518be317853a8d8f1c8c13e8b028d53140425d8486814f029cab846a39a22017466b469986ce1f3ca31467383524d42334c7d31cb22ce4406465186c61f4c0d6933725620792321c31b007e53c230fc7d30a8a289a30ac42929a117fe3ed83b9061917de1b787e901ae51422fac31125624d222f6c5f10ca515360e3840d116a03ec44788f7123d152e1fa92c2820300941b98101066113be46483e908c513763f4945289b704741ca44978fd20dbc8a740f381e64ee21c5c3e911b2118a1a2c2030fba0c443618a0512e10c661f192f08603145c28a8fd0851701b4394851b13850a2638f8523138509661428b0a848309ec585405b897a24aa018c1d700f9005e00b8f3d00621cd402d878b1ea900c6120834306820cdc1a28f6704ee563200bc79904b2005c79982411a5609ec79b4017848209c418082fd0f021e5c3c6828904ba34ac111801700621abc1c28f5505163dac7a58f6f1e8a12b423f88452a99096639a805b1ea909061c58799071609043c68d2a84830c647a7838b0f2e1cd43db87c304820e7c43c825909ba0bfc17e91bd05d20b8c72542418632136c2ff84dd071609643cb873504823e647c991bd08aa0b8c2a542418632125c26d85150482129412c84ef1f5246f40c6829b1f361ba4a0e44ef86320e2c12c84db0bfe1e5c39a84550a960b8c8de8f4e8633090425584da84830e2c24b82590f320d043e182410f2e228418c84ef1ea9152e3e187b705fe0bf41fd83f902ae21da277c4ef1e9d0c6618c838b04b20d043e182410f2e228417f82fd096246f40c682e705d20b8c38287031bfa391471f8e4d1cc6397c72e8201074222cc47d44ef9ede11bc64c8f5b0a2a17fc1a18341066e0d140c784ed1ec2563c2f0866700d647fa276c5330d02062458e431989ba0e2c3cc849709da0c647a584a929b63cca18ccfb11f563e6418c94da89db13741c582590f321e5c39a806f04821f1c3e187b705fe0bf42398531237a0a6c17482e30e6613b41fd83f910ee187c30a44ed8e6a1f0c3db82ff05fa21e472090631f263e6c7d184ad12ad13761c5825905fa097426e8f4f237a0b8c00b84e38e061c3c0c644dd87161e641448385092e096426e825d0f2e1c7c17e848d0a363d2c7aa8319006e310435780171ede0b8c570944d1ec23d14153954a89bb001c697425984b2136e7aa87990715125e1208f6a8717041c3c5838a889b0b04a26438b9ece0e2c120834322ca113424b806b09ba041c1208f6b1e9e3d6c28d846f0bb6287c42184da89bb13fc7ad449784820e2c79e810706820d0c160852b17d6125c0488f2c89b71e547b7449786860d0419b834502fa563a226c38b068209041a182c1020e14ac5f587c30f8e1ccc0378503173617b41a285e7033612fc5dd4447896606321c7c5a509090e2e79e80871e390e263a788ab187d0b864b482e086671814427432d8a522b72185c5132a9631444e2425981123c72120c7810efe041a088c5e12611041e3218f5480e3194421680f111461f042ce4059882a036c953402f82224dea012c38b00e20f941f3836d020e042c18d80c9005e016401283e9042613b412082db0e2213ba120d00f24de024c04290531f82141425f93928427296482a410780e211240e98455005e016401283e707d20414a2b8213100e16942d788870482041c5c28241950e4152110d1171021084e1098025020a515c1b6928300e2115c0e98455005e01642a583e507ce0fa407b8221048213bc68e8d23088e) (ReplayFast.packedGroup 6 0x181c5a785b5168d350645c88bb194534fe55388b9151934f65018a3d26cd09b6010826c9a7710ac37d4b6f96ae11c401084df083a108420f8b3316ca05bc041875916dd34e619d92349a6f02d47f04d3596c222bc5b24d339006208c59145ff86ae17fa3b9c4e909be1e8c1b887bd0ee534c605990f69a5f417c8278d2d84fe40a2695cc5d18c622ac6344d29888a2e92692cd2116c1348e38982229a3f347c6614d21967e22e45ad4d1f997e22e461b4d1d9846317445c8c629a3702247e24d1989ce00ac0e695769a2f04140694d1597c622d45fb4d1180c62aaa67cccf91a2a1e646884d159a164242608c4e71821344e571849115ad344667c905d01224082686c7ef0451209e01084df104d342e04990209a1334241d183a7172934265bb83b1187d0ea66838b7707522f4a683c3a307422db2682ca8d074629f2680c08f1f7533ee53e8abb015e2db267cc47120f633ec67c8cff81123f4a67dccf919f633fc00b905d005a006401084df00fa48a40c1829b1a020b8c173904b1ee631e4682944b044e0db43878a9100ba2d0a682d0a312ae40da681d325214d340667f949c99f333e48484cff99f233f604a909099f733e4238847323b612ac8e54cf989ae137c34d8b4099af135c26f8b40817b04c427d803b017930765658bfb076630fa60cd26729322c723d5c33d0f550ee67ff8fe50266422212ac25507420ee46b34c158a0e15cc2578482925305244944c11805604841ef81269737021c82d4b8da72a07da5c2c08720a910c627d85d50cc610c25c0c5132a951c768898663221d10f627d8430826f1c7421e813b026e3f9a2a8c011002a16542a884e109392de68d98b6f9472435a5a6c8010b8d2626069898928a12ab681584ab20592a1e28d8c188c2b0ddc30a48c390461f8c4618878926b34b482a43338f9e2074199484d81662c723d1c37105e225923b2c9ab035231823a9c3e911ba0da41748f888e3b10f47eb813d203119ce414887e82733f7409c905489b7403413b900e888b2f0c45c8bbc88832314784443da0222a1c83244258be614cc38e440581ca10b4327819b152e49ec35043db883e10745f542e5883a0b9423443bd8fb607f41868f430f450e1e1ad80af0fb60f145c043278f1a220217fc1b300ea43020e3d1f30c89070606e9348828b186c0a241b581ba2bfa0a2c8db265d039e77a8ecf06c6039c74f81b514864aac0e382ff1cc605141cf81c11dee0efc1d38d851d52030c5478323111a1ec471281f910d24a0474741c186da0e7c1b19347106652246c28e2503f20e945b7414585fe398c0738e9f038e0db477a81b5147a24d47678eed077a1fbc9a383f31b0a0e1c19381c11dca02b43018144877b0bfc7318ef501ce3a7c0da8a3d14423b3c77688bd1dee239c3e7906d07b20fc47548d850c0a1a1217fc1c71dea039c74f81b5148e268451e8a21126a28ec0dd8ecf1dda22f41b182ff077a3bdc47387cf20da10146c283db1d52101c40f9267087a09dc426440583821814220844505b21cdc71281450eca3bc21dec2ff268e36140e0842485ff0ef41dd8ef7268e36120e3cb791dda3b3c67b81c71dea039c74f81b5148e268452290d3117a0dac17f82151cc61014212c2dd088110161b1839f077a109477b8ddf0fde036c95c832685ff039c74f836b1dda3b3c67b81c71dea06d452389a1117a0d8c17f839f22e21fd42e842ff887e110420482cb0e963a3a0dacecf1dda22f41b1881281cf3bd47768ecf117a4e9c77a8ecf1dda2ab467b81b5117a0d8c52389a109b636140e08673088210fc6ef84050812101c0728e8f1d520bfc07382df05ba3894731875304760ddc4738f9106a5136e52389a11dea06d445e84db0392110226dcef506c606d452389a1117a07249a8843f1bbe101c75484db05ba398a556c1b50faa22f41b193a7038e28f452392ad13420c34155844126a210fc0578ddf080e3614754824f09b638947318cd10e223bc20dac8bd06c60e7c1da83b707720e847318d851dee3aa448193971d1e377c0da93a7148e25d64d08b84884b0ef42128ef68edf14548ff4765815a515a212c3a307763aa46c2811d823a109418c4753970a2e345a640e79d9e0b7473182df1c4a1dbc07388a908662ab4776876506d63a7c1bb8cf706f23bd43ea88b91dee1d3c4ba81e505563b9405786170ea636123b2cecf05be389416b8e8f05ba398c3b780e7086608ec1658765147a4ab45cd4bdd8fbe0c325cdc7170e223bd477888b90fa23bdc4198e9f061a07e413147659d9e0b7c712876f0e2e1c443b28ef490670fcc89b4765a15e3bc2073c0e7133a49cc76782df1c4a1c5c3888ef51de21d463e8880c81cf3b3c16b8e8f05be389411d82dd1cc60b2c0d187650ede2e34754842301ce0b043a882be8edf0d8c38b8ef481cf0e7c16f8e2506ee0b5c747823b05ba398c165842307b20f7c16082bf1d3e36143b783570ce6039c6ef928b02fa0e723b2cecf05ae3a3c16f8e2504760b7473182cb034633dc1b08b8d1d52108c48182c1057e3bdc3b4818d0ea20e7c1ec83df2aa63a7c6c281e1073a02bc0c481830f822c742ce89731dce434ca4f4751a4860e5c0be8833052a1d443b24b8d880e10fc1cf83a1074e3a7c89b8ef689b70f7c26d4b8585ae10242214b7996f23892175c37105d611825bcc05d19ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54d467c8471003200ac34581df114a03340d58aed15ce22ac5784b67940e2d9c0d54a0795da2b9c45b8ada9403115423883eb07de07740d78b91172a22dc5c349258c9e2a5a40ac03124951d1e23883d90d7b06ac349812a87b3006401580cd0b6e035217ad077108641ca170d59920ed0a36146878b07b235ea146c2e105ea1dd4146878d0d7a09b420e94d90f791af667c86bd00621b063608747195e22ac6534747916222dc66946c19996333c4568ca28063008426f80308d7b008498b950687b311c49df43c988e211cc6bf42e18f161dd400b828d1af60b84126878d19f2139c26b8471004e137c3a78749140e4d3c6b88f972312463c42f874708ce34e48c0918b0cda11c4010917904ea0a7c5c38b6903ae0e2620e807e85eb1dd400b828d1af60b84126878d08e200b440083750e1a0bd43a7885f140e17dc7c48d7104da46048bc8a3904ea2da217ac801002e0bd440a8b2285eb0a3438684e909ae1d541ba878b0eea35ec3c684e708e2008417a83d3106a2594a839317277d0bd61ba84e909ce511417a8462865f1fb42c1428d85c20cbc1468c3b06ca1fe467c8d4507121e3439a874f0e9a1dd461f8c3316f222dc3e78b09185e0f246b589e928ee30dc417864b04661a945fd8c2b0d7a0be436043c988e2008426f8d5317490a361e48d45051a0e7c19782e10e6a33e42398801002e1d3c3a6878b0e2a1c1461f8c33184630dc3528d830fae1af45e98a0107b20fc449292a303762fec565919b0f4e12446c2cb0900e230aa6c1c47108e608046bfd187095646226a2cd7b065e0b84696c2db16ed0f266bd832f05c209343c6847107922ddc5038d2d1a89281e016801922350f263c683c9051d1b062088a0501c225e21e4c32f1af60b841e482d517490f266b5832f1afe087c61982e103f21cd43608a01254630dc52087572336280c51e874f187e1f5c3c583c9140e360649e8c3a940f1c542558c22879307e439a832f1afe087c61986c1140e274c3a78c3f19f211c48318847239a0f243f484dd073602b42af8c2687931d3c1978cf909ce11c4015838916f2491c09383c917f535ae23b84730ed235aa6bfc2e1049a00b400c91830f1a0a3a1e4d063079244e26bec10f226535ee3c68d7988e2413a6b9c05d151935c6acd81fd03fe2f9a6b4c4910b5230aa6b3c70f0e1a3472197c4710f1a0cbc8274d659a22318a6afcd4119a622d46534d41917622bc6574d3b884e4cfa3b1c8bb117a332a378cd41199622f4653432f85be0b863c68cf90ec634ec170832f0de216d438b8b6f96de2d3a378cd5f0de2358e38b8b469abf200401682fd10be514436b87170e9e17da378c717100211c400c802b166e2dbc5a785c314f2034c05986f1086643ea5b7c8b526b62d92378c47121fe3dfc42f4345874202cc87f432f9a761d8c9ad832f05c234ec3b1878d0e6a33e427384d708ee11c401384df08e6005c3ba878b0e9e35ac3788b5b196a2e4465f8ccf0e321a9445a8c5d1946358c3a3885f1abe124464785ab0b3e2a9c63d834517da4b0c4148b6f182d358e2388473100e3eb42488c8e9abb01cc0bd46f186c622cc65e8cc70fa21a949f086bc865f1d2469d42e19a761d8c1708cf9167e1c5c9ad8c3b0e6a311445887490e321c246178c33184630dc3e886a50d7a280450192a3147a1f44408832f06ce1bc454684910b5630aa6a8c491185534ee3b182e10e6a33e46ae8d2f0e2e1dd438887190e12347468f8d3b18760e246198c3f16f251dc3eb86a5116e2c2431686bd185e280432592571856124407085909a7733e46ae87171a5e34ec6a88d61999e22bc6654d3b8f1a1d8c6ae87751a75357e2388473235a10cc8dc4d5d8ec60b8439a8cf908ee11cc59f8b611a4a34d445d91fd169e2d5c3ba87150e1a4f44a3b8b4316a62bd4316864b0fae1a945a586bd0922038450092570b21354e0418a38871330ec1c48c449aa322e4459874f19a5353e2168f089a9b33e46a088b9115e4f446674b7999f230fc61d88ab116e31149e88c2e94732de46a68a39055246526a6d0c9053e432a6a5d1b1233e0a7486a4d4780ea432a6a2d1a7233209cc8c047638f1a1d8a6a1cd43234e10e48af4d43886610d48ab4b6f8746477a52ad22924710b863c68a5506e20b847c4876384da05ca170ca5516de34bc238828d205200ac52a8b6f1a5e0f4c27383eb024a0a34138878d08e211cc17091ad232a44ac0f687630eea46cc6a1826d2195350e28d8729009a0aa48978ba1021e2afa170c471207a29545b787751a5e09c4217847120f228cc14f82e09a5f1c4443e4b6f94aa0dc43c6847116de118c00b8f4d10bd2dbe3c6802109be107420f808302e529563c6847708e200b400c847314aa34bc00b87750e9e1d245978b53044e4d3c59b820322fa3e5c42f8463068e1c045b74d2f94aa1e3419f833706d2217c238874f165e512c6974a558f1a33e423b847316c21dd452a8b5b115622dc5b28b4f0842228445293d1103620bc316864b15ea2cec5a582f901c2350c19d835506e60da43808a79166e2d5c9b38a3b16260b045994d438842259423181a303ba0e7c0bc8ab694ab1e343ba8b610e6a13a426b84710e0a1c341ba8b570eaa2d4c35287d70d7a281452a8d4308c63e24a228b6f16662d943ac91b29a870e7c1f583d3156e2cec40f88530c0a) (q (ReplayFast.packedGroup 6 0x1b0a6c3c28d08e22e54344825d1a71360e215876d1aff0b9c37d4689972a07e467c8ccb1166334c40183630ff204ac00b8763194e11dc016801908ea2d84113822305b21fcc59191c90e06206c60d8d1f05f2101c684823304a6253495281bb254e26744a98689087634a40b3876d27a22c92163c28d08e20b1c6bdc2e11729351e23b847103fa07fc5f88cb90fe61b9a163ccf9199622cc6698763194e008426f8d6505da351c215876d04764f4403e82c69a8f33e46b282ed199622cc6698763194e11c401084df088a35ec0e89229164a0b5c6a34d7b85da11c46a982d7219602148ab4d6599f2332c4598cd30ec6329c1468d311556076c6a987bf088a3514592842d01ca193c0cf47bf88e20b8c6b587be9aa7008426f807d24521db49e84d3180ba2d8239fc3f1111a1cfc40ac14f16c11cfe1f8865585da0a622efc3450bbe1cfc40a865507e2514232ac8150e2e19524c4c0b30922440a32acbf1051a1f9465c847116c208048c5898919f2139c23884df0b86329c2d886630ce246348a581cd0ca926264c485b91ac926265558471003200ac63f89891a611f9623b84710fc920563868814943b329c2e18d64902b00b400c881513cf1c5c114481587e20854a128b610e2a359239fc02d00321cfc3868717044d1f963f286e68e7f177c5ca828d1a25177e1a2828d08e200b400c88810fc621dc41483f507ee20544f3822b0bbe1cfc1708b8a8e7f0fd41fb802d00321f8c4f3822b08e21cfc1708b6c8e7f0fd41fb802d00321f8c4f3822b073e11c41ab87df143a344c5b98717165e35c48c59179061a13fc391896b0e7e06ec50d936524424e62689c47105c12876238907693cf11dc23886e70e26512a2efc7e3051a21dc411834511020fdc5cc802d08e200642ef48158fc60a3443b802d11020fdc4118cf908e2006445a8b990bbf41dc38b93752b310d16095828d19f22b2c1a2881515ce177c45d88b515da2bc43f1882310ed177e40a8ae7068a0a3467c847108e62b6c2df85a9159e177c57690770e0a210c68991c48bbf177c561881515ce2b6c2e1802b003216d406784dd092e0a34238802d07e62aec69c825d26e9177e56d881515ce0d140958acb051a13a426b8471003211d426f802b060a0d5c6a98a71019a35ec57688810fc60e7c2c18877118e2b4c5dc882915e21f8405981e507f22b1c884910721be25ac13884ff0bb606ec30785df13ce1c8c50e4d7b860a2054573834502562b2c1468cf908ee11c423a8837115e475457883fd20ee472442187e7220e02cc5694d53902a170c573481582562b2c67c802109be22e445e88b315da2b6c578935b2406020c55f8815156535160d880751f75205623880751f890d160958acb19f2139c23b847108ea008426f802b1a8a0d1457388bd11662b6c578880326b6480c411801701062afc0908ab3287a2c8c4f287ef158e2b0c1d08814868b04ac5658d45051a33e423b847510020d1456d88b515e2175e00b943d11850d160958acb1a8a1f8c400847708e2006423a802b0c2e170c0678ad314e21a4c34785d7287a2c8c26e882915860d145634d4599f2139c26b862715da18a445c85b515cd343606d8b6781662b0206fc4e70fce037a500cf7f2879252e2da80ce902b01d486646fd805a00643f58d0c8cfb080c418426d87d2488a0b7c25d2895053e02e8aaa829b05340a7846528aa106ca52412b82de09b4146847120ee33e4273801900561bf423388150f7a0dcc1b4894b287e0f4c1f68125019a04ac5768ae7140e22ac4218af10eda541c3ce867d0425252e13688150f7a0da41b98371067e35ac146816f0dfa119c00b8cf908e200b400c8d45286e2e444a58b95116e22ac5c38b990f7f1db44f4879d0a821efc38d494b88ee11c400c84750056252a40ac02109be48a440a494b87de50f455d80cd02d12056136828d0dfa1eac233802b102a50fc1e9937d0056139c092847124961dfc51c8afd17422afc0d39340902b11c46a28b668dfb008426f84ef85d20f263cc8331a4524c520b7c26d0042137c1ba87bd2452117c136802106ea1ef426f92290e2e1c14386828d08e241dc016801908ce0cc40b781af147249945b4426d84da0a3427782ef052a00b438680190e2e4992136c4ef0e2e1c3438a828d08e200b400c93750dfa17dc136879925ae2cbc5bd8d71079109b614684ef0e2a1c5c37e802d00324dd4382837508e2252ca228f8904da2da40b78a388dfb11546a28b2f00c22dea277c28d08e241dc00b8cf90dfa205450084551a8a13bc01892509a8b11c469cc1af20ed13be224845308aa0a3467c847708e2006423a802b17222e1c55d88b1116e2e645ca88032676208c277943d234621dc0d587ed01a9205637e828d19f211c440a826d00620ba420e89911f120da4a25894b17222e1c4588d390eda2e6240ac6fd051a33e4238881505e21e0422592d717222cbc69c8b8703be017453e4d39916222dc5cc8441172920562388d391a8a20549794d458dfa0a3423892d716cf2da451c88158efe492a37ec6fd05de0a3414a46fd85de0a342388cf909ce00ac1f283eb07a60fb40928b670f3a205401583eb09ce0f4c09283ed07ca1124177801709ae11c400c80210d82189c50388030eda06ac14980cd0dfa2ae25b3c44919f2139c238801900561dfca9a8b6709ce) (ReplayFast.packedGroup 6 0x5bc14b82c7068a223469f82d300ba3482169c47120ee332c126941b0ec6055439b8d4305da2e4214bc12b051a33e423882970aba0b4c83b83fb19962fb439b8b9108e20c3c2eb8d2087f7157414b86af05a60d141638cf902de1bc430c87f702560a3423b8475117222cc5f88cd32392306c1d0844107f60c3c6b2444188e24604100820316c219545ca42d399f205bc2ae8345058e186c3f288030c3a0a5c146847708ea005ca1e82d3117a2fb4220820104061ea432a8b9088831f9426b8471230210d41d0914b182e3d1c4f242d3802e33e43f2880310462c8c3e6935b17c6328c5d98441169e0804169939088834d6c5d980171006208c59187cd051a1c2464f823710d21dfc9ad8bb308e200842208bfd271a1e6451c48698e12327c1ab8811147628f495192ad146a33443ab8b8705da1e723f2c7e5195e22cc65147e5917a22d466747a9969e22f45ad455d82de0b1c1a2828d19f2157430d87a90fca230c38b883f969e22d45b247e590020b1c23b84750f87005ca1e47a98aba1f8c1a282c70c360a5c357816f051a33e423887a90f863e5443c83f71ae11ea63f1880108ee11c423a943d1646230c4148d15040246041d08c0b0d6722d460f455d852e05bc67c855d17e20d5c3ef871716c208043828cc304661a943618a0911fa2554186843304a5157614b816f19f222ec2ae87a90d662f8a3d4c2970b7e01845eb86b388e2175e10090288abb0a5c3eb816f19f222ec16385fb068a0a34238907710721c5c59b8b4f05ee18642d48b4716961ffc2a2855d139a275451788fd0d6617fa14bc16f058e0d14095828d19f211c400c802b08e6175c14b87630fca32e45f38b531176326c38486190b7e16a465885c318ea315c6458aa101a626223b1cd250e2232e445c8cb48baf11dc238861b05ea27d42afcc9b117a32d217ac47708ea20043f28c9b116a175c65e429782de33e414b8cb9117222ec65a8c9b0b7e018462b4297825633e410bc0611acd05be095828d19f211dc238816f042e1b9c3f58d670e22018459f421782de0b1c2fd8345025633e423b84751866005c10b8c3f0c3618746178c270fba0a5c59f87090e2e30dc61d88b1188a200c9ad943d174a1d8c11b8bd326ce28ec3d492a3040628d45bb875705da21742204297825630cc10b8c3f051a11c483b801702de0b1c1a2847708ea0a5c1fb855f287a35c47cb429782560d141638217187e187461387dd0c3630bc0b785fb0ec62f4c100829705ea30ea14bc47102de04ac10b8c3f068a0b1c30d8c2f0ec62f4c1009181051a1f8c43c882917f60a5c1d4476382560a3467c87ef28a221e461d88230e2722c46224217851a11c483b816f058e0d140958cf908e61f5c42288390e6e2ddc3898c3b0ff222ac45b8c45185e18646138763167e1efc1b28ba50462085c8c08fa10d6608045e9888d151a204451d8a3d00b2187c6c2476382de0a34187471382560a34238907719f221140b783450e261c5c59f4713842e11c48c0945104022f4a10bc47120ee21a4814416f868a05bc10b839f025630cc146847120ee157c5e987df0e26194461d455f87ea0fc461f873716ed085e095816f186607e416385fb068a0a3467c8471042e30fc3eb9077108a1cdc5bb855f187622dc6178619184e1c4c10a8b3f0f5224f2389cc3303f200b400c8bd304524f0c3848971186e281436dc6a50d85157e10b816f058e139c26b802d0032157c31087e70736279a2afc47108e633e40958217187e0a3483b884523721c1438a8c371ad2308a10bc16f058e17ec1a2812b0c3618746178217184d0bd63d49366842f04ac61987dd03f20a3467c8217187622c462287a910464d9c43c87ef17a5085e61987dd03f200b400c87170e0a08a461b84dd0d4a02b436189d10abd05be163834502560a3467c816f042e186c3f58879185e208c62288b10e1a30ea10bc12b187e0a3467c847708e211d42399077108a20fc8dc8fa50db6359c388870d0e062cfc61d8c37115622dc1b28233092231146178c2b239201c42d5876317f505be0fc834502560e7c0b783f707e2085c61f8bd3167e1f6c1ac830d255a28f43288d8082df0d14163815102560a3467c847116ee05bc61f82f504362cfc69c82cb03f211c483b86510e0620fc61d954f186d0bd661f8cf9005a00641fd82230e2630ec4558d3b188905be23883f502de34e2163c34502560a340168019058e0bd461f888107ea0fdc46389e3968a088a463c12b05ea30fc146888107ee344c5bb48698e6e08045bb83f117a51d8e58486eb1519194601680190e1a1c5c4f842c785ea0b1a2efc47108e6471c42191c4880b29f40318b7a85eb33e4146847105e90b1e1a2828d005a00642ef82c711020fd41fb8405168a0a3444083f707ea0e7c67c84710042137c1708b9116da22f44598b871732480c463935b15f2020c3f68b6916fe194453e81db1a8910161638345051a22041fb802d07ea0e7c2ef8cf908e2006411189e3080a00b400c82231a2510165c88b6d165e0d8c45987d51ae22e64186935b12e22da49558868858f177c1a2812b19f2139c01587631996329c4598cd3058e361c69e88151b120a1c698815f02c6491c555812727a21e1c2024d8996c211c416f904e902b1d8c65381db102934f60fc8ccb042a085c3848bf11972347c3ea86a51a7a))) (q (ReplayFast.packedGroup 6 0xac066812b09ae11c45558bf1037202bc1db90ff21d60ff454b91a3112a0b4a2aec11702ce04a41468cf909ce135c23b8471003211d401587e9239204941d286270e2e1c1438a85d70356033c2d1855d0bff2aac631806316c1175e0b3812909ce135c3138117051a33e423884730b7a16c42ae8c9318fe318c6538cc30922180c8e2455d9176177c6438c530922327a1d2c11702ce04a400c802b0b8616d406783a489831fbc69942c78fca130208bc167025204ac67c8117058e30ec61f88ab116e311461781af1a76059c094812b058e33e408b8c3f187622dc61788ab188a06bc146847120ee210c41c884509ce135c2ae8b0916f21e043b68ba50bfe175c31445ff88e2008426f92291a95175e0b381290256045c1638c3f19f230ec4558c45051a11c483b88451072210c45b8c2f035e15745848b790ece30dc2398071185616cc2eb8d1d0922177a2ebc577074915765fd812909ce135c238810f071a44ec4c58629126e050c0d284458b6e2a32163c167025233e408b86f1025a06bc3a38167025233e408b86f1025a06bc095828d074a0c7c16383ff06360c542ae93d1088a0b8c3a587be888b1bc41d2855d08e204a401084df088a020c51c87991b26078498a455d8f020a4a163c167025233e408b86f1025a06bc01084df058e4f443bf87810eda2952163c4710aba22e460b82c7164115762388c1b058e2c9218fc47708ea279418f91c8835f139c0158125124a0482096cd61117222cc669411782ce04a41468cf909ce11c40158117035e0bf43f7821f024a34cc096855d0d7a1f922aec12b19f20bf43f78d33188a22c4617802b02ce04a4273828d043e04941d2c4710d7904b6146821f02ce04ac67c8471025a22041f9831b061e0b844598b76825b0bf43f78d33005604a4273812508e200641d28c4517f622c46178617019e04b41f9831b05c22dda096cc2f08e215742eb9013025a3fea2ebc47103aa2c240878ffa8abb11c482f43a585fa1fbc69984711166307c1d2905f061f0bf43f78d3308e20fcc18d82e1173106be0b38129003200ac0d780d50aee0c3a1a2c80310460cbe00b8b22861f059c0948019005603543f6812b051a33e443b83d910461f943898c2e835f059c095828d08e211d40d78bd306ba1f541878881073e4d9c51e92ad13560cbc613430f99f204ac0b3801708e20c3c62288b1185e185c69b8c26861f208c401812909ce135c23b847108ea00aca1e8b230fda309c31180b5240643fc09083ab13ca2fea0d7ccf908ee11c423a88b3035e1fb42c186170fca200c4118017064906be0b3828d08e206bc440830f042e05a60b481670252139c01582d3024a0c768d18a96861f11c47f042d388e206aa0d7c167025233e427384d708e2188c0d782d321fe10d41db83a521d62fdc5e78681152d0b4e09484e708e200ac10b92030242279414b82c7179e02d460142c7874a35f214bcb01016a2c420d7c47708ea06bc10b88030f85085e64180b517ed06be23b847108ea3e04500411782ce04a40958cf908ee11c400c8475005630ec10b81170c2e31ec0d78bed01aa0edc05a8f811efe0b1a0d7ccf902ce04ac61d82170c2e31ec146847708e211d417e821f182e0e940d78297154e02c47c082c7a87a43fa14bc7ef05fa11dc2388475250a3d34a1e421f8fde20a41ee8878835f11c460b83a520be11c40d7411799f2059c0958c3b042e04a4146847108ea220408b87ed0b060f640d7c3f306360c3a08bc28d1102059c09484e909ae11c426f9077052e20a45dc821f07e62e440d581af022e0b8210fc129003200ac06a821e852f31ec146888102ce04a4238802d003200ac43b82af0fde32d45f680d5016a087c1f0822b1722080c87b421f88e204a4273802b024a06aa10bc12909ce135c238801900561f9465188031046005c59187ed0fde188c06a8c7b17da180c0b7c0b5220d059e095828d19f211dc016801908ea0d14163816f052e0b4c0b382170c361f944018823002e50f45918b630dfa08ac12e8294842f07e401680190de2186410f8d25042e08a210fc7110e12347c10f8a09140623f451e831d17da17fc665431d91724d9c5f8421f843e22e463f8cb90d4a1f4c361421f996a332c3eb86da82cf087c67c816f05a60a341a282c707f60a5c238802d0032059c3f9831d044e157440a85d68abb11c467c834502de0b4c095828d058e0fec3788297043e059c18e87b11a4a41dc45c88451ac227a46a982df088a43348d380750f02194210fc28d08e233e41698345058e05bc1fd9077052e086c10a8d87117232d439b8b9082cf0a342388cf905a604ac1a282c702de0fec83b829703f211dc23a8d2506be157410f87030d12347c45c884510721ff41198d611722472416c8c1704a60be4203894d254a06ec953899d240e254c21d8d2902ce1db4328cd4d16411576016801913e2089c37884710d1e1a4c2ae8d4285a700b414b871700324dd4169816f058e0d1467c84710e1a08a426e81550baf350c3cc855d904e4c52220c02d0032348c11542d3868a194414bc2c7068a0a5c169945102b2125a169c29702de0b1c1a2828d19f211c416988b907f61cfc6bd43fb99f2186c1fa844085a70a5c0b782c7068a0a3467c83fb05a6186c220c7ef26261f921fdc47107e20c3e1708b9085a733e4146812b1996) (q (ReplayFast.packedGroup 6 0x16fc0ed85a902f6067c17c83a7047a2a6402f8c4c847b068c2df823d15221c5c0308a78847b03843ff82d708120d8421d899d13322454589823100be06e662c87091685067e5ff805f151105ee1ef9246825733e445c802109be2b9c096812b164205ec60b882f13d2020c2178d29025a109c4179247073a05246a2417b825633e409686f1085e22e41d3817b1a7e076c0cf843706be0d5c6928bed0186515c1918cb510fa2e446c187371a5209948a9419f99f208f417c8b210372067c5c882e30042137c03e82c2833f33e409686f128ee192c64780e1085e11cc23b91fd1a3e067c2058d831a4a08cc16c8915133a06c421d41b98de2076c590842f0042137c0dc423d8de2076c590812d085e008426f876d037334a40418d4482f70be42178cf911721bc4096819f02562c84205836101b605ec48a81ad83521d9c3b68d1f046e34a20d4c22f19f211dc23987011a3e08dc1198d291a4a10ac6bf419f99f211dc23987fd0ffe347c64787670e02192c1a388a482f733e445c812b1642036c0d68361074e102c096893f133a10ec165817b0eda51dc161862d1ab905ee21782d71a5104ae67c812d0de210bc45c8473085a07446a689250c9e01c49a9876d182e323c68f8cc91a523a1c17c83a7046e04ac553836101ba24544c39479021a05066a98198825733e4378812d0c9e10b40728d53033d032667c88bb117210bc00c802b02520efc09580ad051a1bc409681af0192033455380cf063e0d840dc8c1705f2101c0a08b21085a35342cf864f26a61db46478d1f199234a406e82372539050606d87a7130e248c07d40c9825233e445d828d0de204b40d7842f015a0efc45c816f164206a40a0840b019216945f6823d191e0bdc1ab9491182e1ffc070896b255a20bc54b92a71276266c4f4862d02f610ec1508d28828306a405683bf0252006401580d518f60c7c3038c17080e043c0a0428d851a16f42e185c505a6314a146c0ad025233e423b801908ea00ac90b80cf0b6a16e42d18d5f153a299464391c90e0a0d840dc8b4f0ffe03746058c9f046603ec17c8407253508f605683bf025200640158bed019a0d5ca48896b03761e9c590816f885a07546594167885a3082095c12919f222e427384d702ce04ac11e8cf90de222e40b7828d0b3e2fb42db8c8f154e06e406e8386847b18a463d86071fcd04ae0b3823d0252195409583bf19f21c1438b870d1fce210c420860717b631dc5a38c7506ae524435282012a4a25c2169c11718e21c3423d8c9a847b04a432a84dd10020bf424b8cf91fce210c7f586d712cd059e0948cf91176045c239816705a61954095823d25221c5483f84a918a508f626b812909d2137c26e880105fa1fa45918bb9047e045c2e185bf0d360ee411e80b1095a312211ec471152a2a442ac823c85a733e445c842f022e1bc40b7828d18f615640588d3f05a61fcc65a847b0b823472169c36d025a04a4217847708ea4724942914f07fe08541438d2505be4152146c47108ea087e3fa858282df04a467c86f1085e139c26b847108e618a4349868f0b6e16cc5538d1d03722aa20b3c12919f222ec0b3812b027e170c0b4cbe3016a31c20b3c8b9085e1bc45f680af016a34fc2db8c7a827f2c545ed80af152904ae2da80de822f33e4238828d0256059c094811702d205bc10f830f0caa0e9483b813f19a6210c88385b5042d04fe08b8cf9061e157438681670252087c32a816f115e2fc465c8357076e175c55581b9015e19fc4b9893705a6043409f45d7822e33e40b4830f0256170c1d2455d82ce04a408b830f043e19540b7812b051a33e42388c3f17a641dc4219107015e02d454685bd184d0e966af8c45187e22b4617430f861e045c400847708ea1f0c08b87e3043e059c094828d09ce11c40158879105204947f0905f02623fea187c1170fc6087c0b38129051a13a426b847109be220443b8bb90355087e0b7811702ce04a400c802b07f905be08b8167025204ac1468cf909ce11c4015816f043e04941d2888107e606ac187831b05c215745bb88b5170d157600c802b0b86252a1d2c16f022e1fa417e880102ce04a427384d708ee006423a802b287a13741cd80cf0b86188a0b7c11702d2059c0948cf909ce135c0b7855d1a8219441d2455d99f205a40b781170e2e34d438a8cd3116a28721d2c28d08e233e40b4816f20ee13a4273811710020bf43f48b23106a059c1df8d41173e0e4c1d2416f822e200417e87e9164605a40b3812902560a3467c84e909ce135c23884df188a30fc4568c2f074a16d483b8bb90c5221145cf4169822e059c094812b051a33e427384d708ee11c423a802b08e615740b48c3f02de1fa48e4812517f60e9461786270c0a177c89d810f0e2a1c145848c23186e01c46a8416f822e059c0948019005605bc1fed4a101a905be095855d02d22f4c61f811702ce04a41468cf908ee11c423a865523aa0ff48e487e7184e181c0b7455d822e1f8c1a24169822e059c094828d09ce135c2388019005615742eb85bd0c5203540b48167025200642ae802b022e175c2de80d509ae139c314847117e231fc05a91070c06329c0d782d28baf175c0b38129022e157400c802b019a1954146847102d305a483b465589ce135c31386518b6a18a20b4c167077e11c40b48b9e8baf059c094855d0032) (ReplayFast.packedGroup 6 0x8426f802b182e104c129846702d60fac5738125036e2d6c1b887090ee61ef42348cbf177a107c3ac8b210106043c8949131053a42da0dbc7ab075a1f6c17b835904ae2ef411881b708d2107c590838d021e261c7f882a5122a06944d580e1154e31ec2d28c8e836f0bdc19c8373154e02bca48896b00b206dc953425786b20eb417b841d1ad61ef465f837304662a9c057949112d606ec953838d036f03745908c8f0c9a066a0b5ccf91156305c12987ab17da0eb420987db05ee20743fd847508e62e440b58bbd083a35ac3de8cbf06760d541b8837304ae0b045ad8aa712d61d5c11988f711224a9c31680dd0b3a323a0b5ccf911562e4460b825317da0eb420987db103a139c015926904ca261c4c282a514be095c234841f1642049c0db87090ee632fc3ac9155112205ac89441b797222fb4016801916b6088c16681b684af0d541b8830d03fa2d6a129cbed005a006417782e905e22e441118bbd16b607f4132902282f3038c0648cf9018e22ac61d8883002e1b04016801902f2067c60b825307ce0bec23580c105de0bc43f98b9110fa089c950425386d205e43de819f19f222ac60b8bbd09ce00ac573812504a60f945c882650042137c914808d0d1e4cc2129cae708ce0bbc9958b90833f0da420d83d108c905e667c88ab09ce00ac0d181d703be07745908121154e2b9c06d8179182e106c1e8924282f320741d9838d021e05e44c5863f126e323c0a186070b3e31ea063ccf901c6220c36080c909ce135c00c802b187e332c0cf825318fe031c2e08aab06ce095c0d181d703ba2c94090862915da033c06d80b103ee03ec1cf83d1123e306c0dd88210719095e67c80e31106032461f819f06d21ef436080c70a82008426f8330818f094c63f80c9187e067c1b48cf901c6220c00b86c1022e11dc2388027004200ac695847b19721fcc06082fb0622077c012825708ca0d442b183d1018d0c4600c802b019e515c2ff4253910633e407186c10b6634ac2db805f1555030627484e70696106c060419f81c6332c0648c3f19f2220c3608bf106ba1f540cf837105e21c246618711197242bc51d8a3d25464ab44678bc3083a26441728257073e077455582ab015e2bb20cfc25318fe038c67c88830d8216cc0cf8b6084a7038c5f88cf911061b04129832316c20c44387819e86232d84665835d0faa204451e92ad19721c6c10085c106222aaa191ccf901c6220c08b87110e3232e423d8d2a863f00c416cc69b2471094e08b8703197211ec3838c62833f018469540e38e2a1c340718cb9022e318c23d8c7f0e2e16f42ff40e38e1a33e445680e31936170c38685bf18ae2a8438b806316a5038e38a8cf9115a038c096819f18e216f454e871700c62d3a0cfc5c30b6a0b646b1412d98a616d462440e399f222b400b812d06ea220c08b855308f6314c382871718b22d0c18f8bd701c616a462640e384020d641198cf9115a045c23d8c530fae20742a2819f11fa2554071830d04a62a441cf82cb21590c7e40084e909ce006401585c30fd22c8c41a841b07a20bec06784dc833f1a943fd8a130f5a233c17b82f917522f5c5ff82e907a23e22071c35b022e11ec47e892701c621340e08b7b073e068c965412d9106032408b8cf9074a16d4613812b8e1a16fc619847b1845032608b8cf9085e032444188af074a04b42df85b50e1a318c63f847b197103260648cd319f204ac2178ccb06c6067c65c87d1063e0a849518bbe863f03246698cf902561bc42178ccb06c6067c65c831f1a3a169c64987d10ff24f449548b251836102c17c80e1267a33e40bd87191a490c7e665811719f211ec63f90af1476291c951925705424f4459292a918360c7c2cf8c92863f1fe40709411059f33e423b8473045e1c0468f8237092234a42c8862d28ed0a863ab876d0ece34a468f82371469067e67c842f02561c3c3888d2500c234720bdc2330462347c6b58d2882571c340648cb9022e1c5c38a8b6118c611ec63f85bd1a21032667c88bb019204ac0cf817b019204ac08b85b50e1a16fc6b582d30b5210ac3b689e927a2229440d882f0c5a170c38b82a1051a102c18f8b4718ee2a5463682cf18050c7e23d8b5319622a846458c0f059f0d7c11980dd09220be459a42a19686312462b8a91189a2ffc62c835f04661f6406e87ff0a8a0be420393e882f70324095811702f60b3c2da8717054216fc187c70d05a50a8608b85a9124a4f440b3881b0b8616fc386875705422d0c6248c57189a2ffc3b387d90a8a0be435a8c5885430c3c23d82a116a50c3e5a382d980c62a52169cc69197a11ec64142cf99f222ec0cf417b819204ac67c88bb02f6067e38b8b4f0e2a314c16985bd00c62a720bdc0c902561c5c064812b0b6a05ec38685bf022e1c140cf8c5716a6170c150c0631541067e3eb8737033e11ec150419f96862ea40cf8c5885432eb45a38c77033f0b3c1af823103fe1a944a7417b819204ac08b802d0032008401585bf02f62b3c386801308f616d4569417b819204ac2df817b047a170c0cf428d963611ec588423d8042137c0418ba91a8a2c320cfc02109be020c11e8d45033d05ee064812b0b7e076c146817b14fa017c5bd428d8b7e2ea411ec05f150105ee064812b0b7e076c0bd8b0d033f017c53a417b819204ac2df81db02f62abc02f8c6882f7)))) (q (q (ReplayFast.packedGroup 6 0x137c2398605200204042a18fe7027e422483f81d3094e0a5c0878bfe82031714080416981be2b6c0b492911fcd05ae386802d0032279c1494101827e3f9a07ac4e709ae055c31340d380fe031c386887d01a60f9c0a984410dea2e1c5c580f516fe18042388d4881eb11c423a87e70b05034e041807f018e1c3443e80d3100213a4273802d003210043f487170e2a2c8c11388350dea04042028b2e81a700ac14e84410dea2e6418e816a818f005c22a844b00fe0dd4400808309ce135c0168019004200ac38682ef05d20bc443e82270bee06a406381cf035a1c14923824b024e0d4c07a85a301a618840b041ad97322fdc1e18f2a818f139c26b80190056189c90080c7248e2e6457883c71e55031e273802b024a06dc06341a980fe1c3422a802d05de0bc42fb8019044e21f422581d303b201fc27384d7003200ac09081e30c4e490c2de81b701aa031e79581f7157501fe0418cf909ce00ac06388b700fe06a42258455035a06d454e82ef05d2074c0ec8b8717662b6c09092432656302a0dac45509ce00ac0eb81dd03be04845388aaf05de0ba40b58a7d15024cac54441ad99f2031c45b807f035206d422a844b09ce00ac17782e905e206b40ee81212486017459d8b2f16664cac55b41b7836e2aec1d98b72836f0f1c1d88ac6836b075c17881ad80ba2d3a0d4c07f019206a43c08b78835303240638cf9116e30bc0d68a8d036a2fec17c83670106311403f82cb0ff22c2406d8411036e06a420882f91d32261c02e8b3f05da0b9c5bb8d0924d234a20dbc7570eda1d9c6948d1f00ea1cea0dac083019206d462241ad99f2031c45b80c9185e020c62281a303aa076c0d78d3b028501fe67c80c7116e020c064807f188a30bc0d681b58d0e2a5a0d6ccf9018e22dc064807f185e020c62287f908e62fec17c81ad16f201c40ea876d0ece30ac5468d291a3e03741b3840f046e260452381b4835b032403f8bfb19f2031c45b8c2f03462c240a181db151a0d9c3fc81ad147606d61b387cf102106b606d841105f2020c0648c4519f24a9c0d4876d0ece34a45898d1e828703245848bfb103e33e445b8c2f159630741c6810f130e262c49b81430c0e309c222841105f2020c0648c4519f206b474c407f99f2031c45b84e70042137c015807f036a06dc3608adb039e2c5c03e81271ef6302c5d98075045e42c4863826507022e1c1f5904c845f0b4416a8b87169e0fac59e41b78ff2020c0eb81dd03be2acc5788ac714e210440bb81b705f20d9c06d87570ece2afc5718075046e2b341588a1305aa28d455b871115bd06d604184e7005606d40eb81dd024205ac57841b599f21b0456d83d5248d01fe67c80c7116e020c273802b025201fc14e822f0d822f8c1e281b5024205aa117c1df02520064015829d019a075c018822f036e2abc5fb80af04ae3eda14ec41b06d20f442314257955e0064094802b019a2fdc05780871fb908be094802b09ce048420d8257073a20bc5cc8b2b179201d4117425788364cb203fccf9018e22dc041807f1816307c0eb81df006210845828a8906ce06dc5d0807502ee1d9c609822f16e62af45e782f7078a02bc589896b163908be1688fc082ef00c40bb41b780621db40bbd5070d1648e203fc02b0252139c092807f07660be406387f90346020c67c8021036e1b040eb81df16562abc208810f0f4e0d9c06d898b130a244c4a0822f02ee01d41c48bc8836f0ecc67c80c7116e008426f8421157a0c7c5f181b500fa06dc7bd8bb2836b0d740d1847303a601c454e81b5190d06de58b8179821e01d47dc407f87660be467c80c7116e1fe40d18083004205e45c38b9903ae077c2108af914fa104408787a706ce036c4c3898b122a2504117817700fe01d45b44179805604a4273812519f2020c0bc8b1f0d822f240ef803116be2abc02e8b6482f32c7c67c80c7116e06dc16d8257006205e40878d0e84af2ecc6c18b4e836f135c0948cf9018e22dc27384731fee043c0bc862717662c5c82a876d03a601c494895070586292c2e7417983ae00c47bd8afc818f020c0648c3b199e1084063836902f22af42318b9107a2305c0108b1f177a1db420c947682f3032461d8179019230ec22a8083199e2b9c17782e917222ef4923932b182d031e0648c3b17da031c22a817915ce0f145f6802d00320bbc1788b9116b6088c0fe902682f3076455382f101c701745ad40c7819230ec0418ccf0842031c1cf8b3d08c62d6c1b9805d154d031e0648c3b0106333c5f680c70fb6038c0bc8aa706b62c740f2830d015a02bc63d81f915ce06dc59e904d049e2d6a0dbc4e909ae11c423a83eb02ae2e442c186f50fe21d520bccca3019230ec0418ccf09ce135c01581d303b22c840908ae70c4e18140b58c17021e40020b5c421267d038e0648c3b0106333c21084e7005625ac0dd80e3154e074c0ec8b2102422b9c3d3933f182d038e02e805f16b61c6462e40c783ae07740ef803116422b9c55383c506b602bca48896b03761e9c60b92390d162a5a041c0c919f2220c07186c1018e22ac61d8179036e020c0ef8031154e017c91c854118b9020e67c88ab036e05ac04141b785e22d6c02e8aa700c2170462e416b88362fb401680190056119c23483d307aa0dc41b98b9115ce2d6c1118aa7019a4c0a041ccf911562fb440e87fb09ce) (q (ReplayFast.packedGroup 6 0x1504061807f010600b400c802b01820384557814108ce059c5cc81510836067c1ea846917ee2bc40668371015e06945b28223259d0546041807f018603040708aaf00b215040a0816708ce0e7c0b2811709ce00ac60f812708224d0c57883e717ee05a420e87bd02a20cec03c82be82d32e645578bc904ca30642d980b31905059e2338165287e0f4c6088af12686307a060c0590a8201fc06080590a82034c061807f0106333c5958141083e119c234839f06e20da45b28bf70e1e20c41008cbc82a3030c03f8469067e119c00b84e909ce135c23a943f07aa20d436987548283008426f82e90661038602c854100fe03066a9931480c7008426f837327d9016606980c300fe020c08b801700b20dc417887a30e120b942348ccf198e2f2420f841b01821fe43e782371656307c38882d30fea2fdc1ae86eb0351016606980c300fe018c070870302822d6c5ab816b0f9e1fe4210847108ea25943d5846702560d541b98369073e2ccc53c8b37046e0bdc4088a3b147a01649568af5163a07943278167015a02bc5a3819b0f622adc0a885828283354c98a879912ca0dcc0b7412b92ca0cec3b68d5325e5038603180d3018601fc0418cf9199e34ac5b287cf06ca04ac5fb80e117920ba43de846706e60e7c557881125b628f45cc92ad07d62c740578af081c3020c0318cf901a634ac5b2812b17ee333c1b287cf018601fc118814106e60384234846505de0e7c1de8b9881c30d943fc841f08362cac60f85ab192e24f40709411148d04ae0418017018601fc27484e7033e1fcc41a8b2306a20094095406381a6020c08b8cf902d20b4c6958b6500c606a62db8aae82d3030c03f816906e605bc5a1817b80be29e20b7c05d00c22a420b5cd53262a1e1c341950681a7030c03f8083022e0dd406985b50e1a16fc169816992ca354c22f41439ae22d4c59b8203165d05065b2812b80c62aba085c5432629034e06183750e2a030c03f87bd09ae008426f85430661030e06480df0185031e2da8c270256045a061c0c901862f4c3ed82f70106311467c847508e630ec45b835d185e031c54b8bfb075a034c61580710b3a16ac584859f06922a3461388a526a607943b68d1f12d62c4c69440d399f203240418c4501862f4c3ed8c3b06ba22dc61780c7152e2fec1d6881f0216034c5bc816f0eda0434694840f0442254a069c10b019230ec67c807f010631140618bd30fb60d7445b8c2f018e2a5c5fd83ad01a6347408b8b090b6e309c23d8c330e06347c248858f16722042085ccf9019201fc0418c4501862f4c3ed8c3b06ba22dc61780c7152e2fec1d680d31a3a040602f8a8c81a715042d386a1185617ec2e085b3151a309c05981e50ac2274c4b940c7819233e461d88b7185e030c5e9835d0fb60bdc0418c450c5a192c3278c2b161203840698bfb075a031c54681011a3a0504518810a8283032461d835d13b24ab40f2810b8b66309a080c0c918760bdc1ae80d317f604044ee8a4526cd04060648c3b01c21fe40418c450b22124461b86eb0ece0b3a069c0e1019230ec3fc8cf90106311423b8475105e472495489e90eae1d9c6948d1f082a08dc4bc8335256e277451a8a3118661fc461340c78192020c6228cf9187622dc617864b1856193c58480e10c5a030c5e9835d0b6e2d2461340c381060324622880300fe33e423b847505fa031c61d87cf116e30bc0618acb01a62c8c8e4881b17f630740808c2b021618b43278b0902860e3407081a5130e2a344ed85b71462309a085c0c90106311403f80c718761f3c67c88b7185e030c0d7810b02822c22085c47508ee020c0648c4501a6472403f80c718761f3c67c88b7185e030c5658165034e050a080c47508ee020c0648c4501a6472403f80c718761f3c67c88b7185e030c565847300e216ac5848143034a2a32069c0c900fe031c61d87cf19f222dc61780c31596020c622811709ce135c3d887f50fe6059c613862918662c24303847b1a3a15042d386a1185618b42e080e1249e02c454640c3819233e40418c4501a6309c0618d1d0b4e30ac08087b10fe6059c6198b0901c2032461d8cf90106311438c8d2506ca20445a48a3b0c5a4a8c150889e820330ec68e85a718561fe417e880308ee11d459191c910362fec17c8d670e321c1c6198d251a3e1a941b2861f1811030e06480d30186309a069c47108ea032c30c821e8187032461d8cf90106311408b847b18661fcc3888d2502f6034c54680c3151e0db41f8914f16ee07e492c8d6d174a0b2c3b692c90215034e67c871100c63492063c0c90e2a308c06480f50e2e034c546407f819201fc06380df81be03d63868c33022e16f4613847b0b8a308a06fc70d1866045c54680df184e11ec38a8c2281bf16e438b8c2301a7018c59f40c780fe020c27384d7018e16d40ee862901a6115418f40d383ba00ac00c81df019e139c0eb812103ee13745788ac315a629c44f280b3158e0eb47ef40c780fe020c273847509be11cc06383490682108420f841b018211246578c1f165619643f4859d17ee325c1d68bf2818f005c063807f06ea118c07a80190056034c1f58abd07fa0fac03f80df00560f4c27381250e1a03d41cf80c7022e00b400c802102d61cd40b481011586004c5638ad30fb6207c300847b10a6126452985c5054a2134538410189ae) (ReplayFast.packedGroup 6 0x16616f81c922b5004e009807f00c608cc167805901920a845b082d517861db43ce9507063e1a2c095431f859e01fc11982a100b2018c0098b6105aa2f0c3b68cd70f390c76316863501e22d2a188c8ff14290bae0308c22812f025c68042cf80c608cc03f8471012a1e5452b907084971e54124423380c61e2439a801300fe016406482a116c2108416d82d5172a2f0c55e874d1ad62fc465c8cc306b208043ef86a50d7e282447e830d073e017417583731555018e031801300fe13a426b82cf04960c4402c80c90542318c21087070e1e1c546618cb90eaa332c1198abd0fa22fc41008d6c86231e2403142cf80c2092e3c4805916c1018e16787950622004c03f805901920a845b0824b08422e5455e8bf1040232e438780628623004c188805916c201fc18e82a10192135c3bf84bf27be541a18ec2a100b201843ce8c630eda1c3c38a8bc31972332c3e8939086231e54167c07f062201e4167431180fe35e217fc0f10b950bae4b782a085cb328c9c88bb2853b14dc91c429183be486a118c7d5033108565b688fb1721071601084df062106e683493b520b106de6178bb31a8a2c5a0ccc35d27ba4e9a078c47508e603c42ce417789ce137c0c08658813b333c31a8ca28107020c0e181c5185d020e54681c91539004e172871906e20c7c03f9239002601643c4807f0639004e17280130e221c5c384807f1986332c65c808311521df44698cd326e628ec95188cf178608eca62408385ca1c641b8831f00fe045c041877514ad004e38c82e506e20c7c03f80130efa1dd4047ca57022d004e0bb871905ca0dc418f87110e2e1c2400b808311522394469809d0026330c6658cb91836329c9b98a3b254623dc46793b700962f0c31a8b250f3e324a009c7190e2e1c441728371063e05dc04188e511a602743c488a900fe004c0d1808f17fe303c60b8c0b0a724dcc4fc8a3b0c0a23dc56381b71c1e2c12047c44f06e2239440e824d0042137c04781b918ba315c629819900fa2c3487781b7175229844c788ce833300b400c80210056383c0e9849915220ecc34c408f88ae005c238802109be06648269063011e0854914807d00f2060c11d8fa7158908562388473219a129c867419986e2008426f83b3075a06647078a0e83332b0c10a829880270b94472878902ee1c641b8831f00fe008426f801308c2107c20e85f921660a4410a8231053a0eb45eb8b9d03322f8a14ecbff18162e840ccc53905fd004e38c87170e220b941b8831f02ee2394469809d0f1222a403f84e709ae00ac1cf83e507d6189c0928331053a004c0cc8c17179e0c8c5634013805a0064010802b196a2f9c1918012853b00ac2738125005a0064010829d05d61262198cca317c62b6c191c93905d702b411f41998e2e14e40cc8ae7037e18148b54199882620749b98a3b147a23dc510888f036e0ccc3168ab3063a066204ec8a919a6333c6348c1f197a32bc3e7853926e628f4510809d06460bac1cf83eb0d0a181457843238042137c20f841d0bf22cac17f8bc8813b22a40d1845713f2418c3028601075a2bc4641935717ed020e38c82e506e20c7c03f802100b2020c66989650842229437d809d24710c7e03f84d70f2a1dfc02c808319a625942108a11114905de17283710e3201fc26b84df063e1e543bf854300b2020c669817712c90c7e03f8d2f24720c7601084df245217e437d877d0efe01e408b43118e8a0b0a172c0c90efa01fc01084df05ca48a42fc86fa85f34b7c22142e581921e54167c07f24710ac63a2922880ff01fc17887970193032402c8c3e854301640418cd280ff01fc3cb8058853b01644548c5d17fe2f5c1d6893884632c141d68b00829f417c424907280ff08c46658b6100fe17140a742318f2e032461f82e90461092e0fc8d468463032461f808319a61084401829d16c20d943fc82cb08ee11c4016802117861e0411892a91142306c3d882f9081e158c177870303f2512c125888701b22ebcad6429d853a2f0c3cb80c9187e0bbc5b08cb90fa22e540ff9258853b2d8414e82331ad6330a14eccb916c20a7445482b314864aac16595ad03fe0b8c5ca429d81920ba461f41518bd2054214bc4eb2351050609e8140851723446a9411b84ea046a12bc7d30ac1094e27f891a845f1f844d5422189fe1b1a10fc36f0715081e237828a83cb0a0c58341d589fe47ba0e5c7f5073506de45688e2828b0fdc0a241b58dba15920d7c67b2ad506b646f8206835314046e441a58842547a02cc83700b1067e13d8ce4831f09e40e5416b89f6447a0b4c51f11c1059e03686ec82a31f048b0414189fe49f2003c1a3000d038e27f848e81a711bca8540c38a4a2a7a060c18f18f901fe5b0806380c2318a02cccf900fe030c06980590d82200c00b80e306e6259403180c10f0e4c52060c0c319f2034c02c86c1100601fc071837312ca005c03187bd01824aa40a088b718162e1c046cbb304ca1e64046414199f2034c02c80c300fe1b04071837312ca1ef421093e30182139c26b802b17222ef460b825304ca0f9c5038627024a4cc2071c0c300fe33e406980590d821e8c0a088b701c62a9a0a0cb4f00ba2a72070c6f5170d03060618cf901a60164360842100fe139c26b801900560bbca1f8abd12ca119c503862706e60f4c0668125047d016602c85c100b2))) (q (q (ReplayFast.packedGroup 6 0x87c1368653055a15dc273802b272a1322156cadb15ce29c42c68ad684db06fc01085a101e24c5c18f42658fda11c400c847500560a4430b80cd0b0507f61f683e9067e0dc442f944b0de9077e273802b10522164092858a837f004c46e80c90026005c0fe87ed1a660bbc17489fd03be09945788b99179206fc60f426583be137c01082e924520bc4177801319f2006401688b104ca1c349ba8799269e050c929426583be004c17782e913fa03245738c1717222ef40dfc1bf2656099499141df819200ac273801305de0ba44fe812504da005c23b847515b62e1c5d981df181507f600b81fc84db005c064801308e200b400c847505de0bc40fe86170fda160c1ec83e90dde4d3a0fec0c90056139c00982ef05d227f4092802508ee11d45698c0316fe2eb40efd32b04ca115479c943d266106b646e84668193032400983ef02f7008426f81fd02e7237400940c5818a05b63f6814c81fb34cc64140d798f6333c3f68d328193004c46e8cf903b207741f7802501921fb43f18c71152a31ec4588c83167a035a064c01311ba33e400b81d903ba009469980c9029a31c464188b118f61c5c07e414d88e211d430e858281fb2a5406bc05d168d032600988dd039e0fbc0aa88810f1a137c010807d02e50096009802d019209340a687ef07d225dc9a78369004a03f40aa88dd265e22043a480d681fb00840a6801307d2137c46e87530792119a012c013029a25dc2a980190056033c01280fd06922374136414d829a03242a9801309ce0064015817b14ee03540ef816d035a08fcabe8136835b237408b8559049a00b400c8ac3016629c41b987bd157e0ccc126802d00320f5c1f68ac704460bec55d826522f505b60ef801311ba00642a9802b02f603540a68a7709ae032426f82ad035a150c19c839f07ae0fb438a816c835b004c46e81ad25810ab617b813683bf0cc415681df0026237400c8553005605ec06a814d14ee0324126802d06720fb422a833486730934009802d003222049978793066b088c17d8abb05b643ca198c2ad002600642a9802b02f603540a68a770192139c5c682f7849a00b400c83ed04460bec7ec42ad8026237408b80190aa600ac0bd80d5029a29dc2738559055a04fc05a81d3160204840fb900107ae043c5e742ad83be004c46e8553029a05ec53b80c9049a00b400c833111024cbc3c982f683bf004c46e81170aa605340bd8a7700320324126802d03be1564156833106674cbc11182fb205d0cc6126802d00320fb422a82f784460bec55d82db22fd0ab600988dd022e077c2ac80190aa600ac0bd80d5029a29dc273802109be04fc0e9807d024207dc22a8f8a83bf00642a9802b02f603540a68a770192004c01084df055a2b6c0ef807d02fa074c0fb83ed06610ab600980190aa600ac0bd80d5029a29dc06481df0026237467c8021262e3f9c336871c82f7004c46e801307de008426f817b03fb13bc233417b839e137c010807d0192093400c8013005a05ec26f814d09ae2d020efc24d005a00640bdd23905de088c17d9252829b154c00984e7003200ac46f817b07de077430d81fd02be2f440a6417b8aa6004c00c802b03be25dc0bd80cf069200920efc0190192154c009802b01aa0ab40ef82f706630bec19842f791be4b2c349932e83bf004c46f81df18010ab600c85530056035400988df019209342738477005a11d41cf83d707da049411182fb0662170c0ef816d047e005c79a943c854311dc23a8f771ef250f20b6c0c900260bec1988373005a093400c82230042137c0158ac3158e2aec57387bd05ee0d6416d87f9278648a455f869f12d60a842078265254e258c55982ad02da451a198c0190aa600ac06a833100ba29c2198c24d005a0064111813f1fb10bee126802d0032088c23b8471059f050c3f582338e921b9a0fec01307de077430d816282f725dc46f801900560bec13681df019d036e0fc847708e22fb410081fd196a2e443f5863c8193004c06480db059e0bc41b88553005a0064388823302f60fa41f6834f0456098a0bdc0c901b60b3c4548553002608cc1f4817a8467005c0098d330e2e0bc41b888a909ce00b400c847509be00ac239846304660d2420f831d0456009498080cf08d61964482432397660b445c3431f89ae137c922431da5ea004a167c01305e222a401680190f5e1fac3f7817b04664bd4115423385e222a41b88b5882f70bc400b8117002600b400c83ed10be08ac37a8719171611ec5bd40db802611dc23a80db16ca200c41181a5002e05ec3e592a30fc61fbc51d8b5b26ce2cda0bdc7571046200c23b8475002e4d6c3b387cb16662d5c3f58237146a2d4a06dc0c91152004c1198b4f02562d6c2a98019005605ec2a082cf0346077c0eb81dd14f2033c57a8ab706ce02c406d897715822cda167c1ad26290a8620f80e5032d06b600b81170026008426f922905d2119c425885f00f105ee06488a902562d6c08b801308ee11c45a1847b16a61fac3a481ad0dce2adc0fc817b0542107c1368b37289620c41d58a9316750a8655b801309ce008426f802b00fa2bd40909315034e3fc43cc810f08ce0f5c59d417b83be05ea095c1170e1a16fc0958b52846722a408b88b116b61c345a98715025711ec5a140c98026237467c407f863a18ec57a40639936328c5f187d10331) (ReplayFast.packedGroup 6 0x1fac018802d0032022c6178435087241341fb887104560382045c0130042137c338935b2452022c82a407580261f8c12580d5004a33e41638075185e4d6c05e8bb280eb33e400987ef0fd6009401084df117a30cc5e9935b24522e947dd80751612353c3ab8767186e08dc9b394eb146903560128cf9058e004c61d935b177a02f616b900e806300940098471003200ac018808303d6035445480bd0f9a1fb443387eb0fc61fbc90b8863026e29c45698adf15ce2b0c05990eb21e21ae40cc40bd827e0094018808303d6005c0098d3301aa22a4273847708ea00ac0858acb14e22bc40df8aef10ae1f2c339881b024a2b1c7f881df017a18b49db8a6313f619dc29b8248817b3fc40128acb06c211c423a802109be11cc078859d00fa2acc06c87a50c7602f42a641df86c22bc4273847109be194c56b80dd0c6a153483380bda2ce017c05e916e837f139c26f880715f63e3431a8ad682170354012803103d6005c009810b0f2a212a085c47708ea2bbc085413f81aa0094018808303d6005c009847708ea2b6c09f925f0217077c3e540d5804a00c404181eb19f20354617810b02f61c5c5a782df201d042e56d802503d6004c00c802b0fda1f8c3f79217037e0e7c09b40d599f2009401881eb0106004c00c802b0216087c06780d50fc61fbc0fe82c681ab22d40128173002e004c0bd8d33045e2bc4641821701a908be27484d708ee11d426f82fd09ba34cc3e58bb9047e2bc210fccf9004a00c40f580830026135c26f87ed045e05ea085ccf9004a00c40f580830026135c238801908ea137c015810b043e160c06682fd1a660b1c117c5b90a86092210fca8d1596006401580cf184e180c05890ec821700945658013003200ac3f687ef242e336461380d58c0643b2018c025002600640158031073e042c3f688670fc61fbc67c82c701aa06fc0fe8acb184e2f4c30180b51fcd07f600c802b01aa22f49ad8c7b15ce2fb45de8603016a0b5c87e41bf804a0b1c0098c2f15b631c46518be3037a0d8c11792ad26b6266c5d982d716f9042e01880250026135c26f810b185e2b6c0de813f19f2045c0b9817b0b8a150c08381ad90be295a09fc025185e0e7c009847708ea22a400b8aef1a6620046578ca3081a0d8c21f899d24e6204a085c031002611dc23a813f021605e6012801319f205e401280f4827f004c26b84df027e33e408b88b502f616f42e28543020e34cc187417b804a004c0bcc345058d05ce4008803058d04fe018801308ee11d4085c86b002e2bbc3ca8471150500c6018802b0026139c9ca4031804a004c26b84df0062162c5658adb0392092429b85430b5e16ec2e28ad715a62b9c45e836319f24f4c4628a4515e227ec31a86768063139401840c9985618d462240af85be0b7403f8833170618d45cc407f80fe2d92047c01310f621fc3bb83328063004c01281e7242652dc5658adb158e00c404782df05ae0b7455b8abf15760ddc11d874f002e4a2c1a987af10fd023e0128acb002641341d08105021223645614031958e10a40c5842d157e03c457882d715ae18d44eb4025802606fc04792f5006202bc01084df0bf206fc16c8031015e106c20f802109be17e40df80c9004a05e40f140af82f6023e018841f0836008426f85f906820d2c0df84d700320324012801308ee11c423a802b07d20fb4224943d027e1fb42c180cd07b216ec0854031837e032400984e708ee11d4015803107ae0fb4092808f02e611a419f8337063e07f4a1e823f1575023e009803107da0f5c1f481bf0192009401084df08ae023c05781d300fa05e6156813f8056139c0928ad31622300c5bf8179021e2eb47fb8b5f05b62d1a057c457022e004c1f683e9037e0064064802508ee11c423a802b019a02bc3f6858310ea04fc37a86e719f62e2c15086b91f0a3e0ca1e413f802600641f483ed005a278a057c02b003203345698b7f027e3f6c7928fdd1e4609dc42f8fea811f00ac273812500320a440eb8265019a2b4c5888c03027e30f2018c1bf0192009400984e70056023c46f846708c6075c0188369063e0484132923915a61a540fb408f837e004c0d681bf004a004c0478c71015e320c136845d06ea33e44588c7a815f03240478a77004a2b4c0df8013004223240d2933b08c62ec4440931703020c7c3bc8af2811f06fc00987ed011e2324699833708c5023e178808f00260cc44bb8bf708e211d43f682ad155e0d6c0648af1015e078c2c181a309ae008426f817d262e311c078821f183e325c2a183ab26e203742dc8aff0139023e047833105ed0cce42b834f05810cc600981bf019209b418fc0190056309217bc62d01920ab40f182f7037e032400984e700562374231939514dd0bde238847500261fb42c184d709be2d0410fc0130fda06fc26b80c909d211dc01384df020e087c08b846300f20cfc263421f820e139c23b847108ea21644888a830f95023e00987ed037e11c423a8021043e160c178931705ee13a426b847708ea009c26f8f65020e1f2c2638859011d0bde83381bf09ae004c2748477004e137c2a1801711ba16e47b28cf9098e48cc14a8b8711622e42178c4d709be2d040df9238855b06fc26b802109be074c2dd807d2489087e0df8013043e0dcc136c8dd08c5087e0568013034606fc00c80c909ce137c01580cd03c6)) (q (ReplayFast.packedGroup 6 0x1fbc1ee91fb0ce502f65a78b87002e11dc016801908ea2f8c11182fb00c63cd43e687ca811f004c0128c2f162e102c0d881e703d20f8c062934718e22f8c3f08063170e1e5c997406386ae0b2c23b8471076a023a02cc025185e2c5c20581b100620b2c009847708e201641cf806303ce07a41fb83f5018a2e1c5f18c7106ae1f84047c43b133a0a94668830d193607e43f5856280c700ac2738127004a30bc58b81b109be008403e80131f7606dc7f8935b02ea196480d40598056139c09380590b16529456d4059981600946178b17081600c4165801303ce07a468c80c5268e02b46388be30fc20d5c1d08c61055501265f683b5172100c60318cf900b200c4009847708e211d400b88d7118a02f406a80e10e12012404780cb026e03645f68b91076a41340a9886b15de05b469c8f9f1efa156463d40d983460d8c221899d24e603643f6814d02a64e9c07840e9818a03669d3880d0fa62f6a065c0250026139c23a802109be04741f181e90cb2413406280e9035a0ed45f68bf717b62c040cc8bde811f068c012801309ce11d401084df011e04740f48659018a03a416e81ac811f04dc16e82d717222e645b98b691a0e208411d8363087e07144cc875728cd01260d1802500261fbc1fa934706d6214406581e911b2086c08e80ad026e012406c82dd05ae0d2c3dc808f16d101268268049182e303c1b182f90ea101261d18d0517222dfc1b082f9009104de2068407183d03660d182dd05ae2e445bf8a7d16d24d2c11d89bb01b20d4a070c0d5017a018c67c801300b2068c018802d003204dc3f783f5268e032c07082270e1e24aa070c0130fde33e446288d7002e11dc23a917102160cfc1aa88570f961bd440d8b91165e2e645c38b8b01c20aca09bc0d5002611dc238802d0032088c167803100b2018c05e80d5026e04fc0168019044633e400988c511ae00940bc816102be05dc3d888630322050a0d6cb9117322dfc57c8b8303330d8c3344191872e1bd42118b91165e2dfc4b68cf516d105e60168019044633e41cf886b0dea08520afc03100b2018c05e80d5026e04fc67c8013118a235c01084df02c205dc0a18829073219cc03e9292828700c40b0805909ce00ac68c82ff024d04fe02c80190056345a09bc02d0032088c67c8013118a235c0d180250fda053406280ad02a6051c0f4921301e2042c0a18231196a2e4466787df076a260a085c47708e208ca078cb6d179e0b74683904c81ab004c06a80308197032c0a640e1881a28ec52388f71342223c03fc44305be01fa05ec013006202f406ac3f725e902f601280bd0e221c3c1758b3e817b00945bb806319f200c4009802d003202f41fa886b04561bd205ec06319f21e240318cf9017a00945bb80590062004c01680190ce621fc5fd87b90dea089c1158b1f268e2e940f489bb047629ac15f40bd804a2ddc009802d00321fac3f7886710c630cc5e9822b03723c9c101807585064092031c031004a004c01680191152018c16388230a9601d49ad82af0456025c6198b7717a62e9410182d12049025e0098025058e4d6c00b8d33017a22f45f68b9105ba025a05ec013170e0c8c5f180978dea0ed4438904c80c71c5c00988a90062018c0578075012d018e00987e3002e34cc3868062812f00946968b3e80eb0fdc997406380261f8c0128173115201640188063167e05e46b940638fc611dc23a80170f9620a4454811701c2018c9979451209a34541da8d0716e5018e00b815307ee0fd442f816d02861bd48bf90f30ab22dfa02cc031004a004c26b84df00c601d44548173022e005c69982c7012e016404184350872171482685430359016600988a9004a005c69982c701c21c5c04b883f0e1a035405780bd00b103560098c9b015e0352070c70d0e2e00b400c937513e24cba06ad14904022f8c1fa9450817b009416384e709ae137c336866322b245742d68542815f0b5c16f8b6f1665025e38b802501ea35cc59f407580ea33e404b8013002e235c05e80d4812f33e403a8013002e235c05e810b25ea2e42045c0f1191d01d60318013011633e403a801701aa042c04b92f5170d025e0188063011633e403a8017002634cc070847708ea042c18e809716e620a433987cb0f1e212a04bcb99081a058c056815f021a0d8c00984e706fe2084a528097130a4d946839347019629f45bf934b27a6037451d8b8311ee03c4316888e812f0d8c52f8a3d27a6025c60f840d111e18b431a80f1180d025e4cd8a5f0026101c21f84430742025c09b93b70c6a02bc5ef413797ee032c641409793ee03c43168191012e19da070c01319f20094070810b25ea2dda092c62d01e20322085d00f1e62404442b82832039038600980d588ee11d47988aee811720240bd4075802600c40128083018a4d1c45480750392309c5e981b30fa60d749d38b09147a04749568bfb0116058c0568199055607e414783a881170094009839f07ee21ac9e18b7703f21bd203ac013004a020c9a38c2f17c606c49d38b17147a291c08e92ad1342302c51683a105ba4f0c5c381f907ee1d3c14c40638062009400987cd0fd61f8c3f78075017a022c454886710c6058c05680d50392326c5f1806303f2080c14c8b8681ab30cc5e9819903f2080c14c8b76817b009461d81c91945022e00987e3004a33e416380750fde) (ReplayFast.packedGroup 6 0x95c31681a30bf61a82024c0250062009c0638c3b00921c3c61987d10e322cfc1b28707186e005c0098d33188a33e42d985a70b8220446138c2b151a28ec06e92a3169222145204049804a00c401381171846012c59f8711009230ca025c02505d5012623d8c270b6e0402018c01311b6009e0128013004e012467c88d718760094013804919f2018c5e987d506ba004c018885910ca30bc2fd84e708ee11d426f8473002e23143e58c45100e201457d8c2b019230dc7d9808b101a124451d8a45184623dc4fd85bb009619d453b8bfb036604745844049804a009c018801308ee11d44548173022e005ca1e8049058e30ec4118d3326b62d8c3f687ef174a30cc6138bd308f6308c02c807f167e080467a407f804e009445481170026005c02482c71a661fb46138477006205cc23a943d10462d8c619847b0e32308a02cc2d50e322cfa024c8a9004a037c013c031004a004c27484e709ae11dc23a802709be01640b9807f073e005c26380490c461fb469987cb058e20a40e586ab011e0a52024c02708ee13a4018802500b205cc26f84d7002601fc2198017098e0e7c454802d00320124041808d07f60b1c4118b63052a08aa046c03109ae00b400c84df0e2e1c3411484dd02aa1c542a1865a81070124013847709d200c4012805902e6137c26b801300fe005c263839f115211d414c808d012e0ea43f188c30f96345441483b516e50126013847709d200c4012805902e6137c26b801300fe005c263839f1152020c046808f058e027417680490752491c45e8c0a813b004c9ad80252af5023e013847709d200c4012805902e6137c26b801300fe10d400b84c7073e11d43f188c30f96345441483a10d6602f2046d45107f5020e018802500b2004c03f8017073e00b400c802b01061bf469982c70e1a4dd4114882709ba1e6465d93148107009c23b84e90062009402c817309be135c0098017098e22a4016801905da1c5c04683fb0fd608aa03fc059004a05cc018801309d2135c23b802d003211d401384df00fe187404781a3010610e40e481b1268e005c5f18b17287a131c08e80e5209a302c0658b4f05da02345c387eb04563caa047c07f00b200940b98031002613a426b847708ea009c26f8017287a131c047904d202200c4009802d0032055404e84dd0e2e1c34461883f0452345417a8201204d027683488a9022e00c40098025005a00641fd82c710462d8c2af86b90aaa409a047c059004a004c05782d70e2e0b1c9ad8bb3117a2ef203fc017002600c427384d70c461fb401280591a660b1c38b85bd0b7205bc41f40598062004c23b847519f221b4432885900c6005c69987cb00b2187403f8f4909ce137c57d8801100e17ec04780c5076e02747b240c595ce2b0c5788ad706c61f5431a821c813b2fdc31a8bde811f2f8c1db8ada80ff06f40e48ada80b300c453b8cf9011e018c00984e709be201c1a8834b1002200c57d805917c631c46578c8719460d5c9d3866914762c5c0dd811d039a302c0cd83a11201016667c8803100e023c03180310bf6004c0e4805906c603a45228a4713f6268433a86790a72027464b8c4d081a1c6403f409d839218d431b8c6916561c6408e8b65026e0b7c221405989ce137c57d880310020d2c403802b199e323c02c8635023a0c649c78f8c811f023c045c08b2779023e009803110b22194197408b804a020c018801310b211dc30e81eb002e3cc41924063802600c442c886510da11dc23a82fd0f960cfc46c80630aee4ef2031c4e709ae4d1c194404b9042104c441804b111e0494584405997da305c1ab8ccf07424d544cc88f7276e012c316809d01162c82018c0310026016403180c50f9a1fac3f187ef011e09341658025002622a4163935b05e64cbc1cf83e101aa07241af88bd1d0e2fb406d92ae81ab30ec619957f17a503160318059002e00c401280131a661e5c67c82c70e2a035445a80c481ab018463440c58026005c012803100c61e5c67c8d33058e1c5407a816e80c7005c01880250026018c699808d167e20fc047408d802e004c69980250e2e0b1c04740638062009400987eb0fc61fbc0318c3b18662cfc5e982ed16ee080c418839f0f2e0c9a031c0130fde1f8c3e68059006207240318bed166e22f41b1880d05ce291c4ba8b9c80c7004c3f1803100c61ea4047406386ae01640e480130fde1f8c3f5803105960bb4173806319f222f42af8b9100922ef4668840918c1018e3cb803080b300c401280130042137c617805900c6068c04181bd01ca2b6c08e9347018a302c5f180cb169e0bb41738b8724520232065c025185e005c16580130042137c06580d510020dec63c845e81ab00946178ca302f651ac51640cb98e21f843f587e301aa326a031c025185e00c400980cb17c602f43e687eb0fc6326c0318b4f01ab080406a406385da0b9c5c38bb30812018a06acca305962e4c17282e3170d02f60128c2f06ae005c165801308ee11d46998caf081a02f43e5882918160e8421d899d054a1e5c67c82c70e2e1c345a78c9b04022f72065c0310f1a005c00987ef1a660094018802d003211cc3cb8cf911020b1c1f9870d0e2e2e1c64d8b4f044e1e6438a81ff155a314a05ec173011f1e5c67c4059804a30bc01880130042137c03e8b170362102c02c8829011e06dc48182e7017a))))) (q (q (q (ReplayFast.packedGroup 6 0x10b401641cb95a247b45728da6839326dc4ca8f11115e3b420e2c8072901070e844813d1fc907060c5889d0cad06f60de8e1e811b13dc04641bf885a4cea0dece31115e38ca0ddc5850c8104560a98114837304f4ab041b7812a41420d9c0891f8d06c6370807c835b19844f9419ba3ea41120ccc09300fd03be04a8fdc81cb01b401c81ed070209e4072809b01dd06460be804a823f007408f418f82aa041402185070b0255cc31c8693277a32340098e3a82db04140b640bf817e2ca20bdd43d080505e618d8153274505de42c926082e7054c321416f89ee1984a99416d8af6549a0afc5530b9105460a48393024505362b68b50828b13d427b9072828700549ed40dd8e5a037209fc72b29f504de3949332825f12f462d40e3825e176c071412d8262409a095c69d2619031e06389c6824b13e427b9094823b12f42e841178f024272085c781214904060ab856681fb211c73d40fb83b224aa07ac5690f4103ce098940e81e31a4c43940ef91de1344a0f40e9a64a5002072c131013601ac0f6838111da24b47c340e1850209fc83440df9572028694a80a081bb17c40564009826a002206ac53301a9035e10c94c481ab19ec2f38afb0a1602b428580d70f12035206dc039031d03665158c6681af21bc64a40d582a24812065c19d18dd00061848000819301ac8e040c792b2533a009c013144d031600980ee817f004cab340bd802603ca05dc01324e902c600991f8815f004c41240ad802613c201ec27921b500be01e802e813b17543684097a9664ecc42c83250c45023e1959451111a15d42e8408d8baa1984307408b899a5322041ca23295501fe29b8249262a4c7429b87810491002639485db07020024103406384f217f202cc5c90e2a172a025c1471199012637488850b0a1d82017c4fd0e4607b44af89ad134a23c44bd802f11d1000605f8001017500c6009842b2acd00b60098b0f185a228a015c4b327cd009e14287b6804b201c5a640219fd63f6c13b8fdc803313f4a7940138092005c0188cf9004e00940098019004216fc2d985c118f622cc641920326b60a2c6998b11175a1fac3f78d4518ea2f6c34381e1152e05146018b7f1a0e19f2010c019004e197c01085b50b8604b402f8a948043008400c8049006233e40138013005631ec4598c8324064d6c1458b11015e2eb2015c017004e004c3f685b71a6600ac02f80490062023c67c402b809200c40318cf880430064024803119f2009c01088b30056317463d85b700be2a9a015c0270b6a170c38b816f168d008600c8017004e004c01085b50fc603f2010c019002e004c06b804906c60084013868f0d0600c408b801308e211d43bf8bfd05a632f43f685830b3e16dc3e880ad160601fa010c0270d1e00640248017006233e4009847108ea1fac3a4810b0e1a1c44699888103f20e7c04588b31062320c5fb831b0b050066024803119f2009c00c85410d3600843868711012e005c00987eb1a660232010c0270a82154c0248031022e004c01082d324064d6c145823d08f60a346a28bb6804300c408b80270a82012467c88b30042170c04140198aa60124018811719f2009c02580590b86027400c82d31166008662e847b196900660258013004e01642e18049002e00b400c80210056480c9ad8d330f9a1fbc0588c5d161a2ea411e8bd706c6102c16b81db093202ce1db87648163009c145801326b6480c2a98031022e012c02c85c3013a012423d828d176e02be6a2868717fa1e0491c409d802e004c3f58d33013a02360468c68813b1c44024803119f2025e459808b98ba01845ad4059809601240188cf9004e022c2d4809d00b2025c031caa711662aba02cc553009200c408b8cf900c60164169847b1166317204ec031004e004c23a847310462f8204bc049002e00c467c80130fd634cc02f808f98ba22cc634408d80261fac38880171a6601845b2405980920d842a980170062045c67c8027002632d40e188b305a6480c6998b1b1a1a0162045c04b0aa600c401385cd01071c5c0b7812a80c72a4423d8aa08097012401385bf0b4e1704025836106c62a9a025c0490026012c03187eb00b232d45508c8b038603745b34063809200c467c806311661c3c65a4063802e004c699870f197901663f587ef17cd012e3ee8049004e004c0258059016a02cc5388aa7028a204453e8a3d255a334202cc04b015a1abc0138013005a006402c8bed154e1fbc0588ae7028a0fd446c832b06d6089a02cc049006233e44598063006233e402488b300b1018e00b8013150a130455740598e32017400b8013166e13045b2404b8fba012400b8013009601644088a4521a601fc69987ef17be018c542407f806233e402488b3192e2abc031c1c31ead016602480170062009c0098bed191e2a9c3f781c301ba34cc07d8ccf123e2484869840d24ae33044cf8a311cb215843168b210bf61a840e88ae700b22e4416e942280b30fcc997404b8092004c182804b191e2a9c0e180dd0bea036c38c8b5a80971f74024803119f2009c0098811147a29149568cc121a6334433f839f086a0edc0258ad7028a2e0a025c0310026095c0e085fb265e29f2024c031022e009c0128013018e30ec02487cd0fda1fac3f78c2718662f4c23d835d184615042d385c1102230ac5468a3d01ba02cc6608b4916ce) (q (ReplayFast.packedGroup 6 0x5234020857b0912045406581b0822b17640848114821f145404991bd053612bc644818d0dd2043c808900d0cde406c39485d5286627ac4f78959145207bc444900b18b64072087c4af27ce16140c68531237a0ad402985f9291a08046448a5102ca17ec9fd932508b202a492181f702c2043c5e281eb0406167cac58881027a07f44248a6b064104f684d900513e63faa087d0671fbe06b47fc40b581264072054c4af008215ec3818488811b14dc98a80a902de0ae428a80891f8621247df82210116286c7dc92211cea3f340468129027a2b647db40a98a6e4c5415c816f002e395c03684b10e3e14543ab853700ae02247e686610152494c2b786dd04ba1e5c0da828717b22b847e984d5053651dc442849d0492167c65640a981123f3401a827b03da02a47db87971fa6326403095471432286c4a39221040a075405a82528153016c0548fd3021e3ee20bfc7971fa502a6051817e80af12c429693f30b2e1a1c50580570152062c8b4820082df05bc25582c90a6e003c237801706320cac199871f097a15e419887350bf61e5c4408aa518bd0cce29b800f08de1c7c03681f10af2419c13e8c990f2e427a195c16f09560b2429b800f08de005c18c871f065615e41978ff500d60cc60f89044865f3ce418e432b895614dc007846f0e3e01b40f885791eca0c7480183298bb61dbc3cb820282df0b2400b8319002e40fc29b800700fe15e484084bd0a2a0ca483088490442022c13e8a1514363ff4912922102fa05bc18a8553253240aa194c4bd0a6e001c03f8f51065240ac02186dd04ba0a1c2438bd928924bb49c043299ea214dc003807f063a3ff42bc9081021e1e5c843410f83da09ec2ea86610a2a210caa38885142a286c91289bf24424dec322810f01190c7622a817d2aa649c49929487003a475a18cc31d06310c9e2f9825b248e086a18ec537001e15e43c6909b208e12ac237806d0e5207c218cc78d21050c56394912126420a6c1bf807b17d60074ad042c98572066429b81b309560b240448fc30f2e0b1c64c8cfe859312f429b8089036612ac237871f0eae0c5492980430ade1b7412e8ae1050e3efc24392ed00da135426c82c903e210a421593351f990c5604484550a6e06cc02384ab08de3efc38f851500da09ec0f88c991f9a33fc34382ed00b63ee49838fb685730224147c78d1f9d054606382e502a20a2406382e505720a3c0a8c0170f02054418f93f50bb242742898a5102ca4fec8249007063a022c7f6906b02060c540a9956301a2167c18c431f85fe0c7c842432380da07c218fc4ab08de4124036872303e10c76330851313e6161418cc4af27cd0bfe2bc909c82a31e3485041238a26198496940a98a5a1a1c9f98597296a004400d876b1909029e0a880a90dca0a1c2f98123014e468a172c78104c90b86143950e858f09f47df414f896e282a045c27d0115031e00b814f063a346c0499013063213dc2ea80c720de12ac17f84f705c9031e330902909ee46f414d903d0f1a41dc063903d0a2a40a4170941d058e14ea18ec78120f10b9e1c88ab8829f005c1738d1b0126404c3c6903d0f0241e4394851500da417c27b85fb20ee4b5c0a7808b1d363fec50a93fb20de30c418cc57920e90c3e9fd946f23790b9e049828709ee005c68d8f4d207a404c90f806d20f21454394879720f619b4173906f08de12ac0f8930920ea176c4948ffa85cf4fd40298531198a41d208dc13102361784173409d8cc20272186c84905e90b6628982d885ff271c6ba903c840719b41014257910a095a17dc72320710be627c8511094e28fc87c42f789fa4ff452441df83be23aa17ac599142a53e2179c881033a21da178c45308920d4a176c18105d705240f342e78702567a172c66128e90b6628b90d885a73f8c8308ffd013604c40b4903e85a3243c9d542cf8b322692165c10502a607aa04bc691012d0b1e25282bf8dd2063205ec5d10b9e152405e42b3828e078a0bbc5730a0e1a440bb80250afd05fe0a98aea8107147c8a68082824705fc1c88122855b13fc84441ff87f207fa10bc029042d0aae258825e854b12dc89f42a1a5922ca214fc22b070614c44654299812a416a148c3af23210a3e8de8198851b112c10f91908517440444f882d01590a26049901e837714c402988850a26199c4e281bb190226fc14d86e914d2191c2514257853e095a13fc06d0a3e1ca414f855718cd06ee29880530cce147c44289cb138a320451489bf0dd2319c25184d1037509b64e28b8084af1ca412b8a3284cb02247e8425794561d7a12ac13d1fc1092e29181750796510403b4249a1524c9a11fc52303da1ca4154827919c1077e0aa869309a6041418b81de838b12dc0e28200824705240914145ab060514838423d81123c8210ec5930439022e27f808a846f13fca64416b80d605aa10ec5330439085e00a821682ef17ac0bb421f8686087a09fc6cf027d08ce28584c6846312dc4e1416b88da05aa117c8a923a908ae258849e844f01a4144421f869a273a0d0c5231f5d031606281a0836706cc83e421d831246fa10dc68722e9085e2a780bc842b06dc83e40bd817a1672090c17d0241080e330909e840348c49718352830b061405741ff8d56418a0e1c1c320c507f612a8d551ab20e9c6ab41df83c63cbc0f541db9cf639e445c8e4e83a3) (ReplayFast.packedGroup 6 0x2a4ac99034815346f414d84ad08da1c7c65b80a9205e02ae8118323206102a64af89571352066c8214063801e00c629b925301120994585827b1f7d003e007904f001e03e401880630a6e005c7a094b1057a0aec5e685730d264c9440c811c80c700c407c800f0a6e02a405594b1058a0a6410a806318d64162031c4ab08de145400b84f90e3e05bc82b85730d262e2424580631fed02ae054803101f2003c00b80ab024a4162055d48d0a62014c650804300de489c5a8814d261602c49b48c0501560cf41a480eb054102a601880f9001e14dc00b817701ba52c414c8215204a41642378047015203bc06d90570ae61a4c5c486e31fee4134a10903881b714cca03945b209a40e406d8ff681bb05dc29b80172962037482c41778a0e14dc00b84f929620b1414c85150e3e049482884ab02de415c2b990e517121a4c35786c90db23fdc5fc8c510c422854a02416f89da2ac4a2688830b0a0a6c6258bcb26f1049614c853729624fd482b853128b63fdc5288165237a0a6c162801709623244115818d01de1ba404d8889144618cc9358129193900c6007803120a903e6007829c818f1ca406340e7939618bc9bc400f8f02003a054c18f11d500567ed8fdf242a3fba007c031002e003c054907314b61e3483c90771e9a15e4349907501823fec2f08015094a12ac83791bd0f2e356c9f3829b20f61ba42c288850cce1d8200ac57920ea1784035907901ce41bc237876f0cce0052073c57920ea41e42ec91bd0f2e12dc22c881928ee41ec44280e68153003c68d408f8cf64b7200ac79720f5003e0188015011e1e34007819880c7061c50a400f802e003c03180a91c2640d2054d085008e144423790a109f2003c01a857904ce2e2484e8fed200e026c2f088f32091018e00b8e1300c6420c7b4903308de011c872826717121b2436c8feb200a2fe464e815720d2036c82340638a2a141c27c871f0d2615cc87284bd04ce1abc36486d9004a2fe464e862102ae20dc39c8a15143226c44a3806309564de42c2870d0b8d018e815903f1fc6018c830400f8f1a049484a80a923ba14dc83f9097212611bc255800f0e3e12f407c902f00861b743cb9043090e426403684d50cce2e044429309139617845149001189605f498740f9a12e14dc007909301f205465c081218f2e426207cc71f1eba271c4e2895918a2400418e817d20ca0a1418a9042815314dc83f90970af2003a047c015006202a407c808e816b14542ee408f802e01bca46829f011e02d207cc0a9002e1cd404784b106260a240c686e90e6a14dc28a80072016083c80694ad2839023e258818d0dee1bfc298806f291a08ac9b493e719220c4c28380530bb2521c22c82610e6602bc49980f90d26023c68140a981521e3484a40a9802e14dc84b8007203217648de904305360484817845927f612c436e818d27ce4a64a2485a50b3e07ac05481608243145413d941d09620afa00ac031002a048453f808902a214dc7e38fd11f9e11bc0238c6b262a3ef446094071f6e3f0c7df80db17123ee20a8c0890a6e3efc0a88e1324a5054629b8fc7262a23047db8033008e11bc27c90e517121abc9dd819e824300c400a80890e423f2a00ac031002e048453f850705b214dc0a884f901123c847e88fcd1f8e11bc25593150ae62e247dc806b0bc21dbc0698667136612f48728cff26f2121436486d902ee161400a8cf082a329fc0448bb51f9d048616c80310a6e005c0a88a7f262a02241328fcd0e3e12bc61a8fbd19223edc60a86af163200442b9850709f22e240908fb91f860a147698a15143251b44a3800d0415054629b9315011229fc7e780dd8ae62c642578c150d26154406e412182ae1a4c0128567191a1a9a08ac8a7111621ac1ff40dd8d9a1b7c2b98509004a4ce494f40d79eca199c7b9408d8a6620f2018c08d02a2045401885370eea005c0db846f0a2212aca5882c5057a0aec5e69059067a035c7fb80dd031240e411b904d05e21a1c9ff40dd9fee01ac3ba9059095611bc82b82fb03e1035e3ba90590a6a05f403e801d207201b439180d703e2415a06bd1a3064d027625e8c6f090500c6046904f022a0544046806f09ee14dc00b94b1058a085414c846f0956035c7fb806b0bb6027482c871f0ede034c090865f0cda26cc82b905d097a4954a268193262e062410c881700b62e3c2c280ed002204240188656813b14dc16294b100de005c284809d20ae14cc98b80dd002249da04ec4ab0a22562c24a85530246027206bc2990a6e085416294b1002e05f406b90590e3e048482b85330be6513412d82190d0e086c211932528024aa2090c4ab08de14dc33081f1097a313a06bc17d0242035c82b41218a1205f42558511097a562c36a84870aa60054008807d09c20484094809c81af513406b825a82a30544046904e82a3023408a8997055504f682d81bb20ad048e2fd89351fb90456046829c821f05f487190c50321032e22a82ec818f0aa4633408d818e0544046816f0a2a1d5c29b8017021e12bc644818d0dd2032c08a81230e6a001c994866f20360a6c2ea9433194a2222091c115012656f208ac4af27ce16140c686e919124fec8de8a51053605943c681151112288c512863313da048c7f4913d20050456528816527f6145409e86612135032e25793e70b2a166c644853100a6))) (q (ReplayFast.packedGroup 6 0xc403f905514ae005482b905d001e12b43ba905b2b12271487a903880ff0054018905d001e00dc25684f50a6e005c34390551e82295c91c944d0eea14cc0c493f520b6414428a95892826271c4e280ef08b626c4082847d26f226ec0f485530b0a0a441ba85ca80631e2400a800f0a6e295a00ac78d014600c40078017014a024c050807f002a1e048f084ad09ea11b484d8f6921421a4c060900500d617843cb904721461ca48bb4015816a028403f84ad09ea1e0405880151eda4214aca86930f2e0304085830b200d005605880a904ba14dc3c089a3095a13d423686930f2e0054a2d814b02fa13540f3845514e50056349871f002a055c22a8ae1099e52dc15a82b702124c94ac780d700d6044200ac2d3002a3fd47fc900904fa0a9c5c040158e3e14dc03585e118a21dbc50a86670a1a0054079904a816302a412e85370f02268c7af8f63022e3fa48408f65208a1a4c3cb80c1213e400c058940b20cd02c604d871f006e12b427a846d04fa04c41c08c412aa2503c35b86b10162178c5ba40a98a6e1e044d184ad09ea11b405d869301b63db481a80c112be02a480340db81b6030479c82411e69036e38f84ad01b603747f982411fe9037638f8037095a13d4236806b0bc231443b780d3134a199c4d9847d12be4de42a98fd9206e18dc9d6812d22e5036e27a846d1ffa40aca3894fe817740c408b8241208902d6050807f02aa23ac2bb8693020a134c9268c8d277a0c5c14640a18176028480e853100a6523427a846d28b6509c2ec948714a202d419d84590d264c940b281eb0252426c7f59005208e42843949172814302ec06d80a12039036e05d80db203a14c4029945b284e1764a43833b01ba41a484d90331fd6401482394212141036e05d80da81bb055c298948d01e1036e475901c817712b427a9427237a560414d80bb27f6406c80f871f1ab61ba43ae8a2913962e043cb8d0a817746f415a829b00a614c42fc9427095a13d423680bb0e3e036c0d8833d0389036eac0948d0bb21a4c6ad84b7264a206437485d10eba154ca748a22814315dc05040bbab2a401c84e879728e209b408540a180a652342ec948702aa040c19d80a0815317841679048814b024c0518031001e00dc2568017015215e403f8f31203a014c1169427237a2944977945d05121c7c05280db05c602ea06dc53328921c0ca7a40bb9fae3fc48069011072a056c13e81312a4102968068f3105c60c5c01f8223294e07d43578c4104fa40440ac80a508a205ea054c0a3001e005c2bc8037095a01fc80e94270486407c10794ca8147028c018800f0a6e022498a828f01521e047e840ab80da17849c240a99f9a12b427a871f0d2602a412e8fbf0f2e33fc5c089c71396269c5148c6705362b84ad58fc281470ae41728537262a1c7c3ab800f006212b400b8681011208f405180a901563f1c023825d01b6055c22a8287099e1e5c57094b705da079c67f829b08522a1c374932502e2091406e886101ce0e74387870d07f203b405d40e7a3d2535c106922f29f650f206ec1570d020ffc393889525520e742d284d50bd9036e00780310d0202a40448537002e02ac7e3825d0146145401b84ad09ea11b495e8fbf058e532c35786b70d62036c50a859901ba1dc40a5818123ee050a06ec4ad142a26c49bc85471f6e3c7c78d8fb9277604c41c085e5243202c206dd55102fd02c601b84ad09ea285450c8a9b242226c44d489cb02264de423e84170a7502ae11e823081531c7c25684f50a6e494c35c895f161609644d68271257a2a6c0ab8455099e1ce441b936b0c49028e5f288eb04ba028c22a8287293655d4570886128dd028e0448fbf04ba055401b84ad0a6e4af413e94cb0d5e04142bb924d05de4762031c9b326f100c63c0800f002e00c403180930f1a425480e90a11ed212b482380a3200a15e484d90f5134a46ac18e810f1fd5028e85090470e52145425684f508da03244e395890f2e428a031c2b90063003c00b803100c6028c049807f01520c7c84b40a980fe003c256846d002e1c7c05485790156036c0f88e3d00da271c22d91ab01620cbc0878fda81b715e47b29003063a4114833810f04423fa450c89a9235502ae256846d00d60ca2054c51500fe003c25684f508da005c7ae907f208615e484980a920020c74832827d0156285454d89b101ce1662055d551024102a638f84ad09ea11b40c389c502a1028e01b84ad0a6e29fc1808089248209940d980a91f7202ac7db803f028e2f9405181051f9a033c0bc812b0cc217542a98aa5087902aea09817e815300dc38f84ad09ea11b403585db29be03240b5876f134a26cc7db866d08fa4de408295231fa5018e00784ad08da018c04980a9212e0a24aca904927ea01b40f8909c815346f414d84ad08da1c7c0548cb7015602c49fd901b06464032058d00306463fd2055c71f0a2a13d4236806b0bb61ab485540a98e3e13d4236901927ea4fec84990010d5a156a031c00f095a11b429b80170602022411e924104ca29fc38f80631f9a07c40368fbe80c71c7c73a8fb902d604647db4031801e005c0318031012601fc0549097206a421417f866105f102a6256846d0e3e02a48178579015502a6256846d1616257c142827b134a26a44e4903b20863ce418e94df1c7a15e48014063801e12b403191bd0536) (q (ReplayFast.packedGroup 6 0x4942ea85230bf601a4570818710921e5c0ad888118ce2f042ab400182e205bc0fc80a1024a175407b8523006601a403982a90e5207b40008187029200e401e827104e609ec04480db02f2115408a879102b622140638a23144a25644bf89ed04de2f1c5fa821b06fe2a2c0b288cd142d00f639482a90a463384002803c81130c140f680f70e520aa405081250baa148c019806904e209cc13d80db02f21154a4b8115033620dc435837f02b609bc442866312ba23c491089ed12fa1824596821b18861f84059403d82921ca4154812500e609a40d0895902ca288c91c845503ce1a74633815a807308dc105400183da03dc39481f90142049429185fb00d20e7c05f803d12b6258448c8947043a03746068111033200e418482050112082c02e958b0aa60002044c309007203dc01e895d2442256c48c81f9017e07b405081250baa01cc11f81b9000a002c0ad81a1016e1a740b280892471050689e892f1216032a091c5d509f611b438f9297028103de019817a8197011403b40b9aa8e056a053c20702dd028674e80578142015c236803302f602e40bc871f0a46032c2ed81bb123a043405386870bf605bc045818708aa0b2c08881910ab200ec04d825102d5032e05080b902f2015c343817117ca39d40c0811101d612a48d589ad134a28a44d8851d0b0a195c0b78883006605ec29182a9189502e60508236814f498c050c52700ae1a1c01b8799014e148c3c584bf010e416438f80a120a212a405c8ff717ca4e2c7ee85852356454428e40b989f611b403485db019205ac4dc89b31fba26a49ec810502be11f2050d0590e3e015c00b852309f611b403485971cea02847fb81231fba176c2ac809b037625ec48e89df0172184407b90e90471029e3cc809980662e6a02bc231035208c4039923902fe015c075846f047a00cc0bd871f0a4613fc2fd80690132037c05381710bb625ec4ef856f0f2e154c2bd815b032242e2053c0d70d0e06040538187008600cc0bd8523097a1b743cb816f090e056c154827d0de655444418310813300cc11e8035048206045f285f30d0e032c08884ff0bf6061c0cc8849050a0c241218a1b13260f341e7837f085e049c0f4809901ee56fa121d4f302f509060bf805701d600cc0bd823d08de1c7c29184ff00d205c42ed897d11e232ac0b7423d82f208de039878d247108d6072816e846308c406e40318a4600c403b423180e61e64928422d897e1dea07fc4bf0d06149c2cb8a7b2712165c25094bf01fe1622103c2a905a2081a115c4a91dd9086e2ea92d083c31e5482e419fa3e24a320a3c5030c41012e0be9271021e051c22a804b03c1001e0bb8179000e05ea05fc27901bd02ee03780be8067067c10d832d0455000e25e86930ae6099c70990e5004a04440b8812501be00cc35786d90d92026c0ba8bf9193a04a405d8157126224b40c3894912320a1418480b700ba000a115c78124c5077e3918599263d01d626988eb0636077a013c187004e01d2111c57d289e220476b421d88da13ec861421b810a08740bb415f8b0a057a0cfc7750446086c0cf42238f0e086c06e421f8f32030210ec0870f0e403a10dc77f0f02295a101c085040508663da9538814f060400b80a6842f054c170421584ee05ba107c0410a0212ec3548571090900ce01a80331fb1082e2fd800f02f1080e043900e840313fc3e488491f1d00be13d802e83ff197418e41fd8cd653da059c357016507ee2f7821c83ef0cec10f40238046085a07ac4bd01e900be035802e83eb13fca7641f18e3e5652059c40b016507beadc816e838b022c0c341c3815e21da0ddc4ff044d029e2f980a7234506de48389b3141906d630984c30c1900060cc8001030d06ce04280911f8106c615182a9207106b634a95351a9e06940f3419f810e413a007c00f0559066e00781fe8333003c0e14193801e450a0c8c00f0771062e00791ea830f003c831417f801e3d520bdc00f211d05e6007908c82ef003c80b4171801e3ffa0b7c00f2081056e007909082b3003c8c94151801e46920a7c00f23cd053600791108287003c8db413d801e4222096c00f23c50496007908a8243003c8e8411d801e470a08cc00f2399045e00791ce8227003c8824111801e3f92085c00f23a5040e00791b481f3003c8b640f3801e44e2078c00f228903be007914081db003c8ce40eb801e41f2073c00f2311037e007902c81bb003c83840db801e414a06bc00f1eb103560078fc8819f3bb45fe8eea818b021c82840c1810e416205dc00f0252052c9bb8ffe815302a482240b580de0352058c687270d02a6442904a814b489496a40a388561bca04acff704ee3fd2049c73912a21202044c0f721cd01fe2ea827e80cb16040aa80de80531a4c0aa924d0aee0414475803f18aa033c0f18a5d0052107c062400f812a003a025c2e7009500c64868c4a802b43d44ef8944801f028c044809300fe00540078037095a13d42368537201e3cec79f8fc114ae415c3ba851320b600c482e8b81138e27144e4813d122e116c4d8880f20a211f423f804726f2154c3ee85850b0e1a4c02c86e3046a03dc082904d1fee0194077806b030e026c09881fb0e49028e044809300fe00540078537201e3f0452b8533031213b4a268775075e2e5a050c52d029e046203fc0150a6e52c400a800f0a6e) (ReplayFast.packedGroup 6 0x2e19286cb0dee002c24d411582be02b403b80690efe02cc25f810d00e631cc0478f530f2a02dc05884a9110a0b5416f8e8b28ee3b3a086c069097e057c034807318e6023c281805701321a54086815701121b2c7a98a59241602dca7d84a90e1201a4281877f01664f7c3ca81ad00ee02c44428e24821b0314034877f01661e64056807318e6023c01b810d0aa63d4c3ca878b016e02c404384a9108a0a0c00c410d818a01a428186951e8e031c035877f01661e64056807318e6023c23693df0a8629643c580770a1e051c04385e1106e13f4a8b407380d205240428141015a045404784b90a0201cc56e93df0a5201dc0598795021904560a080690efe02b408a80b700e602cc0b38087095253920b3c78b00d105863ca80b082bf02140a4c1b302831e64034412b8f2a01a208ac115230a01a208ac06900e6032c3cc80ad00d21dfc3c580b30f2a021c38f80b10502447450a92251466024a086c0b1008a024a080c057013212a451b80b681ef17540b3816e81c707cc15840d581b609d40b740cd81d62944034400180023eda065c0011f95031e0008fb8818b00047e140b780023f1a059c0011fa102c60008fd2815b00047e0409980023c82049c0011f7d023e0008fc4810f00047e7408580023eea03bc0011f9901ce0008fbc80d3000406a405780023c72022c51f04ad00f606d821502f100ee08481e903c6114c0b04039803a00440664033959253e2018c52b03121a2c508944d075e26bc16089ff0b5e02c2005c5a30e35000604380008007002c05640018062000406d8003045a415a018c7991d3a1e6401c80eb08de000401880dd000604942f38c9d02ae061c5c481710cf62e8c08880451c2608d406f4031810a1e640b78031030e09f4019803901d612a4154803709fa000400181250cf61c7c3cb815b108a554400c8a15134e154c91281b71e8e09ac1c08170806300cc3cc816f055200e407580010006049433d804502ae11543a184a9006e021427e80010bce19ec019852300ee00c448389091106116c4da847d24aa154c2c28c8d0ca500e600080030f32049402280850066023c0d7888302ca0312019c0330053416c3cc817a8003000482a80010075000e043803900e6117c01c80030c5a0004039802900771e6409e4039800618b4000807320aa00a41014019803248dc95f400380ae02cc000813d00062e2406e8085070a11b4019817b0e3e148403480990072031c4be8a29007a1d7a01cc0570166000409e80b70006052c5c480dd010a0e1401d8093030e02649318693006605ec31680cb106e1e5c0ad8bfd1b3e038ca798a15138200e2071c3bb07823b544bb8ea081971e5c000813d0d260214019815b108a3c5445393cf2519031e0428099008a00cc0bd863101890266931803302f62214053409380e648e4000813d008a2e2406e816f01260214019817b0552000409e86af0d72037c12e87972aba056c0b2809881270214019817b000204f40b782a917120e1406e814b0d261c7c3cb815b18ce031c51189ad134e024a063c085000204f45c48385006605ec38f8a9b14521cf40b78215018e036c053c79702b5000e05380dd02fe000409e80850c5a000a053c171008a17840ba8085006605ec290846d09fa029c11340c5807a00c2059c0571d390266442803080af03143cc803300e60b0c06580990362021c02280b30d1e18b40428033097e1e5452c905d110a00c40ba8ff71712052c0d6805681971e6410140c58f32461405940c183ca4f2205bc111010e1e647ee40b380022e12042c085047902263498100810b1e2c10f40678f8a1ecc367883a80af413c82b9051110a12a4747400b852e194c002c5f1105602b2000c0cb00ce01cc9288001000a13fc034846d0132148c38f80870016415c2ea897d145206c405281e0800b019c00290770182000400284fb08da00cc85080850f364074851805721361754044904680cf0004002821f000200cc03387991735019e00081a90e3e148c00084b90a02021405b85d500ce14940598add2042221433180bf137e270457b864080cf032c06280cb016e1c7c27f8001097214040348c31017e1e5403340cb8f32000205fc9df142a3c643dd8252816f0004043879920ad02ce2808fb481430674107404d89fe176c94b80e28017015c10140058f1600060059263000a03ac02680010142049407b879102b6198c01e824a814f243c05b400b800a03ac0508125000205d42ea80f70416029a002d26301ee0284092800102ea002c0888523016605e438f820b021a17ec0c89173000a44f4497890b016d002e07b80b30142049400081750a4601cc98a8045020a002c05bc03d00ed002e07b81790e3e082c0508125000205d42918907121618cc06489ed0016086c47a815b025204aa059c16f01420494000817501ee148c03482a90e5202cc088923d01ba087448780ca816703dc15480a1024a00040ba8523028100060008e9c8073031c0b740018142049407b800101be00e414d823702f2082c05980dd0ade154c931879702b6094c1be80a4816703dc38f829b014204942ea852300d211b44be8a29014a056c3cb9262814b1c7c633400d909209f411081df142a003405240898a4601a43948557018d00e607b8237007200f6154816e807305e404380db04ba03dc38f820b0142)))) (q (q (ReplayFast.packedGroup 6 0x1e6405dc7810f1a001a05bc5730a0e4982059ccdb00be018466a40b189fe06d4564873880d300043418068815b382402e8cec8147000c0ae877f011902763c5901c813321743bf86fa811b0234000408f81821922043c4db20390216ad8800080ef000c0bb406f80de0002033c17d05d5010628084bb00821212031c4b504bd013625c928880631a4c0f3401d80d6013200cce7d05ba3b52002c0670111000e000808700325134345800300ee062400280a300610066043801d0032226c002401980ee00740018533003100763439175002e06247b886f309d614cc037801d00ee05ec0c484ed0d0e05148ba86570b2e16142e980eb01ba011c2548493136635d40b7401da2162fa2001c0170005001603b81890a660ebc2264003815a06243468f710a66023c05681890d1a3dc42998063000a021c0568597010a007403b913f013217cc2f3878900f20484085811d0232044c07380f3000603b204cc0b10d1a17440c48f710a664d8404c4005816207ec0c4868d1ee214cc03784bd0ba202cc04e85f1000a45d2059c109097a07ec0c4868d1ee214cc26c86f326c2224c9928b2918de08ec123871a816302b40c4868d1ee214cc2d89400815b06243468f710a6650040c4868d0cae225c2998f7101330ebc992408583121a347b88533289a500404290bd085602b432b40858d1a06247b892790a6603a200ec1890d1a3dc42998085003a005ca0080ad26c20262056c5af14b102660c4927926490076042801d03121a347b880170a66023e2d29400803b15bc00e40638b5e500200ec08701324bfc0a2931700a6007404285850d1a01dc04780dd00c604f2047c1890be6109409391a3248d018e0bd817101d605bc28d85db095235d40314085810e021498b4087802e15e2042c68d0312195c44b8077289a01441604077802e1a1c0478077010e22640c48f71011e4c5c0fd8084810f06247b8808f262e45d437985f10bde02b4042c087010902b64a1808f811e1dd4056408f811e17cc26c84cb262e004400e81890a661e0c3459393289a3dc400b89af0b5e16845e681e303d22c9c22988f8815b4bec04cc07901b9023e3438189149d021e0278011003a06243438f710a66042404780870175023e343889d03821bcc2d7838e810f4bec0834085803e00446378731154603d2005c00b117622d471a40778a562b72039c52b1775012614d804880d3096c9548424803322840ca801880af175427f8b6b017d010e36e804317dd015602a815b01ba1e5c03c40558a6203ac39184ff0baa01b429a8c3102f613fc287872300da11bc4be88f10c56288c02384d502b605fc06b84bd25d6044402a845700ae216c93b804301be28cc98380db03fe05c202bc8170f2e239c06d8883026d01564ef8a150e4613fc2fd81870332212413e86110f761d02016c52b24f22fac4ff81e6803710ac016401988562faa005ce23115a3882001c46f0a361f1a000c15f021a02cc00180b70a3611bc0b380870e3e002c06584ff00e601a434d8047003600646398799011e02b4254803700aa031c03585db02d62dac0fa8001134a031497b952880ab01a4293810d0166000c05b851b0016032c0b3808709fe2f949c580010b0a15648b1401b897e01a200cc0690d36000c05b807318e6023c254801a800701cc034800318e6023a001c0190b2e01dc2c28069010a00642cb8069096a000c34d801b8f2a01dc08680b302ce021c00580cb0162210c4428663019d00660018069096a149424d812b02ce021c00580cb0162210c08680b3006e127427f807300364afc00c89ad04e22a6ca9786af0e122f6200dc00300d212d4292849b0dd204ac00d80770aa61c14677401b82ce021c00580cb0162210c08680b3006e11b438f84ff00e6175428f888508621d6c2ac8a23000203244bf80c718be088c179400380d21e540348525094a050424d86e902ce021c08680b30e3e002c06584ff0162210c0018501011e006c03b851f110a1d6c08a8a22803701a40018501011e13640b380870016032c0588843021a02cc25285250282127402a801f0022007438f807300ae026434180ff14f604043298001255210b417b8197044a1abc4f88162800702c40348525094a050424d86e9093a007c00d8011021a01cc02b8099028e01dc34180030be217bc06186f70e121c1411487cb0fea33ba0a3c167010e002c0658843021a02cc252871f09fe147c442875b144627044f089a7017e094ca97847b011d0506034814118e601ca0a0c59700ee002c065858500d205043318160828304340598167010e01a404780770016032c0a08160810b1e6404241418a3e175427f8843110a19044f5811593c2269ca9d8252810b002c06580850cca0434059851f0baa059c0438069015a1e540588843110a07f432089bf14cd04363bf806881271fb40e1407f89f611b403f400b80d2140c25f93df00d21e64034807318e6023c3bf80b300ee12fc08680ad02be045404981a50f2a02c4442800b016e12a402e82db05aa33dc7318e8f02120fb47c4409380d20584034807318e6023c236868f0f16021c27e877f0166140c98d80c70bc209fc049400b80d21dfc059868f0f16021c38f807318e6023c27e8525110a147c25f810d049a11b42818057013220dc0c2800b1e8e031c03585e112fe287c51182cd1895) (q (ReplayFast.packedGroup 6 0x1d2006c02701c20562004c14f00120374011805b000611bc246809f181a05b40068187027a05e402b820b1092020417a816e8013008c001846f08f201e40a280090eea015c092813d02f6056c2ea827f02dd0026082802308f201e40a2877500b600fc5268187011e42d406a813d02e205ec004816e811f01e40118479028a000c3ba84a9006e154c23e89a5024a04f40bd90f502dd008e02d808f00460372047c08f031d008e0aa805b007e000c24680790aee1a4c08295371976390c1068c8d277a0524011870b027d03de001812480b723ac02d408f86060bf49e3405b80ae016c001846f091a023c0908775134605ec0a2812501be03dc09e412180f20482047c05b0e6a023603c80dc80b7000c02b812501be04f4127849502f20a042bd820900b60414357815b224e202c50c8129128e25a4068400b801606f2003c0070119021e003808e80cf001c043400180ce0002031c00700c600020abc447000100b6003802d000101ce039800081ab001c06a405580aa000201ec007007901d6003807480df01bc0e14027800e009a04ac00701290546037828a817b01bc05e414f800e52c205ac0b5000100ae0158000829b001c69c4021800e00820a4c06f0465051e00386f48287001c55e414190e6000209dc3db000104e61d78000826f001c11c4131a6fe0002096d1bb000104ae85f8000824f49e40004123800e417208ecbcd000104565aa800082274e6c000410fa7ce0002086c00704be000203cc001000e01e2083cd5b0001040e5ea80008203464400040ffa916000207ac52f000102be03780ae81e70af400040f1800e2ec2077c06f0e5d03a6914800080f701ec000405180a20002027c04f0001039e29a800081cb001c82c40e3800e050a06dc007209d0366003905481a7001c3ce40cf800e040a065c0070581031e0038ff6818b001c23440bf800e118a05dc007052902e6003826281632fac000407d80fa0002055cccd0001029e0be8000814b060c00040a3800e415a050c0072071026e003905080af001c06d4053800e403a026c531000101062958000806b014c000400f800201bc003800f0daa1b6425d805703461abc280852b01221dfc9c9905920b61e54388865f0e3e41740268213047213fc78c8a1b006a070c05892210642154c6b780410146415a01ac001000e015c048877f20b612ec0078703031a414428d846f0daa416438f879520ba068c0268213003a3fdc7a080170272028401a404d809a000204cccdf00c233ca02bc0010a02250c003800100de003c280852b097631cc36c86d50efe1c443818795031a402c8079015203a407c810824f25124f7c0e190192036210c5ae8056812701bc04940658002001c032408b8002001c114923b01c501969768bd90561012e0008007069a013c15840478002014411d8ccc806b001c82a904d0276403a00dc06f0002074400d8bea805f072401788b7116222f476e402f805e22d445d8f16805f3b644568eda801f003c0008007097214042438011199a2e9c04c400f800212e442786c50b6a003c38d4013800e0a4a007c001000e12e42808487002214ac3bf8ccd0bf254c2006c193025a178407740058a160012003c7990002003c3c68017001a05c40bc80df0f0205ec0038003024a012c075802f022205bc04d804708de000c092851f0bc200d498388f3002604f2025c0010f2e056c3c68781000e000c092817902f61c7c00780df237a0a6c0b780d9299d003e3c08001001e061c006878d02e205e400b817b000e000c092816f009603ac032802f022101962378003024a147c045813d013604c40b4801380260e12025c0010f1a003c0c3800d02e2035c003816f02f205ec00181250a3e022c09e838104fa17840f880170a62014c52891bd03ee521c1ca829b05c62dc413580ab12ba0e1449780652a020442007c00101ae005c143804b014a003c07585d909c65122052d21f0001003e05c878d02f2012c0b78723001a05c4001812500d6029409e800f0322277c0ea80a6814b1e340bd8179009600340b88003024a1784035825d15c20a6c3cb815b014a288c0698e13070902e6000804b0006049422a8287293655d4414830f005d012e05d80008087062c0788151029e0564a10814c802701bc2b985070d26035c0218c8d193a004c2f4857e808715cc023846f02ae061c072856f01bd00be0b780eb001a05c42f08519005e01ac3c68179002e1c8c02180df11d604f4007878d02f209ec50a805b0f0202e40bd4043831e05b40e2813c805f11bc3c6817901ba0e1401b84a902de166418380dd095200dc3c68179070a011c237800d02e200bc2cc80df142a269488a825d0f02154c0b9817b0f2e061cad5815a801f04f40078c3080632944000400d80021e6405f80c50062010c3cc80bf0332061c006878100061e5c09e815b02f6037c09288470f1a082c0bc95610e3e0a1456a404380021e6400b80bf01ae012a006c001017e0974006810f020a085a006c001017e1e343cc878100624fec00189a300860a6c00680c581ae07fa006c187027a05e40b781250416175400640438002097405f878d0f321e0401893fb0006268c0be8beb15c213540c3804302de01b409e817b02f20444092812301b900c600080bf029621540be82e90061030e8de80008183299c45f40bf8002) (ReplayFast.packedGroup 6 0xac0e783ef027202c44408775019500ae01a800d003a22a4002869b000601043bf80630f16012c016821903a61674614401d800a003402080350276220c00b800f115220041ba801d00060054080811d008e049c0eb81d3097e00ac030907920e6479483a4035801a22a401a87190e2e263401e88b3006e001429f87110e2e39fc72f8047002e01043c5809300de39a43d787ef08f6016c16b8e3900be33a430a837700fa4db405c403d806a003438b88831ca222c446a869b004100de45a88b30e2e39e201ac00d006a150401b803d116a380c02e8ce6807b00dc671805d1bf500de01b8e4f116217147284037916a22cc2e28e78806b00d445a800d006600dc2de85c31c06396c73382df0e1a016c23d8e76806f001445988b5008222a472f898d1c0a39e416f853f00b602bc2db82af1cd211ec73f40359bf60184726403380a600ac02e82df013100ae66e805f1bf900360068775029e05ec0018125004a015c454803502de01fc09780dc801b001409e8179029e001442180570416000c07b816f001a01b439194f9016a28540538c3101990026053811f00110096002813c801b082c02b8179024a05bc0198b2c801303fc05384e100f90016042800500f200940068009115200d470980dc804b0214067400d801a053c010800d800a0034007803c801b001401b80dd02fe15cc283869301ce0024454800521ca12f436486d9004a02245fc809b015e30e2004c053007e003c67e877d007e003c06a8177007e15cc28384bd090a004406a800f0056205c2e8802521ca1b6436486af26220024002800317124eb40c3800d002e025c5fc8129039a02dc03d88370536010c2628a1502e24d140b7403f807e001403c803700430084029403fa0f61e544de8005007900de00a8078800b00dc3c5809f0eea05ec06b8057002e142c0478125029e00fc06f8005030e05bc08d81712636052c053819e807f1e2c3ba8789002e023c0fc8034806f1e2c349814e80430244010403580ae056c092817b02de011406f402b8d221a4c07c4021801e019c809401d8276031200ac1a3000f001c0298067003a0054236878b00ea1dfc042879509e600ac0109097212a41fc38f80350186055c098829b0dd2156c800402ba14a421c851871f006a030c0ab813105361ba42ad9008804300742ea877f00821e54040807509e612fc3c5869b002a198c0158021006e421401f9006806f210c33185d508da147c8f288850e3e32a4a9e402ba142420c0618157009200aa010c06b003a198c2ea807509e6005423688430042147c44280db00ca287a010c77f00c6421200ec01500c6420200ac77f08da005484e8519010a425c27d85d50f161e5485090a510860bd48244015810a1e2c254846d002a007484a84fd00821a6c25f8795010242644428eed004209fc82140218bc218c480080a71bbd00763c584a9006e01043ca80810f2a12fc010801d29ca016481b807f204500763ca90a3003a411a02cc46d00b2285406d90f50152319202cc7c92a8e41b482590f5134a4afc8d585532a523fba00ac78b2126426c34d8795213e016400a954680b312a401b8a15143226c44d49255257e46ac2c285531fd2041402c4067813a1dfc003901b00c6405428c84a908da014c27e8085203212fc033901f203601043ca853f204202048f24067897e406c2ea901f0e3e01043ca815120422214331884318ca287c536806585ba0302003c77f0006001c7f8806b022a4054236901f0a361e2c3ca901d00ca408427e85db1086005450f40078efe001a032c00301c2406201ec08d097e01ca014c4ff0baa0c32010c03d002a028484a904701ca003c0a687952146019400ec0e500061dfc84d807f21410056050803d001e0534020801500ce000c00e9043208a1a6c0f7877f097e1e54031866320920204054822b207d007613b8052802b022c13b80a101b21c8c01e800f029a13f42368087028e007425f81130056009c05185850052147c33294e3002a025403480208143021401e408b81220282032c09100cd00fe01a8130804700fc01180650422022a02ac04100a903860428078800b1aec00240db89fe182a06ac09100a500360068056819f000c0a740c78012066205ac0090321027e00481108137039c077408f8eea02d2034d44f0b4a4f02031c4b3025a0432029c01d00ae030c029876902ad014e00e806300ad008e01f806504520c6c05d401d811e027c06c805b0136007405185d50a3213ec2548057008211b401487950f1612fc09181370102039433188850e3e3bb434d8c65038e30c402981a72b4d007602b877f00ae00743c580e4803b00a4001805300ae0074063879500d1007638f809b0a36027c06c805700b611b400e8022813f021402b408f8efe015a041c0a7056502069e79477016101d625f812a80b7036c0078056809b068c0a74027896a03d2011c79502450026004814f020605ec25b810700b6008c08785850dd203dc01a804d0baa009a011c0230279016e040802300b633f403a40818f12016a03ac4b7021e161408380d900ea1e2409140758006033c2ea80e30dd200d402680278cc62214013876080b7016c15280d280b701e401181070dd2000c2bd812101b6045c085811909fe175404180ec804f0a6c0744009801203aa011cc910aee037403c81550d2e))) (q (q (ReplayFast.packedGroup 5 0xb4005800900060fb40154009802e010401e84530065000e005801911520034020813b028600b434d8009020a000c00b801102a6114c0f180d1007202942b580ab156a055c2ce801b100204743c587170e1a008c009401b8d3630a2008c00b11520034020813b005a1a6c004810501060054001800f017e00fc1ba81cb039e00c403e8011003e00d2005c009005a003434d80150006006445482cb001500260068021003200344548003002a1a6c004801b001700ac01e800b005d006e0028009001a005402d869b000600640078041115200040d5801b003a0fdc0f581090df21c5c013804305be349a013c00d0d3607ac08480431aed006e0028009001a1a6c0008003002e01044548037005e006c04080330a7a009c084803b00e2173a01bc00d002a002434d8003008222a4005877f0101002e002805b001a003c83990750cc61c5c00582df00c212fc7664009800a003400a869b0032005c0078041115204ec01b804508a60fb41e98009035600cc0e588010282011c09381d3097e02ca019c003100600ca022c005006e0064454800d008204ec00a869b001e02fc01580f106ea029c01e81ab039500f600180410036141405d4037801a1a6c0018041039e01f400f81d9115204ec00c83eb017e0dd40188011006b12fc05e4033823a0202015c005265d0076a2f81bf016100660068021001a00ac34d800d002a016c001801d008222a400c80f3010200d473e4019801a005402d8003003a005c02088a900660064727880301024cec16f811d03b60de47014033800600740068017008222a401b88b71176394472a88010102006c38b853d023a0dec0194037801a005402d8003003a22a401a933b1ca622f416f8e810e2e381a01ace55117a0b7c74187171c1100ae00680150006007400b800f008222a409d802b08a60dd41b88373006e00d401e8045267602b2022ce0700ba33aa01ec005001a0054001800f008222a43c2822f0a0a006a01ac005001a0054001801d001e01044548e7d006a02043ba822e806f07740eb803d00f900d673d933b1cf900ae002800d008204ec00a8003003a005c00788a91e9a41cc83a8101023a198c093808103ae39f200ec00d002e003c0208883006a0074015802d002a00dc01e807d0262075c0e5803f08a6010e00680150006005c0078f4d20ea04744429078807f00148398ffb026a417a01ec0050276013c0288f4d20e60404178888706e20dcc82f803904aa1a8a01bc005001a00d40168015000600ac00b800f0082073c0ee807d0272013c7a6907320ea0bc433180fd20bd00b6010800c805700340108005001a010401a813b1152) (ReplayFast.packedGroup 3 0x115c46e846f030e031c424820103ea154c07d8ae8800300140018009001605ec28f81790e3e04f434e800d01d611bc000801302e2029c0084013800a000c09e820b02f2027c099917302ca00460b78055016100060028009001605e400680eb08de05ec28f871f027a1754105809f0d3a205c14d8001016a05c48b98c510192277c5118c4b110618eca8d4001800a00240058179001a03ac237817b0a3e04f434e80570002061c014816e801b0014004817b013e04f408380c300621ba414d8165014e2eac0b88b311445002e001815a8013000c3be815a80070034010800d001e000c00a878b0299000e00688a90032)) (q (ReplayFast.packedGroup 1 0x2001c005000641ea002c00f0003013403b800300021e240ad4001800a01e401280570012034c09285d502f203740bd814f001a12f428f800101d6) (ReplayFast.packedGroup 0 0x280d50006001c00040058f2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44888 : (runProg 6 (evenMask 217) (s44888,get4 s44888 0) p44888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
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
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h85 h108 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s44888 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u91 Z3029 91) 121),(R (R Z6926 u6 6) u70 70),(R u1 Z5 1)⟩,⟨Z898,Z3775,Z898,Z898⟩,⟨Z1551,Z4478,Z1551,Z1551⟩,⟨Z2341,Z5319,Z2341,Z2341⟩⟩,⟨⟨(R Z350 u72 72),Z3210,(R (R Z7004 u6 6) u70 70),(R Z350 u72 72)⟩,⟨Z1108,Z4068,Z1108,Z1108⟩,⟨Z1737,Z4618,Z1737,Z1737⟩,⟨Z2465,Z5506,Z2465,Z2465⟩⟩,⟨⟨(R u108 Z598 108),Z3351,Z7242,(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4204,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1932 101),Z5063,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2646,Z5814,Z2646,Z2646⟩⟩,⟨⟨Z754,Z3579,Z7512,Z754⟩,⟨Z1455,Z4338,Z1455,Z1455⟩,⟨Z2161,Z5154,Z2161,Z2161⟩,⟨(R u120 (R u116 Z2892 116) 120),Z6196,(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3118 57),(R (R Z6945 u6 6) u70 70),(R u65 Z27 65)⟩,⟨Z929,Z3818,Z929,Z929⟩,⟨(R u91 Z1586 91),Z4514,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2376,Z5371,Z2376,Z2376⟩⟩,⟨⟨(R u65 Z434 65),Z3259,(R (R Z7034 u6 6) u70 70),(R u65 Z434 65)⟩,⟨Z1154,Z4100,Z1154,Z1154⟩,⟨Z1815,Z4662,Z1815,Z1815⟩,⟨Z2485,Z5637,Z2485,Z2485⟩⟩,⟨⟨Z666,Z3433,Z7299,Z666⟩,⟨Z1353,Z4244,Z1353,Z1353⟩,⟨(R u37 Z1973 37),Z5083,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2708 37),(R (R Z6032 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z776,Z3619,(R Z7595 u85 85),Z776⟩,⟨Z1501,Z4376,Z1501,Z1501⟩,⟨(R u108 Z2251 108),Z5180,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2916 57),Z6493,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3170,(R (R (R Z6963 u6 6) u70 70) u85 85),(R u65 Z70 65)⟩,⟨(R u91 Z973 91),Z3861,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1630,Z4550,Z1630,Z1630⟩,⟨Z2403,Z5441,Z2403,Z2403⟩⟩,⟨⟨Z488,(R Z3289 u56 56),Z7074,Z488⟩,⟨(R Z1196 u85 85),Z4138,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1873 37),Z4702,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2564 u52 52),Z5692,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z694,Z3465,Z7371,Z694⟩,⟨(R u91 Z1383 91),Z4274,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u120 Z2054 120),Z5103,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2778,(R (R Z6056 u6 6) u70 70),Z2778,Z2778⟩⟩,⟨⟨Z793,Z3668,Z7703,Z793⟩,⟨Z1517,Z4415,Z1517,Z1517⟩,⟨(R u108 Z2267 108),Z5215,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2940 121),(R (R Z6889 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3194,(R (R Z6983 u6 6) u70 70),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u116 Z1033 116),Z3883,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1653,Z4582,Z1653,Z1653⟩,⟨Z2437,Z5471,Z2437,Z2437⟩⟩,⟨⟨(R u27 Z531 27),(R u120 Z3307 120),Z7180,(R u27 Z531 27)⟩,⟨(R Z1223 u56 56),Z4170,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1895 101),Z4951,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2585,Z5755,Z2585,Z2585⟩⟩,⟨⟨(R Z722 u70 70),Z3525,Z7435,(R Z722 u70 70)⟩,⟨(R u27 Z1400 27),Z4308,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2140 u44 44),Z5131,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2831 u56 56),(R (R Z6082 u6 6) u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z824 u72 72),Z3743,Z7794,(R Z824 u72 72)⟩,⟨Z1535,Z4442,Z1535,Z1535⟩,⟨(R u37 Z2291 37),Z5278,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),(R (R Z6907 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3052,(R (R Z6931 u6 6) u70 70),(R u1 Z15 1)⟩,⟨Z906,Z3783,Z906,Z906⟩,⟨(R u27 Z1558 27),Z4486,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2350,Z5326,Z2350,Z2350⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3231,(R (R Z7010 u6 6) u70 70),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1134,Z4076,Z1134,Z1134⟩,⟨Z1762,Z4626,Z1762,Z1762⟩,⟨Z2469,Z5530,Z2469,Z2469⟩⟩,⟨⟨(R u108 Z610 108),Z3385,Z7254,(R u108 Z610 108)⟩,⟨Z1324,Z4212,Z1324,Z1324⟩,⟨(R u101 Z1937 101),Z5067,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 (R u116 Z2680 116) 120),Z5829,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨Z759,Z3594,Z7523,Z759⟩,⟨Z1468,Z4346,Z1468,Z1468⟩,⟨Z2188,Z5159,Z2188,Z2188⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6301,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3138 121),(R (R Z6949 u6 6) u70 70),(R u65 Z31 65)⟩,⟨Z933,Z3824,Z933,Z933⟩,⟨(R u91 Z1596 91),Z4522,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2380,Z5388,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z450 65),Z3264,Z7038,(R u65 Z450 65)⟩,⟨Z1164,Z4114,Z1164,Z1164⟩,⟨(R u4 Z1822 4),Z4669,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2523 121),Z5671,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z671,Z3441,(R Z7330 u85 85),Z671⟩,⟨Z1357,Z4250,Z1357,Z1357⟩,⟨(R u101 Z1987 101),Z5088,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u37 Z2716 37),(R (R Z6040 u6 6) u70 70),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z780,Z3635,Z7634,Z780⟩,⟨Z1505,Z4384,Z1505,Z1505⟩,⟨(R u108 Z2255 108),Z5191,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2926 57),Z6498,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3178,(R (R (R Z6969 u6 6) u70 70) u85 85),(R u1 Z99 1)⟩,⟨(R u91 Z982 91),Z3866,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1635,Z4556,Z1635,Z1635⟩,⟨Z2409,Z5447,Z2409,Z2409⟩⟩,⟨⟨Z501,Z3294,(R Z7097 u85 85),Z501⟩,⟨(R Z1200 u85 85),Z4146,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1880 37),Z4722,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2570 116),Z5706,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z700,Z3495,Z7399,Z700⟩,⟨(R u91 Z1388 91),Z4282,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2093 121),Z5108,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2790 120),(R (R Z6060 u6 6) u70 70),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u8 Z797 8),Z3691,Z7739,(R u8 Z797 8)⟩,⟨Z1521,Z4420,Z1521,Z1521⟩,⟨(R u108 Z2271 108),Z5221,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2944 121),(R (R Z6893 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3198,(R (R Z6989 u6 6) u70 70),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1065,Z3890,Z1065,Z1065⟩,⟨Z1657,Z4588,Z1657,Z1657⟩,⟨Z2444,Z5478,Z2444,Z2444⟩⟩,⟨⟨(R u91 Z548 91),Z3317,Z7191,(R u91 Z548 91)⟩,⟨(R u120 Z1236 120),Z4181,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z1899 101),Z4963,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2594,Z5771,Z2594,Z2594⟩⟩,⟨⟨Z727,Z3545,Z7456,Z727⟩,⟨(R u91 Z1421 91),Z4316,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2145 108),Z5137,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u120 Z2839 120),(R (R Z6092 u6 6) u70 70),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z828 u72 72),Z3750,Z7810,(R Z828 u72 72)⟩,⟨Z1539,Z4450,Z1539,Z1539⟩,⟨(R u101 Z2307 101),Z5292,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),(R (R Z6912 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3076 u44 44) u52 52),(R (R Z6935 u6 6) u70 70),(R u65 Z19 65)⟩,⟨Z914,Z3789,Z914,Z914⟩,⟨(R u27 Z1565 27),Z4494,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2354,Z5334,Z2354,Z2354⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3237,(R (R Z7015 u6 6) u70 70),(R u8 (R u4 Z370 4) 8)⟩,⟨(R Z1143 u85 85),Z4084,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1773,Z4642,Z1773,Z1773⟩,⟨(R u108 Z2473 108),Z5552,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z637,Z3403,Z7269,Z637⟩,⟨Z1331,Z4220,Z1331,Z1331⟩,⟨(R u37 Z1959 37),Z5073,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 (R u116 Z2686 116) 120),Z5850,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨Z765,Z3599,Z7531,Z765⟩,⟨Z1476,Z4360,Z1476,Z1476⟩,⟨(R Z2195 u44 44),Z5165,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u120 Z2900 120),Z6348,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3149 121),(R (R Z6954 u6 6) u70 70),Z35⟩,⟨(R u27 Z941 27),Z3835,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,Z4530,Z1620,Z1620⟩,⟨Z2386,Z5401,Z2386,Z2386⟩⟩,⟨⟨Z472,Z3270,Z7056,Z472⟩,⟨Z1173,Z4122,Z1173,Z1173⟩,⟨(R u116 Z1847 116),Z4676,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2547,Z5679,Z2547,Z2547⟩⟩,⟨⟨Z677,Z3447,Z7341,Z677⟩,⟨(R u27 Z1365 27),Z4258,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z1997 101),Z5092,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2740 101),(R (R Z6044 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u8 Z785 8),Z3642,Z7646,(R u8 Z785 8)⟩,⟨Z1509,Z4394,Z1509,Z1509⟩,⟨(R u108 Z2259 108),Z5199,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2931 121),Z6570,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3182,(R (R Z6973 u6 6) u70 70),(R u65 Z126 65)⟩,⟨(R u4 Z1006 4),Z3875,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1643,Z4562,Z1643,Z1643⟩,⟨Z2427,Z5461,Z2427,Z2427⟩⟩,⟨⟨Z508,(R u120 Z3298 120),Z7122,Z508⟩,⟨(R u8 Z1204 8),Z4154,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1885 37),Z4730,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2577,Z5735,Z2577,Z2577⟩⟩,⟨⟨Z707,Z3510,(R Z7418 u85 85),Z707⟩,⟨(R u91 Z1392 91),Z4290,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2112,Z5113,Z2112,Z2112⟩,⟨(R u120 Z2795 120),(R (R Z6068 u6 6) u70 70),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z807,Z3712,Z7745,Z807⟩,⟨Z1527,Z4426,Z1527,Z1527⟩,⟨(R u108 Z2275 108),Z5250,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2948 57),(R (R Z6899 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3202,(R (R Z6993 u6 6) u70 70),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1095,Z4052,Z1095,Z1095⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4596,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2451,Z5485,Z2451,Z2451⟩⟩,⟨⟨(R u91 Z557 91),Z3326,Z7199,(R u91 Z557 91)⟩,⟨(R u120 Z1245 120),Z4188,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z1904 101),Z4990,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2618 u52 52),Z5778,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z733,Z3568,Z7477,Z733⟩,⟨(R u91 Z1425 91),Z4323,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2152,Z5141,Z2152,Z2152⟩,⟨Z2850,(R (R Z6099 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z849 1),Z3756,Z7846,(R u1 Z849 1)⟩,⟨Z1543,Z4464,Z1543,Z1543⟩,⟨(R u101 Z2316 101),Z5310,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),(R (R Z6917 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u116 (R u108 Z3098 108) 116),(R (R Z6940 u6 6) u70 70),(R u65 Z23 65)⟩,⟨Z923,Z3813,Z923,Z923⟩,⟨(R u27 Z1572 27),Z4506,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2368,Z5360,Z2368,Z2368⟩⟩,⟨⟨Z406,Z3251,(R (R Z7026 u6 6) u70 70),Z406⟩,⟨(R Z1147 u70 70),Z4092,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1811,Z4650,Z1811,Z1811⟩,⟨(R u108 Z2478 108),Z5587,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z643,Z3415,Z7295,Z643⟩,⟨Z1349,Z4230,Z1349,Z1349⟩,⟨(R u37 Z1969 37),Z5079,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u116 Z2692 116) 120),(R (R Z5879 u6 6) u70 70),(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨Z772,Z3614,(R Z7578 u85 85),Z772⟩,⟨Z1496,Z4368,Z1496,Z1496⟩,⟨(R u108 Z2203 108),Z5173,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u120 (R u116 Z2904 116) 120),Z6366,(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3160,(R (R (R Z6959 u6 6) u70 70) u85 85),(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z3854,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1626,Z4542,Z1626,Z1626⟩,⟨Z2391,Z5428,Z2391,Z2391⟩⟩,⟨⟨Z481,Z3277,Z7070,Z481⟩,⟨Z1184,Z4130,Z1184,Z1184⟩,⟨(R u108 Z1855 108),Z4688,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2560,Z5687,Z2560,Z2560⟩⟩,⟨⟨Z684,Z3458,Z7354,Z684⟩,⟨(R u91 Z1379 91),Z4266,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u8 Z2029 8),Z5096,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2774 u56 56),(R (R (R Z6052 u6 6) u70 70) u85 85),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z789,Z3661,Z7688,Z789⟩,⟨Z1513,Z4402,Z1513,Z1513⟩,⟨(R u108 Z2263 108),Z5206,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2935 121),(R (R Z6885 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3187,(R (R Z6979 u6 6) u70 70),(R Z139 u68 68)⟩,⟨(R u116 Z1022 116),Z3879,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1649,Z4572,Z1649,Z1649⟩,⟨Z2432,Z5465,Z2432,Z2432⟩⟩,⟨⟨Z512,Z3303,Z7165,Z512⟩,⟨Z1212,Z4162,Z1212,Z1212⟩,⟨(R u101 Z1891 101),Z4910,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2581 116),Z5750,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z716,Z3519,Z7426,Z716⟩,⟨(R u27 Z1396 27),Z4302,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2135,Z5125,Z2135,Z2135⟩,⟨Z2824,(R (R Z6072 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z815,Z3718,Z7774,Z815⟩,⟨Z1531,Z4434,Z1531,Z1531⟩,⟨(R u37 Z2284 37),Z5257,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),(R (R Z6903 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z345,Z3206,(R (R Z6999 u6 6) u70 70),Z345⟩,⟨Z1100,Z4060,Z1100,Z1100⟩,⟨Z1712,Z4610,Z1712,Z1712⟩,⟨(R Z2461 u44 44),Z5491,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u4 Z576 4),Z3335,Z7210,(R u4 Z576 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4196,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1908 37),Z5057,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u116 Z2624 116),Z5796,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z747,Z3574,(R Z7491 u85 85),Z747⟩,⟨(R u91 Z1429 91),Z4330,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2157 108),Z5148,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u120 Z2888 120),Z6180,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z883,Z3760,Z883,Z883⟩,⟨Z1547,Z4470,Z1547,Z1547⟩,⟨Z2325,Z5315,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6921 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u91 Z3038 91) 121),(R (R Z6927 u6 6) u70 70),(R u1 Z6 1)⟩,⟨Z901,Z3776,Z901,Z901⟩,⟨Z1552,Z4480,Z1552,Z1552⟩,⟨Z2342,Z5320,Z2342,Z2342⟩⟩,⟨⟨Z352,Z3211,(R (R Z7006 u6 6) u70 70),Z352⟩,⟨Z1110,Z4070,Z1110,Z1110⟩,⟨Z1759,Z4620,Z1759,Z1759⟩,⟨(R u108 Z2466 108),Z5507,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z603,Z3353,Z7248,Z603⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4206,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1933 101),Z5064,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 (R u116 Z2674 116) 120),Z5816,(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩⟩,⟨⟨Z755,Z3589,Z7514,Z755⟩,⟨Z1456,Z4340,Z1456,Z1456⟩,⟨Z2168,Z5155,Z2168,Z2168⟩,⟨(R u120 Z2893 120),Z6222,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z3132 121),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u65 Z28 65)⟩,⟨Z930,Z3820,Z930,Z930⟩,⟨(R u91 Z1590 91),Z4516,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2377,Z5372,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z437 65),Z3260,(R (R Z7035 u6 6) u70 70),(R u65 Z437 65)⟩,⟨Z1158,Z4102,Z1158,Z1158⟩,⟨Z1817,Z4664,Z1817,Z1817⟩,⟨Z2488,Z5665,Z2488,Z2488⟩⟩,⟨⟨Z668,Z3434,Z7301,Z668⟩,⟨Z1354,Z4246,Z1354,Z1354⟩,⟨(R u37 Z1974 37),Z5085,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2710 37),(R (R Z6034 u6 6) u70 70),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z777,Z3620,(R Z7597 u85 85),Z777⟩,⟨Z1502,Z4378,Z1502,Z1502⟩,⟨(R u108 Z2252 108),Z5181,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2917 57),Z6494,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3172,(R (R (R Z6965 u6 6) u70 70) u85 85),(R u65 Z71 65)⟩,⟨(R u91 Z977 91),Z3862,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1631,Z4551,Z1631,Z1631⟩,⟨Z2404,Z5443,Z2404,Z2404⟩⟩,⟨⟨Z497,Z3291,Z7076,Z497⟩,⟨(R Z1197 u85 85),Z4140,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1875 37),Z4704,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2565 u52 52),Z5696,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z695 u6 6),Z3467,Z7372,(R Z695 u6 6)⟩,⟨(R u91 Z1384 91),Z4276,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2059 u72 72),Z5105,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R Z2779 u56 56),(R (R Z6057 u6 6) u70 70),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u8 Z794 8),Z3670,Z7733,(R u8 Z794 8)⟩,⟨Z1518,Z4416,Z1518,Z1518⟩,⟨(R u108 Z2268 108),Z5216,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2941 121),(R (R Z6890 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3195,(R (R Z6984 u6 6) u70 70),(R u4 Z161 4)⟩,⟨(R Z1036 u68 68),Z3885,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1654,Z4584,Z1654,Z1654⟩,⟨Z2438,Z5472,Z2438,Z2438⟩⟩,⟨⟨(R u91 Z541 91),(R u120 Z3308 120),Z7182,(R u91 Z541 91)⟩,⟨(R u120 Z1231 120),Z4172,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z1896 101),Z4955,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2586,Z5759,Z2586,Z2586⟩⟩,⟨⟨(R Z723 u70 70),Z3536,Z7436,(R Z723 u70 70)⟩,⟨(R u27 Z1401 27),Z4310,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2141 u44 44),Z5132,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 Z2834 120),(R (R Z6083 u6 6) u70 70),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z825 u72 72),Z3745,Z7803,(R Z825 u72 72)⟩,⟨Z1536,Z4444,Z1536,Z1536⟩,⟨(R u37 Z2294 37),Z5282,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2973 121),(R (R Z6908 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3073 u44 44) u52 52),(R (R Z6932 u6 6) u70 70),(R u1 Z16 1)⟩,⟨Z908,Z3784,Z908,Z908⟩,⟨(R u27 Z1559 27),Z4488,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2351,Z5330,Z2351,Z2351⟩⟩,⟨⟨(R u8 Z361 8),Z3232,(R (R Z7011 u6 6) u70 70),(R u8 Z361 8)⟩,⟨Z1136,Z4078,Z1136,Z1136⟩,⟨Z1763,Z4628,Z1763,Z1763⟩,⟨Z2470,Z5532,Z2470,Z2470⟩⟩,⟨⟨(R Z612 u68 68),Z3386,Z7257,(R Z612 u68 68)⟩,⟨Z1327,Z4214,Z1327,Z1327⟩,⟨(R u101 Z1939 101),Z5070,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u116 Z2681 116),Z5835,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z760,Z3595,Z7525,Z760⟩,⟨Z1469,Z4348,Z1469,Z1469⟩,⟨(R Z2191 u44 44),Z5162,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6318,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3142 121),(R (R Z6950 u6 6) u70 70),(R u65 Z32 65)⟩,⟨Z934,Z3825,Z934,Z934⟩,⟨(R u91 Z1597 91),Z4524,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2381,Z5390,Z2381,Z2381⟩⟩,⟨⟨Z455,Z3265,Z7039,Z455⟩,⟨Z1167,Z4116,Z1167,Z1167⟩,⟨(R u4 Z1825 4),Z4670,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2532 121),Z5673,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z672,Z3443,Z7333,Z672⟩,⟨Z1358,Z4252,Z1358,Z1358⟩,⟨(R u101 Z1988 101),Z5089,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u101 Z2732 101),(R (R Z6041 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z782 8),Z3637,Z7638,(R u8 Z782 8)⟩,⟨Z1506,Z4386,Z1506,Z1506⟩,⟨(R u108 Z2256 108),Z5192,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2927 57),Z6534,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3179,(R (R (R Z6970 u6 6) u70 70) u85 85),(R u1 Z100 1)⟩,⟨Z985,Z3868,Z985,Z985⟩,⟨Z1640,Z4558,Z1640,Z1640⟩,⟨Z2414,Z5452,Z2414,Z2414⟩⟩,⟨⟨Z504,(R u120 Z3295 120),Z7108,Z504⟩,⟨Z1201,Z4148,Z1201,Z1201⟩,⟨(R u37 Z1881 37),Z4724,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u116 Z2571 116),Z5707,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z701,Z3496,Z7401,Z701⟩,⟨(R u91 Z1389 91),Z4284,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2096 121),Z5109,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2791 120),(R (R Z6062 u6 6) u70 70),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z800,Z3694,Z7740,Z800⟩,⟨Z1524,Z4422,Z1524,Z1524⟩,⟨(R u108 Z2272 108),Z5233,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2945 121),(R (R Z6895 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3199,(R (R Z6990 u6 6) u70 70),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1066,Z3891,Z1066,Z1066⟩,⟨Z1658,Z4590,Z1658,Z1658⟩,⟨Z2445,Z5479,Z2445,Z2445⟩⟩,⟨⟨(R u91 Z550 91),Z3319,Z7192,(R u91 Z550 91)⟩,⟨Z1238,Z4182,Z1238,Z1238⟩,⟨(R u101 Z1901 101),Z4964,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2606,Z5772,Z2606,Z2606⟩⟩,⟨⟨Z728,Z3563,Z7462,Z728⟩,⟨(R u91 Z1422 91),Z4318,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2147 108),Z5138,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u120 Z2840 120),(R (R Z6094 u6 6) u70 70),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z829 u72 72),Z3752,Z7815,(R Z829 u72 72)⟩,⟨Z1540,Z4458,Z1540,Z1540⟩,⟨(R u101 Z2310 101),Z5296,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),(R (R Z6914 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3077 u44 44) u52 52),(R (R Z6936 u6 6) u70 70),(R u65 Z20 65)⟩,⟨Z918,Z3792,Z918,Z918⟩,⟨(R u27 Z1566 27),Z4496,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2355,Z5341,Z2355,Z2355⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3240,(R (R Z7022 u6 6) u70 70),(R u8 (R u4 Z371 4) 8)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4086,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1787,Z4644,Z1787,Z1787⟩,⟨(R u108 Z2474 108),Z5557,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z639,Z3405,Z7271,Z639⟩,⟨Z1344,Z4222,Z1344,Z1344⟩,⟨(R u37 Z1960 37),Z5074,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u116 Z2688 116),Z5851,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z768,Z3602,Z7543,Z768⟩,⟨Z1483,Z4362,Z1483,Z1483⟩,⟨(R u108 Z2197 108),Z5169,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u120 Z2901 120),Z6358,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z3150 121),(R (R Z6956 u6 6) u70 70),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z945 27),Z3839,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1621,Z4532,Z1621,Z1621⟩,⟨Z2387,Z5402,Z2387,Z2387⟩⟩,⟨⟨Z475,Z3271,Z7057,Z475⟩,⟨Z1174,Z4124,Z1174,Z1174⟩,⟨(R u108 Z1849 108),Z4682,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2548,Z5680,Z2548,Z2548⟩⟩,⟨⟨Z678,Z3449,Z7343,Z678⟩,⟨(R u27 Z1371 27),Z4260,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z1999 101),Z5093,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2748 u85 85),(R (R Z6046 u6 6) u70 70),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u8 Z786 8),Z3644,Z7650,(R u8 Z786 8)⟩,⟨Z1510,Z4396,Z1510,Z1510⟩,⟨(R u108 Z2260 108),Z5201,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2932 121),Z6584,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3183,(R (R Z6974 u6 6) u70 70),(R u65 Z127 65)⟩,⟨(R Z1011 u52 52),Z3876,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1644,Z4564,Z1644,Z1644⟩,⟨Z2429,Z5462,Z2429,Z2429⟩⟩,⟨⟨Z509,(R u120 Z3299 120),Z7128,Z509⟩,⟨Z1206,Z4156,Z1206,Z1206⟩,⟨(R u37 Z1888 37),Z4732,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u116 Z2578 116),Z5736,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z709,Z3512,(R Z7420 u85 85),Z709⟩,⟨(R u91 Z1393 91),Z4292,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2117,Z5114,Z2117,Z2117⟩,⟨Z2797,(R (R Z6069 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z809,Z3713,Z7746,Z809⟩,⟨Z1528,Z4428,Z1528,Z1528⟩,⟨Z2276,Z5251,Z2276,Z2276⟩,⟨(R u57 Z2949 57),(R (R Z6900 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z300,Z3203,(R (R Z6995 u6 6) u70 70),Z300⟩,⟨Z1096,Z4054,Z1096,Z1096⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4598,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2455,Z5486,Z2455,Z2455⟩⟩,⟨⟨(R u91 Z558 91),Z3327,Z7203,(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),Z4190,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1905,Z5002,Z1905,Z1905⟩,⟨(R Z2619 u52 52),Z5786,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z737,Z3569,Z7478,Z737⟩,⟨(R u91 Z1426 91),Z4324,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2154 108),Z5145,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2858,(R (R Z6100 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z859 65),Z3757,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,Z4466,Z1544,Z1544⟩,⟨(R u101 Z2317 101),Z5311,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),(R (R Z6918 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,(R (R Z6941 u6 6) u70 70),(R u65 Z24 65)⟩,⟨Z924,Z3814,Z924,Z924⟩,⟨(R u91 Z1580 91),Z4508,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2371,Z5361,Z2371,Z2371⟩⟩,⟨⟨(R u1 Z411 1),Z3253,(R (R Z7028 u6 6) u70 70),(R u1 Z411 1)⟩,⟨Z1148,Z4094,Z1148,Z1148⟩,⟨Z1812,Z4652,Z1812,Z1812⟩,⟨(R u108 Z2479 108),Z5588,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z644,Z3417,Z7296,Z644⟩,⟨Z1350,Z4232,Z1350,Z1350⟩,⟨(R u37 Z1970 37),Z5080,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u116 Z2697 116),(R (R Z6029 u6 6) u70 70),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z773,Z3615,(R Z7588 u85 85),Z773⟩,⟨(R Z1498 u85 85),Z4370,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2205 108),Z5175,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u120 Z2905 120),(R Z6406 u85 85),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3167,(R (R (R Z6960 u6 6) u70 70) u85 85),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z3858,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1627,Z4544,Z1627,Z1627⟩,⟨Z2392,Z5431,Z2392,Z2392⟩⟩,⟨⟨Z482,Z3280,Z7071,Z482⟩,⟨Z1193,Z4132,Z1193,Z1193⟩,⟨(R u116 Z1856 116),Z4690,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2561,Z5688,Z2561,Z2561⟩⟩,⟨⟨Z687,Z3460,Z7356,Z687⟩,⟨(R u91 Z1380 91),Z4268,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2032 u56 56),Z5099,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R Z2775 u56 56),(R (R Z6053 u6 6) u70 70),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z790,Z3663,Z7691,Z790⟩,⟨Z1514,Z4410,Z1514,Z1514⟩,⟨(R u108 Z2264 108),Z5212,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2936 121),(R (R Z6886 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3188,(R (R Z6980 u6 6) u70 70),(R u8 (R u4 Z148 4) 8)⟩,⟨Z1026,Z3880,Z1026,Z1026⟩,⟨Z1650,Z4578,Z1650,Z1650⟩,⟨Z2433,Z5466,Z2433,Z2433⟩⟩,⟨⟨(R u27 Z518 27),(R u120 Z3304 120),Z7173,(R u27 Z518 27)⟩,⟨(R u8 Z1213 8),Z4164,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1892 101),Z4911,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2582 116),Z5751,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z718 u70 70),Z3521,Z7428,(R Z718 u70 70)⟩,⟨(R u27 Z1397 27),Z4304,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2137,Z5127,Z2137,Z2137⟩,⟨(R Z2827 u56 56),(R (R Z6078 u6 6) u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z816,Z3719,Z7775,Z816⟩,⟨Z1532,Z4436,Z1532,Z1532⟩,⟨(R u37 Z2285 37),Z5271,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3207,(R (R Z7000 u6 6) u70 70),(R Z347 u72 72)⟩,⟨Z1102,Z4062,Z1102,Z1102⟩,⟨Z1726,Z4612,Z1726,Z1726⟩,⟨(R u108 Z2462 108),Z5492,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z588 u44 44),Z3337,Z7228,(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4198,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1910 37),Z5058,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u116 Z2626 116),Z5799,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z749,Z3575,(R Z7495 u85 85),Z749⟩,⟨(R u91 Z1430 91),Z4332,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2158 108),Z5149,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u120 Z2889 120),(R Z6182 u85 85),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z885,Z3762,Z885,Z885⟩,⟨Z1548,Z4472,Z1548,Z1548⟩,⟨Z2329,Z5316,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6922 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u91 Z3040 91) 121),(R (R Z6929 u6 6) u70 70),(R u1 Z11 1)⟩,⟨Z904,Z3780,Z904,Z904⟩,⟨Z1553,Z4482,Z1553,Z1553⟩,⟨Z2345,Z5324,Z2345,Z2345⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3219,(R (R Z7007 u6 6) u70 70),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1113,Z4072,Z1113,Z1113⟩,⟨Z1760,Z4622,Z1760,Z1760⟩,⟨(R u108 Z2467 108),Z5525,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u108 Z604 108),Z3359,Z7249,(R u108 Z604 108)⟩,⟨Z1307,Z4208,Z1307,Z1307⟩,⟨(R u101 Z1934 101),Z5065,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 (R u116 Z2678 116) 120),Z5821,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨Z757,Z3591,Z7517,Z757⟩,⟨Z1461,Z4342,Z1461,Z1461⟩,⟨Z2170,Z5156,Z2170,Z2170⟩,⟨(R u120 Z2894 120),Z6224,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z3136 121),(R (R Z6947 u6 6) u70 70),(R u65 Z29 65)⟩,⟨Z931,Z3822,Z931,Z931⟩,⟨(R u91 Z1591 91),Z4518,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2378,Z5381,Z2378,Z2378⟩⟩,⟨⟨(R u65 Z441 65),Z3262,(R (R Z7036 u6 6) u70 70),(R u65 Z441 65)⟩,⟨Z1160,Z4110,Z1160,Z1160⟩,⟨Z1818,Z4666,Z1818,Z1818⟩,⟨(R u57 Z2490 57),Z5669,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z669,Z3437,Z7302,Z669⟩,⟨Z1355,Z4248,Z1355,Z1355⟩,⟨(R u101 Z1985 101),Z5086,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u37 Z2712 37),(R (R Z6036 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z778,Z3632,(R Z7609 u85 85),Z778⟩,⟨Z1503,Z4380,Z1503,Z1503⟩,⟨(R u108 Z2253 108),Z5182,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2918 57),Z6495,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3173,(R (R (R Z6966 u6 6) u70 70) u85 85),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z979 91),Z3863,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1632,Z4552,Z1632,Z1632⟩,⟨Z2406,Z5444,Z2406,Z2406⟩⟩,⟨⟨Z498,(R u120 Z3292 120),Z7085,Z498⟩,⟨(R Z1198 u85 85),Z4142,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1876 37),Z4706,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2567 u52 52),Z5700,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z697 u6 6),Z3472,Z7374,(R Z697 u6 6)⟩,⟨(R u91 Z1385 91),Z4278,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2067 57),Z5106,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2780 120),(R (R Z6058 u6 6) u70 70),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u8 Z795 8),Z3689,Z7735,(R u8 Z795 8)⟩,⟨Z1519,Z4418,Z1519,Z1519⟩,⟨(R u108 Z2269 108),Z5219,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2942 121),(R (R Z6891 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3196,(R (R Z6986 u6 6) u70 70),(R u4 Z165 4)⟩,⟨Z1044,Z3886,Z1044,Z1044⟩,⟨Z1655,Z4585,Z1655,Z1655⟩,⟨Z2439,Z5473,Z2439,Z2439⟩⟩,⟨⟨(R u91 Z544 91),(R u120 Z3310 120),Z7188,(R u91 Z544 91)⟩,⟨Z1232,Z4178,Z1232,Z1232⟩,⟨(R u101 Z1897 101),Z4956,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2587,Z5760,Z2587,Z2587⟩⟩,⟨⟨Z724,Z3539,Z7439,Z724⟩,⟨(R u27 Z1403 27),Z4312,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2143 u44 44),Z5135,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u120 Z2836 120),(R (R Z6084 u6 6) u70 70),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z826,Z3746,Z7807,Z826⟩,⟨Z1537,Z4446,Z1537,Z1537⟩,⟨(R u37 Z2296 37),Z5283,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),(R (R Z6909 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3074 u52 52),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u1 Z17 1)⟩,⟨Z909,Z3786,Z909,Z909⟩,⟨(R u27 Z1560 27),Z4490,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2352,Z5331,Z2352,Z2352⟩⟩,⟨⟨(R u8 Z362 8),Z3233,(R (R Z7013 u6 6) u70 70),(R u8 Z362 8)⟩,⟨Z1139,Z4080,Z1139,Z1139⟩,⟨Z1765,Z4638,Z1765,Z1765⟩,⟨Z2471,Z5549,Z2471,Z2471⟩⟩,⟨⟨Z618,Z3388,Z7266,Z618⟩,⟨Z1329,Z4216,Z1329,Z1329⟩,⟨(R Z1957 u70 70),Z5071,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u120 (R u116 Z2684 116) 120),Z5837,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨Z761,Z3596,Z7526,Z761⟩,⟨Z1470,Z4350,Z1470,Z1470⟩,⟨(R Z2193 u44 44),Z5163,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u120 (R u116 Z2898 116) 120),Z6332,(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3143 121),(R (R Z6951 u6 6) u70 70),(R u65 Z33 65)⟩,⟨Z935,Z3830,Z935,Z935⟩,⟨(R u91 Z1598 91),Z4526,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2382,Z5394,Z2382,Z2382⟩⟩,⟨⟨Z459,Z3267,Z7042,Z459⟩,⟨Z1169,Z4118,Z1169,Z1169⟩,⟨(R u4 Z1831 4),Z4671,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2537,Z5677,Z2537,Z2537⟩⟩,⟨⟨Z674,Z3445,Z7337,Z674⟩,⟨(R u27 Z1363 27),Z4254,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z1995 101),Z5090,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2734 101),(R (R Z6042 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z783,Z3639,Z7643,Z783⟩,⟨Z1507,Z4388,Z1507,Z1507⟩,⟨(R u108 Z2257 108),Z5193,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2929 57),Z6536,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3180,(R (R Z6971 u6 6) u70 70),(R u1 Z101 1)⟩,⟨Z989,Z3873,Z989,Z989⟩,⟨Z1641,Z4560,Z1641,Z1641⟩,⟨Z2415,Z5454,Z2415,Z2415⟩⟩,⟨⟨Z506,Z3296,Z7118,Z506⟩,⟨Z1202,Z4150,Z1202,Z1202⟩,⟨(R u37 Z1882 37),Z4726,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2573,Z5710,Z2573,Z2573⟩⟩,⟨⟨Z703,Z3508,(R Z7412 u85 85),Z703⟩,⟨(R u91 Z1390 91),Z4286,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2100 121),Z5110,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2792 120),(R (R Z6064 u6 6) u70 70),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z804,Z3707,Z7742,Z804⟩,⟨Z1525,Z4423,Z1525,Z1525⟩,⟨(R u108 Z2273 108),Z5248,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,(R (R Z6896 u6 6) u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3200,(R (R Z6991 u6 6) u70 70),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1067,Z3951,Z1067,Z1067⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4592,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2449,Z5480,Z2449,Z2449⟩⟩,⟨⟨(R u91 Z554 91),Z3321,Z7196,(R u91 Z554 91)⟩,⟨(R u120 Z1240 120),Z4184,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z1902 101),Z4965,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2613,Z5773,Z2613,Z2613⟩⟩,⟨⟨Z729,Z3564,Z7467,Z729⟩,⟨(R u91 Z1423 91),Z4320,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2148,Z5139,Z2148,Z2148⟩,⟨(R u120 Z2841 120),(R (R Z6096 u6 6) u70 70),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u1 Z836 1),Z3754,Z7836,(R u1 Z836 1)⟩,⟨Z1541,Z4460,Z1541,Z1541⟩,⟨(R u101 Z2311 101),Z5301,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),(R (R Z6915 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u116 (R u108 Z3092 108) 116),(R (R Z6937 u6 6) u70 70),(R u65 Z21 65)⟩,⟨Z920,Z3810,Z920,Z920⟩,⟨(R u27 Z1570 27),Z4502,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2365,Z5354,Z2365,Z2365⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3245,(R (R Z7024 u6 6) u70 70),(R u8 (R u4 Z372 4) 8)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4088,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1788,Z4646,Z1788,Z1788⟩,⟨Z2476,Z5564,Z2476,Z2476⟩⟩,⟨⟨Z640,Z3408,Z7278,Z640⟩,⟨Z1345,Z4226,Z1345,Z1345⟩,⟨(R u37 Z1961 37),Z5076,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 (R u116 Z2690 116) 120),Z5852,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨Z770,Z3604,(R Z7568 u85 85),Z770⟩,⟨(R Z1494 u85 85),Z4364,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2198 108),Z5171,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u120 (R u116 Z2902 116) 120),Z6362,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3155,(R (R Z6957 u6 6) u70 70),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u27 Z951 27),Z3840,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1622,Z4534,Z1622,Z1622⟩,⟨Z2388,Z5417,Z2388,Z2388⟩⟩,⟨⟨Z478,Z3274,Z7062,Z478⟩,⟨Z1180,Z4126,Z1180,Z1180⟩,⟨(R u116 Z1850 116),Z4684,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2551,Z5685,Z2551,Z2551⟩⟩,⟨⟨Z681,Z3452,Z7347,Z681⟩,⟨(R u27 Z1377 27),Z4262,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2000 101),Z5094,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2753,(R (R Z6048 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z787,Z3645,Z7662,Z787⟩,⟨Z1511,Z4398,Z1511,Z1511⟩,⟨(R u108 Z2261 108),Z5202,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2933 121),Z6618,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3184,(R (R Z6976 u6 6) u70 70),(R u65 Z129 65)⟩,⟨Z1016,Z3877,Z1016,Z1016⟩,⟨Z1646,Z4566,Z1646,Z1646⟩,⟨Z2430,Z5463,Z2430,Z2430⟩⟩,⟨⟨Z510,Z3300,Z7131,Z510⟩,⟨(R u8 Z1207 8),Z4158,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1889 101),Z4905,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2579 116),Z5737,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z710,Z3515,(R Z7421 u85 85),Z710⟩,⟨Z1394,Z4294,Z1394,Z1394⟩,⟨Z2122,Z5115,Z2122,Z2122⟩,⟨Z2804,(R (R Z6070 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨Z810,Z3715,Z7756,Z810⟩,⟨Z1529,Z4430,Z1529,Z1529⟩,⟨(R u37 Z2278 37),Z5255,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),(R (R Z6901 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3204,(R (R Z6996 u6 6) u70 70),(R u8 Z308 8)⟩,⟨Z1097,Z4056,Z1097,Z1097⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4600,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2458 u44 44),Z5487,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z560,Z3331,Z7204,Z560⟩,⟨Z1254,Z4192,Z1254,Z1254⟩,⟨(R u37 Z1906 37),Z5003,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u116 Z2621 116),Z5787,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z739,Z3570,(R Z7489 u85 85),Z739⟩,⟨(R u91 Z1427 91),Z4326,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2155 108),Z5146,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6109,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R u65 Z866 65),Z3758,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,Z4467,Z1545,Z1545⟩,⟨(R u101 Z2320 101),Z5312,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3106 57),(R (R Z6943 u6 6) u70 70),(R u65 Z25 65)⟩,⟨Z926,Z3816,Z926,Z926⟩,⟨(R u91 Z1584 91),Z4510,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2374,Z5362,Z2374,Z2374⟩⟩,⟨⟨(R u1 Z417 1),Z3257,(R (R Z7029 u6 6) u70 70),(R u1 Z417 1)⟩,⟨Z1151,Z4096,Z1151,Z1151⟩,⟨Z1813,Z4654,Z1813,Z1813⟩,⟨(R u108 Z2480 108),Z5599,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z647,Z3420,Z7297,Z647⟩,⟨Z1351,Z4234,Z1351,Z1351⟩,⟨(R u37 Z1971 37),Z5081,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2700,(R (R Z6030 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨Z774,Z3616,(R Z7589 u85 85),Z774⟩,⟨(R Z1499 u85 85),Z4372,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2222,Z5176,Z2222,Z2222⟩,⟨(R u120 Z2909 120),Z6456,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3168,(R (R (R Z6961 u6 6) u70 70) u85 85),(R u1 Z45 1)⟩,⟨(R u91 Z970 91),Z3859,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1628,Z4546,Z1628,Z1628⟩,⟨Z2395,Z5432,Z2395,Z2395⟩⟩,⟨⟨Z484,Z3283,Z7072,Z484⟩,⟨Z1194,Z4134,Z1194,Z1194⟩,⟨(R u116 (R u108 Z1858 108) 116),Z4692,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2562 u52 52),Z5690,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z690,Z3462,Z7357,Z690⟩,⟨(R u91 Z1381 91),Z4270,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u120 Z2049 120),Z5100,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R Z2776 u56 56),(R (R Z6054 u6 6) u70 70),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u8 Z791 8),Z3665,Z7696,(R u8 Z791 8)⟩,⟨Z1515,Z4412,Z1515,Z1515⟩,⟨(R u108 Z2265 108),Z5213,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2937 121),(R (R Z6887 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3192,(R (R Z6981 u6 6) u70 70),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u116 Z1028 116),Z3881,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1651,Z4580,Z1651,Z1651⟩,⟨Z2434,Z5467,Z2434,Z2434⟩⟩,⟨⟨(R u27 Z522 27),(R u120 Z3305 120),Z7176,(R u27 Z522 27)⟩,⟨(R u8 Z1215 8),Z4166,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1893 101),Z4937,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u116 Z2583 116),Z5752,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z719 u70 70),Z3522,Z7429,(R Z719 u70 70)⟩,⟨(R u27 Z1398 27),Z4305,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2138 u44 44),Z5128,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z2829 u56 56),(R (R Z6080 u6 6) u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z819,Z3722,Z7785,Z819⟩,⟨Z1533,Z4438,Z1533,Z1533⟩,⟨(R u37 Z2287 37),Z5275,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),(R (R Z6905 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3208,(R (R Z7001 u6 6) u70 70),(R Z348 u72 72)⟩,⟨Z1104,Z4064,Z1104,Z1104⟩,⟨Z1734,Z4614,Z1734,Z1734⟩,⟨Z2463,Z5493,Z2463,Z2463⟩⟩,⟨⟨Z592,Z3339,Z7232,Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4200,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1911 37),Z5059,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u116 Z2627 116),Z5800,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z752,Z3577,Z7502,Z752⟩,⟨Z1446,Z4334,Z1446,Z1446⟩,⟨(R u108 Z2159 108),Z5150,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u120 (R u116 Z2890 116) 120),Z6188,(R u120 (R u116 Z2890 116) 120),(R u120 (R u116 Z2890 116) 120)⟩⟩,⟨⟨Z894,Z3763,Z894,Z894⟩,⟨Z1549,Z4474,Z1549,Z1549⟩,⟨Z2332,Z5317,Z2332,Z2332⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6923 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u91 Z3041 91) 121),(R (R Z6930 u6 6) u70 70),(R u1 Z12 1)⟩,⟨Z905,Z3782,Z905,Z905⟩,⟨(R u27 Z1554 27),Z4484,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2348,Z5325,Z2348,Z2348⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3225,(R (R Z7008 u6 6) u70 70),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1132,Z4074,Z1132,Z1132⟩,⟨Z1761,Z4624,Z1761,Z1761⟩,⟨(R u108 Z2468 108),Z5529,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u108 Z607 108),Z3384,Z7251,(R u108 Z607 108)⟩,⟨Z1319,Z4210,Z1319,Z1319⟩,⟨(R u101 Z1936 101),Z5066,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 (R u116 Z2679 116) 120),Z5826,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨Z758,Z3593,Z7522,Z758⟩,⟨Z1467,Z4344,Z1467,Z1467⟩,⟨Z2181,Z5158,Z2181,Z2181⟩,⟨(R u120 Z2895 120),(R Z6297 u85 85),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z3137 121),(R (R Z6948 u6 6) u70 70),(R u65 Z30 65)⟩,⟨Z932,Z3823,Z932,Z932⟩,⟨(R u91 Z1592 91),Z4520,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2379,Z5383,Z2379,Z2379⟩⟩,⟨⟨(R u65 Z443 65),Z3263,Z7037,(R u65 Z443 65)⟩,⟨Z1163,Z4112,Z1163,Z1163⟩,⟨Z1819,Z4668,Z1819,Z1819⟩,⟨(R u121 Z2516 121),Z5670,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z670,Z3439,(R Z7321 u85 85),Z670⟩,⟨Z1356,Z4249,Z1356,Z1356⟩,⟨(R u101 Z1986 101),Z5087,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2714 37),(R (R Z6038 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u8 Z779 8),Z3633,Z7633,(R u8 Z779 8)⟩,⟨Z1504,Z4382,Z1504,Z1504⟩,⟨(R u108 Z2254 108),Z5190,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2924 57),Z6496,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3174,(R (R (R Z6968 u6 6) u70 70) u85 85),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z980 91),Z3864,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1634,Z4554,Z1634,Z1634⟩,⟨Z2407,Z5445,Z2407,Z2407⟩⟩,⟨⟨Z499,Z3293,(R Z7095 u85 85),Z499⟩,⟨Z1199,Z4144,Z1199,Z1199⟩,⟨(R u37 Z1879 37),Z4708,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2568 116),Z5705,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z698,Z3491,(R Z7398 u85 85),Z698⟩,⟨(R u91 Z1387 91),Z4280,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2076 57),Z5107,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2781 120),(R (R Z6059 u6 6) u70 70),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z796,Z3690,Z7738,Z796⟩,⟨Z1520,Z4419,Z1520,Z1520⟩,⟨(R u108 Z2270 108),Z5220,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2943 121),(R (R Z6892 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨Z194,Z3197,(R (R Z6987 u6 6) u70 70),Z194⟩,⟨Z1063,Z3887,Z1063,Z1063⟩,⟨Z1656,Z4586,Z1656,Z1656⟩,⟨Z2443,Z5474,Z2443,Z2443⟩⟩,⟨⟨(R u91 Z546 91),Z3313,Z7190,(R u91 Z546 91)⟩,⟨(R u120 Z1234 120),Z4180,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z1898 101),Z4959,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2592,Z5767,Z2592,Z2592⟩⟩,⟨⟨Z725,Z3540,Z7448,Z725⟩,⟨(R u27 Z1404 27),Z4314,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2144 108),Z5136,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u120 Z2837 120),(R (R Z6090 u6 6) u70 70),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z827 u72 72),Z3747,Z7809,(R Z827 u72 72)⟩,⟨Z1538,Z4448,Z1538,Z1538⟩,⟨(R u101 Z2304 101),Z5290,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),(R (R Z6911 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3075 u44 44),(R (R Z6934 u6 6) u70 70),(R u1 Z18 1)⟩,⟨Z911,Z3787,Z911,Z911⟩,⟨(R u27 Z1564 27),Z4492,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2353,Z5333,Z2353,Z2353⟩⟩,⟨⟨(R u8 Z363 8),Z3234,(R (R Z7014 u6 6) u70 70),(R u8 Z363 8)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4082,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1770,Z4640,Z1770,Z1770⟩,⟨(R u108 Z2472 108),Z5550,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z621,Z3390,Z7267,Z621⟩,⟨Z1330,Z4218,Z1330,Z1330⟩,⟨Z1958,Z5072,Z1958,Z1958⟩,⟨(R u120 (R u116 Z2685 116) 120),Z5841,(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨Z764,Z3598,Z7529,Z764⟩,⟨Z1473,Z4358,Z1473,Z1473⟩,⟨(R Z2194 u44 44),Z5164,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u120 Z2899 120),Z6341,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3144 121),(R (R Z6953 u6 6) u70 70),(R u65 Z34 65)⟩,⟨Z936,Z3833,Z936,Z936⟩,⟨Z1606,Z4528,Z1606,Z1606⟩,⟨Z2383,Z5395,Z2383,Z2383⟩⟩,⟨⟨Z471,Z3268,Z7047,Z471⟩,⟨Z1170,Z4120,Z1170,Z1170⟩,⟨(R u108 Z1846 108),Z4672,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2541,Z5678,Z2541,Z2541⟩⟩,⟨⟨Z675,Z3446,Z7338,Z675⟩,⟨(R u27 Z1364 27),Z4256,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z1996 101),Z5091,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2738 101),(R (R Z6043 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z784,Z3641,Z7644,Z784⟩,⟨Z1508,Z4390,Z1508,Z1508⟩,⟨(R u108 Z2258 108),Z5196,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2930 121),Z6538,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3181,(R (R Z6972 u6 6) u70 70),(R u65 Z125 65)⟩,⟨(R u4 Z1001 4),Z3874,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1642,Z4561,Z1642,Z1642⟩,⟨Z2418,Z5457,Z2418,Z2418⟩⟩,⟨⟨Z507,Z3297,Z7119,Z507⟩,⟨Z1203,Z4152,Z1203,Z1203⟩,⟨(R u37 Z1883 37),Z4728,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2574,Z5716,Z2574,Z2574⟩⟩,⟨⟨Z704,Z3509,(R Z7417 u85 85),Z704⟩,⟨(R u91 Z1391 91),Z4288,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2106 121),Z5112,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2794 120),(R (R Z6066 u6 6) u70 70),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z806,Z3708,Z7743,Z806⟩,⟨Z1526,Z4424,Z1526,Z1526⟩,⟨(R u108 Z2274 108),Z5249,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2947 57),(R (R Z6898 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3201,(R (R Z6992 u6 6) u70 70),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1068,Z4050,Z1068,Z1068⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4594,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2450,Z5481,Z2450,Z2450⟩⟩,⟨⟨(R u91 Z555 91),Z3325,Z7197,(R u91 Z555 91)⟩,⟨(R u120 Z1242 120),Z4186,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z1903 101),Z4980,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2616 u52 52),Z5777,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z731,Z3566,Z7474,Z731⟩,⟨(R u91 Z1424 91),Z4322,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2150,Z5140,Z2150,Z2150⟩,⟨(R u120 Z2842 120),(R (R Z6098 u6 6) u70 70),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨(R u1 Z842 1),Z3755,Z7842,(R u1 Z842 1)⟩,⟨Z1542,Z4462,Z1542,Z1542⟩,⟨(R u101 Z2313 101),Z5305,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),(R (R Z6916 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u116 (R u108 Z3095 108) 116),(R (R Z6938 u6 6) u70 70),(R u65 Z22 65)⟩,⟨Z922,Z3811,Z922,Z922⟩,⟨(R u27 Z1571 27),Z4504,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2367,Z5356,Z2367,Z2367⟩⟩,⟨⟨(R u8 Z373 8),Z3247,(R (R Z7025 u6 6) u70 70),(R u8 Z373 8)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4090,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1799,Z4648,Z1799,Z1799⟩,⟨Z2477,Z5570,Z2477,Z2477⟩⟩,⟨⟨Z642,Z3413,(R Z7294 u85 85),Z642⟩,⟨Z1347,Z4228,Z1347,Z1347⟩,⟨(R u37 Z1962 37),Z5078,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 (R u116 Z2691 116) 120),Z5872,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨Z771,Z3613,(R Z7573 u85 85),Z771⟩,⟨(R Z1495 u85 85),Z4366,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2201 108),Z5172,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u120 (R u116 Z2903 116) 120),Z6364,(R u120 (R u116 Z2903 116) 120),(R u120 (R u116 Z2903 116) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3158,(R (R Z6958 u6 6) u70 70),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u27 Z954 27),Z3841,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1625,Z4536,Z1625,Z1625⟩,⟨Z2389,Z5424,Z2389,Z2389⟩⟩,⟨⟨Z480,Z3276,Z7066,Z480⟩,⟨Z1182,Z4128,Z1182,Z1182⟩,⟨(R u116 (R u108 Z1852 108) 116),Z4686,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2558,Z5686,Z2558,Z2558⟩⟩,⟨⟨Z683,Z3456,Z7348,Z683⟩,⟨(R u91 Z1378 91),Z4264,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2011,Z5095,Z2011,Z2011⟩,⟨Z2771,(R (R (R Z6050 u6 6) u70 70) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z788 8),Z3649,Z7665,(R u8 Z788 8)⟩,⟨Z1512,Z4400,Z1512,Z1512⟩,⟨(R u108 Z2262 108),Z5205,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2934 121),(R (R Z6884 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3186,(R (R Z6977 u6 6) u70 70),(R u65 Z130 65)⟩,⟨(R u116 Z1019 116),Z3878,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1648,Z4568,Z1648,Z1648⟩,⟨Z2431,Z5464,Z2431,Z2431⟩⟩,⟨⟨Z511,(R u120 Z3301 120),Z7135,Z511⟩,⟨(R u8 Z1209 8),Z4160,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1890 101),Z4906,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2580 116),Z5741,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z713,Z3517,Z7424,Z713⟩,⟨(R u27 Z1395 27),Z4296,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2126,Z5116,Z2126,Z2126⟩,⟨Z2806,(R (R Z6071 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z813,Z3716,Z7771,Z813⟩,⟨Z1530,Z4432,Z1530,Z1530⟩,⟨(R u37 Z2281 37),Z5256,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),(R (R Z6902 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨Z326,Z3205,(R (R Z6998 u6 6) u70 70),Z326⟩,⟨Z1099,Z4058,Z1099,Z1099⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4604,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2460 u44 44),Z5488,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z565,Z3333,Z7205,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4194,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1907 37),Z5020,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u116 Z2623 116),Z5788,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z745,Z3572,(R Z7490 u85 85),Z745⟩,⟨(R u91 Z1428 91),Z4328,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2156 108),Z5147,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u120 Z2887 120),Z6178,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z878 u85 85),Z3759,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1546,Z4468,Z1546,Z1546⟩,⟨(R u101 Z2322 101),Z5313,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,(R (R Z6920 u6 6) u70 70),Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3112 57),(R (R Z6944 u6 6) u70 70),(R u65 Z26 65)⟩,⟨Z927,Z3817,Z927,Z927⟩,⟨(R u91 Z1585 91),Z4512,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2375,Z5366,Z2375,Z2375⟩⟩,⟨⟨Z429,Z3258,(R (R Z7030 u6 6) u70 70),Z429⟩,⟨Z1152,Z4098,Z1152,Z1152⟩,⟨Z1814,Z4656,Z1814,Z1814⟩,⟨Z2481,Z5616,Z2481,Z2481⟩⟩,⟨⟨Z665,Z3432,Z7298,Z665⟩,⟨Z1352,Z4242,Z1352,Z1352⟩,⟨(R u37 Z1972 37),Z5082,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2703 37),(R (R Z6031 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z775,Z3618,(R Z7591 u85 85),Z775⟩,⟨Z1500,Z4374,Z1500,Z1500⟩,⟨(R u108 Z2250 108),Z5177,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2915 57),Z6472,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3169,(R (R (R Z6962 u6 6) u70 70) u85 85),(R u65 Z69 65)⟩,⟨(R u91 Z971 91),Z3860,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1629,Z4548,Z1629,Z1629⟩,⟨Z2401,Z5433,Z2401,Z2401⟩⟩,⟨⟨Z485,(R Z3288 u56 56),Z7073,Z485⟩,⟨(R Z1195 u85 85),Z4136,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z4700,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2563 u52 52),Z5691,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z692 u6 6),Z3463,Z7365,(R Z692 u6 6)⟩,⟨(R u91 Z1382 91),Z4272,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u120 Z2051 120),Z5101,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R Z2777 u56 56),(R (R Z6055 u6 6) u70 70),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u8 Z792 8),Z3666,Z7700,(R u8 Z792 8)⟩,⟨Z1516,Z4414,Z1516,Z1516⟩,⟨(R u108 Z2266 108),Z5214,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3193,(R (R Z6982 u6 6) u70 70),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u116 Z1030 116),Z3882,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1652,Z4581,Z1652,Z1652⟩,⟨Z2435,Z5470,Z2435,Z2435⟩⟩,⟨⟨(R u27 Z528 27),Z3306,Z7178,(R u27 Z528 27)⟩,⟨(R u8 Z1218 8),Z4168,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1894 101),Z4941,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2584,Z5754,Z2584,Z2584⟩⟩,⟨⟨(R Z721 u70 70),Z3524,Z7434,(R Z721 u70 70)⟩,⟨(R u27 Z1399 27),Z4306,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2139 u44 44),Z5129,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R Z2830 u56 56),(R (R Z6081 u6 6) u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z822,Z3742,Z7789,Z822⟩,⟨Z1534,Z4440,Z1534,Z1534⟩,⟨(R u37 Z2290 37),Z5276,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),(R (R Z6906 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3209,(R (R Z7003 u6 6) u70 70),(R Z349 u72 72)⟩,⟨Z1106,Z4066,Z1106,Z1106⟩,⟨Z1735,Z4616,Z1735,Z1735⟩,⟨Z2464,Z5496,Z2464,Z2464⟩⟩,⟨⟨(R u108 Z595 108),Z3341,Z7238,(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4202,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1913 37),Z5061,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u116 Z2630 116),Z5805,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z753,Z3578,Z7506,Z753⟩,⟨Z1447,Z4336,Z1447,Z1447⟩,⟨Z2160,Z5151,Z2160,Z2160⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6194,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z896,Z3764,Z896,Z896⟩,⟨Z1550,Z4476,Z1550,Z1550⟩,⟨Z2333,Z5318,Z2333,Z2333⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6924 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44888 ok44888)
