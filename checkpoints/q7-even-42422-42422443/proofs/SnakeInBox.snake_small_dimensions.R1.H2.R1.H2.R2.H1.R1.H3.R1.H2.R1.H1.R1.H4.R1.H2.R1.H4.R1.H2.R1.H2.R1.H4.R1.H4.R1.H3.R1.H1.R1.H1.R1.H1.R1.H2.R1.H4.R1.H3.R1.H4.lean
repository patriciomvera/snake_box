import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s11035 : Store4 := (node (node (node (node (node (lf 548869) (lf 7449862223) (lf 3375413) (lf 548869)) (node (lf 10268876937) (lf 140202699612375) (lf 1117024664016584800) (lf 10268876937)) (node (lf 1044928033423917192) (lf 16040960235) (lf 12617629710) (lf 1044928033423917192)) (node (lf 4228243487) (lf 1153058410315284712) (lf 4228243487) (lf 4228243487))) (node (node (lf 1155205) (lf 14295916691) (lf 3195229) (lf 1155205)) (node (lf 121508719730829) (lf 15772475619) (lf 15972810803) (lf 121508719730829)) (node (lf 434227) (lf 132507192090855) (lf 1153030367264899142) (lf 434227)) (node (lf 125358017413252) (lf 139105067180221) (lf 125358017413252) (lf 125358017413252))) (node (node (lf 7379454317793297612932) (lf 122609976533143) (lf 136355549110392) (lf 7379454317793297612932)) (node (lf 1581209) (lf 134706081079461) (lf 15838806024) (lf 1581209)) (node (lf 1515687) (lf 1085498367919587536) (lf 140750776959046) (lf 1515687)) (node (lf 14027399367) (lf 141304358756543) (lf 14027399367) (lf 14027399367))) (node (node (lf 7748434236364146507923) (lf 12839492374438441861204) (lf 1144046258022760488) (lf 7748434236364146507923)) (node (lf 15503532199) (lf 66527500755017) (lf 1071965572361470022) (lf 15503532199)) (node (lf 16711622837) (lf 16712114405) (lf 16711622837) (lf 16711622837)) (node (lf 1925339) (lf 141304359002337) (lf 1925339) (lf 1925339)))) (node (node (node (lf 1204357) (lf 16040714439) (lf 3350935) (lf 1204357)) (node (lf 8043492070650799079562) (lf 9371950412022486253726) (lf 1080990369707769956) (lf 8043492070650799079562)) (node (lf 909359) (lf 16846282987) (lf 15838855182) (lf 909359)) (node (lf 12819325087) (lf 1153058410315186360) (lf 12819325087) (lf 12819325087))) (node (node (lf 4764803079) (lf 1744981) (lf 3309935) (lf 4764803079)) (node (lf 10671546511) (lf 130307766132963) (lf 129751768432648) (lf 10671546511)) (node (lf 1466531) (lf 140203907735759) (lf 1071965575582695494) (lf 1466531)) (node (lf 98530627489893313900199942) (lf 141304224653501) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 918820095354028164) (lf 6376104027) (lf 1080987066340999196) (lf 918820095354028164)) (node (lf 11208532131) (lf 61029942616135) (lf 9530605582) (lf 11208532131)) (node (lf 1466519) (lf 958547) (lf 15839395920) (lf 1466519)) (node (lf 15638077641) (lf 9445881521099733975230) (lf 15638077641) (lf 15638077641))) (node (node (lf 6641530511650192507012) (lf 121510733455517) (lf 1080987068354265146) (lf 6641530511650192507012)) (node (lf 15503581351) (lf 66527500509225) (lf 14899314782) (lf 15503581351)) (node (lf 16711622809) (lf 16980549813) (lf 16711622809) (lf 16711622809)) (node (lf 1810637) (lf 9482770504547611443392) (lf 1810637) (lf 1810637)))) (node (node (node (lf 1335435) (lf 16040714383) (lf 3162443) (lf 1335435)) (node (lf 10537312397) (lf 70925010313297) (lf 1144050660901109880) (lf 10537312397)) (node (lf 130853629116558) (lf 9298240007368016167116) (lf 999889287162609684) (lf 130853629116558)) (node (lf 17248559293) (lf 17114816747) (lf 17248559293) (lf 17248559293))) (node (node (lf 11208351879) (lf 14295916693) (lf 3187075) (lf 11208351879)) (node (lf 8191210140077751713934) (lf 130307497681061) (lf 891802895300214792) (lf 8191210140077751713934)) (node (lf 101716973625493) (lf 140203773452463) (lf 1933500) (lf 101716973625493)) (node (lf 1035941177416278150) (lf 139104127525053) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 7600842271574514024582) (lf 16846135515) (lf 8264925063722461151272) (lf 7600842271574514024582)) (node (lf 1026919682362613922) (lf 131407277777095) (lf 114360216289360) (lf 1026919682362613922)) (node (lf 1368215) (lf 2023651) (lf 9445804936808404729936) (lf 1368215)) (node (lf 1486246157188972610) (lf 70927023841401) (lf 1486246157188972610) (lf 1486246157188972610))) (node (node (lf 2080579607) (lf 139103053717661) (lf 1135039060378615872) (lf 2080579607)) (node (lf 7046766601) (lf 132506789404841) (lf 17181016192) (lf 7046766601)) (node (lf 1126004372998078618) (lf 991351) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832738445) (lf 3227913) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 11074084997) (lf 184723389923400) (lf 3244369) (lf 11074084997)) (node (lf 14832345229) (lf 17248821469) (lf 135802974928966) (lf 14832345229)) (node (lf 532527) (lf 1135037413930598604) (lf 120958896865372) (lf 532527)) (node (lf 14295834757) (lf 2072701) (lf 14295834757) (lf 14295834757))) (node (node (lf 1122313) (lf 1098999269653364884) (lf 131952670761000) (lf 1122313)) (node (lf 1843359) (lf 130307766132901) (lf 12617580552) (lf 1843359)) (node (lf 9002839869819446395028) (lf 132507192107241) (lf 120959567364166) (lf 9002839869819446395028)) (node (lf 57729796874311) (lf 70927023726687) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 1712269) (lf 14698569883) (lf 1080987067146305576) (lf 1712269)) (node (lf 1026919682362613892) (lf 9076870068535266394278) (lf 1540236) (lf 1026919682362613892)) (node (lf 4362543129) (lf 9224480056518695862450) (lf 140752387571806) (lf 4362543129)) (node (lf 1679499) (lf 70927023611969) (lf 1679499) (lf 1679499))) (node (node (lf 14429708439) (lf 9298167940976811278492) (lf 1144046260975550548) (lf 14429708439)) (node (lf 101716168319113) (lf 136904835899561) (lf 891802895702867982) (lf 101716168319113)) (node (lf 9298023808194401697948) (lf 2089207) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7449747535) (lf 3326223) (lf 7449747535) (lf 7449747535))))) (node (node (node (node (lf 548871) (lf 6375989263) (lf 3359031) (lf 548871)) (node (lf 12416393365) (lf 122610245099679) (lf 1135039062526099552) (lf 12416393365)) (node (lf 1044936279962468488) (lf 15906726115) (lf 990895281644732430) (lf 1044936279962468488)) (node (lf 12953575611) (lf 9445854497302812360888) (lf 12953575611) (lf 12953575611))) (node (node (lf 1220741) (lf 14698602707) (lf 3318163) (lf 1220741)) (node (lf 1302559) (lf 15504007331) (lf 1071984262045827123) (lf 1302559)) (node (lf 483379) (lf 140203907735787) (lf 15570600040) (lf 483379)) (node (lf 125358554284164) (lf 141304224719085) (lf 125358554284164) (lf 125358554284164))) (node (node (lf 1155211) (lf 1108007568553951382) (lf 138554572365948) (lf 1155211)) (node (lf 1843353) (lf 15906676901) (lf 130851011411976) (lf 1843353)) (node (lf 1515671) (lf 1153054011731837136) (lf 8781641079862801956934) (lf 1515671)) (node (lf 15638012103) (lf 140204578824415) (lf 15638012103) (lf 15638012103))) (node (node (lf 29139004497941) (lf 12839492372788973043740) (lf 8265006131814288850990) (lf 29139004497941)) (node (lf 11745419427) (lf 66527500754985) (lf 13959790672) (lf 11745419427)) (node (lf 12953526441) (lf 16712114389) (lf 12953526441) (lf 12953526441)) (node (lf 1794187) (lf 141304359002305) (lf 1794187) (lf 1794187)))) (node (node (node (lf 1335429) (lf 13893165199) (lf 3162439) (lf 1335429)) (node (lf 1286173) (lf 53332690051153) (lf 1117024664285020260) (lf 1286173)) (node (lf 7449468943) (lf 139104396091627) (lf 130851414065166) (lf 7449468943)) (node (lf 17114325179) (lf 17114833147) (lf 17114325179) (lf 17114325179))) (node (node (lf 4764852231) (lf 1531274456545771540) (lf 3482023) (lf 4764852231)) (node (lf 14966579351) (lf 15638241507) (lf 846754804398145544) (lf 14966579351)) (node (lf 1466515) (lf 140203907735727) (lf 13960183888) (lf 1466515)) (node (lf 98531217785703672605851654) (lf 141304224522429) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 1216014782356905990) (lf 6241869851) (lf 1144046257217454108) (lf 1216014782356905990)) (node (lf 15235063971) (lf 108203214782563847118569510) (lf 1044913188271620110) (lf 15235063971)) (node (lf 1564839) (lf 2056437) (lf 130855843250256) (lf 1564839)) (node (lf 14027399305) (lf 9445881518900173848766) (lf 14027399305) (lf 14027399305))) (node (node (lf 7822122132367603810436) (lf 123709890928845) (lf 1080987068756918336) (lf 7822122132367603810436)) (node (lf 15503515783) (lf 13282196222757233557544) (lf 15570403432) (lf 15503515783)) (node (lf 11585104751532957909018) (lf 16443547861) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1941709) (lf 9482761497348356702400) (lf 1941709) (lf 1941709)))) (node (node (node (lf 1335443) (lf 8781650092566125265038) (lf 3195211) (lf 1335443)) (node (lf 12684861589) (lf 141302345490653) (lf 1144052859924365436) (lf 12684861589)) (node (lf 130854635823246) (lf 1135039063399416036) (lf 891816090245054484) (lf 130854635823246)) (node (lf 1153027620231151800) (lf 17114816731) (lf 1153027620231151800) (lf 1153027620231151800))) (node (node (lf 13355835527) (lf 16443482325) (lf 3219847) (lf 13355835527)) (node (lf 1302685) (lf 15369789605) (lf 11006967816) (lf 1302685)) (node (lf 103915996881045) (lf 9372026984762366017742) (lf 17181409408) (lf 103915996881045)) (node (lf 1035945575462789254) (lf 9445872513900345000124) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 1171597) (lf 14832853147) (lf 8265006128515753967656) (lf 1171597)) (node (lf 1026913085091496068) (lf 128108608413863) (lf 1343628) (lf 1026913085091496068)) (node (lf 2023591) (lf 2056419) (lf 122060555403356) (lf 2023591)) (node (lf 1695949) (lf 70927023841345) (lf 1695949) (lf 1695949))) (node (node (lf 14429659287) (lf 9298167940976811344076) (lf 1144046259633373248) (lf 14429659287)) (node (lf 92919941079177) (lf 136904835915977) (lf 1044957168736731230) (lf 92919941079177)) (node (lf 139101174472891) (lf 1040503) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906480269) (lf 3326217) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 1122437) (lf 184724396580936) (lf 3293521) (lf 1122437)) (node (lf 14832607389) (lf 1153045214564942032) (lf 1466532) (lf 14832607389)) (node (lf 4362461225) (lf 1135039063399366860) (lf 13288898630) (lf 4362461225)) (node (lf 15369576581) (lf 141304224768221) (lf 15369576581) (lf 15369576581))) (node (node (lf 9740205152082650513412) (lf 1761367) (lf 131953073414190) (lf 9740205152082650513412)) (node (lf 1286297) (lf 16443580645) (lf 990895281242079240) (lf 1286297)) (node (lf 93696104730989123072213014) (lf 141303419363565) (lf 122059079008326) (lf 93696104730989123072213014)) (node (lf 44535120453641) (lf 70927023595583) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 114358739894408) (lf 16846119067) (lf 1080989266169593896) (lf 114358739894408)) (node (lf 6912548903) (lf 9076843046387410583718) (lf 936857583540109382) (lf 6912548903)) (node (lf 8120639513) (lf 8121131109) (lf 15839592552) (lf 8120639513)) (node (lf 1794255) (lf 70926889590849) (lf 1794255) (lf 1794255))) (node (node (lf 10330428896601853558792) (lf 9298154428528259072156) (lf 1080987070233313366) (lf 10330428896601853558792)) (node (lf 128105521160357) (lf 9150666052579048063144) (lf 11007016974) (lf 128105521160357)) (node (lf 1135012671898730652) (lf 2023655) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 5436465167) (lf 3375385) (lf 5436465167) (lf 5436465167))))) (node (node (node (node (lf 1106053) (lf 7449731087) (lf 3473719) (lf 1106053)) (node (lf 12416393353) (lf 140202699579551) (lf 1144046261780856928) (lf 12416393353)) (node (lf 1044936279962452104) (lf 16846266603) (lf 114358739402766) (lf 1044936279962452104)) (node (lf 12953575599) (lf 1153058410315284664) (lf 12953575599) (lf 12953575599))) (node (node (lf 1351813) (lf 14430134419) (lf 3457383) (lf 1351813)) (node (lf 52228882915343) (lf 1053968771944571042) (lf 90169349832712) (lf 52228882915343)) (node (lf 1482931) (lf 140203907735783) (lf 1933476) (lf 1482931)) (node (lf 125358554316932) (lf 141304224719037) (lf 125358554316932) (lf 125358554316932))) (node (node (lf 1171595) (lf 1108003719927611542) (lf 1080987066072563736) (lf 1171595)) (node (lf 1843393) (lf 16443547813) (lf 8781695088973470040072) (lf 1843393)) (node (lf 2023609) (lf 1153054011731804368) (lf 120960238452816) (lf 2023609)) (node (lf 13490512009) (lf 140203773386943) (lf 13490512009) (lf 13490512009))) (node (node (lf 46731190542357) (lf 123709890978005) (lf 1080987067548958766) (lf 46731190542357)) (node (lf 15503515811) (lf 57731273269289) (lf 1044949472155336784) (lf 15503515811)) (node (lf 16711688377) (lf 16712114357) (lf 16711688377) (lf 16711688377)) (node (lf 1053962173398220938) (lf 141304224751809) (lf 1053962173398220938) (lf 1053962173398220938)))) (node (node (node (lf 1335431) (lf 16040845519) (lf 3227975) (lf 1335431)) (node (lf 10537361549) (lf 70925010329693) (lf 1117024664419237990) (lf 10537361549)) (node (lf 104465350049934) (lf 139104127639781) (lf 8781343814799604269076) (lf 104465350049934)) (node (lf 17114325167) (lf 16980599019) (lf 17114325167) (lf 17114325167))) (node (node (lf 13355786375) (lf 1531287651155091476) (lf 3252619) (lf 13355786375)) (node (lf 14966579343) (lf 128108474425509) (lf 846761401468010504) (lf 14966579343)) (node (lf 11363716797751741530132) (lf 132507191861423) (lf 14899707998) (lf 11363716797751741530132)) (node (lf 1035945575865450695) (lf 139104664527069) (lf 1035945575865450695) (lf 1035945575865450695))) (node (node (lf 1216014783430647814) (lf 14967087323) (lf 1080987066475216926) (lf 1216014783430647814)) (node (lf 15235080355) (lf 131407277777123) (lf 129751902683150) (lf 15235080355)) (node (lf 1564823) (lf 2007267) (lf 140751448047696) (lf 1564823)) (node (lf 15638012041) (lf 9408965512754617893054) (lf 15638012041) (lf 15638012041))) (node (node (lf 7822230218758660702340) (lf 139103322218709) (lf 9298167925027583557696) (lf 7822230218758660702340)) (node (lf 2751782921) (lf 132506789404901) (lf 1933452) (lf 2751782921)) (node (lf 855787295844221082) (lf 16443547829) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1679501) (lf 3318163) (lf 1679501) (lf 1679501)))) (node (node (node (lf 729663413244969092) (lf 1712209) (lf 3178833) (lf 729663413244969092)) (node (lf 14832345237) (lf 15101321437) (lf 1466508) (lf 14832345237)) (node (lf 1071961176664227982) (lf 1080994218402152652) (lf 891802896508174362) (lf 1071961176664227982)) (node (lf 581699) (lf 17114816699) (lf 581699) (lf 581699))) (node (node (lf 13355901063) (lf 14832803989) (lf 3416479) (lf 13355901063)) (node (lf 1302681) (lf 134706081112293) (lf 129753379045384) (lf 1302681)) (node (lf 9002857885867424759972) (lf 8855513644349823500462) (lf 1071984267280367720) (lf 9002857885867424759972)) (node (lf 1035945575865442438) (lf 2089087) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 1171593) (lf 14967070931) (lf 1080969474959999016) (lf 1171593)) (node (lf 8412526037914533249156) (lf 131407143526599) (lf 120957286056028) (lf 8412526037914533249156)) (node (lf 9076653869361316282518) (lf 2056403) (lf 15839494236) (lf 9076653869361316282518)) (node (lf 1794253) (lf 70927023808609) (lf 1794253) (lf 1794253))) (node (node (lf 10671546515) (lf 8265136760400524181660) (lf 1080990367828721736) (lf 10671546515)) (node (lf 128104447402149) (lf 136904835915945) (lf 1153049057351958632) (lf 128104447402149)) (node (lf 139101174472885) (lf 974951) (lf 139101174472885) (lf 139101174472885)) (node (lf 5436465223) (lf 3162383) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 10000375941) (lf 14430150867) (lf 3342673) (lf 10000375941)) (node (lf 121506572181645) (lf 15504023779) (lf 1112519963132674118) (lf 121506572181645)) (node (lf 532521) (lf 13503516619794991923246) (lf 999907979934023750) (lf 532521)) (node (lf 125358554317000) (lf 141304224768189) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 13490135177) (lf 122609976631495) (lf 131954281373760) (lf 13490135177)) (node (lf 1581213) (lf 15638241445) (lf 108860778528776) (lf 1581213)) (node (lf 1515699) (lf 132507192107217) (lf 15839313990) (lf 1515699)) (node (lf 57729259986953) (lf 141304358985967) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 10403094675) (lf 9224371956933029675162) (lf 1080990365681238056) (lf 10403094675)) (node (lf 6912598055) (lf 66527500755045) (lf 13288702022) (lf 6912598055)) (node (lf 12953526453) (lf 8121131061) (lf 12953526453) (lf 12953526453)) (node (lf 1925327) (lf 70926620958785) (lf 1925327) (lf 1925327))) (node (node (lf 1261038683667218452) (lf 9298167940976408625308) (lf 1080989269927690336) (lf 1261038683667218452)) (node (lf 128105521160329) (lf 1925227) (lf 999889286759956494) (lf 128105521160329)) (node (lf 1135012671898681500) (lf 2023639) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7449731143) (lf 3408153) (lf 7449731143) (lf 7449731143))))) (node (node (node (node (lf 1138821) (lf 14966972615) (lf 3359035) (lf 1138821)) (node (lf 32437673631771) (lf 9371954918371161129118) (lf 9372081019704308629600) (lf 32437673631771)) (node (lf 385039) (lf 16040943843) (lf 9445669792535699652622) (lf 385039)) (node (lf 17114341567) (lf 1121531563521933496) (lf 17114341567) (lf 17114341567))) (node (node (lf 1006706695) (lf 981902380739747986) (lf 3309929) (lf 1006706695)) (node (lf 10671579279) (lf 1876069) (lf 9396355080) (lf 10671579279)) (node (lf 1532083) (lf 132507192058031) (lf 13289095238) (lf 1532083)) (node (lf 1630279) (lf 141304224653533) (lf 1630279) (lf 1630279))) (node (node (lf 1269899) (lf 1794139) (lf 1144046256949018648) (lf 1269899)) (node (lf 1008911880251736216) (lf 9003074085041039229092) (lf 891790800940744718) (lf 1008911880251736216)) (node (lf 1466535) (lf 1153054011597586640) (lf 122059750096976) (lf 1466535)) (node (lf 128106595147913) (lf 9445881521099734106334) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 117110136283283) (lf 139103053766869) (lf 1080987067951611956) (lf 117110136283283)) (node (lf 11745419399) (lf 66527500738601) (lf 14765097052) (lf 11745419399)) (node (lf 16711622825) (lf 16980549845) (lf 16711622825) (lf 16711622825)) (node (lf 1712333) (lf 9482770506747171569856) (lf 1712333) (lf 1712333)))) (node (node (node (lf 1204363) (lf 14966972559) (lf 3293511) (lf 1204363)) (node (lf 14832345243) (lf 70925010329681) (lf 1135043461646352504) (lf 14832345243)) (node (lf 130854635823270) (lf 139104396091621) (lf 891802896105521172) (lf 130854635823270)) (node (lf 1581121) (lf 16980599003) (lf 1581121) (lf 1581121))) (node (node (lf 10134610055) (lf 14832804051) (lf 3375481) (lf 10134610055)) (node (lf 14966841503) (lf 15906676963) (lf 103365099978760) (lf 14966841503)) (node (lf 103916265447589) (lf 131407411994799) (lf 15570796648) (lf 103916265447589)) (node (lf 963883583378350214) (lf 139104664527037) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 1216014783430770703) (lf 14832853203) (lf 1144046257351671838) (lf 1216014783430770703)) (node (lf 1017911383462019235) (lf 128108608643271) (lf 108862658150470) (lf 1017911383462019235)) (node (lf 2023615) (lf 2007251) (lf 9445777915210640457808) (lf 2023615)) (node (lf 1044949476249747592) (lf 2105473) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 7822230220957683957892) (lf 123709890928797) (lf 1117024661869101120) (lf 7822230220957683957892)) (node (lf 3825541129) (lf 128108608659625) (lf 15973056622) (lf 3825541129)) (node (lf 1126003273486450842) (lf 16443416757) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15906611405) (lf 3383707) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1409359877) (lf 1513262256791076936) (lf 3211601) (lf 1409359877)) (node (lf 12684861581) (lf 17248821471) (lf 2023564) (lf 12684861581)) (node (lf 385065) (lf 1135039063399416012) (lf 108864268959814) (lf 385065)) (node (lf 15369674953) (lf 9372081034554964132026) (lf 15369674953) (lf 15369674953))) (node (node (lf 13356032135) (lf 16443416725) (lf 3383707) (lf 13356032135)) (node (lf 1581215) (lf 15906709733) (lf 1071946880395362312) (lf 1581215)) (node (lf 9002857885867424759956) (lf 9372022478413690945710) (lf 114362497499206) (lf 9002857885867424759956)) (node (lf 1646665) (lf 70927023824991) (lf 1646665) (lf 1646665))) (node (node (lf 1155209) (lf 16846151899) (lf 1080973873006575656) (lf 1155209)) (node (lf 1026919682161262724) (lf 131407143297191) (lf 122056797683806) (lf 1026919682161262724)) (node (lf 3825639449) (lf 1859795) (lf 140752253354076) (lf 3825639449)) (node (lf 1925325) (lf 70927023808577) (lf 1925325) (lf 1925325))) (node (node (lf 14429642899) (lf 9298167940976811344028) (lf 1117024662405972040) (lf 14429642899)) (node (lf 128104447402121) (lf 132506789388457) (lf 84671925010446) (lf 128104447402121)) (node (lf 139101174472861) (lf 2040055) (lf 139101174472861) (lf 139101174472861)) (node (lf 6376005711) (lf 3244303) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 11074117765) (lf 14698586323) (lf 3391829) (lf 11074117765)) (node (lf 121508719730837) (lf 15369789603) (lf 1933491) (lf 121508719730837)) (node (lf 167130062766120) (lf 13503584176538449985582) (lf 1071965573972082758) (lf 167130062766120)) (node (lf 116561924391044) (lf 139105067180253) (lf 116561924391044) (lf 116561924391044))) (node (node (lf 13490266249) (lf 118211661586583) (lf 131956428857440) (lf 13490266249)) (node (lf 1843357) (lf 16443613413) (lf 127552476479496) (lf 1843357)) (node (lf 1564857) (lf 141303419347177) (lf 130855172161606) (lf 1564857)) (node (lf 57729796874249) (lf 141304358887647) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 14161191059) (lf 1810525) (lf 1117024660258488360) (lf 14161191059)) (node (lf 11745435815) (lf 57731273498665) (lf 129755660779590) (lf 11745435815)) (node (lf 12416622761) (lf 16980582645) (lf 12416622761) (lf 12416622761)) (node (lf 1695883) (lf 141304359002361) (lf 1695883) (lf 1695883))) (node (node (lf 10268893321) (lf 69825364418591) (lf 1080990369439334496) (lf 10268893321)) (node (lf 1044936279962468516) (lf 909419) (lf 891816089842401294) (lf 1044936279962468516)) (node (lf 4228341791) (lf 13872496543863466164280) (lf 4228341791) (lf 4228341791)) (node (lf 5302181903) (lf 3309873) (lf 5302181903) (lf 5302181903))))))
set_option maxRecDepth 524288 in
private def p11035 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7ec013821907e600ea026c10700990b0616082b106b117f605c80508bb306441a245bf83aa17622c1c01b0345158605f85b883cf079c2c1437f857207cc2b041ab839a1092014c02903550d2603c8242845b0ae4189422b86ce08e20d2c1c30b0501b61168349045500d601a85be802700840d2400b8026002c03640ed85ce03b41bf45fb8066082c0d745c1800a17022fcc1e9034917de00980d48b9f07a400d81a48097029402540a183e202840244245848a173c12145f5813605ea2f9c095046a008c03745f181360eac13b45ef882a08622f6c41704310aa615484228bd70b540da45e986f60de419b45e786f60de419944bf804e00ea18dc1bf004e177a179c1bb097d09f6179838683a309240fb81d084ef09dc0ea827c8113023c04441a9805206a2189c31303ae0c6a193c3270bcb03a416c438f871a0e3c0f2442d838e00b421645e383d20792247c2f9091e068a2f0c1e70849177e0fd821907f201322eec301062d0f261c583c88bb7093410681e48b1b00942c645af83f208622b1c3f90ac5085e1458216881b00a4207840d0811089e11385ae8bb3078418a409d803a0274024457b846e15ea2d7c31b062a0e342d745d7856e15c22eac2b70ac1174e182830304661076117835887f30fe420e43f387e610722c6c2c30b19103620684188ba3092c0e8429f853e0a7400a81b30362081c03b45cf840e06c22e6c1cf064516ae0fe85aa8b97095c12a84048b930a7c071c0e3019d16d60e685b48b8f082420f404f8216013a2e2c151021d101615782bf06b103f607282a3019d03de07b80fc84030804202405f80be08f4113403181920552017c02f00620552207c1fd081d170e2d881e48b83003406a45bf806e05522dec2c30ae110b6104842c8b770adc19145b983e6007c02445b7860210a21c2c365070916d60f582b7084916ce14c82788b630c142d7c30306b1169e0f785a68b5b108c1ac830503c916ae17f81d08b5307ac0f245a7862a0c641d383448b4b07ac2d2456f8602082419c856e870b05841c245a58586160a053c0a700a10c360f582af057e065c211827b061a07922d1c25906b116860f783110b3f0eb421181e48b3b0e8c1ac459b83de16661d383108b2f07ac0e282c308490f3601282c303490e5605980508317062c1ca83cc885f0ad42174595853a0b621fec1070ac504ee1fe813a84c70e641314567840a159a2b0c30106720c52042c0850ac1164e0f582bf06320d9c0d2459186ce0eca2c7c19f0b130dac1634587805a00522b3c0270acd0ab606582ac8af708c41ac42c580460692159c2b3058a0d62207c2c903550c7618e82bb081d15c60f48023046a06922b7c2d10669012e013804a886708240d742ad855a0b341524431841600cc0284295852a09341068286885b0b440d8441383d21092194c1ef0af504161948104882307d42c4440983ea161a1e2c20d07890b2e1ba82ca835706540d541a9832a06a21fcc40907f1074621981d0881b10b42064405886210120e8c41303a1101620881d08277101409d456383fe158a212c01b03410896021842480ef089403b4089808e02220b4c37702d1157e1bb856e8abb0ddc2af43c786f615c2028c04500a105be1bc83c6824f049c0b743cd86f20f32024c04300910e1e1bb838687070ddc1c1438186ee0e021e5c379079501860958060826f049409b42db86f60b6a070c37b01c10b661bd82d8819f04a4067436186fa1572121c37d04850be617c83608b0b00940f48233058a0692214c20903c9108e12885848577108c21442ab85560aec1ac458d83d2162e0e781a087e710241f94589837208622c3c1bb0431036607d815481a3036400580d08b0b093c1ac40fd81fa05522c1c025034115d61c983c88acb08741ac444383d209cc119822f083d037e06f810e831309340c4441f83ca0c24183835887df0fbc20f43c5878a0a1a210c433084109161be8244888307b401082bd03410e9600d8040873b0e741d28358887b00b40e281b0886f043419b43ff88460ffa21ac02303d208d40cf442583da012203bc07704850f261bc83c882db011c093816c87e3109422040b1828604fc0584189852a09e20b6c18902d90e161bb8384871310b41f8416b86ee0e22091c3770ac9021e091808702d50fde206842d07ed101e21b8406885f0aa41ac418d86aa0eca096c18d06690486090812c88570de41c583c6880704940ba815d06d204da1bfc13b06fe100c21b842e884b110c1ed843c8307011c093818302d90ff6215842487df10d41fe436d87de100c09d417186da04e2089c127022504d609281348273049409c4113872a05c2088c1110296044a044c253011101ce1be8073043a090a1b0c37706c215d22c0c12702d9123e1bb848e8aff0dec07282a305b115f61a58355047115ee1d383eb04e6123e0b38363070d109e237848f07a612421f6c3ed084d15e60b181030aef052c0c9455f82ca0e22191c0210abd04161be832303ca088c1408393048605341e4410182020504082457582ce0e1a2b9c1e3002905a60b483888ae303a414e82d88adf0d841c0456d860207922b5c25506b115a60158567821601322b2c35f0709102e218840a8ac700ac02643f588620fd22b0c07f02a905c60c581708abf07b40d042df891a0b7c22f40e181c20b622aec0730485) (ReplayFast.packedGroup 6 0x15b419c82110086051c1ef82a9059a0fbc2cd85b306650f7e1808211008a07bc1f985a086d7034c06880cb06de0d6202ec05d004600521b2c58f0849041e08384b881d70dac2b240e581ca03ac00a42e1837e086a0c9c3df07d5057601f8102824305140a78192810f04840ae80868483050c0a881028293052412041e38136078a149c29306c90af60f98318837b00b41704029837a00a20d2c2bd03490a0e0f585d48447088c1414037841200da077c1bf040503b607780ec8483050c120445d818a09e2028c0b700a1115e0a085768887025c024443786f6053c0a98379086d0fe610780450613095c184430b83d60c2a0e3c02d038d0d9e02382530b0d06861b381eb034103562bf859501a90dd601a81b480d3003c0038068805f00bc02841818b6a016a06ec37501ba06021fbc1eb05860c52199c30106720cca1f9c2a90ad909ee128838f04f50a7e240848307b611aa0f1c2990ac504ae0f4819f045e08cc203802d038a006c0ed81e304a206b4095829f06b10f7e19283e686db157c20085f8859f103413c41ad86fa0dec0d642ab87ee10320d8c1e9049e0944155819d0466076c0f08423059e0a9400681b086cf172c2c4413786d204da1a4c14b027e040a141c28306910d9612685fe85030fcc25f410789b200e402983f9020e14bc2ab8530820f136402981070a010866111828104b903c607881bf04310b5e11e81b4838307042d24037806e0b5c0d8427186ce087c11c426f84de09a4138844283cf08cc0f3406b846201aa0b0c3df079104e61b2816102710c6e10e8244862f0e442158316820f041c18d4181830201c41b6430b857e0c2a064c019019105fe129824f00c1032607980c8810f05fc04343ef83e60c42148c1d30c150a1e0e981d5050d0a36146829085d300dc10485c48193032406941d783ae0fba172c1d303610b8613081af041215fa16fc2df08ae0b84174845c85bf115c24682e508bd0b7616e82df09150fe6280852707f212e2184c30903c916ce09683c88b570e042af835f06210e461c8816e8adb0114108856c89130a641d3827688b70d5c1a9825c85bb122422d82dd08b9122617382e3091100a617f80288617172c2e140f986160792055c0ab015e03e22c4c301041a16a2236c1eb033d10ee0118494812b0254186857088730f5c22f44278872045c21d43e987d2109c23684728a9b006c2a64575813216e21fcc3fd07f210222acc1eb0c19151e00d81c5005a0102238c0f10a450fa61da8470865f0f5c197437183de151a092c02502490b260ca85aa84d70ac4164405f84aa017a076c37101d9079e13581e686530fa4194455780421252164c0cb05aa183a163c357058d00a616481090051154e096810c89270ccc096857483bb0774188420586ae0d3411c404f840a013a238c42708e211b61eb846c88e30f44238446d87b6124a197c3d107aa11b2074c32f01d20a822a6c407038a00b414f82da8a8f0e9c2d945458ba6178a16dc4070b12067a151c0e505460b6a0e5c2c303950a36146855705161532146c28d051e1512148c5590a8e0a442a9460f86060a92306c405080d1816161802501a517ae019820b0361176e04b85b88acf0ec42f5449f815a10c224dc5af07f2159a026c1fb004e01320a3c30103de176a092c147027a040c092449583d61812094c495093d049609481250586035224ac49b0929181615b81c30341180e0f582b70621126e301849a863b041c18e4603804204a409282c301ad16b60f581c30c09161e0f785b6825704a40958586856b06fc27541fd8066082c022860303fa16b2150c2a105b10aa615a82a8813f07ac04f83b1086a08d42b8830d0c17076c13d43e5858607ac1f241d183a2105c10b4609804a07a40d04607839e16921fbc24f07ed181615b819c831b0d3c0c644778402105223ac2230485115e23b847505c6115a1f7c1e104f501f61f7807c844f16fc11341c7838e06ba130c02d0365090601a824103690926124826087d30ddc1bc83e88c0700cc0d74601812a09da2f8c0cb002917ae04d827686630cac19882fa830b06140c945e1843a0d840344187830e0f2a2e2c2d70369114606582a482ab05342e240f981f203cc0aa411d823a046422845a38416168a2d6c077002903d6084831e81b303d406c45a386f60df401981b48b170dec0da456983de16b2100c24905fe080220fc25b0b4510360ea81e1063104be09780d080f30df403c8154831307bc1d8809b03110d4609980d0853f0d4414f43c1837e10321b1c29707810bce0dc82f2860f08242f5427d86c609f20f8c2990be102760f8809c826b05d409a401383da004a156c307055901de1be8076881f07bc207408f84a6023c13c4115830a0452096c12d06650bbe14e82ef01c108960108224880f071421241cb839617821fbc251080907fe01581ff07ee15a210bc1f7042d10061b1838083cf08bc132841e8393072415e81e687cb008c2c543cd83d60f320cfc01b038a067a024c1f3009105762038400824f011c2c08127027e0d2c1c3413582ba0da409a416587ca059409145ff8136158a2f7c35f0701158e1d58278882302cc05f8286881f0ec418b43c1878202bc14343f787ee103a1fac14d04850c762b18410809b0134101c3f50bdd012e101804a83fb00342bf81b0805307f418e80288433)) (q (ReplayFast.packedGroup 6 0xcb408e846308a5019e056806706dd012e073830103d60c6201ac007039e0272003c00d000e012c094820905a20ccc1c58339060204b42f382b904d600d40a483bf01b20bec1c2835f0b820b5c1ac40358672082418082d1025a0ccc2f382b90ade09ac1e4824902c20f8c198803501f6036411f83748097001c19c822d0019001e0068597000d010605e845c800f039c0068007060201040f7826b04120c64094859f008a03d2020c14f04120c040a985a3021a17a201bc209005a01e401b80850081001e0068597001a012c1358301019a039c0f5831902520ebc1d0810500d208f412a82e90852040c00341058602003418c83a1075e04a4135814506b20954082406980d20d62078c163025d03360f580cd001a012c18080e706320e840788105860210a42b680f58086016a066c00d009609ac18080470b6e01a412c825b024a107c16080cc81e3097410f83cc81df121424183d308d5012e00682c30096010c006801f041207d2073c2c30019012e00682c30095005e01b8016800f001c00880d2814306ec006409d8b4a0032025c04b001a016c1048045004a07d203cc37d0b1501a610485a3086d012e2cb800c806b0fac1de859c803b121424083d708d5005e03c80350865003626982710a56025c180801d001a005c19c840f0a2d005e006809709a6010c00e81470a3a07dc03484b10a4606fc23880a109f2005c28a80ef0095005e04c8253013a0dc42878521002e0a3c140821a8143025c006806909a6007424c812905990036269801d001a0084050400d84ae134c02181f30b6e0c0400e8129041210dc1278251028e008420285f901ea08cc13781e704ce108c1f782d50c1e003418383610446090c08280c70286061419b401d89a609c400e40cd875e0c6200ec0970a2e095c269801d008607cc2db812904aa0c241048301086e010c010840503e9007603484af09a604a400e80f1019a039a078c04303e616dc019823b0431007628c84d300420894021820903ea148c03482570202007405f80bd08e204641458511002e03c208cc2a7037e0b8422984590836047408c833b061e0ffc1f685330656047a078c0f109f9085e11481098212085a073c04303e616dc10483010ade0ce407340cd808607cc2db825904b60824180833905a2179c249842f07de0e8c066841e8477010c0f985b704b2096c2d18339085e16fa073c2d10432039c11d421984120b4419981b507260862066c20905aa0a94066823a84af014c26941a1879e0a6a0b6c1eb04ae0c42053c033014d01a602b81eb0b6a01a409e81c5005a08240cf843d025610cc01b81ad06ce08bc2c3815f031205b4094855882db0e7c18085dd064a0e5c0b68581052a0fd209ec09709b901a62da81eb04c60714016819f080e10cc01b82bf043a08e40348081027a03fc2a3415f80e603ae2a380ff0286090a034c1eb080e067c0e2802d08660abc10481ad01d6087401b801b0b6a15f4040854701fe050c0af82430342172c1e1841100d1098e04b84ce8213105c2108108841f098c107428380ae138a138c0210885095e12b82c4815f02bc1e2426383d6180c1e68257871e15ea107c5a90c0609c41e641f583d60c042c9831506320cec107409783ea00ac04b852a831f0154282411f823e0bac0c783db07ba0cbc243424d88b60792124c3e1079108ee2a98334841f0e3c1d941f58056138a0d3c025079a07ac1808593034d06ee18083f6832b0b0c0ca41b9807e0d420d4c33b07ed069e11c821f0ad906561d8831281eb07bc19d83fc8117161401285f908a21072015c02b01ea022c14184ec81eb03d40d38263042a00e40e785a5091903d607a831d05e503d60458263034e065407a84cc832b08542d2848b039d04261458248805700ac24640f580aa12a2048c1b909d5012611783cc80571104024802b01ea024417e40f58116117a015c04904c6022c2d281b7005607fc264402b8116132c015810b0995012604584ef00920af40ca826301ea04a404583cd008a13a424b820f049a151207ac263057206ec04583cd01ea098c1e682b90252022c10d8497051e174c23b40f5825207d420d82bb092e174c19f80f4815b00242fb4049811613bc0ca8049037607d420484170836105415d840b035208ec1ef820f015a0422123c30504ad042617f810905920c7c12383b505110f061818450809301240ca42bd832a022c275808b078213ba07ac4f107720bfc07a419580aa0af2024c1bb0116065402484e6891b022c276448b80aa132223bc33f09e10dbe1b782388883022c27743df811613a217ec08b09910bce04584ea857b022c253426389a6022e02b826305e6022a131c263088206dc045426380ae022c0db8323037206ec25a82b70a45022e045808d0449022e04580990449022e045855501160f7c010844300a6140a045c263057a022c125c531012f025c112408b83ea06542f6824b0842174417e808a857b0f7c02984f684c70f7c02984fa811716e41e682c3011608a413182bc86130834184425784ae0792048c1bb0935012623b8216803b0074048804888c7045c231445f8b6a129a154c21106020ce42f382a887fb0c042cc43f38ad60792154c33903de15b415485be8217042c2ef43df83ea080c1fe42cd83da15b4166824f04a210142e6433f867e166a166c30103e6) (ReplayFast.packedGroup 6 0x2642da809d0b4a015c0db80710199027602b84d08133015c2764097838a05a401885468123024426e4031803600c2044c05709e2025c2768007013207ac04484068133012c1414089840e10f404482ef008602042a3408585a603dc0428546806300c4247409780ae0194003813d010e010c04484f0810f02040434089825607ac2da8299074e0dc402080bb0652151a021c1eb003616d40e2819f080e00b415f8239043a010c0ef81ae810f07ac2da81c5033e101c2a38597005a08c415780e10366091403ec15102bd01c626d81ff09c900e601681c5003600d409980f3007206bc21981b303a616542124035806a0764038407b83a6076c0f14071880e071400d803506ca077c14e843c80df044c0bd406d805614f2032c24b09d9018e2ad81bf09810176177843c809700ac26e4035838a00b400d8034808700b4110821d037a005201fc1d3033d00e603b85e100dd00d62a681d3035e10f403b80e50072087401a858280730d840754035869e0b1a018c02d039a0be417a82e5035500be10e80138486050c0a680a9001b05540174005879e0014009800d000e10ac0158031077202fc061844b088e06841d885d704da16b423c80650a2500c6015800500260034003803104da0f342d6851e80630f3c14d8013851e00ac00383cf000a10ac24283b9087e003415b8129006a00e42ab801300a612740184039805616d4094800700b6035429f804b0b5a082c2a2403580560a3c24283b9056e0e6400380350aae16ec0098543036e085a01ac007051e12141dc802b076e0f3c01a818d09c210ec11585ac806b0f3c01f8165024611ac0a0813f02ce116408d810f08c900360068007079e001421580350772031405f80c3017211cc2258447089e0564038806d053500d601a800d0056001c0028039008609b4236852880870f3c14d800c807300340628007079e0014215829b075a09b41c083cd0202017404e4035801a0f3c00283b105350036003828f00fa0ee41dd83b706e600ac1e78005085604a40218039075a01ec02a800d0702007428580bd016e030409a8449006a1134222846700ee029403180890be6143203dc3cf0bde021c240801d055e02dc060857908fa1134222845905ce01c42518097098900e6003828f000a0f3c215802b00fa0edc1dc804307760dcc09480a1010e00e402a800d094217bc240801d017a02dc0608457022a04d4224844d088a0b64232846700c601c40ad847f01ba0fec03d4087879e17bc240801d016e030422b8579089a111416c845900e2056c23f82e301b60b2c251813a80870f3c1d78381007f120400e817702ea05cc05b80c10892119c234844d088a018c0ab835d010d001600282b706250016003828f000a0ee403e81eb079e001c01f80e7053500fe0f583cf062e0362002c007051e027c01f81eb079e001402180210ac2068404c805706da040406c83cb072203440a58311052216540cb82df0a690016003828f013e00fc01581eb079e068400280d90722061c18883f10586034400c820b0a51027e0568195051e04a40f583cf000e00fc04d800501b20de41e5818b0722061c09f831107e205e404f8170815b0a3c1e78007053600fe1e7848300fa035c1e8855d090100160f583cf000e10042af85ab02d60e041b685cf007e06740a18141069e00140e78243054206d203ec3cf090a061c21580ac80db097c136847900ca01f403640e7880216ac05f81d681b303141f440d7879e03bc056c0ad053d03562d1849c81a30e440b7839303c90336003854a813b115421c8460803307ac00383e907e2016c1e5839102de052c09f831106aa0e4c2ca80ff0b52084c0e2854706c20982006c00d003216e404c85db079a0fdc1c685908033016c2da801900b6001c2d28597036e03342a04035890a113413f847a8063174c13382130b51006606885bd00b600c402d85b501a200341d683b1073e016c00c8007006a115c090840301aa02740248358806b001c006842b01a200d400e826d0799007600e80d707ba0f6424840d7803a11cc1ea846e806b003406b82b90069035e1d6838081a3016c018800701a20314088828d08ca045c22c40d180b6001c006842b01a20d7c2da838081a30a3414d801c819b00ac2a8854f03fe141a064c573002a060c1cb40ad879605bc09f834b070500fe0e981dc801b0b0c1894007801a00fc003833906020ab41088129008a179c154820e807f00fc003405d88e212da023c04700b9027615883c0812f0d6c0764069800e169a025c1c3036100fe006837f030100d61c2812301f60342003c00d060206a40034031807e1692003c097000e003416180350252012c01880c90a4e169416180f102ea05740684031858600941f2840301a2035c0b1809d04820d24018403580d2039c025800d03d60f342d280ad008a0fe40a38591006a06e40d340ad801a01a40f585a5004a039c094804b015a00fc01a40ad841a0c0406880d306d210dc00880cb048e0fca050c34d06a60eca04ec14502a6040a034c00700d200342d2809d007e163204ec00d012e001c02585a5036e0f3411483990a7214dc084853a80d3039c00381290096003418080d10c0a0a8c034839f076215c40458145026d01a604b80070a4e003402580a10c0a00441e680e701a20da4180835105360a3411c821f0b52))) (q (q (ReplayFast.packedGroup 5 0x2a405c80b304ea00cc022822f00c2090c00a81990bf500d6302836b0afe0b5a002c21509e6001427a403183d60b3c0f5827904ee076c15581970359006e105803308620e5405480b5003500b603385f0803b0d2406f401b804601dc03582428033082c01985a3008a055400c85a908b6179423a81b48033008c182830301d215ec0da83cd00ee038c00a400b8106008c24a8141028607ac00c802300ee090c00a83570462033c098800a803306d416c82a10499005e118805e8023085429980050a59003e007803f0b6a00da007c00f00ae006400e8283002201bc00b80410139005e0088019003a003c1a0803500350046008805700e2010c2764011801e024c0408019003a06440948011052e031c01c802d038a081c2a381af00f200c4055828507ce0ea400b834080730a0c00c801d001e004401580930102064414b80c70146015402b84c703f600dc00384e1009e0244101403780ae0a0c01584de8023003c049808100e2151c01c8007002100d60c8812903d2026c1d5807b03e2078c03981e104a20154117829903d2023c21b803c802f00b41048079002d006e0c8805c802f082421e82d5064a071401684330322006c094803505b60a5c11e81d5050e0e7405780170326059c01b406f83d204ac0f1405d83d2026c1d58299011e0174037407383d20a4a01ec2b30c12022c01e8193016209f2037c06f07ce04e40be403f8b6a10b401f401183d6101c15780810a8e0264043400f811201cc0e2802d003207a40958413001e00440cf803f003a08bc2cb8371055e02ec1d280e1087a098418d820700f901ce04481c5005a028404f803f838a006c00c812906820d0c04b854700fe00fc1bd82ed010a101c0d181d303aa071c1b18072807f0714016843d04c20c6c01f40a1800e14c2008c1e9033e08bc0e28413005a025c176854704c201fc122400f83d2067c1178233025600b400d8019025210b4104801d087a01e414c832105aa0c942e38359001e00441cd83970192049c1f3409f8b6a07ac02184070102021c15783a50133081c070843c812f0bc417b843d03a6101a044c52b0056149a02ec2350c0100f601e80c68083001c0f783a7053204a40c485d903c617d40c58251049e10341f38377058100761a3800706890066038802d0132001c2da81eb08da101c1578129008208bc00c820700f210f418583c701c2109a00cc089079e01c404c85b50082025c236822f025604a42cb800700aa015c00c83b1073e09b4215855902420072020c071013207ac2038007008602040438547040e017200cc1eb079e010400c407180e200ac02b84dc813b00ac2674071831e) (ReplayFast.packedGroup 4 0xbc0da40058afe03840694001802e04a400980010416168c02284d5000a174c2f1826504ce09a40184005820207ac019820b008a00242f581b5000a10c41ca85fd044609d2002c07703d60854003815504860d3c12780150336004414c834507020b74002401184e6159c1d380f9002100562fc85c9002900262d1820b008a00e40f58215000e00cc07e801b0012008c21883950bfa00dc244827b04ee093c1118345075a10141134023800e03a41e38068803700cc10585a3008a07f42fc830d078e0e52000c001007d002e11b8231000e008c0fe81970066011c00540018026005c15a801b05fe00040e884d6803711c42d7841508320e2401d80030402135a005c1eb008a082c2d185b103ca001c019800b0032097422d8387036a0e3c1c9816d064e0d142fe805107cd006600c801a8027005c09485ad038617ec10e8215000e168c1058012802f014c00b402d879a0b0c105804503d6091c01985a30069005e105804503d6091c10a80070066168c094849f09a6009400682c3079a069400e8017040a17940da823d06d5005e01280330b46011400b802d0af500fe10a800709dd00f60158215000e14fa006c5a3041600cc2c28025008a16f41e680490ba615a42f185f102fe050c0a68075001900e604a8434806f082c0f480a70862)) (q (ReplayFast.packedGroup 3 0x3400f85b9088602342d281b70976130c0fc84ab0b5e042c20b800305fe1744256400d801600040108443095d002e00084a680130004260400580a604a400084c1094a0044022820b0066085400381eb034a0f3400685a3000a08c411b85b1001616a42bf80cb001100462528215000e07ac0d28025093e00740164001802207b400a81a500260004031804d0a11005629280138022008422181068023085402d800180ca014c00b81eb042a001c019820b0b4601140948001001a0f340d28005046208dc00585b10afe032c0f28009836a107c00c4005842a001c01281eb034a0f34161800d0066082c2d18205000a) (q (ReplayFast.packedGroup 2 0x9c4002400783760cf40034001800214aa002c0010a91000e27180018002085400740018056000c00084bc800700040368001007a001410a80010c0e001415c8003003e00ac0008053088613fc013810b036e0c8a002c0010056146a001c04b000300240008003001615d42594003842a001c00280010016) (ReplayFast.packedGroup 1 0x60164000400389da000c00384d28007134c0008003039213aa001c4ef0002072c0e084a700521372000c0030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11035 : (runProg 5 (evenMask 217) (s11035,get4 s11035 0) p11035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h44 h56 h72 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s11035 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u37 Z1972 37),Z3563,(R u1 Z7 1)⟩,⟨(R u80 Z602 80),Z2420,(R Z5847 u56 56),(R u80 Z602 80)⟩,⟨(R Z1038 u88 88),(R u101 Z2729 101),(R (R (R Z7121 u30 30) u44 44) u108 108),(R Z1038 u88 88)⟩,⟨(R u27 Z1570 27),(R Z3099 u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),(R u121 Z2100 121),Z3743,(R u98 (R u65 Z68 65) 98)⟩,⟨Z717,(R u121 Z2525 121),(R (R Z6645 u44 44) u108 108),Z717⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2833,(R Z7538 u18 18),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z3193,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩⟩,⟨⟨Z191,Z2214,(R Z4710 u56 56),Z191⟩,⟨(R u80 (R u72 Z820 72) 80),Z2585,(R (R (R Z6866 u44 44) u54 54) u108 108),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u91 Z1380 91),(R Z2908 u88 88),(R (R Z7781 u44 44) u108 108),(R u91 Z1380 91)⟩,⟨(R u98 Z1845 98),Z3247,(R u98 Z1845 98),(R u98 Z1845 98)⟩⟩,⟨⟨Z455,(R Z2350 u38 38),(R Z5414 u56 56),Z455⟩,⟨(R u91 Z971 91),Z2655,(R Z7007 u6 6),(R u91 Z971 91)⟩,⟨(R u91 Z1424 91),(R u121 Z2974 121),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z1901 101),Z3293,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 Z1996 101),Z3613,(R u65 Z21 65)⟩,⟨Z666,Z2434,(R Z5853 u56 56),Z666⟩,⟨(R u24 (R u21 Z1152 21) 24),(R u101 Z2740 101),(R (R (R Z7155 u44 44) u54 54) u108 108),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u91 Z1591 91),(R Z3103 u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R u1 Z92 1),Z2117,Z3824,(R u1 Z92 1)⟩,⟨(R u80 Z755 80),Z2568,(R (R Z6728 u6 6) u54 54),(R u80 Z755 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2840,(R Z7703 u30 30),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z1787,Z3199,Z1787,Z1787⟩⟩,⟨⟨(R Z298 u86 86),(R u37 Z2278 37),(R Z5174 u56 56),(R Z298 u86 86)⟩,⟨(R u65 Z859 65),Z2600,(R (R (R Z6894 u6 6) u44 44) u108 108),(R u65 Z859 65)⟩,⟨(R u91 Z1385 91),(R u57 Z2917 57),(R (R (R Z7800 u44 44) u54 54) u108 108),(R u91 Z1385 91)⟩,⟨(R u98 Z1856 98),Z3260,(R u98 Z1856 98),(R u98 Z1856 98)⟩⟩,⟨⟨Z506,Z2362,(R Z5689 u56 56),Z506⟩,⟨(R u91 Z980 91),Z2667,(R (R (R Z7017 u6 6) u44 44) u108 108),(R u91 Z980 91)⟩,⟨(R u91 Z1430 91),(R u121 Z2979 121),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z3315,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u101 Z2000 101),Z3661,(R u65 Z29 65)⟩,⟨(R u80 Z708 80),Z2449,(R Z5870 u56 56),(R u80 Z708 80)⟩,⟨(R (R Z1197 u85 85) u88 88),Z2800,(R Z7210 u18 18),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u80 Z1648 80),(R u121 Z3142 121),(R u80 Z1648 80),(R u80 Z1648 80)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z2152 98),Z3866,(R u65 Z126 65)⟩,⟨Z776,Z2574,(R Z6797 u18 18),Z776⟩,⟨Z1347,Z2850,(R (R (R (R Z7715 u30 30) u44 44) u54 54) u108 108),Z1347⟩,⟨(R Z1814 u97 97),Z3204,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨Z352,(R u101 Z2310 101),Z5333,Z352⟩,⟨(R Z931 u86 86),Z2626,(R (R Z6951 u6 6) u18 18),(R Z931 u86 86)⟩,⟨(R u91 Z1390 91),(R u121 Z2936 121),Z7817,(R u91 Z1390 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3265,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z2374,(R Z5748 u56 56),(R u27 Z518 27)⟩,⟨(R u24 Z1008 24),Z2680,(R (R (R Z7021 u6 6) u44 44) u108 108),(R u24 Z1008 24)⟩,⟨(R Z1499 u85 85),(R u57 (R u27 Z3003 27) 57),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z1940 101),Z3353,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z2034 u8 8) u38 38) u56 56),Z3691,(R u65 Z64 65)⟩,⟨(R u80 Z712 80),(R u80 Z2477 80),(R Z6368 u18 18),(R u80 Z712 80)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R Z2804 u86 86),(R (R Z7516 u18 18) u30 30),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R u98 Z1753 98),Z3158,(R u98 Z1753 98),(R u98 Z1753 98)⟩⟩,⟨⟨Z141,(R Z2166 u108 108),(R Z4298 u56 56),Z141⟩,⟨(R u80 (R u72 Z812 72) 80),Z2580,(R (R (R Z6832 u30 30) u44 44) u108 108),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1357,Z2886,(R (R Z7776 u44 44) u108 108),Z1357⟩,⟨Z1824,Z3219,Z1824,Z1824⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R u101 Z2320 101),(R Z5399 u56 56),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z935 u86 86),Z2642,(R (R (R (R Z6985 u6 6) u30 30) u44 44) u108 108),(R Z935 u86 86)⟩,⟨(R u27 Z1400 27),(R u121 Z2945 121),(R (R Z7826 u44 44) u108 108),(R u27 Z1400 27)⟩,⟨(R u101 Z1893 101),Z3274,(R u101 Z1893 101),(R u101 Z1893 101)⟩⟩,⟨⟨(R u91 Z557 91),Z2379,(R Z5813 u56 56),(R u91 Z557 91)⟩,⟨Z1029,Z2688,(R Z7086 u18 18),Z1029⟩,⟨Z1549,(R u121 (R u91 Z3038 91) 121),Z1549,Z1549⟩,⟨(R u37 Z1961 37),Z3390,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u37 Z1973 37),Z3572,(R u1 Z11 1)⟩,⟨(R u80 Z603 80),Z2421,(R Z5848 u56 56),(R u80 Z603 80)⟩,⟨(R Z1040 u88 88),(R u101 Z2732 101),(R Z7122 u30 30),(R Z1040 u88 88)⟩,⟨(R u91 Z1580 91),Z3100,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R u98 (R u65 Z70 65) 98),(R u121 Z2102 121),Z3756,(R u98 (R u65 Z70 65) 98)⟩,⟨Z724,(R u121 Z2529 121),Z6693,Z724⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2834,(R (R (R Z7548 u18 18) u44 44) u108 108),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z3195,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z2219 u108 108),(R Z4714 u56 56),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u80 (R u72 Z821 72) 80),(R u98 Z2586 98),(R (R Z6867 u44 44) u108 108),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u91 Z1381 91),(R Z2909 u88 88),Z7785,(R u91 Z1381 91)⟩,⟨(R u98 Z1847 98),Z3251,(R u98 Z1847 98),(R u98 Z1847 98)⟩⟩,⟨⟨Z471,(R Z2354 u38 38),Z5535,Z471⟩,⟨(R u91 Z973 91),Z2656,(R (R (R Z7009 u6 6) u44 44) u108 108),(R u91 Z973 91)⟩,⟨(R u91 Z1425 91),(R u121 Z2975 121),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z1902 101),Z3294,(R u101 Z1902 101),(R u101 Z1902 101)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 Z1997 101),Z3642,(R u65 Z22 65)⟩,⟨Z671,Z2437,(R Z5857 u56 56),Z671⟩,⟨(R u24 Z1158 24),Z2781,(R (R Z7156 u44 44) u108 108),(R u24 Z1158 24)⟩,⟨(R u91 Z1592 91),(R u121 Z3132 121),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z2139 u34 34) u44 44),Z3830,(R u1 Z101 1)⟩,⟨(R u80 Z757 80),(R u98 Z2570 98),(R Z6737 u30 30),(R u80 Z757 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2841,(R (R (R Z7705 u30 30) u44 44) u108 108),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z1788,Z3200,Z1788,Z1788⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u37 Z2285 37),(R Z5189 u56 56),(R (R Z322 u5 5) u8 8)⟩,⟨(R u65 Z866 65),Z2619,(R Z6897 u6 6),(R u65 Z866 65)⟩,⟨(R u91 Z1387 91),(R u121 Z2931 121),(R (R Z7801 u44 44) u108 108),(R u91 Z1387 91)⟩,⟨(R u98 Z1857 98),Z3262,(R u98 Z1857 98),(R u98 Z1857 98)⟩⟩,⟨⟨Z507,Z2366,(R Z5734 u56 56),Z507⟩,⟨(R u91 Z982 91),(R Z2673 u56 56),(R (R (R Z7018 u6 6) u44 44) u108 108),(R u91 Z982 91)⟩,⟨(R Z1470 u30 30),(R u121 Z2980 121),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z3316,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2009,Z3663,(R u65 Z31 65)⟩,⟨(R u80 Z709 80),Z2464,(R Z5871 u56 56),(R u80 Z709 80)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z2801 u86 86),(R Z7239 u30 30),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z1654 u88 88),(R u121 Z3143 121),(R Z1654 u88 88),(R Z1654 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z2160 98),Z3868,(R u65 Z127 65)⟩,⟨(R u80 (R u72 Z805 72) 80),(R u98 Z2577 98),(R (R (R Z6799 u18 18) u44 44) u108 108),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1350,Z2853,(R (R (R Z7717 u30 30) u44 44) u108 108),Z1350⟩,⟨(R Z1815 u97 97),Z3207,(R Z1815 u97 97),(R Z1815 u97 97)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R u101 Z2311 101),Z5366,(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z932 u86 86),Z2630,(R (R (R (R Z6952 u6 6) u18 18) u44 44) u108 108),(R Z932 u86 86)⟩,⟨(R u91 Z1391 91),(R u121 Z2939 121),(R (R Z7818 u44 44) u108 108),(R u91 Z1391 91)⟩,⟨(R u101 Z1889 101),Z3268,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u91 Z548 91),Z2376,(R Z5749 u56 56),(R u91 Z548 91)⟩,⟨Z1018,Z2681,(R Z7027 u6 6),Z1018⟩,⟨Z1530,(R u57 (R u27 Z3012 27) 57),Z1530,Z1530⟩,⟨(R u101 Z1941 101),Z3359,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z2037 u8 8) u38 38) u56 56),Z3694,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u80 Z713 80),(R Z2482 u108 108),(R (R (R Z6374 u18 18) u44 44) u108 108),(R u80 Z713 80)⟩,⟨(R u24 Z1206 24),(R Z2805 u86 86),(R (R (R Z7532 u18 18) u44 44) u108 108),(R u24 Z1206 24)⟩,⟨(R u98 Z1754 98),Z3187,(R u98 Z1754 98),(R u98 Z1754 98)⟩⟩,⟨⟨(R Z164 u8 8),Z2170,(R Z4406 u56 56),(R Z164 u8 8)⟩,⟨(R u80 (R u72 Z814 72) 80),(R u98 Z2581 98),(R Z6833 u30 30),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u27 Z1377 27),Z2887,(R (R Z7777 u44 44) u108 108),(R u27 Z1377 27)⟩,⟨Z1825,Z3221,Z1825,Z1825⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R u101 Z2322 101),(R Z5404 u56 56),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z945 27),Z2644,(R Z7001 u6 6),(R u27 Z945 27)⟩,⟨(R u27 Z1404 27),(R u57 Z2948 57),(R (R (R Z7827 u44 44) u54 54) u108 108),(R u27 Z1404 27)⟩,⟨(R u101 Z1895 101),Z3277,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R Z586 u16 16),Z2380,(R Z5819 u56 56),(R Z586 u16 16)⟩,⟨Z1030,Z2695,(R (R (R Z7088 u18 18) u44 44) u108 108),Z1030⟩,⟨(R Z1550 u86 86),(R u121 (R u91 Z3040 91) 121),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u37 Z1962 37),Z3432,(R u37 Z1962 37),(R u37 Z1962 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z1974 37),Z3577,(R u65 Z19 65)⟩,⟨(R u80 Z608 80),Z2427,(R Z5849 u56 56),(R u80 Z608 80)⟩,⟨(R Z1041 u88 88),(R u101 Z2734 101),(R (R Z7145 u44 44) u108 108),(R Z1041 u88 88)⟩,⟨(R u91 Z1584 91),(R Z3101 u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u121 Z2106 121),Z3789,(R u98 (R u65 Z71 65) 98)⟩,⟨Z739,(R Z2537 u97 97),(R (R Z6717 u6 6) u18 18),Z739⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2837,(R (R (R (R Z7549 u18 18) u44 44) u54 54) u108 108),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z3197,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z2220 u108 108),(R Z5038 u56 56),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u80 (R u72 Z823 72) 80),(R u98 Z2587 98),Z6879,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u91 Z1382 91),(R Z2910 u88 88),(R (R Z7797 u44 44) u108 108),(R u91 Z1382 91)⟩,⟨(R u98 Z1848 98),Z3257,(R u98 Z1848 98),(R u98 Z1848 98)⟩⟩,⟨⟨Z472,Z2356,(R Z5568 u56 56),Z472⟩,⟨(R u91 Z977 91),Z2657,(R Z7012 u6 6),(R u91 Z977 91)⟩,⟨(R u91 Z1427 91),(R u121 Z2976 121),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z3303,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1998 101),Z3645,(R u65 Z26 65)⟩,⟨(R u80 Z699 80),Z2438,(R Z5863 u56 56),(R u80 Z699 80)⟩,⟨(R (R Z1195 u85 85) u88 88),Z2784,Z7186,(R (R Z1195 u85 85) u88 88)⟩,⟨(R u91 Z1597 91),(R u121 Z3136 121),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z2143 u34 34) u44 44),Z3854,(R u65 Z118 65)⟩,⟨(R u80 Z759 80),Z2571,(R Z6768 u30 30),(R u80 Z759 80)⟩,⟨(R Z1330 u30 30),Z2842,(R (R (R Z7713 u30 30) u44 44) u108 108),(R Z1330 u30 30)⟩,⟨(R Z1812 u97 97),Z3201,(R Z1812 u97 97),(R Z1812 u97 97)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u101 Z2304 101),(R Z5294 u56 56),(R (R Z323 u5 5) u8 8)⟩,⟨(R u65 Z872 65),Z2621,(R (R Z6898 u6 6) u54 54),(R u65 Z872 65)⟩,⟨(R u91 Z1388 91),(R u121 Z2932 121),(R (R Z7802 u44 44) u108 108),(R u91 Z1388 91)⟩,⟨(R u98 Z1860 98),Z3263,(R u98 Z1860 98),(R u98 Z1860 98)⟩⟩,⟨⟨Z509,Z2367,Z5736,Z509⟩,⟨(R u24 Z995 24),Z2674,(R (R (R (R Z7019 u6 6) u44 44) u54 54) u108 108),(R u24 Z995 24)⟩,⟨(R Z1494 u85 85),(R u121 Z2981 121),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z3326,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z2011,Z3689,(R (R u65 Z34 65) u97 97)⟩,⟨(R u80 Z710 80),(R u80 Z2465 80),(R (R (R Z6074 u6 6) u44 44) u108 108),(R u80 Z710 80)⟩,⟨(R Z1199 u88 88),(R Z2802 u86 86),(R Z7311 u18 18),(R Z1199 u88 88)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z3144 121),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z2161 98),Z3875,(R u65 Z129 65)⟩,⟨(R u80 (R u72 Z808 72) 80),Z2578,(R (R Z6803 u18 18) u54 54),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1355,Z2855,(R Z7728 u30 30),Z1355⟩,⟨(R Z1817 u97 97),Z3211,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R u101 Z2313 101),(R Z5369 u56 56),(R u80 (R u72 Z384 72) 80)⟩,⟨Z933,Z2632,(R (R Z6953 u6 6) u18 18),Z933⟩,⟨(R u91 Z1393 91),(R u121 Z2940 121),(R (R (R Z7820 u44 44) u54 54) u108 108),(R u91 Z1393 91)⟩,⟨(R u101 Z1891 101),Z3270,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u91 Z550 91),Z2377,(R Z5779 u56 56),(R u91 Z550 91)⟩,⟨Z1019,Z2682,(R Z7033 u6 6),Z1019⟩,⟨Z1539,(R u57 (R u27 Z3014 27) 57),Z1539,Z1539⟩,⟨(R u37 Z1959 37),Z3382,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z2093 121),Z3696,(R u65 Z66 65)⟩,⟨Z715,(R u121 Z2516 121),Z6596,Z715⟩,⟨(R u24 (R u22 Z1212 22) 24),(R Z2829 u56 56),(R Z7534 u18 18),(R u24 (R u22 Z1212 22) 24)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z3188,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩⟩,⟨⟨(R u72 Z185 72),Z2207,(R Z4538 u56 56),(R u72 Z185 72)⟩,⟨(R u80 (R u72 Z817 72) 80),(R u98 Z2583 98),(R (R Z6849 u44 44) u108 108),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1378 91),Z2888,(R (R (R Z7779 u44 44) u54 54) u108 108),(R u91 Z1378 91)⟩,⟨Z1828,Z3239,Z1828,Z1828⟩⟩,⟨⟨(R u65 Z437 65),Z2325,(R Z5408 u56 56),(R u65 Z437 65)⟩,⟨(R u27 Z954 27),Z2649,(R (R (R Z7002 u6 6) u44 44) u108 108),(R u27 Z954 27)⟩,⟨(R u91 Z1421 91),(R u57 Z2950 57),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z1896 101),Z3283,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z2381,(R Z5839 u56 56),(R (R Z588 u16 16) u44 44)⟩,⟨Z1035,Z2700,(R Z7090 u18 18),Z1035⟩,⟨(R Z1552 u86 86),(R u121 (R u91 Z3041 91) 121),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u37 Z1970 37),Z3433,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u101 Z1995 101),Z3589,(R u65 Z20 65)⟩,⟨Z621,Z2432,Z5852,Z621⟩,⟨(R u24 (R u21 Z1151 21) 24),(R u101 Z2738 101),Z7151,(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u91 Z1586 91),(R Z3102 u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R u1 Z89 1),(R Z2112 u97 97),Z3799,(R u1 Z89 1)⟩,⟨(R u80 Z752 80),Z2541,(R (R (R Z6724 u6 6) u44 44) u108 108),(R u80 Z752 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2839,(R (R (R Z7698 u30 30) u44 44) u108 108),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z1765,Z3198,Z1765,Z1765⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z2276,(R Z5053 u56 56),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u80 Z826 80),Z2589,(R Z6892 u6 6),(R u80 Z826 80)⟩,⟨(R u91 Z1384 91),(R Z2911 u88 88),(R (R Z7798 u44 44) u108 108),(R u91 Z1384 91)⟩,⟨Z1854,Z3258,Z1854,Z1854⟩⟩,⟨⟨Z495,Z2361,(R Z5634 u56 56),Z495⟩,⟨(R u91 Z979 91),Z2662,(R (R (R Z7016 u6 6) u44 44) u108 108),(R u91 Z979 91)⟩,⟨(R u91 Z1429 91),(R u121 Z2978 121),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z3313,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u101 Z1999 101),Z3649,(R u65 Z28 65)⟩,⟨(R u80 Z701 80),Z2443,(R Z5869 u56 56),(R u80 Z701 80)⟩,⟨(R (R Z1196 u85 85) u88 88),Z2790,(R Z7206 u18 18),(R (R Z1196 u85 85) u88 88)⟩,⟨Z1606,(R u121 Z3137 121),Z1606,Z1606⟩⟩,⟨⟨(R u65 Z125 65),(R u98 Z2148 98),Z3858,(R u65 Z125 65)⟩,⟨(R u80 Z760 80),(R u98 Z2573 98),(R (R Z6795 u18 18) u30 30),(R u80 Z760 80)⟩,⟨Z1344,Z2845,(R (R (R Z7714 u30 30) u44 44) u108 108),Z1344⟩,⟨(R Z1813 u97 97),Z3202,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R u101 Z2307 101),(R Z5309 u56 56),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z878 u85 85),Z2623,(R (R Z6950 u6 6) u18 18),(R Z878 u85 85)⟩,⟨(R u91 Z1389 91),(R u121 Z2933 121),Z7814,(R u91 Z1389 91)⟩,⟨(R Z1869 u108 108),Z3264,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩,⟨⟨Z510,Z2368,(R Z5747 u56 56),Z510⟩,⟨(R u24 Z1006 24),Z2677,(R (R (R Z7020 u6 6) u44 44) u108 108),(R u24 Z1006 24)⟩,⟨(R Z1498 u85 85),(R u121 Z2982 121),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z1939 101),Z3341,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2032 u38 38) u56 56),Z3690,(R u1 Z37 1)⟩,⟨(R u80 Z711 80),(R u80 Z2471 80),(R (R (R Z6076 u6 6) u44 44) u108 108),(R u80 Z711 80)⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z2803 u86 86),(R (R Z7513 u18 18) u30 30),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R u98 Z1752 98),Z3155,(R u98 Z1752 98),(R u98 Z1752 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z2163 98),Z3881,(R u65 Z130 65)⟩,⟨(R u80 (R u72 Z811 72) 80),(R u98 Z2579 98),(R Z6804 u18 18),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1356,Z2858,(R (R Z7769 u44 44) u108 108),Z1356⟩,⟨Z1818,Z3214,Z1818,Z1818⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R u101 Z2316 101),(R Z5378 u56 56),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z934 u86 86),Z2639,(R (R Z6954 u6 6) u18 18),(R Z934 u86 86)⟩,⟨(R u27 Z1397 27),(R u121 Z2942 121),(R (R Z7822 u44 44) u108 108),(R u27 Z1397 27)⟩,⟨(R u101 Z1892 101),Z3271,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u91 Z554 91),Z2378,(R Z5783 u56 56),(R u91 Z554 91)⟩,⟨Z1025,Z2686,(R (R Z7061 u44 44) u108 108),Z1025⟩,⟨Z1542,(R u121 (R u91 Z3029 91) 121),Z1542,Z1542⟩,⟨(R u37 Z1960 37),Z3385,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z2096 121),Z3708,(R u65 Z67 65)⟩,⟨Z716,(R u121 Z2523 121),(R (R (R Z6642 u44 44) u54 54) u108 108),Z716⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z2830 u56 56),(R Z7537 u18 18),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z3192,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩⟩,⟨⟨(R u72 Z186 72),Z2211,(R Z4658 u56 56),(R u72 Z186 72)⟩,⟨(R u80 (R u72 Z818 72) 80),(R u98 Z2584 98),(R (R Z6865 u44 44) u108 108),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u91 Z1379 91),Z2896,(R (R Z7780 u44 44) u108 108),(R u91 Z1379 91)⟩,⟨Z1837,Z3245,Z1837,Z1837⟩⟩,⟨⟨(R u65 Z441 65),Z2329,(R Z5412 u56 56),(R u65 Z441 65)⟩,⟨(R u91 Z967 91),Z2651,(R (R Z7006 u6 6) u54 54),(R u91 Z967 91)⟩,⟨(R u91 Z1422 91),(R u121 Z2973 121),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z1897 101),Z3291,(R u101 Z1897 101),(R u101 Z1897 101)⟩⟩,⟨⟨(R u80 Z596 80),Z2401,(R Z5843 u56 56),(R u80 Z596 80)⟩,⟨(R Z1037 u88 88),(R u37 (R u21 Z2716 21) 37),(R Z7119 u30 30),(R Z1037 u88 88)⟩,⟨(R u27 Z1565 27),(R Z3076 u44 44),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z1971 37),Z3550,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11035 ok11035)
