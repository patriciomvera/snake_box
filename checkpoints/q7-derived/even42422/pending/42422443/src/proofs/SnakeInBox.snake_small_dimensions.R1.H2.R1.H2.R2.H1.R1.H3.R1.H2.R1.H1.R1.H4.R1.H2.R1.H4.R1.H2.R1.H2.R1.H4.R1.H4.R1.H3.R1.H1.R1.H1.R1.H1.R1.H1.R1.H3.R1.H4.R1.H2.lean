import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s11985 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226783) (lf 70926084153425) (lf 1071938084570775572)) (node (lf 7600842271574514024582) (lf 14027448519) (lf 141304224653501) (lf 130855172161606)) (node (lf 6936696433977169445004) (lf 123709890928797) (lf 3195179) (lf 6936696433977169445004)) (node (lf 61027123585039) (lf 61029942616135) (lf 138553498501216) (lf 61027123585039))) (node (node (lf 9463472261) (lf 15302557896) (lf 132506789224625) (lf 120958896668764)) (node (lf 7822230220957885309060) (lf 1080987069898670280) (lf 9445881518900173848766) (lf 7822230220957885309060)) (node (lf 88521357582479) (lf 140202699612375) (lf 3211601) (lf 88521357582479)) (node (lf 1532083) (lf 66528037642341) (lf 9150611973642008690728) (lf 1532083))) (node (node (lf 11208351879) (lf 57729259986953) (lf 16980582645) (lf 1153043559793819742)) (node (lf 88520954912905) (lf 16443416725) (lf 70926621089857) (lf 88520954912905)) (node (lf 123705863954585) (lf 70925010313249) (lf 3252619) (lf 123705863954585)) (node (lf 9076653869361316282518) (lf 9150666052578913616040) (lf 9298276037806919712880) (lf 9076653869361316282518))) (node (node (lf 1155211) (lf 1794255) (lf 1153058410315284712) (lf 15838953498)) (node (lf 51129505521685) (lf 16846135515) (lf 3162383) (lf 51129505521685)) (node (lf 3825541129) (lf 1153045214430625952) (lf 123155503644696) (lf 3825541129)) (node (lf 106115557187741) (lf 61030076833839) (lf 9396355080) (lf 106115557187741)))) (node (node (node (lf 1106053) (lf 106115691323553) (lf 132507192107185) (lf 999883789067599898)) (node (lf 10403094675) (lf 14966972615) (lf 139104127525053) (lf 140751448047696)) (node (lf 1302559) (lf 1008927827197329564) (lf 3506487) (lf 1302559)) (node (lf 131403384938639) (lf 131407277777095) (lf 139654083887216) (lf 131403384938639))) (node (node (lf 1155205) (lf 1630279) (lf 2007267) (lf 1153030365654286406)) (node (lf 10268893319) (lf 131956429430984) (lf 70927023841393) (lf 10268893319)) (node (lf 105014032031887) (lf 9371954918371161194654) (lf 3408215) (lf 105014032031887)) (node (lf 1098981675520925874) (lf 66527500738601) (lf 9150666030031676768320) (lf 1098981675520925874))) (node (node (lf 9740061028098481635332) (lf 13490512009) (lf 16980549861) (lf 84671925010446)) (node (lf 828750302635278484) (lf 12618104419007622332438) (lf 141304224751809) (lf 828750302635278484)) (node (lf 1008911880453079192) (lf 141302345490641) (lf 3219847) (lf 1008911880453079192)) (node (lf 12416622761) (lf 15906726115) (lf 1466508) (lf 12416622761))) (node (node (lf 9463480452) (lf 1925259) (lf 1153058410315186360) (lf 122056528871456)) (node (lf 103914386186389) (lf 14967070875) (lf 3293455) (lf 103914386186389)) (node (lf 101716705222793) (lf 15369789603) (lf 131952670539816) (lf 101716705222793)) (node (lf 139101174472861) (lf 110621361578709332299202606) (lf 693632417336082446) (lf 139101174472861)))) (node (node (node (lf 1204359) (lf 141300197728417) (lf 132507191877809) (lf 10738565152)) (node (lf 29139004497941) (lf 14966972559) (lf 69826438225983) (lf 15839510622)) (node (lf 52231030448159) (lf 1826911) (lf 3547567) (lf 52231030448159)) (node (lf 105564995961000) (lf 9076870068535266394278) (lf 9150593952646429409308) (lf 105564995961000))) (node (node (lf 1543577607) (lf 1035945575865450695) (lf 2023603) (lf 15570403432)) (node (lf 10671546503) (lf 14698602707) (lf 70927023808577) (lf 10671546503)) (node (lf 8191075032088930599054) (lf 1843297) (lf 3318163) (lf 8191075032088930599054)) (node (lf 1515687) (lf 62129453998121) (lf 9150611991234194735176) (lf 1515687))) (node (node (lf 9740205152083657170950) (lf 15638077641) (lf 991351) (lf 11812372500)) (node (lf 6862900449933387776138) (lf 1108007568553951382) (lf 9482770504547611443392) (lf 6862900449933387776138)) (node (lf 1315106070263562244) (lf 123709890896033) (lf 15033172035) (lf 1315106070263562244)) (node (lf 16711688377) (lf 1135039063399416036) (lf 127552744914995) (lf 16711688377))) (node (node (lf 1216014783430647814) (lf 7449747535) (lf 17114816747) (lf 8781695102167609573408)) (node (lf 121508719730843) (lf 1810525) (lf 3195157) (lf 121508719730843)) (node (lf 1044931881915957384) (lf 1876069) (lf 136352327729216) (lf 1044931881915957384)) (node (lf 1135011022429913244) (lf 140203773485231) (lf 990869992743075854) (lf 1135011022429913244)))) (node (node (node (lf 1335443) (lf 581699) (lf 141303419347153) (lf 1441932)) (node (lf 7822122132367603810436) (lf 1513262256791076936) (lf 140204578824415) (lf 7822122132367603810436)) (node (lf 86441664369572614550798358) (lf 105785658228184424664121374) (lf 3162443) (lf 86441664369572614550798358)) (node (lf 131954281685160) (lf 1908841) (lf 8412616109902717845544) (lf 131954281685160))) (node (node (lf 10134560903) (lf 1035945575865442438) (lf 1859763) (lf 1044956069225103452)) (node (lf 18143619751945) (lf 14832804051) (lf 70926889590897) (lf 18143619751945)) (node (lf 1318945) (lf 70925010329681) (lf 3309929) (lf 1318945)) (node (lf 1564839) (lf 128108608659625) (lf 9298240000213807661152) (lf 1564839))) (node (node (lf 900803497552822404) (lf 1044949476249747592) (lf 2089207) (lf 8781695095570539806740)) (node (lf 8043618172539877081226) (lf 6241869851) (lf 3178761) (lf 8043618172539877081226)) (node (lf 15503515811) (lf 1013431976714698912) (lf 1117024658312331376) (lf 15503515811)) (node (lf 1531963) (lf 138554573168868) (lf 1153057309057876060) (lf 1531963))) (node (node (lf 783713206178758790) (lf 5302181903) (lf 2072701) (lf 17181311104)) (node (lf 121508719763613) (lf 12839492374438441861148) (lf 3440927) (lf 121508719763613)) (node (lf 163834346553390) (lf 16443580645) (lf 125359358771296) (lf 163834346553390)) (node (lf 12953575583) (lf 1974385) (lf 693635715870965780) (lf 12953575583))))) (node (node (node (node (lf 155653) (lf 17114325167) (lf 132507192107241) (lf 720660612170121242)) (node (lf 1812111379) (lf 14966989007) (lf 141304224522429) (lf 120960238452816)) (node (lf 8117288054694580748428) (lf 139103322218653) (lf 3391797) (lf 8117288054694580748428)) (node (lf 97318524477583) (lf 61029808136231) (lf 139653010145376) (lf 97318524477583))) (node (node (lf 10000343173) (lf 14228717700) (lf 141303419117745) (lf 127555966435432)) (node (lf 5838725143) (lf 123159329751240) (lf 9408965512754617893054) (lf 5838725143)) (node (lf 105014166282383) (lf 122610245099679) (lf 3244369) (lf 105014166282383)) (node (lf 1466531) (lf 62129454227529) (lf 9150666016837537234984) (lf 1466531))) (node (node (lf 13355835527) (lf 57729796874249) (lf 16712114405) (lf 1071984264059142248)) (node (lf 101715094446217) (lf 1098999269653364884) (lf 70926620958785) (lf 101715094446217)) (node (lf 123708011454621) (lf 70925010214945) (lf 3424633) (lf 123708011454621)) (node (lf 3825639449) (lf 1925227) (lf 9372063014101892137072) (lf 3825639449))) (node (node (lf 1171595) (lf 1925327) (lf 9445854497302812360888) (lf 8781695098869074690074)) (node (lf 103914654638235) (lf 14832853147) (lf 3211535) (lf 103914654638235)) (node (lf 7046766601) (lf 7181492323) (lf 131951596797976) (lf 7046766601)) (node (lf 139101174472891) (lf 110621361578709332567834702) (lf 1044912088491556872) (lf 139101174472891)))) (node (node (node (lf 1138821) (lf 106115557171377) (lf 132507192074449) (lf 1044919785341386778)) (node (lf 14161191059) (lf 16040714439) (lf 9445872513900345000124) (lf 122060555403356)) (node (lf 18144022454287) (lf 1135030266232520860) (lf 3522871) (lf 18144022454287)) (node (lf 1071961176731410598) (lf 131407143526599) (lf 138555109113976) (lf 1071961176731410598))) (node (node (lf 1220741) (lf 98530627489893313900199942) (lf 2007251) (lf 13959790672)) (node (lf 14429659287) (lf 5839167571) (lf 70927023841345) (lf 14429659287)) (node (lf 122606218076303) (lf 9371954918371161129118) (lf 3490135) (lf 122606218076303)) (node (lf 1098979476296319124) (lf 57731139051561) (lf 9298239982621621616704) (lf 1098979476296319124))) (node (node (lf 9740205143286557491204) (lf 128107132035271) (lf 16980549813) (lf 87970459942926)) (node (lf 828750302635278472) (lf 122609976631495) (lf 9482770506747171700960) (lf 828750302635278472)) (node (lf 1008911880453062808) (lf 123710025113761) (lf 3416479) (lf 1008911880453062808)) (node (lf 12416622745) (lf 16846266603) (lf 1146999) (lf 12416622745))) (node (node (lf 10470137994) (lf 128657491869834) (lf 17114833147) (lf 15839002656)) (node (lf 121506572230805) (lf 14698569883) (lf 3326223) (lf 121506572230805)) (node (lf 128105521225897) (lf 15772475619) (lf 131953475846196) (lf 128105521225897)) (node (lf 864795044787683484) (lf 132507192058031) (lf 720654015100354574) (lf 864795044787683484)))) (node (node (node (lf 1335431) (lf 106115288670369) (lf 141303419347177) (lf 990879888347725856)) (node (lf 83418980732527781374738436) (lf 16040714383) (lf 141304358985967) (lf 140752387571806)) (node (lf 52228882915343) (lf 53332690001951) (lf 3162439) (lf 52228882915343)) (node (lf 131953275027624) (lf 9076843046387410583718) (lf 9371954881531346681884) (lf 131953275027624))) (node (node (lf 4764803079) (lf 963883583378350214) (lf 2056419) (lf 1933452)) (node (lf 14429708439) (lf 14430134419) (lf 70927023743073) (lf 14429708439)) (node (lf 8191210140627843104918) (lf 53332690051153) (lf 3342687) (lf 8191210140627843104918)) (node (lf 1515671) (lf 66527500509225) (lf 9150666034429723279432) (lf 1515671))) (node (node (lf 9740205152083657170948) (lf 14027399305) (lf 974951) (lf 15838904340)) (node (lf 8043492070650799079562) (lf 1108003719927611542) (lf 9482761497348356702400) (lf 8043492070650799079562)) (node (lf 6912598055) (lf 141302345474209) (lf 1080969473014235200) (lf 6912598055)) (node (lf 12416524441) (lf 131957302051044) (lf 127552745037928) (lf 12416524441))) (node (node (lf 1216014783430770703) (lf 5436465167) (lf 17114816731) (lf 14765391964)) (node (lf 103914654638229) (lf 68725718605909) (lf 3408153) (lf 103914654638229)) (node (lf 1044936279962468488) (lf 15638241507) (lf 138551351017536) (lf 1044936279962468488)) (node (lf 1135012671898681500) (lf 9372026984762366017742) (lf 1044913188271620110) (lf 1135012671898681500)))) (node (node (node (lf 729663413244969092) (lf 15369674953) (lf 141303419347121) (lf 122057602990174)) (node (lf 7822230220957885309074) (lf 1513271052884099144) (lf 9445881521099734106334) (lf 7822230220957885309074)) (node (lf 88521357615255) (lf 105785658228184424395685918) (lf 3195211) (lf 88521357615255)) (node (lf 434227) (lf 66527500755045) (lf 8855337967672552390696) (lf 434227))) (node (node (lf 11208302727) (lf 1646665) (lf 9224480056518695862450) (lf 1071977666989375580)) (node (lf 10330428900450345598996) (lf 14295916693) (lf 70926889590849) (lf 10330428900450345598996)) (node (lf 10625756950164884652056) (lf 53332689952801) (lf 3211631) (lf 10625756950164884652056)) (node (lf 1564823) (lf 9150666052579048063144) (lf 9372026976508780085344) (lf 1564823))) (node (node (lf 900812293645844612) (lf 745551) (lf 2023655) (lf 87971265249306)) (node (lf 18143888236565) (lf 6376087579) (lf 3211529) (lf 18143888236565)) (node (lf 15503581351) (lf 1153045214564941984) (lf 1135039056821846128) (lf 15503581351)) (node (lf 855787295844221082) (lf 1957999) (lf 1153057309863182440) (lf 855787295844221082))) (node (node (lf 927828394254614662) (lf 7449862223) (lf 139105067180253) (lf 14899707998)) (node (lf 103914386137229) (lf 139103322218715) (lf 3178785) (lf 103914386137229)) (node (lf 1433647) (lf 16443613413) (lf 126458870415456) (lf 1433647)) (node (lf 17114341567) (lf 70926084202601) (lf 720657313635237908) (lf 17114341567))))) (node (node (node (node (lf 548871) (lf 17114325151) (lf 141303419363565) (lf 10335911962)) (node (lf 82814444134824463330082835) (lf 16040730831) (lf 139104664527069) (lf 122059750096976)) (node (lf 8117414157133615939724) (lf 139103053717661) (lf 3408183) (lf 8117414157133615939724)) (node (lf 105015240155279) (lf 108203214782563847118798886) (lf 136355548954736) (lf 105015240155279))) (node (node (lf 1122437) (lf 15302459524) (lf 2023669) (lf 13288702022)) (node (lf 10268893331) (lf 131955422773448) (lf 2105473) (lf 10268893331)) (node (lf 122606352326799) (lf 140202699612319) (lf 3293521) (lf 122606352326799)) (node (lf 1466515) (lf 62129454227497) (lf 9372026945722454507560) (lf 1466515))) (node (node (lf 13355901063) (lf 14027399367) (lf 16712114389) (lf 1153049057351958632)) (node (lf 101715631349897) (lf 1761367) (lf 141304359002337) (lf 101715631349897)) (node (lf 123708011454617) (lf 123710025212113) (lf 3449251) (lf 123708011454617)) (node (lf 8120705081) (lf 909419) (lf 9372081028500401651824) (lf 8120705081))) (node (node (lf 1269899) (lf 1695883) (lf 1153058410315284664) (lf 114359947362336)) (node (lf 121506840682651) (lf 14967070931) (lf 3244303) (lf 121506840682651)) (node (lf 97318121824393) (lf 15504023779) (lf 123155772080156) (lf 97318121824393)) (node (lf 139100906021021) (lf 110620845065368920025317422) (lf 11812274184) (lf 139100906021021)))) (node (node (node (lf 1204357) (lf 106115557105825) (lf 132507192074417) (lf 1153006176398475290)) (node (lf 10403111059) (lf 13893165199) (lf 2089087) (lf 15839494236)) (node (lf 52229017165851) (lf 1135028616763703452) (lf 3350935) (lf 52229017165851)) (node (lf 1071961176664227982) (lf 131407143297191) (lf 139654620758136) (lf 1071961176664227982))) (node (node (lf 1105927) (lf 98531217785703672605851654) (lf 2023651) (lf 14765097052)) (node (lf 10671546515) (lf 5839151123) (lf 70927023808625) (lf 10671546515)) (node (lf 122606218043535) (lf 9371954918370892693662) (lf 3195229) (lf 122606218043535)) (node (lf 93696104730989123072213014) (lf 66528037642313) (lf 9298276011418640646208) (lf 93696104730989123072213014))) (node (node (lf 9740205152082650513412) (lf 114912455614601) (lf 16443547861) (lf 122055320911886)) (node (lf 828750302635262088) (lf 122609976533143) (lf 9482770506747171700928) (lf 828750302635262088)) (node (lf 124256760676515) (lf 141302345490593) (lf 10604339230) (lf 124256760676515)) (node (lf 16711622837) (lf 132507057873125) (lf 2023564) (lf 16711622837))) (node (node (lf 1171471) (lf 5436465223) (lf 16980599019) (lf 130852622024736)) (node (lf 103914386186381) (lf 16846119067) (lf 3391763) (lf 103914386186381)) (node (lf 128104984289417) (lf 15504007331) (lf 123158187999296) (lf 128104984289417)) (node (lf 1135012671898730676) (lf 140203907735727) (lf 103363623616526) (lf 1135012671898730676)))) (node (node (node (lf 1204363) (lf 141300197695649) (lf 132507057856721) (lf 999887087602483232)) (node (lf 83418980840616371656237074) (lf 1712209) (lf 141304358887647) (lf 130857453863016)) (node (lf 52228882882575) (lf 105785658228184424664186958) (lf 3227975) (lf 52228882882575)) (node (lf 131954281685166) (lf 9076870068535266164902) (lf 8855473069064303984668) (lf 131954281685166))) (node (node (lf 4764852231) (lf 1035941177416278150) (lf 2056403) (lf 15973056622)) (node (lf 7895918115861830975622) (lf 981902380739747986) (lf 70927023743041) (lf 7895918115861830975622)) (node (lf 8191210140627843104910) (lf 70925010329693) (lf 3514795) (lf 8191210140627843104910)) (node (lf 2023609) (lf 108807751488355205353373736) (lf 9372026963314640552008) (lf 2023609))) (node (node (lf 110512261111941) (lf 15638012041) (lf 974935) (lf 130851816718356)) (node (lf 8043618172539944263818) (lf 1794139) (lf 3195139) (lf 8043618172539944263818)) (node (lf 11745435815) (lf 141302345375905) (lf 1116998270033264704) (lf 11745435815)) (node (lf 16711622825) (lf 138554573168874) (lf 140754065391744) (lf 16711622825))) (node (node (lf 9961593105864873598982) (lf 6375989319) (lf 16846250171) (lf 15570698344)) (node (lf 103914654638221) (lf 12839492374438441861204) (lf 3162395) (lf 103914654638221)) (node (lf 1044936280432255112) (lf 15906676963) (lf 139650862661696) (lf 1044936280432255112)) (node (lf 8523358271) (lf 8855513644349823500462) (lf 1071934786035892238) (lf 8523358271)))) (node (node (node (lf 1409359877) (lf 15369576581) (lf 132507057660081) (lf 127555161129064)) (node (lf 7822230218758660702340) (lf 1513271053890756686) (lf 9445881521099734106302) (lf 7822230218758660702340)) (node (lf 88521357615247) (lf 123710025162911) (lf 3244363) (lf 88521357615247)) (node (lf 417811) (lf 66527500755017) (lf 9150485872852442087464) (lf 417811))) (node (node (lf 13355786375) (lf 57729796874311) (lf 8121131093) (lf 1153042460282191964)) (node (lf 84122774184073) (lf 16443482325) (lf 70926889525313) (lf 84122774184073)) (node (lf 88521357631641) (lf 70925010313297) (lf 3285391) (lf 88521357631641)) (node (lf 1368215) (lf 8855486620552901755048) (lf 9150666049822886068324) (lf 1368215))) (node (node (lf 900812294652502150) (lf 876635) (lf 2023639) (lf 11812421658)) (node (lf 51129505521691) (lf 14967087323) (lf 3227913) (lf 51129505521691)) (node (lf 1384489) (lf 9445746397716005126304) (lf 1135043454868357240) (lf 1384489)) (node (lf 1126004373065261234) (lf 69826572574823) (lf 1153057310265835630) (lf 1126004373065261234))) (node (node (lf 927837190347636870) (lf 6375989263) (lf 139105067180221) (lf 1933500)) (node (lf 121508719730837) (lf 139103053766869) (lf 3277089) (lf 121508719730837)) (node (lf 7449468943) (lf 1099008067021611234) (lf 131956428636256) (lf 7449468943)) (node (lf 12819325103) (lf 62129856913489) (lf 9933258772) (lf 12819325103))))) (node (node (node (node (lf 1161964988953313284) (lf 1441222253865320504) (lf 132507192107217) (lf 990876589812842522)) (node (lf 10134659219) (lf 14027448463) (lf 139104664527037) (lf 130855843250256)) (node (lf 8117414157133615890572) (lf 1135030266232520916) (lf 3424567) (lf 8117414157133615890572)) (node (lf 131403519221903) (lf 128108608643271) (lf 138554572243056) (lf 131403519221903))) (node (node (lf 10000375941) (lf 15302557828) (lf 2056437) (lf 1071965572361470022)) (node (lf 10671562903) (lf 131956429430990) (lf 70927023841401) (lf 10671562903)) (node (lf 87421577519247) (lf 8265145767599913156766) (lf 3342673) (lf 87421577519247)) (node (lf 11363716797751741530132) (lf 66527500738633) (lf 8855446067257749012544) (lf 11363716797751741530132))) (node (node (lf 13356032135) (lf 15638012103) (lf 16712114357) (lf 1153052355886841966)) (node (lf 720660063086346376) (lf 12618104422856248672278) (lf 141304224751857) (lf 720660063086346376)) (node (lf 864779649745649816) (lf 123710025212065) (lf 3187075) (lf 864779649745649816)) (node (lf 12953526453) (lf 16040960235) (lf 1146931) (lf 12953526453))) (node (node (lf 85771370446980) (lf 1925339) (lf 1121531563521933496) (lf 120957017227296)) (node (lf 86322065875085) (lf 16846151899) (lf 3260687) (lf 86322065875085)) (node (lf 128104984289447) (lf 15772459235) (lf 131951865233436) (lf 128104984289447)) (node (lf 139101174472885) (lf 110621361578709332567638062) (lf 8781695088973470040072) (lf 139101174472885)))) (node (node (node (lf 1335429) (lf 141300197728433) (lf 141303419363537) (lf 936836692819181600)) (node (lf 1220629) (lf 16040845519) (lf 70927023726687) (lf 140752253354076)) (node (lf 52229017165839) (lf 1135030266232471708) (lf 3440961) (lf 52229017165839)) (node (lf 106114751783081) (lf 9076870068535266394310) (lf 139654889193596) (lf 106114751783081))) (node (node (lf 1006706695) (lf 127007486189767) (lf 2023635) (lf 14899314782)) (node (lf 14429642899) (lf 14430150867) (lf 70927023808609) (lf 14429642899)) (node (lf 122608365592719) (lf 9371950412022486253726) (lf 3162463) (lf 122608365592719)) (node (lf 1564857) (lf 66528037642281) (lf 8855464086054305038408) (lf 1564857))) (node (node (lf 79791760605869319544422404) (lf 128106595147913) (lf 16443547829) (lf 8781650056275731136526)) (node (lf 10404368998033204142098) (lf 1108007568553951430) (lf 9482770506746634698944) (lf 10404368998033204142098)) (node (lf 434217) (lf 141302345474257) (lf 11275427880) (lf 434217)) (node (lf 12953526425) (lf 139104127639781) (lf 135804585345118) (lf 12953526425))) (node (node (lf 1216014782356905990) (lf 6376005711) (lf 16980598971) (lf 140748226822176)) (node (lf 121506572230797) (lf 9224371956933029675162) (lf 3178773) (lf 121506572230797)) (node (lf 1044936280432255142) (lf 1053968771944571042) (lf 131954281152576) (lf 1044936280432255142)) (node (lf 1135012671898730652) (lf 131407411994799) (lf 9530605582) (lf 1135012671898730652)))) (node (node (node (lf 1335435) (lf 141300197630113) (lf 132507057856689) (lf 1044923083876270112)) (node (lf 83418980840616371656237060) (lf 12396716473473078771784) (lf 141304358756543) (lf 9445777922907221852254)) (node (lf 52231030431759) (lf 105784551419033653416149022) (lf 3293511) (lf 52231030431759)) (node (lf 1080969475564880040) (lf 9076870067985174806694) (lf 9372062967922403770396) (lf 1080969475564880040))) (node (node (lf 9597689991) (lf 1035945575462789254) (lf 1859795) (lf 17181016192)) (node (lf 18143619768329) (lf 1744981) (lf 70927023611969) (lf 18143619768329)) (node (lf 8191210140627843072142) (lf 53332690051105) (lf 3539303) (lf 8191210140627843072142)) (node (lf 1466535) (lf 128108608659657) (lf 9150666047623862812768) (lf 1466535))) (node (node (lf 756688309476966532) (lf 128107132035209) (lf 2040055) (lf 140747421515796)) (node (lf 8043618171440365453450) (lf 6376104027) (lf 3318163) (lf 8043618171440365453450)) (node (lf 15503532199) (lf 1153045214564942032) (lf 1135012668542779456) (lf 15503532199)) (node (lf 16711622809) (lf 138554371817700) (lf 1153057307581481030) (lf 16711622809))) (node (node (lf 113811198828687) (lf 7449731143) (lf 16846119099) (lf 15973351534)) (node (lf 121506840682637) (lf 12839366271999406669852) (lf 3195163) (lf 121506840682637)) (node (lf 876591) (lf 15906709733) (lf 123159530176596) (lf 876591)) (node (lf 4228243487) (lf 9372026984762365821102) (lf 1152999579328708622) (lf 4228243487)))) (node (node (node (lf 73733) (lf 15369674885) (lf 141303419314385) (lf 1540236)) (node (lf 7822230220957683957892) (lf 1513271053890756680) (lf 9445881521099733975230) (lf 7822230220957683957892)) (node (lf 105014166282395) (lf 140202833862815) (lf 3178833) (lf 105014166282395)) (node (lf 1482931) (lf 57731273269289) (lf 8855464068462118993960) (lf 1482931))) (node (node (lf 10134610055) (lf 44535120453641) (lf 8121131061) (lf 1044957168736731230)) (node (lf 88520954929289) (lf 14832803989) (lf 70926621089889) (lf 88520954929289)) (node (lf 106113677910169) (lf 53332555735073) (lf 3309935) (lf 106113677910169)) (node (lf 2023591) (lf 9150666052579047833768) (lf 9372026979807314968678) (lf 2023591))) (node (node (lf 900812294652502148) (lf 1486246157188972610) (lf 13872528070710259515448) (lf 122056126218266)) (node (lf 51129237069845) (lf 14832853203) (lf 3326217) (lf 51129237069845)) (node (lf 2751782921) (lf 1153045214564843680) (lf 85772107743256) (lf 2751782921)) (node (lf 1126004372998078618) (lf 62129856897071) (lf 96766419599368) (lf 1126004372998078618))) (node (node (lf 927837191354310794) (lf 7449731087) (lf 141304224653533) (lf 17181409408)) (node (lf 121508719730829) (lf 139103322218709) (lf 3195173) (lf 121508719730829)) (node (lf 61026049777679) (lf 1892455) (lf 136354475212896) (lf 61026049777679)) (node (lf 12819325087) (lf 70926084202577) (lf 990873291277959188) (lf 12819325087))))))
set_option maxRecDepth 524288 in
private def p11985 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13dc351825a89e313c402c4703806e14c428d80c30d991c0613d85048a6301ec36082010a611bfe075808901ad1bf604582cb0569033e08682db019d152e13b854a8d9f04a436744fd8de609aa27ac2d90216033c09dc4f50275139e37d813b09fa139a37dc27d0df5096e085825b00dd1bee087806e8d5f0f1c03286ae88df07fc23746f982c61ab2368c0b900951a9e14586a68d8f0ddc3634447878e1b420e6c44703991bde1bb82b28deb0d4c185454185261502379c3cb0de30f2421d46ef883611fc1ea46ed845a05ec1bf83f48dd7144421d83cb04d51ba61e285068a5710dc16842c988760e1c1b741cd839a1192050c22d05921a9204dc0a1001a026a1e7c37506f6086c288830d079e09aa0cbc52b030e01f40918121065a059c10981968dcf1214288826a8daf009436b413d806e04f409181210dcb146c02b46e388fe0f42235c4d309a211ac25146e186ca0e4236fc26307a51b761e3840907a51a861e3840307a5031606286a08db7144c26c46d9882e0ddc1e946d7849200f402c40df8106037c06746d58d4601ba357c28f0d5d1b4e0bd80708d8b088c361c44d06f9133625184cc8d7b0aec21d46038056089a05fc0bf0a35156e012803d0492016a2a5c381045915261f283790a2d151e04480d28a8b00ac15f82268a83061c3604535805e01ba297c28b046514ae0c3829300fd147614680430101146e0b281690381117e146804300f5115601b86bc80bf09b402f440f851e103a229c28f0c05066e22a819a870b114c1c242c788aa0b1a228c45108bd08b610c822c84570864115446f834211ba27dc29109f51436145855a89db151427644eb8a1a13aa283c5490a0d001e2a4800689ff152427f45198a6a14aa042c54b010914562a085148a0b151c28245098a8e14ba12fc51d04bd141e28d825e8a0b146412f41ad8a1206b2276c5070359135628281ac810b13b4042400789aa001a352c2790d490ace0128224815f0acc057439388b60e4a35fc0650d851a6e22b86be8d33115c362415788b6055a06ac06501a9034603280d081af019406b40d980ca036203cc06300f1020603180808937116424d41df8342077a251c4590945127622c849c81a70194069406b80c201aa233c45708cd118622b84608943116425044c588b61a6a1cbc45b072d0e3e22d838e872b116c34c439188b60e420d1c45b072905360d1814c80f7018c03d443980c61312033c06100cd0b3e22e82ce85a31174168407d852601f2218c4310871185614386148da30a2c135451185c21442104c0c10d9a05a40b2832d0412051a29fc261061114c60c181c086f314c429f437386e60de421d43e7891e0f9a104c32d00c608240c781c1007e01e226fc50d09bd03de03080f680bf08fc14d405d80ba002402f4189869e0a9a03ec0630082062403e46cf824e0702288c2df0875142e0d685110a1513de2a484f687830f041df8365072d13ee03182e9025613ea304c0650c1113ee27d80d288e711cc24f46cd806e008c02b44af8aea15b42578570881f0d242074557855e10ea27dc01100f513c6053855680a714b429040518a9213c2000c053000201420eec1a103b9107e20f82a089eb13d42a384fa868f0b741a3450388ba140a03fc06300fd180e1a686028a1f12541fb446f88de077212dc25b0a1d14f6129855889fb14f427e452d8a9214b2365c3290d930b94169c45d05a51aae03280890d851856031803700f5182604482e901a510e60db84390721180e24a832a8bd700f412482348bd306940d1801a8abb1a2c19f86688ab70e2412382348ab300ac15f82228aaf016c02c81d301910cb6090812303810ca61968261065115561318267064d02be05782d0893f116424f440f881e0a9a224c4490aaa157425e85588aa7012c270c4e10a8e13621a3c3470615119622b846489bb150426e446988ae11a22a1c4570d55118e22b81d508c5143e04180ce8a070abc16942c98a2a150427242ab80ca018c03086150c06044c2f5419b81460aac16440bb812202ec0cd41a784060fd20cdc19b034d13ce22c846b0935122e03280630262018430186090bd2043c2a64449889212ec25c85528893156c26085568377143c2a28542826b11242454131826206ec09a41ab81be180a05dc0bb035613ca1c9c365072506ae2a585028353113c0d5419f833e06a20d5c19f03551b0e17180d28157117405582af05a1076e0d081da86db115c361415988b605641b68390819b109c21a82c2818f03340d980c68b8311fc269830703aa111423345a98b52170425585c281ef03dc01480668a730184013806689af135c29c46c780520892034c061005201a20bac0ab0195055e0ab839482e305c40d881748d8b075423346c383ae119a360c06300f91afe22184608d7b018c03d807d00b60164059820103a61a72356c2410d591aee03080688caf02e432b46b9806a09e403746b7803e058c02646b5878e09aa359c41d054d14062a485008d630a1c15246af85d209aa205c28508160a92356c03300991aae22084648d5305b402d416f83a605ba289c5470a251a9e1c482348d4b00d4038431f850a0a92102c20508d60c7a351c54709c11a8605f81c08d3f151c27a44c5850e01f218fc459063e131424f469d88b6055c0e0469b82b60e5a34cc1570721059e0b581670381) (ReplayFast.packedGroup 6 0x166c079819e813f0984148853f061a120c1af4087810e027a13ac2750a091c9e17180d883f709bc393417583f6128204fc08902650266057809f0132072c0ba411182220c623bac6d10bf903ee198829680cf03ec03340bd804602f40438098816b02f404380b48ee70cec2ae4455851a11523b0c29102561d8406c42f785b2037417b4771838e1b3a3b7c2e306191bfe17186fe83f3061403f81f9032904b601f812c83e708340f9476d84ce0f523afc0410a611d0e0c2807e8d3b010c22f81210a61115622d845d008608e2091c185024601e20b5c21302d60662060c0c10d9910c624483d8815b12243af815480ab015421e81850306117c146803700c6008c37686cd0bd2030c381874308b608e202ac43d030a117c1468539006e05b40b480ad00aa08d4119843101661a72056c16902da10f40c2818308be0a3429c803700c617a422a87430472116c0ac80ac8ed70f4413383068ed309c41fe82968ecf09dc12d450585b61412380c2d7078a1c02388c291006e1c423b2c07b024e14c23b1c291025601ea3b0c01100f51d7e133830a87af099c1eb475d8522049403f4549870215223a1c45d016607021a3c48901f20d1a1f3c27b07cd02b601b80630a360154056471784160662376c0bd0d9913d62478588885b1d0c28f40a7814e03220e2c42d0e2d06ee0e281ba87d3037427a427d84fa1bb2049c27b07d1007600e80928e73108c0c44085833a02122cdc0230b35112e13c8738861f0d4c18741e783ce112a3adc029044502be22e80ae8eb3098c1ea458f8b1a15d425d858e8eaf092c14084148eab0a0c359475385060d2c359424d85020934152475185c60394185403b891200ea3a7c281049a0ef20d3c1a707e50ee61b283b907290a7619e829c8d5703ac35546a984920aca221c253056502fe170870480b309b411f822c80770b8c078830c807300e402c80bf00b500e601d8039018a146c02e43bd883a0a921cbc4650852110c1cb83bc84ab009412a86a885f70bec135474d84de0ccc14c465f84de197a3a5c02f0df5033e06d80ce8e930a0412282a48e8f1114230474589e2136218fc411063d1d0e10c82d704ea14123a0c2510e591cfe128837704491be60128249044519a60b18243003e0a6a32fc33b053101be087827d066e0b5c037464d85060a9a0a0c0370c2a0094129873702820162325c2d70e0116f6120854a8a871044129831e8a7300dc2a0444b838e112c0cf44c9899207442a141df83fa077a299c10f0cbd07260e481a889e309e42de445188221142275c41b09020f521b6c36d0c960434326436d8226042c334415589120f52058c20100b2016c05884f1018605540e04317888a0db2037c06f062d0f8e275853281cf039c29c43b384fa0eca02fc033047e1cfc02f408180861494040837904ba0f8a36dc01f0df1152613b854904590e3e1b2838e80df14cc275806e809f1b6c027429b84e600bc14d873f89be013239ec0090d751c5601b84388d5b00cc12086ad0db6152a196c03702d2059419680788237023408d80d28d4f010c353459b810e02f404e43e9878a166a040c28d0a4a147c1bc850906320c5408482c5010208e40bd837f07d10e8e0be83a28ddb043c054422b84f208aa20ac41505491b56138829a8b7b00d435185130dda01c22d9c245044108ae28986a3006a08ac03782c50e7908b6019822c85470d1415145b186ea0dec2d7c511060d168e05982d08b430914111459f824a117a2cec48107b1166e24783e28b33100414f455380860a341194535804a089a1d9c1130a690ec6143807a875f0b4c38a82d0815300bc36a804c814b02a4052801a875b09cc03843a384e600bc2a98070861f03e4241830e815b02b400d407384e601ca03ac03504f201d21d0c3a307410eae136829a8753116c22c83f2874f00bc02643a5876e0e4a1d1c3a5074e0ec41d185a0874f0e942d183ab0b790e961d683b3074e167a1d0c3a1074a16bc1d485b2874b0e941d785b08743166c2ce83a10b310c6e08482c506351cf608483268e770b5c13785068e7300d411644db81b6136a058c0b1014e0162010c0210d751cde14382a28e6b123c18c41d383a605ca115c03504551a7e012824908a9037e16c80de89df047403d425b806608aa049c0b901b6020c04984ef0d461a7c12d43eb87d61cce0ad8390849f093c01e86a68e63134426784410d3111461a882a6887b010c14686c0837710f425881bb08a11cbe1e383d48e5b1054150472b85ba0a3c135472984e20ff414d472786660a5a206c3c308f20f520cbc40d032d0c2613383d2840f03941718308837706ec10346d1803a1b4235ec2c10d79035e17180d68e4b01a430f46d58daa1362378c46d08ae0eea236c3d907a611b437846a186ee1a82391c291024a01ea390c3070e3f0f2c1e482bd057210ea293c4eb0a4d1c7619f829889bf137c293471b892a0ca238cc5150a451c5e1b48365003608dc11a8289015d1c5614482348e270f1c1fb460982561822227c44f033d1ba613b86e88e2314c4096c12d00f51c3e17382e50e09097e28a825e8def095437b470d84b21562385c0d708de034a22ac28d007a08d422a82328e1305f435240cf8106033a383c2af0585139e087833709cd0bae17682eb0e0b0dd41bd843a84b700bc12d44db803a00bc36884db09b2)) (q (ReplayFast.packedGroup 6 0xa4e03182930d690cae128840a8403125c100832a86d30db432d85330c9105361b4814c85df10dc21982ee868b108c1a2434b850e09aa1a2c3490c99044e08980a886531c3c27e43278e1e0c22152c28306960494380807f054e0c9c15282d2826f00ac382822481d700ac08840458d561bfc0758045026d08ae115826709e10b961a2828305410a9621a82e5054a0caa193c32706520b9c15243b7876e1b82055c1b1037a032a02dc03d0492009436b805b01560ee426844398cbe149c37d41af804a06ba067c10d019d068614281a087df04e43b9414188aa05021f6c2e50df90fae20d859c879f0b3c2e0408184f6020212fc3c504be02c2042c0b10702021428b438388e209aa01cc01f00710df608e845e814300d424a828f07ee0fcc0bd837f014104ee1a5864c819f033c19d80db017204ea1b5c02902210d9e1c5815c866f106c23f876d04e90cd627c8118865b14340048110861b098c1e842c7886e10a4161408d857e00ac2d04045808a023411980b30d7d0ab62468314854b0fb4101849c83eb163c15685a903ea0a92156c4ad096a12a42d641f5898212c40fa42a5895a129c2d541f5897617120ddc1f503750a8e07084e68513154c0218287046a0a9422f8439016614ac1f541c587de056c02541af8d52092401e81c5035d03be077806a84eb11fc37a425586ce0df2104c2af046507fe38f826a83f70a2401e82350772016a0f5c009008e1b8411240ed81da13ea0e7c2830545072e2088748835f1aa436186f8834b117c39b831d0aa5068620382a6833b1114383416982d21a3c1998688831f11ac2c14169866a0ce434141658d261a1419e868a82bb0f241b741498d82080403d4141851a1a7209fc287054d04f62228464825b010c146823481eb03d40354121878e1caa088c377048e089207dc2430d6d034e1bb83d0818306840d28726803b136c00e823b0181031603485c88187091c04f4027804e1aea05ac18705260f1c20483f4814f00ac00d408f85d21d8203cc2430c6100060b1800080970dac1c8400780d2184403480a700d218ac11f8033016a023c13b863300f2030c00f80550ba618e438e85210a3e148c289850909ba01643b3804d00960e0c0b080068187008c114870d00f300ac11f803304ee0ddc20b8545044e0aec16087250b3a007c03c851f0a46144c26e8059009a0dfc2e4815d0de101e638e80790c7902de07e84890ab20afc2a283cf04c20c32033c02700cd01de39d852103f5001e05b827704321ba400382d9033a01da05ac0690169030615b875a816b029c05a862a817f0b7c05f40b58c2208fc05a84dd0a4608fc03c82770e3a015431986310182024c20b83770b3a18f2060c633082e0ddc1ec867f08fe188205ac0330ee902c601985bc814f008c2f0409f86ee0882049c37703fd02161bc809280f30d0c1ff829e80ef0ab4042852909aa0b1c248833705ae044202bc2e90256034a02ac01f02c61ab2027c0ed00d500e6120803302c6013c2a54023804600842e64023804614e401bc0690c69008e0118063006e00942f4402380d200e4011805700aa1892011c0790046015401b81230182082428d8169027a02d202bc03900f218bc30880570162072c315833b047a18141e2807680f30a440968711035e1c0a02bc0b1006e095401c80230ec6015c36686ed00b6030c298823b00f218bc31880a7013e183a053c2190c5618b419d86de813f0ff410c86670c9e07ea03cc2bf013e11ba03bc2190ed209d428f405782ca05a4011803700c60224367876500f2098403b81850036151c0a680e90866077201cc021014e050401c869f0c4900e601b80a7004a072c3158039065a04fc02b403987fa00dc091803904760e0413b817b030603141e286e500ae0f94090818f06f2052429280fa83971c5431840d582b205342958238814f01a4058869f0c4a1c5406a8611006e01e436082910c5618c41c082290a7218cc317861f004a0cec25b80a706be15ea06ac7150c22060c0c2817b0c5618c41fe838104ee00dc012863301aa0a4409687630e22146c02b81cb039e0f141f2853b0a0205e40ec861f03da07ac244810281ab17f41e283fd04ee0e041f2853b0a0205e40ec84f7043218bc30f873b019e18b4302848901e20b8c06a81f10ee207ba0abc3fb07c9029e0ab81a300ae06c405346ef84c61bba058c02504a602c21d5c3ab0e32152a38ac03704a91c06148812c8dbf1c0428f87688d331004323429788020a5a0a3c11d028d193e380851e80ef098403b80d8896f106c25b413f806e01e409f819081c7036406980e303b9112e20d844a898b036406981e10331121e1a48754819306f40d880c8877711fc1a9876a831b06c40c64193882e0f641e986dd0332064c1e484c9098a0eea0c6c1af031911b61ec848708d918561a287548b37099c186439784e2193a1a7c2a9077e0d3c2058397078114fe20b86de8a0b09fc16d81130e6907fe20b8430826f07fc09b409f81fa027a1dfc45b08ae0efa225c20f03310f7e35283df089511be35586ff08de02f225bc20f032911ae24684af096212dc2bf414781c6051a213c46b0e621a6421384a2852f0ce414b44d1807a08da228c2d705e9107e1428450859f115c22c84d0816300dc38a80b10c2903ce1a7841e817b03ac3b740b5816a0b3c21582af017a) (q (ReplayFast.packedGroup 6 0x147c29186a309ba00c42f9874b0c2d00c600f8163074e17ba002c2d7066609bc0cb832d0266007c14583c708120ea406281070e9a148428f85230a5a1a8c28484dd000a17cc2e885d3005e01cc1d983a700e2045408b860b02c2057c0bd81ad01460fdc28c83d1091a11e418a819b009900163a6852309ba149426b852109fe04e416b833304de007c20483c702c6039c00083a7000a00c42f684eb0dba0be42fb8371080205441da81c3017501ce13986a30a120c640394133807a1782016c0e7005a1502084c6a30da60a22073c0fb04860422023c13300f500f601080c50c3e039c127828b007a1be4354824906ea14bc0238373012a060436b816f0ab5069e010862481cf00840cb405f80b2101402f835308fe0dec0738222832f041c3124195841606520c9c2610e160f4205ec2bf017905de171822504420034182870a820f001c034862a816b0bbc13540a380ca0bac13540a183720e4c0d34059880a016202fc405032d01361998450806f0f2c17340078146001c02f86db09b2028411e826d09ba148c00f816300d20a6c14c83f9066200dc026862e8147001c02f86db09b20284136823d09ba148c051829881430d8c01b800700be1b6c11e826d09b2144c116837f00d218cc05a85ee806f001c02f8055006d017e03485e1042e00a4003823d00d2041c0c983c702ee0d8c204862f01420a3c31b84f100bd05de0838217000e08f43a683130a3e1a8c0bb86a4842f01a410b85e0832f11fc02c8353032d085e014819306c601a43168215878e10240aa8724832f0dec1ba821b0b5d064e0038107006a01a41c68634820f01a417a836281ff11fc1a9876d020e1c841ea40e785721c1424984cb099e0854233405f8a3e0ec2003c217000e00a43508036809b0a3c1154007809a039c1b18007027200a4159837700d2171c2e5862d00be1c9407f83eb0c6d01360268363000e00a40348377018a08a42f785cd0eba1c040c28167032501360cb8069070a18bc07380070272086411f80690b8e172c026862c81471a8c28980a30d71065e073800706c601a41c283830c5e03140348197043308fc034821905ee18b21c2c02905660d8a0bfc35302fd0b3e1ab857c832f17340cb8634842f01a431840e780d2039a0bfc377082e031410b83bb02fe0b3c38f40e781ce18ca1c1c0690bdd0ab616282ac85130f1c144436380d218621a1c2ff01a50136026874c866b007c085816301510c4e216874c85cf0b9c13542f78c9e1d3217ac0230bdd0b6605c85fc800f01a4319800700d218c430c82b381261c92073c0e70bc1096e1a1833b0c8101661e386e2806702e41d14007800e00a60348632800f001c01080e6800f04640fb802900d2096c2f1823f00660fa428f851300b20dfc0038643078e102405a85f3087213c4147863e800f0fa428f86a3052a001c38485f284b700a40fb806902321a842f0829507d2147c3518635000e1c242f741f780d218b2073c6f70c6100a6339861900521bdc33a40298cea00a411d86c68053046419f826d0e3a1484291852d09ba1794014837700661b441138651056e0bdc073865c8303102423e872e81430f1c20280a082ff104c37141538e7a150208cc0690c21028e189825a80bf007c136823f0432148428f86a30a260f7c35286b900b2096c02f817f07c2060405181610a0e192c159404d803e00cc136823f0432148428f85230d46144c26e86a50d72016412d804d02a607dc051816109da142c27c8537070a0d8c283873b05b20462159c4ed05b20cd2084c4df0e99037e1fe8668814f042409580df0cb5022604480a684671b141594097879209aa04ac44d0aad014e02982f48007025c0018094817b11bc24480bc846311cc1c1849e83d70a04122823303d608c21f8c21109a50f0633580b90ca507ee14381fa86470a1c27742b185620c8a023c28b008d028613c80a0877f0efc1e043df8d46144c1ef43ef80ca0b8c223413f88320d5409f429784de0a5a0e8c4010cf1056e0ad839307e504f60e8813c817710fc05d415b87e6056c1fb43ed878e100c1f943878d361d1c113437388ba116c11840bf817e0f5a11ac2df05c20dcc11082bd04c2099c288838706de004c11a41ab891206aa000c24300010fa6136823f0e390c8e19185a285f314b4283840d05f10eae21082510d61069612281a486330c640bd848d07ed0e3611e83aa80b7009402d4133829204ca023c047071a08d21e6c3c70812055203ec285083a0ee43588187087a01f21d8c33d0b310e96015822707da0ca2144c28f080a143a0d2c1a505110e7e3778738873b0db427983d4853b090c39440ff84e20ffc14e40ad81fe02b21a4c39907b612941fd848f09e616d42df839d073e170c23185a484ef09cc13885f4810702e404183e8810b0fec042425f843209dc12f432986f60ca212ac3cd04a906ae2cd815481b706ac30385ff01b6184a161c42f058506ae1a481ab0bf50d2607080dd0bf109a6134801a837f06fc3af42a78bbe058c30e416987de199a0b2c16902c907ee21182a6820f115c22c84ca8203041c3938100808301041d8405b83f6016a197c267065e15541f8820306921272102c01f02c6044a037c02f00dd01f61e3807d030e02d41d2807f07ee08141e8440b88c21a6c22083d087730a1c35943ab87fa0eaa1b6c4710935) (ReplayFast.packedGroup 6 0xdc19e833f0cd619bc04b826709d500de0a58151005a0314146845500c618cc01b83a5012e0adc15d82d50e1e0c9c1eb813707f211e411d80530da9011e1db8238805b0a54062814b02a201dc1788359005a0a34021806307b6117c04380c70ac20f0405180810096011a040c2f1052a031403b802d06b2115414680430eca082c2b6845f024e10f40c1814900c60f6c051814d0a4202042a98239076e1ccc1f58429058e128423085770b0606ec2bf408185e200b414a83590aa209c41ed82d1056210ac21a8437055e09ac25187330aee0f0c2c1857b0a0e06ec1ee82f30afe02042c084c708c1021e14680430292117c031802b010e006c044804701660562044c0e9024e022203bc59f05e20f6c1be843d00ee0a340218063013101de2cf83db0086048c0a081b305a210d425184370856117c15880af05e210f40d8820d051a018c14a8633028a09ac03c873301aa0f0c0968269043a0fac0b2835708c2160c2bd85510afe15e408983dd00ee0e6c34b40998aa608e41238733038a02d2044c28d00861824044809902b3154c11c824702b1053614e8630809706f405982390722012c05a404d83ba11d40264097806e0e9404b86bc813300ac04c82bb05a102ae0158603029a113c055809c82d706cc0d880d482a301a40a8861e82c30ff4318415182a218c406f85ee82a3052c06282f10c66028e20b82470186044407583770146002429f820908d9052e0348006828b105c0b540f581ea19f209ec2950cfe005c33d410d800a00a2084c0690c6a041e14a80050c65000626f800081cf11dc1354025849e0092066c26f0199033e23e83d4819b09cc1cb40bb88b608da012c6a9049200940d7823304ca0d942f540ad83d20342051c4250585001e003862480e7156406380730bf9026e19d8610812b0d4c07c8211012a0c3c18b814a812b0d4c24183f08123033404a408186b200b42be40738172158a010c5b10ed5005e2528073000a13cc01084f5000e01cc0408069002e001404882ff0186189a048c4a506ae0202033c15101860a340ff405b8d52016c37c4017810212941af8005094a01cc279802109ea020400284a500e613cc0108017090a019a040c021032d01ce048800500421294040807302190086010800502c10086010872481230ddc1ec4081894a00143a3869b081611a423083870a6a0c3411081b3036210ac004825905a2012c11c407382ea02ea033c30305fe11842b380a3028a079c2b1809b0ad6024432a402180e600842528005073a0ce4033835f015901ce002818f00cf00842528339059d0086252800507fe1004073802101260204321402181ce10041ff800500e6013c0108067000e033c1b58680819f19c433185e7019e1962039c0e7094a0d74002839d08020ffc19c80070cda1a541bb83d900e618ec31380e101d61802039c10703d2132403940e787fe001409c818f000a19b4252833906ae1294002839d041a041a056c4890eda129418380e7027a0422040c35f015900c61468043091e09bc19c851f00620204284817b06fe147418d8238832f0ce42be416b82d60502018c28d00860ffc19c827b091e149428f808106f214241bf83e704720974018418f894a12240aa80f9041a07cc1b681cd03e905c61d983e30a0905be37982c882d300bc0be83ac80e701cc25f84b30b2d05861ff8676809b01340ed806504d5029e09280a6812b117404a4133836e04ca044c0650111057e188834882a3091c11a405b8436016a099c1bd037d0486131832e822f167c152411584b61842073c5b701ce16e205dc0bb022a12f4260858a822b15c425c8572822712bc235818f09861632086c5850b12129c2c341098b7616e425585a6820f15b42be84b50b05039e25385ba8147028c07384c1096a1632073c5850962162205dc5870b0a12ec2b740a38ade15c4256857480e71644256859280bf07c40f781c7035101661d384e100e1013623b81dc807b02e401782a2805b15741998168800b01a40024017894a0d5a002c62b0266065c1968079000a186200ac02f0bdd001600b8015000a0a2c1e3840907520f3413783ef003e03143118163005a00f414b852309ba0e9c2f6403d8bee044c306402d86220fbc02c837b06ea1444223800b00be04c4245854d021a0aaa00bc00505260b7c17080c508aa018c14583c70e0a02fc37382fd0716089c007836e802b01e400b8005007a00540b882a70a9e048430d4015818a10241e6802d02c617b4139802f003e0e9c26c86a300e205ec00a867a805b0f343114017800a018c090862e802b005c090801505160f1c1d4871307ea12641c5837b0059005e0908017002a0a2c1e383a907a2121423d8367005b0b7421d82cb05720ad2002c62d032e001401680a300e60b5c199826f005a065c002804305161d3428f85090c620e2402683ec814708ec353863080e7065c002802d00860a2c318838907da08e4317832105250136156823880630b1418a402d800a065c099861900c60a2c1e38409030e00b428e83f704d60c943174005832e0014099804d0bde058c121801f04e600bc14d83a701ce074426c81090c3500160998197000a01341218030809b0cb431840318bde058c00f8273005e19a41d3840109b21a8c038817b0c6e0a243174005832e0cb40998079032e0cb409980050e9a)))) (q (q (ReplayFast.packedGroup 6 0x189430f8181002a020c2fe40198476091405482790c49002e00680030c6a01ac00e4003804218c400c85e1000618bc1ed800d001618443a5806f09ca0b1426e81eb0db61892005c62f083a1d2431280b1010a0e0431b83550d66098c0054021801a094420a82630db1006637b800d0e9e000c31783db083a18c4221801904a60e3c1bd82630c3e1d64275815f0c6d002e1e2817d04fe145c1bc83e50c3e0fec275863680070034141800300321782001c00d0ea61844015800b0c6205f413f807109ca13742718051001a016c01085fd003e0adc07080b90092053c001400b82fa0034015827f00e2139428a85cd0b920f6c20e82f10162189400580150796033c392402b805e00d403985e0802b09140158079026d00161e38033021a0a14036806506d204c43a480450a9a062417d800480170e640f582cb048a031400a8009059a0ebc005828106e6107419480590b65009e38f8154801b01a4006401d821a10442a1828500a600bc00e81cb063e0cac11d8027078e01a431886250e8a1ada013c0f50c65007600e810d0a86014c0628411050a01dc01383c700d20ea431786110c6218b400f803d02c617f413e802b0476088c15082bb06b6012c30f4027821a150c02986910c6619ac3468027007a194a03bc0770219007610a810d00ba107c2a180530c6619ac3308027003a194a02ec10d050a03bc03283c70c65006e086805d003618ca03cc2bb044501de128831e80eb09e412080a880e71d3c0d3400587a200141428033078e0ddc0ad80a1046101ae208813a80cb0194171826a80cf1074218405f881e001202ec005050a00cc1e3802106861d0202dc02b0e7d01661cc821f058e06741ca83a0802b09142d08015044901560d88132808f01f4002404583420012019c407000900c61bd82c10c0500b6034800f801e18b2012c2510829006612983bc802f0294065400f801a003c00b8619003217ba010c251013d0066319841d0272178400c8281004218c412582e50e5a03cc31783310c6e0f140be874b02e2138c3028501008a009439240218bc2007c0178163004218bc3a584e509ba023416c8048804300bc13f82e5047605f402c401980320082012c431091203c40bc81d900bd00862f0863100aa189200bc6190bde003429e800d001e04e41ed802104ae005c210816d00ba03241df81d7069d0086006800f0c620084312824d083a18ca010c17d078a09fc1c086330c2a18bc087807509d20e7c1bc81570c6d006e210825105521d6c180806a802f1084126400180021a1a007c1f7023203dc30c801706a218cc00786b2802f000434180010cca03dc0064015858e0242007c41d04c6055430f400d8c56000614a8001001a0014012814a801b052c02d8000800f0b5c12f400180d2186403485e100d2041c003800d005a18b40628015001e18cc00b800f00c60a3422a80150042006c000863480430cc408a847f083600c4010400180f2184431885fd07fa02e40004031857a0ae438f86eb06ea1b8a00dc455051a010c031802b057e151405b837b06ea1bac045801b00ee02aa00bc635018a050410980430246005c198863107fa18bc19c81630c6e106c2138568802f031403c801707fa0a7c3178031011218da00bc63f0066005c3228031053d00ce20d80950c4500560078633051a018c16e826b08aa1c7c1e482dd08aa0a340218063087a117c0e2823905960c743758485060d003e031845500ce18ca006c00d005a17bc31682770c6a003c00a86330033024c30f401580f200542fe8611003e00ca00ac0790c6602f43028631066a1842007c633068e187a006c007005a03140068019001e0a541fc863302aa10c4244807304c60f2c023803b035603e407e835f041e12dc00a81df03d9003e34680a3001d006600680190c4101ce1ec875907aa1db40238306803318cc1fc801900e611fc09e4047812e1c7a00cc1610c69005e1fc801707fa1a6200bc2950c7e005c322400f8c760ff431c400d801a003c3194015839206a40c68190801f003c00c8093002a0cc408a84eb041e106c2258267079d006604980f9066e03e42448087066202bc05f830a801f028c2f8863b01be18e2006c67d0c5a00340078019008d003e04c8047082e0444061837702fe01cc00782bd057202bc23d816e808f0334023867a8133021c20b817f027901ce1bb80c3048e034c18683730e3d0036316800d0032021c04d862e8033091c20b80730c21003631682e301ca09d408d800d0662081c3a882b908f61c2c1688011003202640bb80a7015f173c19c85d4814f0ae415e82e300ca1c7c21d826b045e057204cc705043602ea04bc21b06e5022620d80fe808f01e43028631040a17ba006c087082e04441bb800d0c42039435f80d7008e047c026408780f20a7c28f86a30bde05a431a401580f20a7c29184dd0c62005407d408183fa0132000c001053d00b61b1802d00a501de075828d008605aa029c0690bc1012e27583eb06f61bca023c263032500b60348109005a1c9201bc47501cd00b601b802d02a2052c062804b067e0a54062814b02a200b401b8077018e0f6c1788046809701dc178866b0146117c0a6852109ee029c2fd4047851a010c21e845f0ec6060c06d81030aca157c1b0831d07820fac0238552806f052c0a8802d018a01dc146845500c6) (q (ReplayFast.packedGroup 4 0x5cc0cc803983c602b2003c6930bae176c2ee80070bb100de00081b5050e1074012807b00220154011876d02e6131201ac001008e008c0164033828e0d6a015c001050e0614094807e804b0094000401d8b9a17240e04005801a00041d5800100060a44095807f030e00cc01f800905d20044007800500ae0364021802300a6007c0158037068a0134090849d01d207940f082d30a0610ac113846104aa07d400e86290c8a00e432340338ec60002017c1f5089208c2016c055090213ac107844b03f20f2c0b981d5099900ae031834a804b0a1c0124021809a04a40fe807e803f007c000c0690001007e0068117001a04941a682910b3e1c043ae801f0402080c365401f824a01043ae801f03160d340fd800c803f007c08b810c803f1c8c01f8043024a114c364834d0e35007632b866e8037099c1318323023a004403f80d903fa038a00cc2670d62086c1e940158eae0692007c12f0e850016143812b011e03b4040807e8007018403180018bde01a431986190002000c036800f0c5a18d402e841f0a86006c02986050c220014318801f0216073c0b1801880030434000800300da00b2005c04f0e49000e03486330c32000c00686350656003400186350a86014c3188163003e17342e4800b0c220074357805f0c0a18dc085834100ea) (ReplayFast.packedGroup 3 0x8c042805280070034001800b0c650016120854880070004143841d07720ef4012800500060474392803506b6019c10d803a80070004002802b004a0a1c1de83b9083a011c011805308be01ec008800900261aec00d802101a203640628007027e040400b821b0005005e18480d88007000c018822705d606d40cf80170139001e00082ed05c6099c143840b06b6050c00c822705d604d40178006803700dc00d841d0182009c01d401b80020a1c20e8025006a0ee401983d50796006c1ad403380020a1c20e802500f600d41dc80230022015401c819903a600ca01bc001050e1074012807b0022015401181b5006e))) (q (ReplayFast.packedGroup 2 0x181430a862d01ba18d414383c500aa003c380801d090e18dc20e802300a60694318862503460e041fd80050b2a05ec0ca8104800f01a43198001000e003400a8624800f18d4003800107560032003c6310002008c188800d050e001c2118633005a1c92003c001000e000c01180530c1a0b6c12f40078002) (q (ReplayFast.packedGroup 1 0x400180470c65000e00380690c5e000400682870052107403480550e02003c06285cd003a000c0b387170c3d000e0008069003e003401486110006) (ReplayFast.packedGroup 0 0x348619000a00040a98002800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11985 : (runProg 5 (evenMask 217) (s11985,get4 s11985 0) p11985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h38 h44 h72 h82 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u18 Z1096 18) 21) 22)
  have u30 := (R u22 (R u21 (R u18 Z1100 18) 21) 22)
  have u6 := (R u22 (R u21 (R u18 Z1101 18) 21) 22)
  have u54 := (R u22 (R u21 (R u18 Z1102 18) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s11985 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1596 91),Z2876,(R Z6915 u6 6)⟩,⟨Z352,(R u101 Z1985 101),Z3199,(R (R Z7780 u44 44) u108 108)⟩,⟨Z718,Z2368,Z3519,Z718⟩,⟨Z1168,Z2600,(R (R Z4887 u8 8) u72 72),Z1168⟩⟩,⟨⟨(R u65 Z62 65),(R (R u98 (R Z1759 u97 97) 98) u102 102),Z2904,(R (R Z6986 u6 6) u30 30)⟩,⟨Z511,(R Z2058 u102 102),Z3262,Z511⟩,⟨Z755,Z2420,Z3690,Z755⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2658,Z5405,(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R u65 Z126 65),Z1828,(R u121 Z2973 121),(R Z7030 u6 6)⟩,⟨Z602,(R u98 Z2163 98),Z3282,Z602⟩,⟨Z810,Z2451,Z3854,Z810⟩,⟨(R u91 Z1393 91),Z2699,Z5869,(R u91 Z1393 91)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u101 Z1895 101),(R Z3099 u108 108),(R (R (R Z7380 u44 44) u54 54) u108 108)⟩,⟨Z684,(R u101 Z2310 101),Z3382,Z684⟩,⟨(R u18 Z1003 18),(R Z2487 u108 108),(R (R Z4744 u8 8) u72 72),(R u18 Z1003 18)⟩,⟨Z1529,Z2819,(R (R (R Z6724 u6 6) u44 44) u108 108),Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1640,Z2889,(R Z6927 u6 6)⟩,⟨(R u65 Z437 65),(R u101 Z1995 101),Z3204,(R (R Z7802 u44 44) u108 108)⟩,⟨Z724,(R Z2377 u102 102),Z3578,Z724⟩,⟨Z1193,Z2626,(R (R Z4900 u8 8) u72 72),Z1193⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),Z1765,(R u121 Z2932 121),(R Z7008 u6 6)⟩,⟨(R u91 Z546 91),(R (R Z2063 u72 72) u102 102),Z3266,(R u91 Z546 91)⟩,⟨Z764,Z2431,Z3718,Z764⟩,⟨(R Z1355 u82 82),Z2662,Z5747,(R Z1355 u82 82)⟩⟩,⟨⟨(R Z162 u8 8),(R u98 Z1848 98),(R u121 Z2977 121),(R (R Z7061 u44 44) u108 108)⟩,⟨(R Z614 u108 108),(R Z2194 u44 44),Z3303,(R Z614 u108 108)⟩,⟨(R Z828 u72 72),Z2469,Z3868,(R Z828 u72 72)⟩,⟨(R u91 Z1422 91),(R u101 Z2732 101),(R (R (R Z6074 u6 6) u44 44) u108 108),(R u91 Z1422 91)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R u101 Z1903 101),(R Z3103 u108 108),(R (R Z7469 u44 44) u108 108)⟩,⟨Z703,(R u101 Z2317 101),Z3388,Z703⟩,⟨Z1032,(R u121 Z2523 121),(R (R Z4795 u8 8) u72 72),Z1032⟩,⟨Z1542,Z2831,(R Z6885 u6 6),Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1648,Z2895,(R (R (R Z6939 u6 6) u44 44) u108 108)⟩,⟨Z471,(R u101 Z1999 101),Z3231,(R (R (R Z7824 u44 44) u54 54) u108 108)⟩,⟨Z734,Z2382,Z3620,Z734⟩,⟨(R (R Z1248 u72 72) u86 86),Z2642,Z5175,(R (R Z1248 u72 72) u86 86)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1812 u97 97),(R u121 Z2938 121),(R (R (R Z7018 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z555 91),(R u121 Z2102 121),Z3271,(R u91 Z555 91)⟩,⟨Z772,Z2435,Z3756,Z772⟩,⟨(R u91 Z1380 91),Z2666,Z5776,(R u91 Z1380 91)⟩⟩,⟨⟨(R Z166 u8 8),(R u98 Z1856 98),(R u57 (R u27 Z3003 27) 57),(R (R (R Z7231 u24 24) u44 44) u108 108)⟩,⟨Z665,(R Z2219 u108 108),Z3315,Z665⟩,⟨(R u18 (R Z907 u17 17) 18),Z2476,(R (R Z4023 u8 8) u72 72),(R u18 (R Z907 u17 17) 18)⟩,⟨(R u91 Z1427 91),(R Z2800 u102 102),(R Z6085 u6 6),(R u91 Z1427 91)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u37 Z1961 37),(R u121 Z3142 121),Z7484⟩,⟨Z707,Z2329,Z3413,Z707⟩,⟨(R Z1038 u82 82),Z2541,(R (R Z4856 u8 8) u72 72),(R Z1038 u82 82)⟩,⟨(R Z1551 u86 86),Z2847,(R Z6895 u6 6),(R Z1551 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1672 1) 37),Z2899,(R (R (R (R Z6975 u6 6) u24 24) u44 44) u108 108)⟩,⟨Z507,(R (R Z2033 u8 8) u38 38),Z3251,Z507⟩,⟨Z747,Z2406,Z3661,Z747⟩,⟨(R (R Z1253 u72 72) u86 86),Z2647,Z5376,(R (R Z1253 u72 72) u86 86)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1817 u97 97),(R u121 Z2943 121),(R Z7023 u6 6)⟩,⟨Z576,(R u98 Z2148 98),Z3275,Z576⟩,⟨Z777,Z2443,Z3799,Z777⟩,⟨(R u91 Z1387 91),Z2677,Z5848,(R u91 Z1387 91)⟩⟩,⟨⟨(R Z189 u72 72),(R Z1869 u108 108),(R u121 (R u91 Z3038 91) 121),Z7288⟩,⟨Z670,(R u37 Z2285 37),Z3351,Z670⟩,⟨(R u91 Z977 91),(R Z2483 u108 108),Z4710,(R u91 Z977 91)⟩,⟨Z1447,(R (R Z2805 u86 86) u102 102),Z6672,Z1447⟩⟩,⟨⟨(R Z347 u72 72),(R u37 Z1971 37),Z3158,(R (R (R Z7672 u24 24) u44 44) u108 108)⟩,⟨Z713,(R Z2353 u38 38),Z3463,Z713⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u98 Z2581 98),(R (R Z4883 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u91 Z1585 91),Z2859,(R Z6901 u6 6),(R u91 Z1585 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1597 91),Z2886,(R Z6917 u6 6)⟩,⟨(R u1 Z411 1),(R u101 Z1986 101),Z3200,(R (R Z7797 u44 44) u108 108)⟩,⟨Z719,Z2371,Z3564,Z719⟩,⟨Z1180,Z2613,(R (R Z4888 u8 8) u72 72),Z1180⟩⟩,⟨⟨(R u65 Z63 65),(R (R u98 (R Z1760 u97 97) 98) u102 102),Z2905,(R (R Z6988 u6 6) u30 30)⟩,⟨(R u27 Z531 27),(R (R Z2059 u72 72) u102 102),Z3263,(R u27 Z531 27)⟩,⟨Z758,Z2421,Z3691,Z758⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2659,Z5412,(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1837,(R u121 Z2974 121),(R Z7032 u6 6)⟩,⟨Z605,(R Z2166 u108 108),Z3283,Z605⟩,⟨Z819,Z2455,Z3860,Z819⟩,⟨(R u27 Z1397 27),Z2700,Z5870,(R u27 Z1397 27)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u101 Z1896 101),Z3100,Z7393⟩,⟨Z700,(R u101 Z2311 101),Z3384,Z700⟩,⟨(R u18 Z1005 18),(R u57 Z2499 57),(R (R Z4747 u8 8) u72 72),(R u18 Z1005 18)⟩,⟨Z1530,Z2827,(R Z6727 u6 6),Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1643,Z2891,(R Z6928 u6 6)⟩,⟨(R u65 Z441 65),(R u101 Z1996 101),Z3207,(R (R Z7818 u44 44) u108 108)⟩,⟨Z726,(R Z2379 u102 102),Z3579,Z726⟩,⟨(R Z1196 u85 85),Z2632,(R (R Z4901 u8 8) u72 72),(R Z1196 u85 85)⟩⟩,⟨⟨(R u98 (R u65 Z70 65) 98),Z1787,(R u121 Z2933 121),(R (R (R Z7009 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z548 91),(R u57 Z2067 57),Z3268,(R u91 Z548 91)⟩,⟨Z765,Z2432,Z3722,Z765⟩,⟨(R Z1357 u82 82),Z2663,Z5748,(R Z1357 u82 82)⟩⟩,⟨⟨(R Z163 u8 8),Z1850,(R u121 Z2979 121),(R (R Z7075 u44 44) u108 108)⟩,⟨(R Z616 u108 108),Z2207,Z3311,(R Z616 u108 108)⟩,⟨(R Z829 u72 72),Z2470,Z3875,(R Z829 u72 72)⟩,⟨(R u91 Z1423 91),(R u101 Z2734 101),(R (R (R Z6075 u6 6) u44 44) u108 108),(R u91 Z1423 91)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R u121 Z3132 121),(R (R (R Z7471 u44 44) u54 54) u108 108)⟩,⟨Z704,(R u101 Z2320 101),Z3390,Z704⟩,⟨Z1033,(R u121 Z2525 121),(R (R Z4834 u8 8) u72 72),Z1033⟩,⟨(R Z1547 u86 86),Z2839,(R Z6886 u6 6),(R Z1547 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1649,Z2896,(R Z6940 u6 6)⟩,⟨Z481,(R u101 Z2000 101),Z3239,(R (R Z7826 u44 44) u108 108)⟩,⟨Z739,Z2389,Z3642,Z739⟩,⟨(R (R Z1250 u72 72) u86 86),Z2644,Z5177,(R (R Z1250 u72 72) u86 86)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1813 u97 97),(R u121 Z2939 121),(R (R (R (R Z7019 u6 6) u44 44) u54 54) u108 108)⟩,⟨(R u91 Z557 91),(R u121 Z2106 121),Z3272,(R u91 Z557 91)⟩,⟨Z773,Z2437,Z3757,Z773⟩,⟨(R u91 Z1381 91),Z2667,Z5783,(R u91 Z1381 91)⟩⟩,⟨⟨(R Z167 u8 8),(R u98 Z1857 98),(R u57 (R u27 Z3014 27) 57),(R (R (R Z7275 u44 44) u54 54) u108 108)⟩,⟨Z666,(R Z2220 u108 108),Z3316,Z666⟩,⟨(R u27 Z954 27),Z2477,Z4538,(R u27 Z954 27)⟩,⟨(R u91 Z1428 91),(R (R Z2802 u86 86) u102 102),(R Z6087 u6 6),(R u91 Z1428 91)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R u37 Z1962 37),(R u121 Z3143 121),(R (R (R Z7667 u24 24) u44 44) u108 108)⟩,⟨Z709,Z2335,Z3433,Z709⟩,⟨(R Z1039 u82 82),(R u98 Z2570 98),(R (R Z4857 u8 8) u72 72),(R Z1039 u82 82)⟩,⟨(R Z1552 u86 86),Z2853,(R Z6897 u6 6),(R Z1552 u86 86)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u98 Z1752 98),Z2900,(R (R Z6977 u6 6) u24 24)⟩,⟨Z508,(R (R Z2034 u8 8) u38 38),Z3258,Z508⟩,⟨Z751,Z2407,Z3663,Z751⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2649,Z5378,(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R u65 Z117 65),Z1818,(R u121 Z2945 121),(R Z7025 u6 6)⟩,⟨(R Z588 u44 44),(R u98 Z2152 98),Z3277,(R Z588 u44 44)⟩,⟨(R Z799 u8 8),Z2444,Z3820,(R Z799 u8 8)⟩,⟨(R u91 Z1388 91),Z2695,Z5849,(R u91 Z1388 91)⟩⟩,⟨⟨(R Z190 u72 72),(R u37 Z1879 37),(R u121 (R u91 Z3040 91) 121),(R (R Z7300 u44 44) u108 108)⟩,⟨Z672,(R u37 Z2291 37),Z3352,Z672⟩,⟨(R u91 Z980 91),(R Z2484 u108 108),Z4714,(R u91 Z980 91)⟩,⟨(R Z1494 u85 85),Z2806,Z6700,(R Z1494 u85 85)⟩⟩,⟨⟨(R Z348 u72 72),(R u37 Z1972 37),Z3192,(R (R (R Z7713 u30 30) u44 44) u108 108)⟩,⟨Z714,Z2358,Z3469,Z714⟩,⟨Z1148,(R u98 Z2584 98),(R (R Z4884 u8 8) u72 72),Z1148⟩,⟨(R u91 Z1586 91),Z2864,(R Z6902 u6 6),(R u91 Z1586 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u91 Z1598 91),Z2887,(R (R (R Z6925 u6 6) u44 44) u108 108)⟩,⟨Z429,(R u101 Z1987 101),Z3201,(R (R Z7798 u44 44) u108 108)⟩,⟨Z721,Z2374,Z3574,Z721⟩,⟨Z1182,Z2616,(R (R Z4898 u8 8) u72 72),Z1182⟩⟩,⟨⟨(R u98 (R u65 Z65 65) 98),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u121 Z2930 121),(R (R (R Z7002 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z541 91),(R (R Z2060 u72 72) u102 102),Z3264,(R u91 Z541 91)⟩,⟨Z759,Z2424,Z3694,Z759⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2660,Z5414,(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1845 98),(R u121 Z2975 121),(R Z7033 u6 6)⟩,⟨Z608,Z2170,Z3293,Z608⟩,⟨Z822,Z2463,Z3861,Z822⟩,⟨(R u27 Z1401 27),(R u37 (R u21 Z2716 21) 37),Z5871,(R u27 Z1401 27)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u101 Z1897 101),(R Z3101 u108 108),(R (R Z7461 u44 44) u108 108)⟩,⟨Z701,(R u101 Z2313 101),Z3385,Z701⟩,⟨Z1021,(R u121 Z2516 121),(R (R Z4761 u8 8) u72 72),Z1021⟩,⟨Z1536,Z2829,(R (R (R Z6822 u24 24) u44 44) u108 108),Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1646,Z2892,(R Z6931 u6 6)⟩,⟨(R u65 Z443 65),(R u101 Z1997 101),Z3211,(R (R (R Z7820 u44 44) u54 54) u108 108)⟩,⟨Z728,(R Z2380 u102 102),Z3613,Z728⟩,⟨(R Z1200 u85 85),Z2639,(R (R Z4902 u8 8) u72 72),(R Z1200 u85 85)⟩⟩,⟨⟨Z88,Z1788,(R u121 Z2936 121),(R (R (R Z7016 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z550 91),(R u57 Z2080 57),Z3269,(R u91 Z550 91)⟩,⟨Z768,Z2433,Z3743,Z768⟩,⟨(R u27 Z1377 27),Z2664,Z5750,(R u27 Z1377 27)⟩⟩,⟨⟨(R Z164 u8 8),Z1851,(R u121 Z2980 121),(R (R Z7153 u44 44) u108 108)⟩,⟨(R Z617 u108 108),Z2214,Z3312,(R Z617 u108 108)⟩,⟨(R (R Z878 u82 82) u85 85),Z2471,(R (R Z3982 u8 8) u72 72),(R (R Z878 u82 82) u85 85)⟩,⟨(R u91 Z1424 91),Z2780,(R (R (R Z6076 u6 6) u44 44) u108 108),(R u91 Z1424 91)⟩⟩,⟨⟨Z300,(R u37 Z1959 37),(R u121 Z3136 121),(R (R Z7472 u44 44) u108 108)⟩,⟨Z705,(R u101 Z2322 101),Z3403,Z705⟩,⟨Z1034,(R u121 Z2529 121),(R (R Z4852 u8 8) u72 72),Z1034⟩,⟨(R Z1548 u86 86),Z2841,(R (R Z6890 u6 6) u30 30),(R Z1548 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1651,Z2897,(R Z6941 u6 6)⟩,⟨Z482,Z2011,Z3245,(R (R Z7828 u44 44) u108 108)⟩,⟨Z742,Z2403,Z3645,Z742⟩,⟨(R (R Z1251 u72 72) u86 86),Z2645,Z5183,(R (R Z1251 u72 72) u86 86)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1814 u97 97),(R u121 Z2940 121),(R (R (R Z7020 u6 6) u44 44) u108 108)⟩,⟨Z560,(R Z2112 u97 97),Z3273,Z560⟩,⟨Z774,Z2438,Z3763,Z774⟩,⟨(R u91 Z1382 91),Z2673,Z5785,(R u91 Z1382 91)⟩⟩,⟨⟨Z183,(R u98 Z1860 98),(R u57 (R u27 Z3015 27) 57),(R (R Z7276 u44 44) u108 108)⟩,⟨Z668,Z2276,Z3319,Z668⟩,⟨(R u91 Z967 91),Z2481,Z4542,(R u91 Z967 91)⟩,⟨(R u91 Z1429 91),(R (R Z2803 u86 86) u102 102),(R Z6100 u6 6),(R u91 Z1429 91)⟩⟩,⟨⟨(R Z326 u5 5),(R u37 Z1969 37),(R u121 Z3149 121),(R (R (R Z7669 u24 24) u44 44) u108 108)⟩,⟨Z711,(R Z2350 u38 38),Z3441,Z711⟩,⟨(R Z1041 u82 82),(R u98 Z2573 98),(R (R Z4858 u8 8) u72 72),(R Z1041 u82 82)⟩,⟨(R u27 Z1560 27),Z2855,(R Z6899 u6 6),(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u98 Z1754 98),Z2901,(R (R Z6978 u6 6) u24 24)⟩,⟨Z509,(R (R Z2035 u8 8) u38 38),Z3259,Z509⟩,⟨Z752,Z2415,Z3665,Z752⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2655,Z5379,(R u57 (R u27 Z1270 27) 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1824,(R u57 Z2949 57),(R Z7026 u6 6)⟩,⟨Z593,(R u98 Z2160 98),Z3279,Z593⟩,⟨Z804,Z2449,Z3823,Z804⟩,⟨(R u91 Z1390 91),Z2696,Z5857,(R u91 Z1390 91)⟩⟩,⟨⟨(R Z192 u72 72),(R u37 Z1885 37),(R u121 (R u91 Z3041 91) 121),(R (R (R Z7336 u24 24) u44 44) u108 108)⟩,⟨Z675,(R u101 Z2304 101),Z3353,Z675⟩,⟨Z989,Z2485,Z4722,Z989⟩,⟨(R Z1495 u85 85),Z2811,Z6712,(R Z1495 u85 85)⟩⟩,⟨⟨(R Z349 u72 72),(R u37 Z1973 37),Z3193,(R (R (R (R Z7715 u30 30) u44 44) u54 54) u108 108)⟩,⟨Z716,Z2361,Z3472,Z716⟩,⟨(R u21 Z1164 21),(R Z2589 u82 82),(R (R Z4885 u8 8) u72 72),(R u21 Z1164 21)⟩,⟨(R u91 Z1590 91),Z2865,(R (R (R Z6910 u6 6) u44 44) u108 108),(R u91 Z1590 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z1628 u24 24) u30 30),Z2888,(R Z6926 u6 6)⟩,⟨(R u65 Z434 65),(R u101 Z1988 101),Z3202,(R (R Z7801 u44 44) u108 108)⟩,⟨Z723,(R Z2376 u102 102),Z3575,Z723⟩,⟨Z1184,Z2623,(R (R Z4899 u8 8) u72 72),Z1184⟩⟩,⟨⟨(R u65 Z66 65),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u121 Z2931 121),(R Z7007 u6 6)⟩,⟨(R u91 Z544 91),(R (R Z2061 u72 72) u102 102),Z3265,(R u91 Z544 91)⟩,⟨Z761,Z2430,Z3696,Z761⟩,⟨(R Z1330 u30 30),Z2661,Z5734,(R Z1330 u30 30)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1847 98),(R u121 Z2976 121),(R Z7036 u6 6)⟩,⟨(R Z613 u108 108),(R Z2193 u44 44),Z3301,(R Z613 u108 108)⟩,⟨(R Z824 u72 72),Z2465,Z3866,(R Z824 u72 72)⟩,⟨(R u91 Z1421 91),(R u101 Z2729 101),(R (R (R Z6073 u6 6) u44 44) u108 108),(R u91 Z1421 91)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R u101 Z1901 101),(R Z3102 u108 108),(R (R Z7468 u44 44) u108 108)⟩,⟨Z702,(R u101 Z2316 101),Z3386,Z702⟩,⟨Z1022,(R u121 Z2519 121),(R (R Z4764 u8 8) u72 72),Z1022⟩,⟨Z1539,Z2830,Z6879,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1647,Z2893,(R Z6938 u6 6)⟩,⟨Z459,(R u101 Z1998 101),Z3219,(R (R Z7822 u44 44) u108 108)⟩,⟨Z733,(R Z2381 u102 102),Z3616,Z733⟩,⟨Z1232,Z2641,(R (R Z4903 u8 8) u72 72),Z1232⟩⟩,⟨⟨(R u1 Z89 1),Z1797,(R u121 Z2937 121),(R (R (R Z7017 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z554 91),(R u121 Z2093 121),Z3270,(R u91 Z554 91)⟩,⟨Z770,Z2434,Z3750,Z770⟩,⟨(R u91 Z1379 91),Z2665,Z5775,(R u91 Z1379 91)⟩⟩,⟨⟨Z165,Z1854,(R u121 Z2981 121),Z7165⟩,⟨(R Z640 u5 5),(R Z2217 u108 108),Z3314,(R Z640 u5 5)⟩,⟨(R u22 (R u18 Z894 18) 22),Z2475,(R (R Z3986 u8 8) u72 72),(R u22 (R u18 Z894 18) 22)⟩,⟨(R u91 Z1426 91),Z2784,(R Z6084 u6 6),(R u91 Z1426 91)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u37 Z1960 37),(R u121 Z3138 121),(R (R Z7473 u44 44) u108 108)⟩,⟨Z706,Z2325,Z3412,Z706⟩,⟨(R Z1037 u82 82),(R Z2537 u97 97),(R (R Z4855 u8 8) u72 72),(R Z1037 u82 82)⟩,⟨(R Z1550 u86 86),Z2845,(R (R (R Z6894 u6 6) u44 44) u108 108),(R Z1550 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1652,Z2898,(R Z6942 u6 6)⟩,⟨Z485,(R Z2032 u38 38),Z3247,Z7845⟩,⟨Z744,Z2404,Z3649,Z744⟩,⟨(R Z1252 u72 72),Z2646,Z5191,(R Z1252 u72 72)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1815 u97 97),(R u121 Z2942 121),(R (R (R Z7021 u6 6) u44 44) u108 108)⟩,⟨Z570,Z2117,Z3274,Z570⟩,⟨Z775,Z2439,Z3792,Z775⟩,⟨(R u91 Z1384 91),Z2676,Z5847,(R u91 Z1384 91)⟩⟩,⟨⟨(R Z188 u72 72),Z1863,(R u121 (R u91 Z3029 91) 121),(R (R Z7277 u44 44) u108 108)⟩,⟨Z669,(R u37 Z2278 37),Z3326,Z669⟩,⟨(R u91 Z971 91),(R Z2482 u108 108),Z4546,(R u91 Z971 91)⟩,⟨(R u91 Z1430 91),(R (R Z2804 u86 86) u102 102),Z6600,(R u91 Z1430 91)⟩⟩,⟨⟨Z346,(R u37 Z1970 37),(R u121 Z3150 121),(R (R (R Z7671 u24 24) u44 44) u108 108)⟩,⟨Z712,(R Z2351 u38 38),Z3443,Z712⟩,⟨(R u22 (R u21 Z1046 21) 22),(R u98 Z2579 98),(R (R Z4869 u8 8) u72 72),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R u27 Z1570 27),Z2856,(R Z6900 u6 6),(R u27 Z1570 27)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u98 Z1758 98),Z2902,(R (R (R (R Z6985 u6 6) u30 30) u44 44) u108 108)⟩,⟨Z510,(R (R Z2037 u8 8) u38 38),Z3260,Z510⟩,⟨Z753,Z2418,Z3689,Z753⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2657,Z5404,(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1825,(R u57 Z2950 57),(R Z7027 u6 6)⟩,⟨Z596,(R u98 Z2161 98),Z3281,Z596⟩,⟨Z809,Z2450,Z3824,Z809⟩,⟨(R u91 Z1391 91),Z2698,Z5865,(R u91 Z1391 91)⟩⟩,⟨⟨(R Z193 u72 72),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z3075 u44 44),(R (R Z7378 u44 44) u108 108)⟩,⟨Z678,(R u101 Z2307 101),Z3359,Z678⟩,⟨(R u18 Z992 18),(R Z2486 u108 108),(R (R Z4733 u8 8) u72 72),(R u18 Z992 18)⟩,⟨(R Z1499 u85 85),Z2813,(R (R Z6719 u6 6) u24 24),(R Z1499 u85 85)⟩⟩,⟨⟨(R Z350 u72 72),(R u37 Z1974 37),Z3198,(R (R (R Z7717 u30 30) u44 44) u108 108)⟩,⟨Z717,Z2367,Z3489,Z717⟩,⟨Z1167,Z2594,(R (R Z4886 u8 8) u72 72),Z1167⟩,⟨(R u91 Z1591 91),Z2867,(R Z6911 u6 6),(R u91 Z1591 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11985 ok11985)
