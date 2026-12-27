import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16868 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 9150620974244193681436) (lf 548883) (lf 548883)) (node (lf 105015240155279) (lf 8560081971703559094304) (lf 105015240155279) (lf 105015240155279)) (lf 139103053766869) (lf 1157564758855778496)) (node (node (lf 99516071190675) (lf 9298185957018279116896) (lf 99516071190675) (lf 99516071190675)) (lf 1414197357364863002) (lf 134706081079461) (lf 3440993)) (node (node (lf 720662262378037388) (lf 140748226822176) (lf 720662262378037388) (lf 720662262378037388)) (lf 7896134315035445444742) (lf 139104127639781) (lf 878307491728326696)) (node (node (lf 8412490009117514285188) (lf 87970325725196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14295916693) (lf 16980599003) (lf 7379409283991684235292))) (node (node (node (lf 4630683653) (lf 139648580960286) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 8781532981377116962864) (lf 4362477609) (lf 4362477609)) (lf 105785658228184424664121374) (lf 3375413)) (node (node (lf 10671562903) (lf 90169349013516) (lf 10671562903) (lf 10671562903)) (lf 12953575583) (lf 128108608413863) (lf 3375481)) (node (node (lf 122606218076303) (lf 130853695766576) (lf 122606218076303) (lf 122606218076303)) (lf 1695939) (lf 1144045712696983726) (lf 954870335466537012)) (node (node (lf 8486285992611741450374) (lf 8560172032700990390284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 999917328870719638) (lf 141304224719069) (lf 9297915703657241051164))) (node (node (node (lf 122891) (lf 136350985551916) (lf 122891) (lf 122891)) (lf 134152768102548) (lf 8657838173) (lf 3547567)) (node (node (lf 828750302635278484) (lf 120955809267726) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288670369) (lf 57731139051561) (lf 3408255)) (node (node (lf 6510092321) (lf 140750642741316) (lf 6510092321) (lf 6510092321)) (lf 7315496973) (lf 8121131093) (lf 1116999922857476160)) (node (node (lf 1044936280432255142) (lf 6493974567954688507918) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 16711950489) (lf 1153061709118554334) (lf 102265050841116))) (node (node (node (lf 3288457229) (lf 136352327729216) (lf 3288457229) (lf 3288457229)) (lf 4362543129) (lf 8634112179769926238370) (lf 3244369)) (node (node (lf 51129237069845) (lf 96767358402586) (lf 51129237069845) (lf 51129237069845)) (lf 55531042054213) (lf 7449976939) (lf 878300893853155356)) (node (node (lf 1351717) (lf 129757942218856) (lf 1351717) (lf 1351717)) (lf 1513262256589733960) (lf 16443416757) (lf 15033983072)) (node (node (lf 11879686285) (lf 8117360107336654782484) (lf 11879686285) (lf 11879686285)) (lf 16846151899) (lf 14167680482238421467232) (lf 9298113862040845713436)))) (node (node (node (node (lf 1597573) (lf 9298275991627431346204) (lf 1597573) (lf 1597573)) (node (lf 12819226767) (lf 8560172043696106668064) (lf 12819226767) (lf 12819226767)) (lf 1135030266232520916) (lf 3383707)) (node (node (lf 117110136316053) (lf 9298276029010826690656) (lf 117110136316053) (lf 117110136316053)) (lf 1564735) (lf 9003074085041039229092) (lf 3178861)) (node (node (lf 990879889489035404) (lf 120957285662756) (lf 990879889489035404) (lf 990879889489035404)) (lf 1646665) (lf 138554371817644) (lf 1008913530189774888)) (node (node (lf 3154452519) (lf 96766418878476) (lf 3154452519) (lf 3154452519)) (lf 16443416773) (lf 17114816699) (lf 8412426952121298173980))) (node (node (node (lf 13221601413) (lf 8265096200508301541416) (lf 13221601413) (lf 13221601413)) (node (lf 106114751766697) (lf 127556503011396) (lf 106114751766697) (lf 106114751766697)) (lf 9371954918371161194702) (lf 3359031)) (node (node (lf 14429642899) (lf 108861046964236) (lf 14429642899) (lf 14429642899)) (lf 17114325179) (lf 1044962122311188646) (lf 3473785)) (node (node (lf 8191075032088930599054) (lf 1802332) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1925315) (lf 9372022478413690945710) (lf 1144021519816441908)) (node (node (lf 10920940896786378440740) (lf 8191345237617185357836) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 15101255881) (lf 1153060609606975708) (lf 7379481341585722294300))) (node (node (node (lf 94568470126724) (lf 123157382692916) (lf 94568470126724) (lf 94568470126724)) (lf 1396149973103722518) (lf 15101321437) (lf 3260741)) (node (node (lf 102815008792731) (lf 87970862596116) (lf 102815008792731) (lf 102815008792731)) (lf 869299194036617376) (lf 136904835915977) (lf 878288798956634136)) (node (node (lf 106113677893785) (lf 129755660517446) (lf 106113677893785) (lf 106113677893785)) (lf 909391) (lf 8389566517) (lf 1117002671837872200)) (node (node (lf 15772016813) (lf 7305703364793423233038) (lf 15772016813) (lf 15772016813)) (lf 1117010369560772760) (lf 1148555359906676926) (lf 7822320292945868685340))) (node (node (node (lf 270349) (lf 125357748158536) (lf 270349) (lf 270349)) (lf 8120639513) (lf 59930430971941) (lf 3424599)) (node (node (lf 51129505521677) (lf 120956614574106) (lf 51129505521677) (lf 51129505521677)) (lf 954873085387358340) (lf 16040943843) (lf 1035935127148740636)) (node (node (lf 99517145063587) (lf 78074720927756) (lf 99517145063587) (lf 99517145063587)) (lf 14698586323) (lf 1693419988130267192) (lf 1135032463510175844)) (node (node (lf 15906218125) (lf 8117450179329202356244) (lf 15906218125) (lf 15906218125)) (lf 9224371956933029675162) (lf 141304359002305) (lf 9371909845535072895004)))) (node (node (node (node (lf 1335443) (lf 7895981169550786134046) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 8781650066171335786528) (lf 131404458745999) (lf 131404458745999)) (lf 1135030266232471708) (lf 3375385)) (node (node (lf 7822230220957885309074) (lf 139653278580836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8523358271) (lf 9003074085041038983332) (lf 3162479)) (node (node (lf 86441664369572614550765582) (lf 140748495257636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1477237857281687620) (lf 69826438291503) (lf 878300894926897196)) (node (node (lf 11745435815) (lf 8781442889593360089100) (lf 11745435815) (lf 11745435815)) (lf 9003002017000365523092) (lf 70926889492573) (lf 9371657643955939688476))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (node (lf 105564995961000) (lf 8560280149878373056580) (lf 105564995961000) (lf 105564995961000)) (lf 9371954918370892693662) (lf 3391803)) (node (node (lf 10330428900450345598996) (lf 129751768203276) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1581121) (lf 66527500755045) (lf 3219847)) (node (node (lf 1318945) (lf 1949806) (lf 1318945) (lf 1318945)) (lf 761933) (lf 2007267) (lf 13087752250)) (node (node (lf 128104984289447) (lf 8560289126291302236172) (lf 128104984289447) (lf 128104984289447)) (lf 14430052505) (lf 2089087) (lf 8412499009715336232988))) (node (node (node (lf 94568470126724) (lf 8486457139288823463994) (lf 94568470126724) (lf 94568470126724)) (lf 1564839) (lf 17248821469) (lf 3490121)) (node (node (lf 981871590655615122) (lf 108861583835156) (lf 981871590655615122) (lf 981871590655615122)) (lf 1153027619828400288) (lf 136904835899561) (lf 878304192119652376)) (node (node (lf 1008911880453079196) (lf 127558113624156) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7449862223) (lf 16980582645) (lf 14228676692)) (node (node (lf 128655344107682) (lf 8191237152325639897102) (lf 128655344107682) (lf 128655344107682)) (lf 6376104027) (lf 70927023841345) (lf 109961632350236))) (node (node (node (lf 10403094675) (lf 8412724220483030745172) (lf 10403094675) (lf 10403094675)) (lf 16711622837) (lf 128108474425541) (lf 3244381)) (node (node (lf 121506840682651) (lf 96767761055776) (lf 121506840682651) (lf 121506840682651)) (lf 1630279) (lf 2056427) (lf 878294296917508126)) (node (node (lf 125905692598437) (lf 6493920523659648335884) (lf 125905692598437) (lf 125905692598437)) (lf 8043744303020015894674) (lf 16712016057) (lf 16913031292)) (node (node (lf 130303739076749) (lf 9445723839029763080212) (lf 130303739076749) (lf 130303739076749)) (lf 53332555767837) (lf 141304224751841) (lf 9298167905236374257692)))) (node (node (node (node (lf 1089541) (lf 8265096195010743402526) (lf 1089541) (lf 1089541)) (node (lf 4362477615) (lf 107763145932836) (lf 4362477615) (lf 4362477615)) (lf 69825498701855) (lf 3162395)) (node (node (lf 1237015) (lf 78074720927756) (lf 1237015) (lf 1237015)) (lf 8523341871) (lf 131407277777123) (lf 3309935)) (node (node (lf 122606352326807) (lf 120958090969136) (lf 122606352326807) (lf 122606352326807)) (lf 15638012101) (lf 140203773452495) (lf 900827139535339566)) (node (node (lf 15503515811) (lf 127552744914956) (lf 15503515811) (lf 15503515811)) (lf 14967038163) (lf 141304224768237) (lf 8412471988117571960860))) (node (node (node (lf 13355901063) (lf 8265105209906579554348) (lf 13355901063) (lf 13355901063)) (node (lf 11363716797751741415444) (lf 8707908158857985982556) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 70925010329693) (lf 3375425)) (node (node (lf 88520954929301) (lf 96766553096206) (lf 88520954929301) (lf 88520954929301)) (lf 96718788228421268019740704) (lf 66527500754985) (lf 3441021)) (node (node (lf 4362346525) (lf 122058944790596) (lf 4362346525) (lf 4362346525)) (lf 7315497029) (lf 137455329886418) (lf 963877535526600768)) (node (node (lf 828759099802173604) (lf 9445804899425009385484) (lf 828759099802173604) (lf 828759099802173604)) (lf 15101239449) (lf 141304358985951) (lf 9371729701549977747484))) (node (node (node (lf 113261375774854) (lf 123157785346106) (lf 113261375774854) (lf 113261375774854)) (lf 3825639465) (lf 1153045214564941984) (lf 3293515)) (node (node (lf 1286173) (lf 129752305074196) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 1117020816129425576) (lf 13087473688)) (node (node (lf 1351843) (lf 127558247841886) (lf 1351843) (lf 1351843)) (lf 16040845519) (lf 16980549845) (lf 1144031966183538774)) (node (node (lf 59926672416805) (lf 7231817312605183361044) (lf 59926672416805) (lf 59926672416805)) (lf 14832853203) (lf 70926889590881) (lf 8265096193911231774748))) (node (node (node (lf 945840594210685075) (lf 138552693194836) (lf 945840594210685075) (lf 945840594210685075)) (lf 12416524441) (lf 134706081112293) (lf 3211615)) (node (node (lf 88521223348365) (lf 122056528871456) (lf 88521223348365) (lf 88521223348365)) (lf 127008023060679) (lf 13429788191944845590572) (lf 1026927928028200990)) (node (node (lf 125906229502117) (lf 8559955859918876213260) (lf 125906229502117) (lf 125906229502117)) (lf 12544308438262509879316) (lf 8389615675) (lf 9150395792063801491480)) (node (node (lf 12819243183) (lf 127553684439066) (lf 12819243183) (lf 12819243183)) (lf 105180088500219139439820828) (lf 1157564759124410592) (lf 9150611967044938924060))))) (node (node (node (node (node (lf 1106053) (lf 136349911810076) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 8781442900588476366880) (lf 131403519221903) (lf 131403519221903)) (lf 139103322218709) (lf 1157563659344150720)) (node (node (lf 99516339658901) (lf 136354475212896) (lf 99516339658901) (lf 99516339658901)) (lf 16845889723) (lf 130307497435301) (lf 3514795)) (node (node (lf 990879889489084564) (lf 1343524) (lf 990879889489084564) (lf 990879889489084564)) (lf 8486430125394151096454) (lf 139104127590573) (lf 900827139132686376)) (node (node (lf 8412526037914533249156) (lf 8191075021639542636556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14832804037) (lf 16980598971) (lf 7822131141761518780444))) (node (node (node (lf 4630814725) (lf 7822257249148155150376) (lf 4630814725) (lf 4630814725)) (node (lf 97318524526761) (lf 8781713125362212110384) (lf 97318524526761) (lf 97318524526761)) (lf 123710025097375) (lf 3391797)) (node (node (lf 10268893319) (lf 96766418878476) (lf 10268893319) (lf 10268893319)) (lf 17114341567) (lf 131407143297191) (lf 3408249)) (node (node (lf 122606218043535) (lf 140749300564016) (lf 122606218043535) (lf 122606218043535)) (lf 1794255) (lf 1076488969238724782) (lf 1026927929504596020)) (node (node (lf 57727649128485) (lf 8191246158425383026700) (lf 57727649128485) (lf 57727649128485)) (lf 15101255893) (lf 141304224653533) (lf 94568469331996))) (node (node (node (lf 221195) (lf 139649520484396) (lf 221195) (lf 221195)) (lf 466983) (lf 6510321697) (lf 3178821)) (node (node (lf 1269787) (lf 122055320911886) (lf 1269787) (lf 1269787)) (lf 141300197695665) (lf 66527500509225) (lf 3441023)) (node (node (lf 106113677910173) (lf 120959567364166) (lf 106113677910173) (lf 106113677910173)) (lf 1695823) (lf 8121131061) (lf 1135014321366990912)) (node (node (lf 1044936280432255140) (lf 87970459942926) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 16711753881) (lf 1153061709118554302) (lf 9150422815860589019164))) (node (node (node (lf 122893) (lf 139650862661696) (lf 122893) (lf 122893)) (lf 8120705081) (lf 1876069) (lf 3293521)) (node (node (lf 51129237069837) (lf 1261594) (lf 51129237069837) (lf 51129237069837)) (lf 97926090784102505085681668) (lf 16040960235) (lf 878307490923020316)) (node (node (lf 29140078370853) (lf 130857453863016) (lf 29140078370853) (lf 29140078370853)) (lf 1728595) (lf 1693423836756607080) (lf 1117015865977405536)) (node (node (lf 15906250925) (lf 107762072190996) (lf 15906250925) (lf 15906250925)) (lf 14967070875) (lf 14167680482238421270592) (lf 8265105201110486532124)))) (node (node (node (node (lf 1204359) (lf 9372062967922403770396) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 8191345248612301635616) (lf 16040583343) (lf 16040583343)) (lf 1008927827197329564) (lf 3178765)) (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (lf 4362592315) (lf 8707908163813707907236) (lf 3195245)) (node (node (lf 1302559) (lf 122056797306916) (lf 1302559) (lf 1302559)) (lf 4899528773) (lf 1135037413930598572) (lf 13087604776)) (node (node (lf 6912548903) (lf 7231916387398939181068) (lf 6912548903) (lf 6912548903)) (lf 14295802005) (lf 16846119099) (lf 86871887822876))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (node (lf 864788446912544936) (lf 140750642741316) (lf 864788446912544936) (lf 864788446912544936)) (lf 8265145767599913156766) (lf 3506487)) (node (node (lf 10671546503) (lf 120955675049996) (lf 10671546503) (lf 10671546503)) (lf 12819226783) (lf 1071984270166769830) (lf 3506553)) (node (node (lf 8191210140627843104918) (lf 1818718) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1925339) (lf 958547) (lf 878307492936286266)) (node (node (lf 10920940896786848227366) (lf 8560280119092047478796) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 16711950551) (lf 1153060609606910172) (lf 7822203199355556839452))) (node (node (node (lf 10470137988) (lf 109963645616186) (lf 10470137988) (lf 10470137988)) (lf 1564857) (lf 17248821471) (lf 3293509)) (node (node (lf 102815008776339) (lf 96766955749396) (lf 102815008776339) (lf 102815008776339)) (lf 1153027620231119024) (lf 136904835915945) (lf 878294296514854936)) (node (node (lf 123708011454621) (lf 130855172161606) (lf 123708011454621) (lf 123708011454621)) (lf 647183) (lf 7852564565) (lf 1135017070347386952)) (node (node (lf 102266259734690) (lf 8117360104038119899150) (lf 102266259734690) (lf 102266259734690)) (lf 1117015867253129368) (lf 2105473) (lf 7896107269240841109532))) (node (node (node (lf 401421) (lf 126457259802696) (lf 401421) (lf 401421)) (lf 12953526453) (lf 64328745918533) (lf 3490135)) (node (node (lf 51129237020685) (lf 122056126218266) (lf 51129237020685) (lf 51129237020685)) (lf 1026930679425286276) (lf 16846282987) (lf 13087506460)) (node (node (lf 99517413499043) (lf 7305550241306580729868) (lf 99517413499043) (lf 99517413499043)) (lf 14698602707) (lf 1693423836756508728) (lf 15436636262)) (node (node (lf 97318390243469) (lf 8560172037099036901396) (lf 97318390243469) (lf 97318390243469)) (lf 1810525) (lf 141304358969569) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597587) (lf 8264916051025648255006) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 9445732852826087604256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1826911) (lf 3424537)) (node (node (lf 7822230218758660702340) (lf 136354877866086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228341807) (lf 1892455) (lf 3211631)) (node (node (lf 88521357615247) (lf 1441840) (lf 88521357615247) (lf 88521357615247)) (lf 13490512069) (lf 13503516619794991923246) (lf 954870334929666092)) (node (node (lf 11342766215) (lf 107761535320076) (lf 11342766215) (lf 11342766215)) (lf 1761367) (lf 14020102025499227619436) (lf 6420223628153316507676))) (node (node (node (lf 10134610055) (lf 136350717116456) (lf 10134610055) (lf 10134610055)) (node (lf 105564995944616) (lf 9445732872617296904260) (lf 105564995944616) (lf 105564995944616)) (lf 9371950412022486253726) (lf 3440955)) (node (node (lf 1261038683667218452) (lf 130851279847436) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 11806208975238511067168) (lf 57731273498697) (lf 3375485)) (node (node (lf 4362346527) (lf 2097280) (lf 4362346527) (lf 4362346527)) (lf 893005) (lf 2007251) (lf 1116999922454822970)) (node (node (lf 101716705222821) (lf 8781650055176219508748) (lf 101716705222821) (lf 101716705222821)) (lf 16711868569) (lf 70927023726687) (lf 95667980976156))) (node (node (node (lf 3154370575) (lf 116560715481146) (lf 3154370575) (lf 3154370575)) (lf 1564823) (lf 15101304993) (lf 3162443)) (node (node (lf 981886983952629915) (lf 120956211920916) (lf 981886983952629915) (lf 981886983952629915)) (lf 565315) (lf 128108474212521) (lf 878307490654584856)) (node (node (lf 1008911880453079192) (lf 129757136912476) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 14966972615) (lf 16712114405) (lf 1144030866671910996)) (node (node (lf 128655344124066) (lf 8191246159524894654478) (lf 128655344124066) (lf 128655344124066)) (lf 6241869851) (lf 70927023808609) (lf 9150485866255372320796))) (node (node (node (lf 14161191059) (lf 9150593983432754987092) (lf 14161191059) (lf 14161191059)) (lf 12953526441) (lf 128108474425509) (lf 3277149)) (node (node (lf 86322065875085) (lf 1310752) (lf 86322065875085) (lf 86322065875085)) (lf 56630687899719) (lf 1941613) (lf 878297595452440606)) (node (node (lf 125906229469349) (lf 81373255860236) (lf 125906229469349) (lf 125906229469349)) (lf 1744981) (lf 1153058410180968632) (lf 17047249022)) (node (node (lf 1062946280693858444) (lf 9445732846229017837588) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 68725987057693) (lf 141304224751809) (lf 9371954881531346681884)))) (node (node (node (node (lf 1409392645) (lf 9150539910550412492830) (lf 1409392645) (lf 1409392645)) (node (lf 35737416605737) (lf 129753378816036) (lf 35737416605737) (lf 35737416605737)) (lf 69825364418591) (lf 3326235)) (node (node (lf 2080579607) (lf 81373255860236) (lf 2080579607) (lf 2080579607)) (lf 8523341855) (lf 128108608643271) (lf 3482023)) (node (node (lf 105014166282383) (lf 122057602613296) (lf 105014166282383) (lf 105014166282383)) (lf 127556839325892) (lf 140203773452463) (lf 1008913530592428078)) (node (node (lf 11745419399) (lf 130851279847436) (lf 11745419399) (lf 11745419399)) (lf 14430134471) (lf 141304224768221) (lf 8486258964412544385052))) (node (node (node (lf 13356032135) (lf 9371909854331165917228) (lf 13356032135) (lf 13356032135)) (lf 134702322458773) (lf 53332690051105) (lf 3408193)) (node (node (lf 10805780631) (lf 1163278) (lf 10805780631) (lf 10805780631)) (lf 106115691323553) (lf 57731273269289) (lf 3539325)) (node (node (lf 6509830173) (lf 127556503011396) (lf 6509830173) (lf 6509830173)) (lf 5167947789) (lf 2007157) (lf 1008913531800387648)) (node (node (lf 8560118009301034123428) (lf 81373390077966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16711852233) (lf 141304358887647) (lf 7379508363183486566428))) (node (node (node (lf 113261375897743) (lf 136351925076026) (lf 113261375897743) (lf 113261375897743)) (lf 3825639449) (lf 6913040483) (lf 3342667)) (node (node (lf 18143888236557) (lf 130851816718356) (lf 18143888236557) (lf 18143888236557)) (lf 1728707) (lf 1117020816129196200) (lf 1144021517937393688)) (node (node (lf 15235063971) (lf 129757271130206) (lf 15235063971) (lf 15235063971)) (lf 14966972559) (lf 16980549813) (lf 1026943873429831776)) (node (node (lf 59926672416781) (lf 87970862596116) (lf 59926672416781) (lf 59926672416781)) (lf 16846135515) (lf 70926889590849) (lf 8412670146501176623132))) (node (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 16711622825) (lf 130307766132901) (lf 3277151)) (node (node (lf 121506840682645) (lf 127554087092256) (lf 121506840682645) (lf 121506840682645)) (lf 127007083520135) (lf 13429720636300764741676) (lf 13087522846)) (node (node (lf 125906229436549) (lf 9445399575458545303564) (lf 125906229436549) (lf 125906229436549)) (lf 12544308438262509764628) (lf 8523833403) (lf 123155503644696)) (node (node (lf 11879702671) (lf 8117450182627737239578) (lf 11879702671) (lf 11879702671)) (lf 105181121531399715726917660) (lf 1157564759124410560) (lf 9298185919634883772444))))) (node (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (node (lf 11745419407) (lf 120957017227296) (lf 11745419407) (lf 11745419407)) (lf 139103322218653) (lf 3514795)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 16845856923) (lf 134705543946405) (lf 3359079)) (node (node (lf 990879889489084556) (lf 107763145932836) (lf 990879889489084556) (lf 990879889489084556)) (lf 8486466154191170060422) (lf 138554371817700) (lf 954870334661230632)) (node (node (lf 8412526040113757855876) (lf 8560009903114404757516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16443482325) (lf 17114816747) (lf 7895918118056491204636))) (node (node (node (lf 10000375941) (lf 102265856147496) (lf 10000375941) (lf 10000375941)) (node (lf 106114751783085) (lf 108864805060676) (lf 106114751783085) (lf 106114751783085)) (lf 140202833862815) (lf 3424565)) (node (node (lf 14429659287) (lf 1146892) (lf 14429659287) (lf 14429659287)) (lf 12819325103) (lf 1071984270166999238) (lf 3424633)) (node (node (lf 122608365592719) (lf 1605700) (lf 122608365592719) (lf 122608365592719)) (lf 1925327) (lf 1144045712696787118) (lf 13087703092)) (node (node (lf 89464347826477860678582308) (lf 8560181039900245147660) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 16711868629) (lf 139104664527069) (lf 9150359765465805717532))) (node (node (node (lf 3020136461) (lf 139649654702126) (lf 3020136461) (lf 3020136461)) (lf 466967) (lf 8657838113) (lf 3195205)) (node (node (lf 32437673631771) (lf 127552879132686) (lf 32437673631771) (lf 32437673631771)) (lf 141300197695649) (lf 136904835916005) (lf 3309953)) (node (node (lf 106113677910169) (lf 122059079008326) (lf 106113677910169) (lf 106113677910169)) (lf 647239) (lf 8389566565) (lf 1144021520621748288)) (node (node (lf 11745468579) (lf 8560009904213916385294) (lf 11745468579) (lf 11745468579)) (lf 1117015867253227720) (lf 1153061709118423230) (lf 9371783744745506291740))) (node (node (node (lf 270351) (lf 116561655005256) (lf 270351) (lf 270351)) (lf 3825541145) (lf 55531981545509) (lf 3391829)) (node (node (lf 18143888187405) (lf 107762474844186) (lf 18143888187405) (lf 18143888187405)) (lf 97926681079912863791333380) (lf 16846266603) (lf 900827138327379996)) (node (node (lf 55528894308389) (lf 140753058660456) (lf 55528894308389) (lf 55528894308389)) (lf 5839167571) (lf 13872528070710125199416) (lf 1144037463741677664)) (node (node (lf 11611185293) (lf 120956211920916) (lf 11611185293) (lf 11611185293)) (lf 14698569883) (lf 141304359002361) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 9372080982320913285148) (lf 1335431) (lf 1335431)) (node (lf 16040452239) (lf 8560280130087163756576) (lf 16040452239) (lf 16040452239)) (lf 1135030266232520860) (lf 3293453)) (node (node (lf 6641530511650192507012) (lf 136354743648356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362592303) (lf 9003056068993060733092) (lf 3244397)) (node (node (lf 52228882915351) (lf 127554355527716) (lf 52228882915351) (lf 52228882915351)) (lf 7047028807) (lf 138554371768492) (lf 1116999921246863400)) (node (node (lf 6912598055) (lf 7305703363693911605260) (lf 6912598055) (lf 6912598055)) (lf 121510330671253) (lf 9372081034554964132026) (lf 9150296715071022415900))) (node (node (node (lf 13221666949) (lf 9298167911833444024360) (lf 13221666949) (lf 13221666949)) (node (lf 97318457409704) (lf 127558113624156) (lf 97318457409704) (lf 97318457409704)) (lf 9371954918371161194654) (lf 3522871)) (node (node (lf 14429708439) (lf 122055186694156) (lf 14429708439) (lf 14429708439)) (lf 17114325167) (lf 1071983720075411622) (lf 3539321)) (node (node (lf 8191210140627843104910) (lf 1900648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 128657491869890) (lf 1666398940121808978) (lf 954870335869190202)) (node (node (lf 10920940896786848227364) (lf 8781641047976964751372) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 15101255833) (lf 1139548161054703836) (lf 7895990175650529263644))) (node (node (node (lf 11543879812) (lf 8265096210403906191418) (lf 11543879812) (lf 11543879812)) (lf 1515687) (lf 15101321377) (lf 3342661)) (node (node (lf 120409073901723) (lf 1212436) (lf 120409073901723) (lf 120409073901723)) (lf 1153027620231119008) (lf 128108608430249) (lf 878296495538143256)) (node (node (lf 123708011454617) (lf 140750776959046) (lf 123708011454617) (lf 123708011454617)) (lf 6375989319) (lf 7852564533) (lf 1008922877850550356)) (node (node (lf 128654538801314) (lf 8560081961807954444302) (lf 128654538801314) (lf 128654538801314)) (lf 1117015867118911640) (lf 70927023841401) (lf 8265042150715703230492))) (node (node (node (lf 401441) (lf 136352864600136) (lf 401441) (lf 401441)) (lf 12416622761) (lf 59930162274341) (lf 3178845)) (node (node (lf 88521223397525) (lf 129752707727386) (lf 88521223397525) (lf 88521223397525)) (lf 8412670170696942895236) (lf 1958123) (lf 1116999920441557020)) (node (node (lf 125906229436579) (lf 8117206980551277395980) (lf 125906229436579) (lf 125906229436579)) (lf 14430134419) (lf 17249018101) (lf 1117019164512288870)) (node (node (lf 130304007577765) (lf 8191345242015231868948) (lf 130304007577765) (lf 130304007577765)) (lf 51133398294557) (lf 141304358969537) (lf 123155772080156)))) (node (node (node (node (lf 1597603) (lf 9371720695450234617886) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 9445804910420125663264) (lf 1450033) (lf 1450033)) (lf 69825498701911) (lf 3473689)) (node (node (lf 7822230220957683957892) (lf 139654620758136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228341791) (lf 61029942616135) (lf 3260783)) (node (node (lf 122606352326811) (lf 107763951239216) (lf 122606352326811) (lf 122606352326811)) (lf 128106595147973) (lf 13503584176538449985582) (lf 13087637548)) (node (node (lf 15503532199) (lf 108861046964236) (lf 15503532199) (lf 15503532199)) (lf 1540282755446358038) (lf 14020102025499227619420) (lf 7822176177757792567324))) (node (node (node (lf 11208351879) (lf 109962706092076) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460663054372) (lf 8781650087062056714310) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 1843297) (lf 3522875)) (node (node (lf 1261038684137005078) (lf 81373390077966) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 11806492703664705568816) (lf 57731273498665) (lf 3391869)) (node (node (lf 6509830175) (lf 108864805060676) (lf 6509830175) (lf 6509830175)) (lf 630797) (lf 2056419) (lf 1144021520219095098)) (node (node (lf 128104984289445) (lf 9445732841830971326476) (lf 128104984289445) (lf 128104984289445)) (lf 15101239497) (lf 14093889002893577404478) (lf 9150368772665060474908))) (node (node (node (lf 95668115988614) (lf 9150539925943575281722) (lf 95668115988614) (lf 95668115988614)) (lf 104465954029718) (lf 141302345474209) (lf 3195211)) (node (node (lf 981886983818403986) (lf 122055723565076) (lf 981886983818403986) (lf 981886983818403986)) (lf 581699) (lf 136904835670185) (lf 963877532842246168)) (node (node (lf 1008911880453062808) (lf 130856648556636) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 16040714439) (lf 16712114357) (lf 14362894422)) (node (node (lf 1417261) (lf 8707863079980758712334) (lf 1417261) (lf 1417261)) (lf 6376087579) (lf 70927023808577) (lf 9298059818845317169180))) (node (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 12953526425) (lf 130307497681061) (lf 3342685)) (node (node (lf 121506572230805) (lf 107762877497376) (lf 121506572230805) (lf 121506572230805)) (lf 98531217785703672605851654) (lf 68726792429613) (lf 878307491057238046)) (node (node (lf 125905424130181) (lf 7231790286609372577804) (lf 125905424130181) (lf 125905424130181)) (lf 51132995510293) (lf 2056315) (lf 1144050657881211000)) (node (node (lf 1433647) (lf 87971265249306) (lf 1433647) (lf 1433647)) (lf 68725718556701) (lf 141304224555201) (lf 8486529180390187106332)))) (node (node (node (node (lf 2483134469) (lf 125354929586206) (lf 2483134469) (lf 2483134469)) (node (lf 3288703017) (lf 107763951239216) (lf 3288703017) (lf 3288703017)) (lf 105785658228184424664186958) (lf 3359007)) (node (node (lf 5838675991) (lf 84671790792716) (lf 5838675991) (lf 5838675991)) (lf 12953575611) (lf 131407277777095) (lf 3359091)) (node (node (lf 122606352326799) (lf 127555160834096) (lf 122606352326799) (lf 122606352326799)) (lf 876621) (lf 140203773255855) (lf 13087653934)) (node (node (lf 15503581351) (lf 8117450174931155845132) (lf 15503581351) (lf 15503581351)) (lf 14967038151) (lf 139105067180253) (lf 92369446043676))) (node (node (node (lf 891803995751956615) (lf 123156845821996) (lf 891803995751956615) (lf 891803995751956615)) (lf 101167217803412) (lf 8657838175) (lf 3440961)) (node (node (lf 10805780629) (lf 107761669537806) (lf 10805780629) (lf 10805780629)) (lf 141300197744817) (lf 66527500738633) (lf 3359103)) (node (node (lf 4362346521) (lf 129755526299716) (lf 4362346521) (lf 4362346521)) (lf 7315628109) (lf 8389599349) (lf 1026927930309902400)) (node (node (lf 1044931881915957412) (lf 8117234003248553295886) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 16711950537) (lf 141304358887615) (lf 8264979100320919928860))) (node (node (node (lf 927837191354310790) (lf 109964048269376) (lf 927837191354310790) (lf 927837191354310790)) (lf 8120639541) (lf 15504023779) (lf 3178833)) (node (node (lf 51129505521691) (lf 87971265249306) (lf 51129505521691) (lf 51129505521691)) (lf 1859779) (lf 1117020815994978472) (lf 878294296783290396)) (node (node (lf 1368227) (lf 130856782774366) (lf 1368227) (lf 1368227)) (lf 16040714383) (lf 16443547861) (lf 15033171979)) (node (node (lf 59926403915789) (lf 8117288049742616723476) (lf 59926403915789) (lf 59926403915789)) (lf 14832853147) (lf 70926889394241) (lf 116558702215196))) (node (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 172631513350203) (lf 134705812644037) (lf 3293535)) (node (node (lf 121506840682637) (lf 129753110380576) (lf 121506840682637) (lf 121506840682637)) (lf 127008023109831) (lf 13429788191944845393964) (lf 1116999920575774750)) (node (node (lf 6641602578041397330052) (lf 84671790792716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14832804051) (lf 17114833147) (lf 6420178592157042720796)) (node (node (lf 16040468655) (lf 7231916398394055458848) (lf 16040468655) (lf 16040468655)) (lf 105181121517887267174711324) (lf 9482770506747171569856) (lf 9371972895929856196636))))) (node (node (node (node (node (lf 1335429) (lf 139648446742556) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 127554087092256) (lf 16040452263) (lf 16040452263)) (lf 139103053717661) (lf 3547567)) (node (node (lf 99516071190661) (lf 139653010145376) (lf 99516071190661) (lf 99516071190661)) (lf 137451705688218) (lf 9003074085041039229124) (lf 3424615)) (node (node (lf 990878240020267148) (lf 108862657576996) (lf 990878240020267148) (lf 990878240020267148)) (lf 8486466157489704943750) (lf 130307833233580) (lf 963877533915988008)) (node (node (lf 1368103) (lf 90169349013516) (lf 1368103) (lf 1368103)) (lf 14832803989) (lf 17114816731) (lf 8264852999531353325596))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783081) (lf 120959433146436) (lf 106114751783081) (lf 106114751783081)) (lf 140202699579551) (lf 3473717)) (node (node (lf 10671546515) (lf 107761535320076) (lf 10671546515) (lf 10671546515)) (lf 12819325087) (lf 1071984270166999206) (lf 3449251)) (node (node (lf 7010483411371519295630) (lf 1622086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1794243) (lf 1144045712428351662) (lf 1116999922052169780)) (node (node (lf 10920940892388331929636) (lf 9445624755439914237964) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14430150809) (lf 1153060609606975724) (lf 6862972507520915324956))) (node (node (node (lf 81000834017453136196747268) (lf 109963242962996) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 516135) (lf 12987084341976450695200) (lf 3227973)) (node (node (lf 85232590831888008332066826) (lf 129751902421006) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 141300197630113) (lf 128108608659625) (lf 878287699444989976)) (node (node (lf 123708011454623) (lf 127556637229126) (lf 123708011454623) (lf 123708011454623)) (lf 778319) (lf 8389566549) (lf 13423370312)) (node (node (lf 12550791341) (lf 8191093037137563779086) (lf 12550791341) (lf 12550791341)) (lf 1117015867253227672) (lf 1153061708313116862) (lf 105563585773596))) (node (node (node (lf 401423) (lf 123158724870216) (lf 401423) (lf 401423)) (lf 8120639529) (lf 59930430971973) (lf 3359063)) (node (node (lf 51129505521685) (lf 108861986488346) (lf 51129505521685) (lf 51129505521685)) (lf 97926681115943859833552900) (lf 1941739) (lf 954870333855924252)) (node (node (lf 55528894341157) (lf 130857722298476) (lf 55528894341157) (lf 55528894341157)) (lf 14430150867) (lf 1693423836756607032) (lf 15302418532)) (node (node (lf 15906218149) (lf 129752305074196) (lf 15906218149) (lf 15906218149)) (lf 16846119067) (lf 141304359002337) (lf 9150548916650155622428)))) (node (node (node (node (lf 1597575) (lf 7822176178857304195102) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 9445723845626832846880) (lf 131403384938639) (lf 131403384938639)) (lf 1135028616763703452) (lf 3326221)) (node (node (lf 7822122132367603810436) (lf 138553766936676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362592287) (lf 9003074083391570215076) (lf 3309933)) (node (node (lf 52228882915343) (lf 130852890460196) (lf 52228882915343) (lf 52228882915343)) (lf 7047028805) (lf 1957999) (lf 1144021519011135528)) (node (node (lf 11342766243) (lf 8117360102938608271372) (lf 11342766243) (lf 11342766243)) (lf 134704470204565) (lf 2072701) (lf 9297870667660967264284))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (node (lf 105564995961004) (lf 129757136912476) (lf 105564995961004) (lf 105564995961004)) (lf 9371954918371161129118) (lf 3359035)) (node (node (lf 1261025489527685140) (lf 127552744914956) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 17114325151) (lf 1908841) (lf 3187075)) (node (node (lf 8191210140627843072142) (lf 1933420) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 630853) (lf 2056437) (lf 1008913531397734458)) (node (node (lf 97318121824421) (lf 9445723834631716569100) (lf 97318121824421) (lf 97318121824421)) (lf 16711868617) (lf 1153060609204256988) (lf 8264925057125391384604))) (node (node (node (lf 11544002701) (lf 8412670162993851039802) (lf 11544002701) (lf 11544002701)) (lf 1515671) (lf 141302345490593) (lf 3293511)) (node (node (lf 837756402579759250) (lf 107762072190996) (lf 837756402579759250) (lf 837756402579759250)) (lf 1153027620231053472) (lf 136904835899593) (lf 878297595049787416)) (node (node (lf 1008894837821505688) (lf 122060555403356) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 7449731143) (lf 7852433461) (lf 1026937276360065108)) (node (node (lf 128655344124076) (lf 130851414065166) (lf 128655344124076) (lf 128655344124076)) (lf 1794139) (lf 70927023841377) (lf 8412616103305648078876))) (node (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 12416622745) (lf 130307766132963) (lf 3195229)) (node (node (lf 88521223397517) (lf 130852219371546) (lf 88521223397517) (lf 88521223397517)) (lf 1026937276495052932) (lf 1925347) (lf 1135014318951071772)) (node (node (lf 99517413531813) (lf 8559928838321111941132) (lf 99517413531813) (lf 99517413531813)) (lf 14698569875) (lf 17249018089) (lf 16644595832)) (node (node (lf 130304007577741) (lf 8560280123490093989908) (lf 130304007577741) (lf 130304007577741)) (lf 68725987057749) (lf 141304358772929) (lf 9150593952646429409308)))) (node (node (node (node (lf 873787397950718084) (lf 102265185058846) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288719401) (lf 96768029491236) (lf 3288719401) (lf 3288719401)) (lf 53332690001951) (lf 3490073)) (node (node (lf 7822230220957885309060) (lf 139654889193596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8523341883) (lf 13208364209916567371814) (lf 3285391)) (node (node (lf 88521357582479) (lf 108863462883376) (lf 88521357582479) (lf 88521357582479)) (lf 15638012103) (lf 140203773485231) (lf 878307492130979886)) (node (node (lf 11745419427) (lf 120955675049996) (lf 11745419427) (lf 11745419427)) (lf 1540278906820018198) (lf 14020088513050675347548) (lf 8264898035527627112476))) (node (node (node (lf 13355835527) (lf 8265096202707324796972) (lf 13355835527) (lf 13355835527)) (node (lf 1387172460663054356) (lf 9445732885811436437596) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 6510338141) (lf 3350935)) (node (node (lf 1261038684137005076) (lf 87970459942926) (lf 1261038684137005076) (lf 1261038684137005076)) (lf 11806492703664705568800) (lf 66527500755017) (lf 3416479)) (node (node (lf 2214830105) (lf 120959433146436) (lf 2214830105) (lf 2214830105)) (lf 6241755205) (lf 1859795) (lf 954870336271843392)) (node (node (lf 128105521225897) (lf 8707908114877520871436) (lf 128105521225897) (lf 128105521225897)) (lf 16711950549) (lf 14093889002893577273406) (lf 9297942725255005323292))) (node (node (node (lf 113260302033030) (lf 117660227125306) (lf 113260302033030) (lf 113260302033030)) (lf 4362543157) (lf 17248821409) (lf 3260747)) (node (node (lf 981886983952621714) (lf 127553281785876) (lf 981886983952621714) (lf 981886983952621714)) (lf 1614019) (lf 1117020816129425608) (lf 1008913529116033048)) (node (node (lf 11208532131) (lf 140752253354076) (lf 11208532131) (lf 11208532131)) (lf 13893165199) (lf 16980549861) (lf 1117010368419266646)) (node (node (lf 26941055082509) (lf 84672327663636) (lf 26941055082509) (lf 26941055082509)) (lf 14967087323) (lf 70927023611969) (lf 9371846795140289593372))) (node (node (node (lf 14161240211) (lf 9298185950421209350228) (lf 14161240211) (lf 14161240211)) (lf 16711688377) (lf 125909316706469) (lf 3162463)) (node (node (lf 121506572230797) (lf 120957017227296) (lf 121506572230797) (lf 121506572230797)) (lf 127007486189767) (lf 13429788191944845590604) (lf 900827138461597726)) (node (node (lf 99517413499013) (lf 8117234002149041668108) (lf 99517413499013) (lf 99517413499013)) (lf 12544200348022960848916) (lf 8523849851) (lf 1144052856904466556)) (node (node (lf 11879702695) (lf 120956614574106) (lf 11879702695) (lf 11879702695)) (lf 105181121531399715726983244) (lf 141303956119745) (lf 125354795368476)))) (node (node (node (node (lf 4630618117) (lf 138549069316126) (lf 4630618117) (lf 4630618117)) (node (lf 4362477613) (lf 129754184122416) (lf 4362477613) (lf 4362477613)) (lf 105784551419033653416149022) (lf 3457321)) (node (node (lf 5838725143) (lf 87970325725196) (lf 5838725143) (lf 5838725143)) (lf 12953575599) (lf 131407277777063) (lf 3252619)) (node (node (lf 87421577519247) (lf 129754184122416) (lf 87421577519247) (lf 87421577519247)) (lf 99740291233317385855844362) (lf 1144045712696983758) (lf 1144021519413788718)) (node (node (lf 15503515783) (lf 8191237151226128269324) (lf 15503515783) (lf 15503515783)) (lf 14967038103) (lf 141304224719085) (lf 9150341751067296202780))) (node (node (node (lf 106507) (lf 9371954890327439704108) (lf 106507) (lf 106507)) (lf 134152768102564) (lf 6510338081) (lf 3522881)) (node (node (lf 12416458905) (lf 108861181181966) (lf 12416458905) (lf 12416458905)) (lf 141300197744801) (lf 66527500738601) (lf 3383707)) (node (node (lf 6509830169) (lf 130855037943876) (lf 6509830169) (lf 6509830169)) (lf 6241755149) (lf 8121131109) (lf 13087801408)) (node (node (lf 1044936279962468516) (lf 84671925010446) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 15101141145) (lf 140203773386943) (lf 8412553052910864777244))) (node (node (node (lf 2214715405) (lf 123158187999296) (lf 2214715405) (lf 2214715405)) (lf 4362543145) (lf 15504007331) (lf 3211601)) (node (node (lf 15944730714125) (lf 90170288537626) (lf 15944730714125) (lf 15944730714125)) (lf 1613893) (lf 1925227) (lf 878297595318222876)) (node (node (lf 1859747) (lf 140752387571806) (lf 1859747) (lf 1859747)) (lf 794697) (lf 16443547829) (lf 15033172035)) (node (node (lf 11879686309) (lf 8560009907512451268628) (lf 11879686309) (lf 11879686309)) (lf 14967070931) (lf 70926620958785) (lf 9150539909450900865052))) (node (node (node (lf 46732801187861) (lf 125359358771296) (lf 46732801187861) (lf 46732801187861)) (lf 1414197357364863002) (lf 128108474179749) (lf 3318163)) (node (node (lf 121506572181645) (lf 130852622024736) (lf 121506572181645) (lf 121506572181645)) (lf 8486466157489772093634) (lf 13429788191944442740780) (lf 1144021518340046878)) (node (node (lf 8412526040113757855906) (lf 6493974566855176880140) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14295916741) (lf 16980599019) (lf 6862900449926877265948)) (node (node (lf 97318524477583) (lf 7305703374689027883040) (lf 97318524477583) (lf 97318524477583)) (lf 105181121531399715324264476) (lf 1157564759124213952) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p16868 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15c0198254968b118c2834b4389c6141a1bfc37f071214e25a0c47b0a0d0a961528286967f15642d441eb844e0732063c02703d60122037c06f01c2031a59ec58b161502ae05380ab002d2cee07e804e967300940244b3783c22cd40038048966b07840c24afd86ba2bf2599c55d09110bfe1ce82fe966307840244b2f83c22982596c317060503b60768a788c770adc318c6310c752c060ab801695970b1c1184ab181d6006c0234485805a0bba23bc477090a14e2546c37505cd299e2a984c508ba1222327c1df0301186634c8512800318641e980c7000218aa17ac2f50a261a64327438d805a0e341774a3d840628d61ae805a8d8b0c940e646bf86ae00dc02e46b7893a0c0a31bc0370c6d1ad61ab803700ad1ac62a18a8c8d2f077c34b46af86a6299a171c2d305c50b9e16982e685cb0b4c17242f585aa0bd2259c4b10965031e02180c68d230a2c51e4047807e011a341c35d160119061a28a348c6f0d5456546358c8218d230dc6370c35195635886548cd71a0c33546518d06194233fc6b70d6918c635b86308c3b1afc30e46778cfe1b12315c6af0c55196635786908caf1abc33b431f8cae0c7a32ac655063d194e32c831e8c57194c18f42498c5609223bcc27b156110c616b84308d3b131434e430785b20c1a17fc2d905fd1536131877886e30b6c1b842e985ae0ba20b3c54d02cd0c1616c830486030b64180446185ba1182177c2d705dd0bb616b82ec85d70b5c175420f86ba083a540c1e71501298e16b8a628d2f07ec089805b064a29f234ac03706ae19ee0fd80588843145421086950d2e19ea595c1df14f92ca60da8180964f0d541964b1387b62c4a03ac1130b5e0544005807505760b0402a8b2583fe095234cc67f0d312c8e238847d0a712c860ef81fb02b2072c53e832509e22c2c02d4b1f8b66145258ec35d0406148a568c35d15a12c6e01581808d3f1a7c27d4b1981fa0784027418589da07f40e6417f830a001c0bf420f806a083c02c4b178aae16b258ac26b04ea0232589c3d90a712bae13a826b012518b612486410c5917fe2ff8aeb0c012c4613982c895df13bc5774a49879a137452484d693eb27d44c0897d01ba265a4fac9f501b603a44fb49f5940a038c4fa4a2b85b60cb2513ca270b2228aa339c6730d2e1922587c5870b892c36104825496170a9c14345298a6a13ac2548528961300d402c4b0789da0732582c345124d2c0e0f28a608d4f05640e846878d4e1a1a1b3c3670a712bd62258af49603083457fc4ed0a492bf6106805a95f70fe4337865e95ab048456a468b8d161ac432f46818d4a1a02334c6a70cd12be60ac818295ef0b74277832c95eb15bc2fc4af389d613a429c4a3586920d1c51a4af187c6034a577c15f03a52bb629885350b592bae2a885ac95d3009c0f2805095cf0b7429c4ae583ca29f2571c0ef00952b8613a82c895bf10e41fd4add801a2b5a56dcacd02a5183e31b860e95b3083402c466f8d6219ba56bc4ed03a52b5603883e301a12b4e07e804a95a3080c02c4acf82b2074a566c2bf058a0952306c60d09f92b2e24e831506052b261c383c6958f139c1964ac5822e046c12a468f8cfe1a3a218c02f05d910b6218832308592b0e1548a929583020c550c26f0481196e32d831e8d7b2a8435e4abf8d621a2a55ec6bf0d792a5654a82b48c8b1ac4322464d8c1e18dc32646258d4e189255dc07d046d18be35f862e9573229c03188bc93b3038c4ec4ab7832a12a255ac25301812ace4eb8236956313442b94aaf86fa14e2546c25d15192ab615685228ccf15041ca85691542199a555c57d0b81199635b8664955309ac553c55b04812a8635f86a08d37099c55041ab953a06aa30fc69b0c3d2a9631e86a58d4e1a92551c5570b51181630286aa954306ac54fc569153b187c34d86a8953709ac1204a8d8ad208d44ebc6230d4504b60348a8c825304a4129812c8c7f275c07189e48c0f181c31f46138d4e184a058c07b01611a762a98a97049a15ca304c55504e215ca296c6090d3a14b254cca870c212a5e22e84a8952b18ec311c6b70c452a4e2c485c48c53182431482488d0b1afc3424a918c261a9c31e461584ca06ac05a861f0d361852547c57d0a712a3603188b68c2f15f42d446058c0a185a545c5890a712a2603188a2950f1afc3334a858afa170a541c063117d2a062738a7c94ff114c05e80fb02a929f60ac81cc94f7055c0d045af87ba03422d5c5af0a5e16aa248c5590b59122e0cc845f094d0b46245853109210b3e168824b059d29e603880d094ef03f453ac029009529ce15185c494e309e40e04a6f81f229aa536c08514d700940254a6985860af412a4a67873a0c02532c1f1004e013234fc68d0c8f1a7c32340ff804a03fc0254a6380520baa181c2d906052986014804c94bf09cc13c8152838707ac02641bd837a09340e14a5d833a296e22e84a6949309e45244a5983fa148a52bc26b0599295634b867294a70b4c19c846d00460b92528c4e30659293e1ef853894970abc2be8a4a8c331abc30c460d8d1e19fc3064a4d88d213ea1cac3650729292e21285e70b8929260ca8254948f0aa42c48286948b0d7402e451b8a36290e0ce84ac9483224c25a8832896712cc436416784ae059c11a4a3f836e06c412a4a3d84ae0ad251dc45b092d1de612b82610ef1) (q (ReplayFast.packedGroup 6 0x284a4efca0d01d6277a5f2c94f17ca250a61fc34906c130f61ea862a9877139c0fd81ce887f10fc2228a36823f015c08f8b0c96cb0f9c5b242a583a20a940e64c3986b6047402d407180e2035a61bc55f047d2d1e5628b46986b02b412a4be984d6303a58fc351163d2f2e0508b0c970f0c645c34001808600025ddc33317d12e2e1a48bba954309745504a1783b6285a5a0c26b17952a360f68b4086730ce45c5402180422a32580c2a11601307e12e8c1e98270a5c609447f83be11fa173c33905cd2f3e12e8bce87330f7c1cc4ab1867e2ac234fc3390d3e0b92092c35b024a0ab402e46a789ce1a9a619c02905d12dee2778b7a9863156c56047798aa61de20bfc3250a11025e04b817e985f0f745934c2d814204ba615c29f042530a62af84868d5f0b643574aad955a147a5c5c1d91715309e068832300ad30960408016862f00dc18b4ae785b62b9a5e8c4ed039d0dde01b837694b313b452c4b3d89ce0732066c0cd16792c961e88b248a5314a41434b01828a2fda293c35306b21292290c527064a1482550cc1f13ae2e5228ec071019d10ae16c803b16010e7e1cf842a8a2f145c28e832c8b2b07f45e845618af2165205bc417016d02262b080891541308e29f84bf0acb099c2b24c11852e3042610c6a50acd1ace54386b2982b150c60a42378a9208da60fc543046930761358c1b8ab608fa60cc08302012dfe2a18b7e982f15dc2db4c15954a2dfa548ca91015d304e2bd85b6982315ec20c85b6981f0a84166427184e20902606c2710aaa08fa54dc56101162a6a1a0c341008d03de55282b280a303dc0284429873a10a25f2c2d917c9302e0138c0983ca0132603c357006e1ad4180810b0726107a11ec26f04790bfe1a982fe980b0ca400b46c583c21b12245c00d09160c0a57bc4a5095614d45778af704a20f8c1434c0388ba129235bc0370d6d2d0e24084750a71108602b8059021607d421046a783ce1a9a0f8c47b03e22d0a362c1fb009a000c00386c500b130060ac81ca8a570b8c1cac67307ed0dee08e86b486ef0b6418986ae848b0dec2958376816f027c1ca40af816e09140574b7f84ba159a01cc03916fd2ffe01482ee97fb2a7c0d24af995f207ca5fdc4bf0d352c9e16c8b2697f300dc1ab830097ef09d41664ab584ea2ad41664bd393ae08e227fc5410acd11de23b802f805e0bba27cc83d06be20d218ec4f9063a13fa105c20704160952544c56d0c05287e5448bd2942f077450b4a1b943e075c50d4bf5866a0cbc4d04bf385560a9c56b4bed870a2c4a186c30f061a24d2544c067151113062608bec930f076c0ec8986972b150c5ca4bf189721ffa5f7c62f0d6513065f78833098222325f7c4c3097a20ba5f6c82710d212fc4364beb87420be41e64be989c20d243154be78b7614925f2c0370d5d2f8e2c1861c97c329541ff460d8682183402345af81e216ba33ac3e3022a10aa037c3d300dd0ff633983fc8c37186c33a4bdf8c16011a5eec19d094d2f6e261869a97b315fc2c0832c971b00b45c64bd7853216d25eac4b114752f4e44c806b11712f462768b2a979f150c2b44bcd853a0a1a5e5c14b05992d6601b8b5897930a4415b461d81922c2a088c063016a044430e8610878f15bc22b83c6978f138c2844bc58afa171256fc3d115bd2f0e1eb8b2986b20cb223fc02f02b211fc5944b21886e0d8234bc69716412f062c181d0977f23cc03288ba977b0abc2e44bbb88820d825dcc4df0b1e14220e1c0270385189e30f862682a704740a9407581e201d25dbc32b08152ed60198a68817702fc05d8254863f0c7c52a83f697670d6c08e805697630b1c1194b6b89c6080c1ae820f16d6141a5d7c06311492eb61f1812e9733138c29246538abe2e6230cc6190ca52eae0128b309753160c1434ba583b22e925d3c46314c52e962708b9d17152e8e58681238246015a5d0c45d0a712e7e1f084f106592e76347865285cf008c23682e697370094079804a973305e411f4b8d87162e325cbc0f700952e5612e8564862f0c5c35b4b938b120aa42e14b5580422d522c9c67f0b252e460f7804c971f07840264b8d86260ba25c5c46d09f7138427d44898aae1222592c3510c552c3602b8b2500b108161028b0c964b0aac5924b8981ea01c406a4b8785d20bac238837e970b05b400b4b83806600d412a4b81805e0f9c1f2847705dd2dc616c8b7096ff00ec12a4b7d89ce078c283439987320dc2327c1590c9d2dee0af846096f3120c5ae46b786aa1ada5bbc1f116eb009c0284b7383d2013a5b8c4e3164d2dbe0f7804e96db160c5854091870e024232dc509065a163c1e783fc82fb05f40c084810481183e307865a89cb2c4c29c84e506590556229815496d72a5c2914b1b87360dc2142c3e7050a0352008c0110301025e58d82408123025c002809096d3139c0f181cc82ab00dc1ab86b500b207fc56282c1017e05525afc48108ea2d7a5b3c11300b92d961f2853896c728f4101820f0236045c5628a3f058208c25b0c20d150128ae28285a58b4a16745898a2b0a7103b608980ec96bf2c4c206840b0b3a2aba5aec4e303da141a5adc1e900992d5619b8b5496b30d5c02c4ad986ba2b625abc5a30a092d561ba82e296a707bc5304b518ade115c3014b4f8c0618045a6c57d0b912d2e15485890b912d261928506968f) (ReplayFast.packedGroup 6 0x253c21e895688030cac20743ed80c602fc4634381870214e218fc22d04660a7c5348bf683f3077c0fc822c863b0a8c29242e39796015a141c0e91251080603488fa82ab07f457f4153877e104205fc069003e23ca023c0a10181007e28980bf16b2007c6248513017e2d6400f804702a615bc22b8b63058e1804301857d18722d3c5a58bbd188a016c006832503a5054e185894c803f144c00f815195a2003451e811301ef080c56b86830b122c2a00fc93102a203dc2898697003e186462d41518a261a5c05f80f70a26054c1638231036e06c42798201064a054422b82c7046206dc0d88c39158a0154006803302aa074a0a8c32309c2007c19d845505c6163c562815101b21832100cac500b505565a58a3f050617fa0a9c047003e1a7c48840f7817e011c0ea8a15045d02fe0fd8512808f011c28980bf06160c3c34a8946817f011c28982df0d260c6c34b84f305be0b4430c8868808f011c07b85130d2a0c2c5b1894a808f0c7407b85e109c2144c00f833b0616054c18f80bf0d12182c27d804708da03644838155121102fe18582d30cb202fc58f81f516b2250c03a88e682a70d2418584e10612144c00f833b007e0b4c0a98be50b2213f430686890d1a19645dd8647079e0fb420082e71215054e289845312562ecc1ad8c39024600d410082550176054a2f0c0f70a2607741858695120d03de289869701ed11ae1338bfc80eb114c03a431d8d2e144a0a9c2c102a503de07b859108d60c7428980f708d61a3c5b1890e88d703dc289833b007e0b4c0ee846b09c223644858b250cba2e2a07bc0f716c6144a07bc0f711c21a4c19d8641121e294c32386610cfa2572235c51303ba19e448740f78d26144c00f833b05a6143c27088e10c8203dc62d846d121619f4484865d08a601d405f88de81ef1a4c28788e10c8213842578131042a007c19d81dd121616cc33e843d0cbe198c32286990cee0b9458f846b09ea178c2f0828d04c603dc2b448e18a2623660fd8c388d271a54289468f8b220cec27e868f0cc62e2a33ec43d06c119e60ea8ad1001a061218fc351063d186e2c884fc89ef11b4486431f8b22138419d803f05a610e41e88b25063e1a2417084e109ed18662368467121915c61e8892a8a2b077c0e8431d88da0c74529451380c622ea06bcb6501ad13c62b784dc881b15bc26d4385870a2aba171c01f081210341b980d905c5107e06f80bf17bd03c60788c50870f114c1c3841088030d6c08e844d0a2a30e21a6c34d1879056e16e815b002d00960128912867301a4478431789e207320ecc26b04a90096035802481fb309c57140bf86a230f2012cc4f05a60cbc45281d906120c3c185802501fa000c6138bb3123a245c48f88e112362cb418b8b5900860d1c1ea8493124207d405f40fd95c62b4c470891d122e247c48c8043006e0d5c18b837b16b20c0c4758921188607d424980bf89c21862012cc7506160c2419782d3083e000c0048027004a309c5d98c43017e03f41ab8b59060607d424984010a26314c4758437180e19e455f857111de0ce446f45718cde0b4c0218c730caa138446d451383ea0b4c59d81c9065a0f3c49884e10c32144c02186931896237a200c95d1216138462340fd928a252c4738ba5120d02fe63a8c4317660c2c184832f05a6259c4768961129223644ad804307aa2cb4250849b06ae1ad45ac830109262b14085811703ea0e6c05f85710c32137c07e8953086e01be639861b00dd03f622980fd17da0cb42008bea883f31d41858309065e0b4c5718ad3188624bc63b8927006e0d5c35a8b5906020c0c08581f50726124c4958c5311d610dc20f86790cfa1a6463888ef09c2144a638c04318e21952629c95511d213846294c7786f6249a63ac30b054e249a613c003000a044c0778c2698e70f4c1ba80e107f12b6e22b8ada83b3313c45281d91225310e1a4834718860dec4ae41d9925e3164639802703b131ce02681e503b3240c0ec8c7189c224c262cc35d041a2b6402d800d0226316456b4c6f841a30e2636c0bf04092cb61ab8b2c96430d1c5904c6b822616ba634c0890482156c2084c67853e0b2a1ccc4e1069e18aa1c0c38107312f865aa837501ce2f843244c6589460c1a1ccc0730731318e2b784d88a2b14542174c578086315a47cc43711f10e761ce8306893b127418344fd89c213f228ac5b103ea1452296c52d0d41318609086b498af0f4c5dd464b98ae0d8218ec64b0d1e0c7262fc2a105911a7e2368c5a83b3008c23681d90d3d06a654e81a893070d6c4c14c5d892a21aa065c05906420c941ad801703a60154053c0a70195275e4eb8b7e98b7138434f45fd884e17f262cca470d052e9602183d505a62e9262bcbbb0cb92bd62dd8af498ab0f742074c5380860f5430c4c5187ba034a61ec043187901c61f18070989f244c626c06d11e5311e623833898972afc19c42a7841a2d62065c2a7019604aa624c30f0616251a623c5130cb21a225f6c40d17da10424b0c30f12c12e261ee8b88970b05ec5c24011800a0042586c10900e20412091c03302452816195850893b700d4586464d940a03ac4ed42e3808e19341714c458402046c02a48eb87a60f444754c4386920d144a54c41886e11044af4a15858e24ca509cb550c9a2ac2480c901088223da508ca15087a2842506c4370882))) (q (q (ReplayFast.packedGroup 6 0x129421582f900f219d4499892f1256119c21e8a27110906fe251831a831f063c0df81d888f321a444584b71119109e25e8892837f09bc25781bf054609bc11f8531181a30dc257820b0952129c1aa8154840311a4481418f84de08f40408087181a30dc0118201031e076c10543ed900212d43cf43998f7a1f0c2e987c4871f186406741db8332076a100c0150652080411381d28403082c0ce81a18652032e00a81d2814f12fc385402384de0a74053823d186e08fc6068087010614bc0ec8bcd02ba00e401184af040207dc1c78321001e0c9c1948a79039a2c040a2822901960684097847915ed0e3e0ae8081010e064c0c7819f041720bc520888c840308f413780bd0591008e14e80a7047a09bc11f81d90a5e057401c8bcd0106021c01182c9028a2b8c53c83270416064a01cc26f05b200e40c9402d87ea0fcc3a64023853a09bc053823f03b208f460e8c0d186e022405e8bf7004600b20edc19f0325032e0ae8035019500b605e853303b60e3c0168201115d0a0e624893a83b7076c1df892d036213c20edc3a1078a0c6c0d884d9093e0e62011c29d014e08f405e8bf704de08fc0ec852f02ba07dc5b48215030e2f340418c1d181a30dc0448ad507c6112c53c8411084e06c426c802d15ea29240cf830903260ca40e681d503c2076c14188b3114222c401188a685070fb414188f4884f112c11e8c1d181a09bc11f8c37011217e421383c5017a0c6c1c7858b915e13be2f088c4862f19dc29e8316870326ac1f68a30862f2a742b141db8dba1b9c37786ed0a8e1a6a053c26f053a076c164815903be029c12a81f7062d029e137829d03b60b24506823b0f0e162c0ec8ae703ee029c59584ef07011e1e1378785810603022c5c78504de0a740ed82c902b2077c0fb8a0d062e162c5e64785853a07620edc0bd03b5162e11d8a79064e162c1f28785032614e40bc819f16f51e16193832b0326066c53e450b8a161e143f1841b0fe51e1620c84170fd1142e3c38785082a1e4227bc03503fe015219ec5831799081e01a805483b70a740a481db03be071c0b78ae903b2051419e819f040d0e665a585f8867b29ec105c035143d076e0a4829d04de09042978ae903b22f342af8145142a076c00580110322081e02a8a1e83b705140a4826f0482157c14e81d90a5e2f3450a8ae90aaa14cc554814d0d1e0224068832306560f3c1f18b810a1629f4105819d040a081c0cd8a17078a0c1c18484f7122624bc0ed8997132a264c4b4897313360cf45aa80410732190a27bc4f71255285e1d88303074128560d781f7002229f419580d0941b09bc06040a7853a05640a2812f014e00d400b802b0181082e14e826b169607640ae820b160d27be5c28c368327021c612418f8326063a325c3330c95279e62b868909f527965568bc486770cec17246a789ce079c35381590a0e142424084750bc6160c573853907ca0cb2028c1ef00a2277e0038b3493132b0c290498783fa2f424c2c16f107d063e0c7801692fb16142e042138322084a4b3c35d14a1258603388ba8b2710142d545438a862e542c986a292bb139c0e7453788da11a4518438f871e2ffa29ac5370a6a0fa24adc52f0a6a123a417c95b105e12c4418495b897e12e444544cb89962ada125c251049606e2108c2111489254e5f7827e907f09b460d483b898a296a41cc2ad169920562f28aaa9027150c5598b9490230ad45528b9489ef13dc41c8813083620fa27bc4f71022105440a44f7882e106441d4387925e261c1c38988854b07a415240e989ee28a2072c0e901ca2792037c33700dd0d3616a834c89f70ccc27d433980d60ce24a5c331164125260a18c5e90db110c50642398a9e08e228ac29710d901de1f280768843056428a4021866e00821a8c3510841044604d811092430eb421940f981f22eaa422c41712552086422805310410e6616a839888f30d645f3446f88de11e2339c2e50ce60fea48fc0f916712476568803716d51aae1ae86aa92232b441078bb4921713845ce84fa87ff0dd41ff46ab95b213b4106800d001e0cb402d80cd15ad19462c88932883b16c420e4387942e286a07dc6510d55024653f80fb012230741c3490984062b2a1bfc45d06fd16be08a85ae854b013400382a4920f0f7c1f0832b06b216ec5e385070a3e167c5d0445f8332117c25448ef829a2fdc167829f045908e612d807d0471075e50e81d7143123b60bf852491cf201c40185d30fd9028e05080a300ad23864cb897301c225f246fc3a507760c02155c0590556015a463c8c713be2612463c8c7135603944f748c781ce03a44bc486d8af609f21b6c5a3178d02a61b680a900f11a7e01b83570605024607d80bd01211a662718bc28ae3140c24744e584060d74271852288f311e4272439b8ae224a203bc39b00ed0e2e03488b0817f249405f88a4805b00b41c5831905d91a4e362868c86fb0e0c18c8c3280ef01dc1be468f84de31a2345c35b1745186e1998b8b0d16186a346c8a50cf301a44794071824201c230dc33d0c3519de13381a48cc7078c61d412386b6048a011c0230d3d19760fd8b6881bf037c4fb465993ce03ac5174645986e306c286443f888610fa320c86d10d612e44134619975a03521bec37d06e118360d981af04a9178e5e082a48bc3017c47d44fd8afa15442d444559882) (ReplayFast.packedGroup 6 0x103c2cd88ee831f09bc0fc816b0abe090461b808102a60364011826f045a0a7c0ec80bd031d07e60a980d9005a008c04481b5107e08f41df80870822012425a8a3e82d700b40b583c309b105ae0fc815381b2054c0a682fb02d602f434742fb818e02f411e416b804600b4184822502a60aec0a282c702d602f411dc8e10c7e037e07580de82d7075406c80f101a61474578832306562c3c11e805b05da14940f6851302d624cc497861b133505ae4b689ad135226bc2d9882082a703640b5823b05da054c4fa42ed818e29ac11e415382d60364016808902a508ee06c808918aa05de13780c101b2008c137808114d612d40bb81d882d70364011826f0ab6306c55481ed010205ac5c480d507ce16b20b5c0d904de306c063816b047607b40bc8aa90ab602244fa840b176e0c9c2c08b130b4e1184122c1db14d108ee1df802c835f06242354197831219dc1338541153d060644c8065113d02fe05f892e82ef147406a81450966049a038c0eb13c500b601780230112060429d855b0aaa157c016823d00f6020c03883eb171210440a680ff02ee200c3e887dd0fee201417082450cca1a8c2b185cb0b9a2fdc151880682ef10440a680db09ba05dc11482a105460af422483ad032e1434497892b126606bc40f841b10f906be2e6884109ea22320cbc50d112e224442184f5125d01c6016823d017a01c20bbca3f09b901c60cb802d047a020c04080870302157c2aa855b0a5e00bc011808902ee0af42fc8a49035e037428e838f00e224445de41af8302157c2aa808904de008c017855b005a08f40438083032e05dc15e8a4914d20bb43e882830072066448681af03c619120d7c1af05061a7c2778a6b115d06be25587cf0a6e28e20bbcbf702ee08a426e81e117ee0a8c25a88e712c905de1518049096a05da0cbc1810abe15542988023029a065c26e84d7044e08a451f81b105420a8c15e83ad08b206bc1ac8353095906be219832b039d065e016823d0106021c598802d005e05340c0855f011208f404382ed032e26840348a08832f00b4017890d029a06042af8089047a021c1768083010215542ad853b004606bc14f81d9032e07fc0cd8039071e064c14180db0dc906be0a68089004600bc0408083035e12d44fa81d901aa0e3c1918b08835f0eb40a681af17ee172c2f7823b0f961f5c3e987cf0f921f541b285770ac61194296423b989222bc5fc84ee835f0a8c15e8965100a06bc20687f6835f1f5c2e687d2805b0604137823b085606042aa855f047609bc01182fb018e108425b8089086214bc299802f01820aec0a282c70c1a00b4008807903da2bc42e28177070206bc51889a101d627aa1c0c659136d06be00f899882ef239c499402d84de022401781810ab615542af823b096e108406081450576076427b860d05f610c425d81f702ae031c116817703da005c0d783810dca00b43a544bb84de008c0c0823b01820aec0ec819b03bd12de13782fb0d1e10ae0a680c0830309bc12080bd030106be0d7842b045a0a0c0bc82ec884306d426e84db02f207e20c0c18104de008c11f842108a22fdc14f81df83be3002210c089158206041378023047e2edc21041f98cea08b206dc99913f2036c5034181830207e2255c7c90faa0fbc3e640dd940e27e406e8a2c83f309bc2558bf703f208fa255cbf7053e008c137823f04523002206c2e10fb90606137823f057a18341378241158208fc53481570956060401a86eb03250606011826f048202045608127095608fc0438a69085600bc04480c7030205e4112843109e20a0c3d4878109de014c4b741818856055c11681810cea066c4f782d70dca103414144ab84de08fc53482bd048202045608023031f031c25b402f8046022413784af031e00bc2aa860907860f041208ac1057a0b1c53485f30822020430680c7095612de4fa80d5071e12ce19189da89571f44375879d03b612ec3ff42f9897a190425b84c31061082e4018bf10f39049e150812682d310b4285892a82b70a8c0ec403d828a2832017c5e102d200bc0c7826f045a05ac0bc81770982082c01e819f0ece064c17c815b05f7052406042f9828a03020adc02f02d212cc0c785e1045a05e43fb826f041605ac0bb84c1007a067c3b3819304a20be4554802301122bc406983b107ba03041df82c710ea21ec40e887f111e105c1f885d9146d00f60c784af03b229a415082bb007a2ad4040815b03260b64254403d85f600f451a84aa8bc312cc0b4818f04de0a7c33a820b0abe090404086190bc21c2c5c245e189721dac4f744b382d212cc33a85e1041519d614f819d03b117860c784b3053e09bc2af82410102178430cc19b03b117863b78b84897b190444984bb106512ce0c7802309663002093c38f024d12d615082bb0a3a27d2259c02f031e05e444644a384de05243c241cb817a0902017c02f02d308a40118227031e05a40e5449f86aa14941958b1b15e5109e259842710d5029e053876e805f00bc231818f04de0304043864e85f3063c137816b02ee082c0ec819f03b606fc00b402f8292051415d8463031e008c137820b03b206740ab819f045a05dc01783210646076c00b80d3037f09042998078805f063c231820b057607640ce822d03da05dc2608089005e0524163814d095e09bc05e81bf04822aa434785330a62)) (q (ReplayFast.packedGroup 6 0x436257815b02e6082c54b845d093e129a017c0dd0092040c0438011011200bc554815d021a1f742a0880282bb17cc0df410d802200bc0bb8aa901ba0124081808703b20a8401d815b004604340c98acd0b96022403d85630d4619940ae84130a16287c35f83a106c606bc3f6843b026a0de43c141af8672227a0aec15d035e287c02d8339130506be09a877f02a61e420c9c011005e06fc5544177829a17d4167410d810e03740248103100500be06e80490206021c0ec82a102b6008c044826f03be194c08681af005e1efc3c487fd0fb61fe43f584190336054a017c1af021a03740248103010e0764150815b004602240fc81f70732064c0bb802f0fdd07e629f854b0fbd07de008815b021a06bc0fb85f9059d07de04480230022056c0ec82890542021c06e80490206077c086803b04de194c0fb82bf017a248c11e816f042e1e720c9c80d03261fc40a98808835f043413780dd0092040c04381d90542056c0088555048206bc0df41f78f561df43d387b90f6e1ec43d7854b0832173c60b81530d861ed433480b707661eb2086c26f03be194c06e80490206021c0ec82a1051200ec0ad8011004602240a682cf0b9617dc402810d0f561df43dc87b50f62152c0fb87930aca1a8455e8c1708360eb43d6410d84de194c3fb8289100a151440187c10f16201c08681f70f3904362bc818904ce1594350862f157a18a460b810d050107de0b7824a83bf008c01d808701ba0124081801103bd054e2e9815283bf1e8c4ae8c01070d06fe05e82ce835f15bc1d9842d0a1625620cdc5410a8e20220cbcabd1825040e0a48c188093128c02480ff0205020e13384fe8093012401d826f1836156c6188b770b5a15fc5724049810e00ec0ad801101060b3c0a480890fba0b3c0a4814d04de02f411e824102c2009c2aa855f009205bc0cb87b703361eba0cbc1af033620243d087fb097e065a0d7c0f10f2e1fbc0cbc217032d066e1f7895702ef17642e7880a81072b340bb80dd010629aa0c9c7f10f1e1064406418f8f1a014c3da417784de2b34060410395d208f2041c083020503760ec82a10046037419584a301a505ae0b5806700da2712093c91300da049a06ec4a301b905ae5008065139903ee07d831082bb1fbc3de87f302a7158c35e8c1281e31fbc3f584bf0f2d037601d802303b20a8428e8acf0479021e0ec82a10076056c008802304de0364043814d059e17dc06e851d019e034c12083ad000a002c191832b07ba14c42af83bf0a4a0c0425684d70096231c213847881bb09bc0448023002200ec043814d059e17d407880dd01b22dd40c740dd84de022401180110076021c0a682cf0bea03c422880dd047a036453540dd84de194c0088087029a0b3c2fb816f077e0372078c0d913ea100407881cf159e07ca078cb570ca61422043c0d903b20a8401d8023011209bc04380f10a3a054c4fa8411176e2b3c60d415982b20fc41f9887682b321c41fa888082a7036453580f081bb130426e80dc824f244c03389c281e32834043c1d9054200ec0088023017a036411e8ae9010d036e06d80811225036e06d80671225036e4dd80e1137d021e06c868f0702033c069800b06462d9c04380bb923222ac03088c0810f229407588cc8103019c460403d92c2244a01dc29f03b100e61378081037d00be2e687f2805b07dc0ae8c0503a50046137802f047e004453482bd0a5e02ec0448c37090a3074606802d077e0ec42fc803d0072172418d803b06aa319201cc0bb04de00bc11f853100220af4534803d183a303401683bf0bf216ec1d88087011230dc24280db00720c6a06dc00d06360d4c1834087833200e4252403d802200bc1378a69057a30dc05d8023147e318c33a819903b60ca40e94011817600bc6068011007a00b458083bf076202f45fb82a311ce142c216895e805f021c05d80db02c2004401e802f042a008c044812701e205640c940878046021c093c22703bd021e05d80870c9e02ec05e826f0ca6049c0cd831e824f008c0ef40f18dba1b9c07885410cea11ac0c586e881e31b7c36e81970dcd036e008803d005a0f0c40140d58d0e125a05dc011007a00b4017821500460224137823d04822aa40b0853b0aaa157c1df80c10576051416383b1017618340c380d501b603c4404878d0fce1e943fc87ef0f8613d42bc80b707de1acc2cb40f188d61e843cb85d91265036e3ec87df0f2a1f842ec831681ab058410a822510061e740d787b2802300440a480830202070c11e40118022128c1764011805a008c044826f00220204041851d01aa2c040a282a1024e0c8c19383e507ce0ec406d80f114d228fc01a81db13de318a078c31b090a11dc61b40db806e0914183401184de030413782410abe1554297823d007a00b418480230112053415d814502920b1c078860d15e2034c2e2801107622e040ea850b11ce28dc4da89f3142628ca01ec02d005e008c13780d902a605ac06d81f902ee08f4120803d05f6231c2af82bb0c1a00420bbc0db01b2008c28e8b89028a05da0fcc15301b207e206dc15301b207e40b5802f01b6053405e838181b21a3c11d42fb877e1a3a008c51d019e004411e41f9818e063e0248087047905b6193840a82d709bc0fc816b0abe090461b847302da054c06c8089031e2c4c116829f03b2066c0c98ae70816) (ReplayFast.packedGroup 6 0x140c2ab834305f204b45a183710756219c19c8387134e31744dc4387887a268c62e89b2867305d4003800504660ce463585e2868711ec24180270032118c5fa88af12ca012449d83430676191c330867d12b108461b88b42824b0d5c18d407788f6120c092859d168601dc18d41258a06140400385e2821f218442f85d310c500e6092857d005605d40138009000611d4241847b0a02140c2ab8b4300720e1c03783e507322c3c08782108733168c2f4810704760abe119815d122501be593831a807301bc01c832c824b0494157838790722a02157c1250afa05ec0ba8475090611ec28085030aae2d0c1cc82ae824b15f423a85010aae04942df85bb070d04960ba80270006140c1d88a8505460ab409283ac876317a40ba80270a061a9c1ad83798466287a157c57d0056009c0028161055e20545558bbd0b922d2c2e585a301ae0de4083823b05f20eca157c02b004e00240b082af0b96168c2f485e50762146419683e5020e08ec3e987bb017a2a821d8c16105f20ec428b83e5020e08ec1d9c7d315421eea1d8c22b0a460d7450f42af8afa000c1c38a7304230abc1568211075b08ac50f439980920e3e001835506020dac5b84387978a00242e1806f16510e061308a9105710de612885bd094d0d3e41584c311050bd61a782f486c7101c59f423780fa08da073c5830b5903961b180e501ce265a1b1c64d13010d86132853f097e15a20c7c227031d0c7e3528b7e862f140c58b4311880e124217dc3490c9506ee5ca8c1f095e05840dd42ed84320a3415c429582922b82144c27304520b22141c29f044a0b22123c243048e0ae45528c2284ff2e0c02e423784b608da05cc0b9001506760ce825484e3147c0ce852481cf039c4b9426f88be12a416e801684cf138c28f424b9752074a122cad7148e14a2120c23d12cd08fe00f892e847b0f64191846e840f0f945a141f984ba204a0fbc5990b3e2b9a0efc24b1621073e0f484e706ba083459e81cf001a005402e80cd158d076e19b85090a0e163c231867283b306342888a3a839714fc5fd41bf86ea0b4c1fc866d0ce218ac32384df168a00820d4c66f0caa2ee41fd419b8d8a2efa0c9c5e30a11063e13981910371060619c88a282ef0aac095416986622bec1b0415d8f3a08843e3415b8c0a2dfa0acc5f502a7100c59f412d84ee15ca087c2a3161d04362a48234820715442818aed0b5615bc24340b5813a02d2078c55504e102ce04e836500fa0e5c54c80b281bb112c21440db828e015a069c46309f5033e29185c2817b200c3ce84c30fa102ee2c68ae6816f0b5c284848e811304b40c0408789c623b2037c587149d012618682828077051402b403986a60c6a017c10f00dd008e4bb806b13c10046034806b00c62702005c26f0046004401782510592002c0c880bd047a05bc600400b84de004401782510592021c1378011005e0944164803b0092002c011885b004620941378011005e0944164814d00462164011801104de00bc12882cb0592051440b85cb01061a8454380b700460d7c42583b110ad002e024826f002200bc12882c90292053404484110072002c1fa8928801709bc008802f04a20b2c2e582c9029a061c0058889105a02f4133826f047a09040b0855f110212fc0d48c22801709bc008802f04a20b240a2881f00720124062801104de00bc12882c9017a008c008826f005e0944164814502920534044841107e208f4005838114ea29944fd802501b5002e1f880cf01a60014005832300ae012c05d4049811221e41378011005e09441648149029a022420880390596172c0a28023009220a44398819109a14f414a80c50af209fc48986330c6a087435286bb106e308c2b0865302b1012601c826f002200bc12882cb0b960b240a48145004602241f980491036215414a80c50af209fc4fb86350a3a1aec120853b0ac1012601c83f304de004401782510596172c16481450046022429e804904ce037425f84b901e2158461086b881e30224137872d109e21442af81db048103762e583f30a7a1594351867f0ac2214a024c80f10460a54062857912a6158201cc26f002200bc12882c9029202243ee826f002200bc12882c90292053406e804900720b2c0a287ed01e20d7c3c587d1082e0ec43f240f18b1e066c2e5813107de200c2b18681088d0376024803904de00440178251059205240a2814d0596008c04488050bd21f7440187c10f161fb440385410832054a024c26f002200bc128803b059100e61378011005e09441648039007715540e54039807209bc008802f04a20b240a48145029a022401d8675040e0124043c0bd15510126078841102ba04343ce403984de004401782510592157c0e5402f82b60764150808701ba0124081802f095e00e430483b30bee05a201cc02f002205dc01c410d897e1fec3d887890fb60fbc029810c82bb1f7c40487b5031e1e7c1f7810d842e272a01dc03b07da1fe201dc03b0f3212c43cd403b897212fc3fa4039805e037402481030072021c01d808904de05742af810d186d057604380dd0092040c01784c1041612bc0ec82a100760044137815d048214c425486bf143d05760ae815b00220efc2fc81be82bb00bc008815d02ef12bc538415d811200ec04380dd00720124081802f0ab612bc0ad802304162bbc253849f0951)))) (q (q (q (ReplayFast.packedGroup 6 0xb5c4924207876a1d420ebc2d705b228920d4c70b04e61cfa0cec329002a319c1658183853a074a083c1070edd05ee2be8ae682eb244c0358992821b095c086415d83ae264a096c553091904ae18d8702824b1dbc3b5810789721c2a075c7710ede176c39f40e5801e0c84112805881af1d843b885d90edd02f63b985d10ee102961938321124210ba03bc195095901c62ad818280df00245c882ce80c300245c7405f88260e82022c5410ac500e6102827e805707f412240278a06120c03b80450612017c0388599007200ac0ba8027000a163c037823300c210d422b80e5021205744c58971131e25fc1978be080c3180403083bb075e0842037c071008a01dc0158175004e0024241847b0a02140c030832d024a01bc0d4810880df11ec23a80450a0200240388061065a120c03780a5024a17cc2818077017a00ac0ba8027041606a407240a585ee1292030c3230d4d017e05e8071008a01dc0158175004e0024001848308f6140428180eb00be0494196806100b2015c15580d701ca042415782c9049e0294103812a81af044c08b80d7020e0abc2f982c5033a082a030c47b0906011402f8125017a01c403b802b02ea009c00184750a06016448e8bb104662f7407281090be6082a02fc0eb00e205d42418503117a018402f8915176223d2075c12d067e01c4022830902ea009c0048019090611ec280850308c60cec3248a5502f603ac1ba865b024a02240d4cbb1143d05ee01588cc825b01dc49440bd80ee11ec4a8802b08f6235c05e848308f6163c23180a5127603ac1ba833907a2256205ec02708f62662038c071008a0c2403b802b0032120c23d858f12a224ec46b896506ea02f40528958817b0cdc1e884390a5501c605e8483025a250405285030906009c022830900ee05ec015858f03520cd4038865f060a24e2038c58f0a06120c013802b02f601dc0228309035219bc49c8071126d081e2c0820680e300ac241858f00e22b7a0d4c975133e26741a383d1087a0cc44a588490eba1d7c32f866f035201fc1fb412d814a011418480770056009c00c858f08c60cbc17286470cc204b411a830d129622b2186c9a9060b0d1c33e4235865e26d44bd8371135d04b603b80a508aa04b210dc9f1087a27b2096c0450612118c00c8077065e0b943238661014a140c01580030b1e018c0358c3f0436037e4aa88c115a2246205ec04500ee0024241847b0aae02f418d82f717b216a206bc0df13b227a205ec04500ee00ac0138003090611ec18d83a9060e0c8c09280bd047603640028077014a11640ba80270a060d0c06840bd808a11ec24183a900060c6c1838125077a01dc052845902ea082c0a58503004e05d41bc40a5808a000c241847b014a0c6c1a9839c808b009c0ba802b00ee011411a812d017a00240028475090611ec2ab85a917b2160c1a9842301ae012411d81070fa102f622785f10212039405e422d84e22a5c28f412d846a011401581750032000c23a848308f6140c2ab8463060a08b421a858f0436018c03588bd025a245210dc331061e0cec324864714aa198461f821b11aa03ac1ff421b868e086c031806b11b6232c56888b4845b0c141988235008a10d401580270032120c2c788ad1136229c1e88375061e14aa096c22d040608cc5ee85f5025a0be2182c077004e22ac11a8045086a01dc0ba80190906118c19a894f126e0d1c187833b0c8e1984034867d187e23dc4ab806300d625544608909123108d6022843500ee00ac013848308f6140c2c78463046a0c144a8893b11ae25641a3821a846b009c001847b04690c164d58979134226c41e8833706ea0e54010421b87a20cfc01f80eb037d011610d80770056009c001848308f6140c0228235915e01a403188fb17662312022cbf509f22544457893b11ae256401f804507a210dc1a381be843700ac0ba80270032120c28085030b1e0c1410d8235070a0c3427c834f114e24e4034806300d60eb447a88bd122a24244a0434f86620d3c44d88ad06e30dd41e884370a550d3e022806300d60d3c1e8843703b50d3e48d88c3040608b211ac0390a0202941b8421b860a05d4001848308f6140c2ab821b00920c3c3578939086e20f41a7882b05fa08741198914843700e40bd8175004e000c23a847b02c2140c2ab84f9046a300c17c82fd10ba08cc413821b122508d611a8bdd16b208b450f430580ee00e40bd8175004e000c23a848308f605842818557070e0e3c4558937061e08d40318bdd16b2230211ac2f9060a219c17e83a5046a21942a78846871f0c34601894318ba25521c3c077007205d4013847508f614042818557070e0e14254827106ba22ac03188c0870f0be428f82fd06ba0de21c2c501071e2c9c2c08b4286e30d6428f4339866e0ff40104235908e20d4413886f10ba096410d85d705222a5411a42fd8be604b2052c00908ea11ec2808527065a2f641ef8b4280ef11ec03b837102ea0e1c1cc82f9067216740158027001211d428085030aae2c4c196838516be0f341e280a505fa12a412680c102920de21d6c43d10cd0e6623d892c870f0ce40ba802708f6140c2ab85a3025a0de21b8c339004e114c0444343828e0de219cc0090a020ce419684750aae2c4a19cc59d08ea0e141ae847b06ae300c241807700920d6c191859d0b4605d401380050a02) (ReplayFast.packedGroup 6 0x322094c04b143d03263b0835f0e8d030e0618b4b0341030e3b8802d002216e400f82730642003c02c8329002a00240e9828705922b8c50f40a1939e0024033806500a6018c50186fb1322050c025407785ba0b6403b40118ee20c840078059003e0864111813d002223c400f802d05ba0b6c11288b9005a172c02986f5025e04a405080c3036a1b4c2f581370e821b8c29e81eb01921a84395862f0af20a4c14040118432088c3b8802d003e08d40088321001e016402ec0651171004616b8321001e016400482d913fe27f4008830b12fe012c19482dd002a0c8416c81d30b122d2c30e852300ba065426684a8846b0b7416d82258b7214e42258a88827b1c5c10c8223003e04f4478813302821bcc212871a827b0c84007805911e204f409986cf185a1bca10cc71d04321cfa111c771005a0ca416e801505b6088c301856d1516074a111c4570059081e12e8bd316fd02b616d82d9015a0e820ffc775082a1d8a0f5c2690acd075e0048295009506de2888bd6836b06d409e813f0e7506d636981410dad06c62bc828b04f904b6012876d0e921d5c17981d6823f092416d82d9015a0e8422585fc81d70fbc04040b3805a02cc3bb40cf85b23122030c32905ba0b5c096855302e2081a00fc2d9003e12bc16b8234803f082c0678061035624b408f81b504520c84007822300b20784044801f114211b43b48b510059018608f8329002a018405ec22903d501860d8892d019e018426b873f0ade02f2030c061023e24b419480cf0a0a135407589330c06115c1c588fc8363018408f892d03620b7400782d9019612b40758ad112662d4404441ab84861c52067c11f06520b7416b832105b206ac2e580bd005a02cc3a187770452089c1518509019e2adc24385230a5e170a067c32905ae0c840da84c712b6033a0d5c93306520b7416b81ab044a14241688487067205842b687250d621dba0d5c933023e0854004800f064206dc26881ab03fe1dbc02c871d0112013411486530e7e1c941468263102107fe08f8329044614240ff4225823e0b5c004800f064205c4114822305a204b430180591722115c2c541ff8012047c111804d044e0b5c0da84d10356256c2fd860301120ab422582030b9106ae1638b50823f00243b8802d048a1c2c0d582c3058e0af42b78225047609545c78101801e0c84044805900ae07fc08f8c3502022b240824255805a0b1c007832104fe19ec044423b80121dc401681ab058e08ec5c78088844b00b42f7856f058e12bc10a82dd05b208943b7853d0d36061c0c584ad0ed508961948009001e0c84568852501120894026409d827a027430a41ab8ee200b412282310e1612bc2e5821505ba0b6409585fb0a361cfc3b7876b04be14f42b2818b035504ae3b8802d0ade0912024c2d705b20124095424585ae0b6411ac04906361d1a096c2dd05ae04b2103c509090d02ee15180ba835b050c5f441a98bea164a088c55105f900b62c7802c800f001c5ad401b8036107a06bc0690221032e16e82d9099500b649980cb01ae02cc3b98249005a0a8c16681ad0352032c124827504d608d436c8725179e1a8c3118237040d08d625782348477003c190827505c506a60d481ad81961dba0d4c249005a02cc3b982a3017a14f43a381ad042a0b3416e82d903522f6c0c4818b0e3a146c3b541ad849200b41674119826e2322065c24904ee00b4059877305460b32062c04d048900b605e873f018a0c9c01683b70296103c0a5801300120534047804b064e051c068823b01e21b8437386c700fa2332016c0b3064e0b6c19082d9005a094c15182a10eca1bfc21783a1108a1d62016c02d018a09dc165402d835a02cc3b982bb018a09dc004800f0026032c2e38119005a095208cc327064204641cf40cb86520abc11280cb035b24cc0598773018a082c16b80150642004c16c8a4715862e4c0fe85af14b22da40d6874709920c6a0d6c92f0b220c2c4a140c5926606b415880d700260c9c0a580d105ee1bec3758a470e62031447142b1828e035a0b7c16f0371036e06d8a1e816724cc2d880b305ed02ee1948327053a02ea059c5b11266092418280b3076e0ac2059c933060a0edc3a8820b05b21c941d583bd07821d543a386d905c2096c34e80b30ed50c163b885cf0ec102ce17980b285630ca4193800900260f042aa8ae70b1a0a745a0830c84931cfc05ec77112660cec1a783b7017a082c108c2e1060902f649982b105ba0b6c16c87790aa61a741e080bd0ea21c2c36c876b07562a2c2a3825f03161d543988365013a0a2c31482490c4219ac55d83970e4a0bcc1088608860b0ef43a3405d801e0c8402e8719060a1bda1a7c933056203aa1a1c20b0ef20b863b382e10ea101fe3a8807f0e490c7618e873e867f15440bd433b8ee217743b0433985ba0b5c614432f8ec2177c3b742a98552074a18ec7730bae1d82187c55f091d0c3604780f0860b04cc02988b685ef1dbc3b985cd0ee10b962e9876e80e30054004855700e10abe00a818481eb0ca4190829f063903ce07980f5059a303c14e8b0c84ff0024025424580b202220e8c329002a0742046c009002602341dc809484871d9c27a8770814f029c3b3423585ba0b6412682730952049206dc00f0642036a119c23b0dd506b60758932834f06b412181a6842303ac26787468417)) (q (ReplayFast.packedGroup 6 0xca400a827305120a0c0c14047808e1dca04ac6d90e6204fc05788f70c22110421b8196811f004403e808380161d42023c5e9008d0116008800b008a29bc3a8807d8ab2008a022c14b0ec2052c0a1800b008a1d4403e89330ba61dbc03fc3bb019101f6190800f00ae0b1c50f4045801600440228a9b0ab605ec3a940458022050c0a48131001601f42e585e90be61ca4022815b0ee901f6008800b008f1d443b9857d06c501163a986ff0db61564011809b04b602c2011c2d705b6101c1c8400b8022011405e80230ab62aa40bd800b1862011c5378143064e0c8421787610ee61b6437d826508320a6c06b88ac808f008c0088c1d0012302400780230022002c618826b017a0c843b086d9011204fc02b82ab035e06b42f98100801700440118aa906e6002419080130096023c00580b901460222011c00906e6004c0238095017a05b402580450022003c375807f0ec204ec1f880b712ee008c4ee806304360b0434589bc808f0114008800901aa02942e585e90be602dc39287730ede096403e80830db21ab413a8149008e0134141871d03120a6431680990181011e03e86d9029209d4023807d0db20524007832101e5029649980d5017a002400783210e4a1d8405286d9027e01f446480f50286226c02b8063116903d6464844115a6234a052c2750292029206ac011008a0dcc004801300f6024c13a8149016e029658082cd0546029406a40b785ba0b5c2e585f30e4a1dbc2a7820702c204940b280b70ecd03ce02b808881ab0a8c14f8251017a0b7416c871d0df603d43b98761026a12b406a8a10817b0dcc00883270012004c2fa80bd029610140d4810d00de041457580f2817b0dcc00880090026046455480bd011e094c00541198012012c1b98013012a04ac0048013012a0c9c08c814701a2114c11941198012004c04a86eb0db201fc08c412b802217d40a68ab4824b1c940b18714821b00442fa814b080a06a4037810881d708e431381a6817b2aa42fa800900262d0452b814d011d02de2ab8570814f0b7416d8125014e01742ab8a8e80bb0b7416c80b709490116022870b0b960ca400a80bd00b90356288876a80bb09cc0ce4045808a017438540c581aa1064378405d802224cc2fa85f304e60314075819500ee133407a82c9001e0c8402e80571766051405683ca80bb09cc004805d037103ae49980c5002217a41b98329002a0024190851f01d60afc0868213143e012c077824a821b0c8400780571766051405683c681d724cc06280eb04e6003c19082ab059103ae49980c50012022402681e503bd0316004800f06420b1c11480c4808b24cc004800f0642011416382bd0e160a24062c2270189011600889330be617a407582c5057e012416c82dd016e12944998321021a02cc3b9876f0ed61d9c02286a10d0a076438e821303222d1a08fc1f70021043600882dd05ae155c0fb848681d70b6416e80110bd202dc25285f305ae0b6c07580b30aae121c2468599168503ae007832102d60aac1648273009103562098415015a1c1a02ecc09143d00b602e88f0803f05e409b401181aa0044385802d00220184135801f06520b5c004821d042e1c5438e8653053e1414075804b00d6019c4c9802512d103ae3b8801100c2007c016826b05920c9c0078321153625240a5875100ae10240758760805b004406a8061003e0914257877102561dbc086802d0b961c945508161172a1a8c31182dd05ae0b6c385821702ca1c743b3816f0db208dc3a8855d091e14e427985750a85043601685cb0e4a2a840b0870b043a085c38a871d03e613cc0e385430af21cc206ac01f1225032e16e82d7091a299424340b786520024007832100260b64138826f0a3d018638582210e7d004600f832905ae0c8400881910ee200b406a84f3025e02dc0b0810d00c205c408f80cb0bda147c615802503ca05d2096c1c70e61047e01685cb05ba0b64392876f154212bc050cab701410186008810d04e602dc0b0812f01aa1dc401685cb0322007c0d580610e4a1dbc55084af0381043605b8161025e03543b8802d0b96047c0d580610e7e1c943b789d70219047e09787710022007c08f40b7825e1dc4008801f0012063c05b804d023f071c09e40b785b20b740088771005a063c0c8801f037209ec2fd851b037a12bc13c812f01aa13cc2e5832905ae003c19081f3035602dc269855d143e015c012811f02ba04b438886cd0e2601f40fc416f853e075a09ec02d0b96244c036873f0e4a1cc412b828b0c7606c2097c0d50022064400f826d02de04ba09bc2dd05ae0c3a097c32905ba06ac0b9855f016d035600f892f00122d6c061c913017701ac45240b38ede02863b584b10ecd00463b880110ee6004419083290a4a01dc05d80610142086428280b30b96007c16b85770e3a1dac3b3818d0a2206dc22d8a2114461b0c23380d481430ca419085250ee61c74190800f00b2007c3b58511014102ee00880b306420ca429280770bf602ec3b887730b961c742bb876b031a14440db86c30d0e1dbc5ea876681771dc400885f90b960c841948525003e030c12880bb0abe1c743b980770ed615dc13981b70d821b0c31186a50ede06ec39240c384e6115c164406189a20182008c011002a0ca4154401186520c843b8802d002217bc0618523032a0b7416c84a9099a) (ReplayFast.packedGroup 6 0x86415940238012003c0a98010803f082c00783b70422004400783c10db200241db87510aa20054392800b05ba0b5c16d877900c21c2c075853902c20494281895a802b00241058933001e002c00882d90ab605ec39f87730baa1dbc1db83c107560ef436c87550e8e0b841a1869d0e161dac0c5806101390026008800f0be2002401d855b008e008c04c801504c6172c0228291003e0ad2023c49305ba0b5c2578107016605cc246401f8c7a1a9404c801f0029008e01d80990022002c0114045801e00442f387728077003c00885e70ee6026401d8047012615ec14880150b961c9413e831f0c6500ee01d872501320a4400a82630022172c3988045182a0ae2022c13902661bac5f186fa8077026414880150012124c00780110be2172c392826305ba0b5c34888110c7a12bc05986250aae12340b08c1e802b003c00885f10edd002600780110be21dbc04c800f0022179c2e582630ed6017425780150e4a2e5435086a90d461ab43178abd0c3e188c303803b0022003c39285e700ba12bc3b9809906520b7416d83210a72155c3b381670e2a14543988093038e149403b80088077026400780110bce1dcc14885cb001615d42c185b50e62143c348807700c10056008800f0bce017425780990ee60a4413185cb00160b7416d82d90ab614e42ba856b0d421ab455e86070b6a0ad42878a430431002600a80090132003c00885e70b96002c19482dd06420b642928231014a12b4099818703ee2be40e9804b17c61bc437c81650349008e0308985008d007e13185cb0ad5003e041800f00220b7416d89330b4201c2007c00b0022002404a804b009a014c2ad8c31004626140bd81b500fe24cc007811f01ce022c00f86db0ea61c3c130822105720e0431e807b0d4a03c427f8774803f003c02980110ab605ec0048095009a012c03f8933023e039c045801f1862002c0da898500761b5c384872f0eb608840228247039500ee0088009012a013402580530ab601fc499800f023e16b42ba817b01ce022c00f8c31001606d44c2802300be0984024803b0e5a1d3c38283610089017e36886cb0442097c15c8639157a304460986c90826105405686d4809300440048095009a012c029855b00fe24cc007811f0b5a15d40bd80e7011630c400581b5130a098401d84ff00920884022838100fa1cca024c07f126600440298009012a01344c2870d0ade0122022c26105b60b6411082b9070218f431c807b0c262af455380f1016a304c127805f0ead003e03f801100a6156c0bd8009012a012c618800b036a01344c280230e76003c36987370e021d143958265008a1b0c352861309fe02bc3a0807d80f603c2029c00b00fa1cfa022c57b052e16c460885b7008a1bd2007c00b0e7600440048095009a012c194832705ae003c190858317c6071c18b80570dea1c5c39e813500a622dc0778a470e8a10bc5728b5b083227444ea846d138d01f63b0801100fa172c2eb85df0ee613f43b7407d828200440048095009624cc08f807d0afa179418885ad011e095c042873105160adc31e86a5011a1dba042c01100120254026804b001e0c845238be301de015c0f0812680fb050404a80110146026c2978583011602142a6807d01621ab430382b6810b004404d8583011624cc08f814100120254026872504ae02dc0498773010a0ada05bc9330022002402682d7125e244c0e189030ade040c3b3846901d102c62b38b7f0ad614fc25780cb0e45029615c82ed05221c7a03ec72700fa1cca04dc933023e026a051c933001618041e180c88137002c2ff407d84ae1dd45e48639157a304c608841303fe01f437e4095812a0b5c0418933023e02fa04cc00b0e7d020e0058011063a0cfc041409580fe24cc008891305ae01ac033899312d207dc0124093801604b410c408f8022156c392408d96fe159c2a0872081170a4414587348047022c011403b85221a843568abd0c0e16dc15c822100750216318851480ff002c03f8083865e1cfa03fc5cb001600442a88617063901f60568756808f087c38a4045882602b439c84150e8900ee062870e8017011c00480450096004400585f501b60b3a005c04700120114025800b0027060403681ae8017002c3a8800f064201fc01d807d00fe0114009814f022e0c84007820500b1004e0048013162901fe0238009008a04a203ec047001201140258a1f05ae0b6c008855907220044023832905ba0c8410585a5004901c62cd8538808f011c1638009008a012c0388011008a002c19482dd002a0b6c00987510ab214e414285e2808f011c499807d00fe0b943b0407f808e01fc041407d8022020c2ac806f82f61dca023c20b008a002c008832905ae0b6c3a884030ab20e441da808d0e8e30740678a8d0b55011600883270012004c0228085008e10140d4810d00de01f40828b4117ee024c0ac8583161a11640908088808f011c3b04085808e00442fa876080fb0ca419382dd06420a7415085a51619011e03e804703a101f60088045011e003c19085830c3a03ca023c0110016011c3a8808500f9011e022808f008e01c41674047808a023c023807181ca0222023c011008a023c04c804705ba0b6c0fb81f300e214e42c1859b021201ec04a40478022002c023408f808a0044005808f00f603fc5cd808314da0cf404a80468133))) (q (q (ReplayFast.packedGroup 6 0x7ec03b805b187201541918325001a03b40e681d5125e24c4466839b09c2183c5584079924a01ce34a8026803f007c04f4027965e029200fc01f06260bfc1f08072803f009c00f831305fe16e4039407783f61974006805480e7298c1bf8c3280cb019447a405f8b660d4202bc5cb0079013e19b83fd05cd005e180848b002d012e3058340807b244c004c03d0012249201ec0250079002649780c30012011e53b8c4c8013313449580c300120ccc1a38a7514c203bc0ea80470096250c04088e905aa010e355804307aa2554485808305f5012e53a80d9068e0f4400c8463124e0b5453081d514ea03bc01e88e30d56279c4984047886e24a200cca6317fe0dcc18481688013011c00c80c30052049c5308b590d6a2e5c1ab8037038a0022023c0c314ee006601e804705e2030c16f804d009612bc0248315003211645318c330d3e2fe44338a67074e220c3bd826901f615aa025c3130095013601b8357005203f45378a6116b21ad40e48117038a01e403040479606030a01dc357006e2fe434f88df07460e9c22e803b008d012e5318c330d3e1174599404986ae0c546198a63006e0c0c24d8bf900460e9c23e84a10c6e20ec01dc071074617e42c2808700c100b64be85c10b0e0182015c91300b2013c052400f809a043c2ef85d71129002e0058b61001d009e1f5804a803f0d4c06e40158d2a00aa007c02d00be003c00581f10145003e0058a6500162d8402f802d001e002c532800b03da017c04980490b3e138c00f85e9058600545a4851f1732117c1138096802b012400f802d00be024c2f48111001607b45bc859909c6009c116803b06ba005200fc00b03da007c101822e803f00b402f80a2802b0c6c042801505f22d0c126815700e6007a01dc03b044e1482024c00b14ca015c024800b16ba022a024c00b09c611d4240807b0016017c0168049012a138c1ae8077013a08b204aca65001d024e00581e7178d01ce039817c8117017c04a40878b0e14e41b583690791021628989a480fb01f400c405191060144442407d888a21b421e8a0a80bf002c5328049014d01462e68886802f02a400b404d910e220c2ea885e809316540054019887e017a005c0190116002c024804d005a22fc0428051010d002e0268019005a01f448b805700150136045801909c630bc5b883db0549012e22189008033022c016801900ae012c02688bf010b019c48b404b8096250c45f894506620104033806507a210dc48b88f303de2d4c5b78a6f126a03640df88d0809b138c1ac8061010a07bc026401980ae0064045804f024d0136050804c80af073c045404d8a0e2a8c502401981162dc41aa84e3042a07bc2838a050aae01c42d480a116de0134530800300ae013400c800314c2036427180a10a0e2dc450285570b1e0f3c2878b6501de117404980df00ca23da049c35506060c24271809f0156076c33689390cae0d1c04940ab86620fec04fc44311f1015e1f4809f06d61272004c00900ad029e1538a1e8117022c052c8a500c6029a045c2a70115024e1aa826701260c1a045c0ab014a022c016806b122d022e016808b128e2d8c33c408b89ca12bc04540ab805a22a2052c02d01472a0c454405782ee015a04ac02d001f003c4b580671319003e035800e80970d1c1a589d2805b00b404a804b039e004a025c2f1005a012c272808b88be1972016c095011223cc036808b0059025662c80a300960bc404a40a189c60d6448380608097029404580a1014a012c04440a1809e02945b180a1014f144c44c40a5814a004c05088f300da073c45c40a5809e029450f811315f90296051820d0d062b645238adc8147013c50f40a180ca23cc0278bae8117277c5c8404f83d2001c077804e810f07f40f1808b130e291c0aa808716920cf401d822a813f14d41f485330919027604e8b0e80f3005c1b78078813b094454b8aac8137238c07189288133083c51e890903662b12015c35d15a228f400680350226046c015407d89c607f40f18b7d167a2f1c1b6855708be057c0fe898700fa262204ac1fd03c606144c3822f08be0aec1638a590a420d64549405983c6198c32e81fb001a016402a817f02262db2049c3930839023e07780c6811b1b1445d400783d2139c0038192811707f44c38a470a4102161ac83e109d60182041c309174d01fe1eb835b00c101ee1ac806f00f501f61ac807100f70d64527806080a707740294009801202aa03bc00912cd01c60048bd880df00245cf406180120cb200bc009002d017e4368a0e80bb1a4c04440458b760112029c3331499012e101835d00b62b440068bf309da074c0198a3f02aa03dc11885890242244453940498012138c4b3835d0d32012411e84990a0a2d5c4f2826680930024271835d048228aa023c3cd00460f2a022c35902a900ee0ca84c7152d008e2ae8366803f00240cc819f002d00562608a9705f100464b181a3121d003e03189c88017019c45f400980161cfc0088015001e1dbc00f800912661754037401f895e0b7416c85570142029a007c015095e082c00783bd019e1d1a00ac0091266002c008873f003e1dbc2ea8773002a155c0bd401580161cfc008800f001224cc00f876f0baa1dcc52586fb051e04cc2be80150e4a095c10580230ea20b843a383a90eaa027c3338bcf08261ab42e28607055a) (ReplayFast.packedGroup 5 0xc03688f318de0014001804712520014001835b000201b44798c3914c2072403083df079e08240f2806f0246047400682d5000e2c1453a80d903aa0ccc00c844d08c600e45918a5f0eba20ac4858010801b0004493400b976604741ad8033006a007402d40018002006a004c201125900061538001001222b435a8005000608540098113113a0f541ab8037000e13cc45984e1001600f2004c2a700110006002800300da0dec44f82a706f6298463088dd16b2001c47f800111ee072403f4009800a000c10a800709e600241ab803700520ddc18982e905d62e3401e8bf90d3e237c1c483a30076297452d8017005a1afc12680fd181e003a004c31906fa001c002800309e61adc0044007800e24ba004c215009a0d5c18a8a630d3e2fe46198471098a008c024800900e20e8c03e802d00a100160028067000e001410a80251175001e00f8007001a0052003c0070029007e626800480372584002401581760016002891303360172002c00512262c6400a40059226000c0158015125e24a4002839b125610dc00d88e3011e03bc481846d011a010416981e1166e247c49888cd1776190c010401b811a00bc07c88cc800b244c00a801b000a238a00dc913002a24a4015892f0006078448f88cd01c20dd400d8c0b1205006e1e982d3009e0b9c3288643008a315c49840158056244c001823f114900360778b72800b03bc08a83e301a200145984003922600543628003117a003449b80151632019200ac00d000624dc453801f126a01a403188f5117a009c00a8063117a01a447a8697126a006c49f402780c622f403488f516c624fc34b801b80c622f403488f50036016449e401b80d223d403188bd11b224e400d807511c9006e48281dd09c201a447a82d5066a006c04888ce803f000c34a8ab8801710f402f4003965e00340398929003e1aac044800b0006029200fc0a50d2600340398027014a00344948075125e0e0c229801e804f24a40528931124e13844528027007e1a5c481403f83f630e403a88e312560ccc1a6868900a624b2013c1fb187201d423f890311c6077427082d5066624ac1a6801b0d1213ec231838d1199000e5688003041e2d8c1c1845305de2a5c58e832b09d613a420484890aae02642d3401f80ee198c5b680cd0811000627083d314ea036453081d506920cc435a837b0216007c00080190d12034a006c00d122500766368ada801b249403c80270d8a009c00681510d1900360138693124e003445283eb013600fc16a802703f61a5c61c88eb1262240c00e8055125e2eec0ee804a80ab0164013400d924e009c452803f02260d1416a833107d6)) (q (ReplayFast.packedGroup 3 0x13cc023800d0002015c22a4001800a000c023800900da23cc0408c6f00020014001806d11e6011c0048081187207d45d9803106b6250c006835f000e00a44aa84e105ea01bc24a8b8712a100260068007000a000c27982150882006c01e8005000601b44798c6f000a000c000806d11e60034220800b05aa0d6c53a80ef14c20754014806f03ca001c0088b870011002e005894c801b001c0028003000201b44798b0514ea03bc53081d5008e0ccc00682d50036003c009894f008623a2009c001000a000c03688f314ea03bc00d800f001a0b5458280d914c20754475801908c61aac008c0071262279c471400f800a) (ReplayFast.packedGroup 0 0x5124a0014001806b114a00140018007042a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16868 : (runProg 6 (evenMask 217) (s16868,get4 s16868 0) p16868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h4 h8 h30 h56 h68 h85 h94 h102 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5985 u4 4) u30 30) u68 68) u94 94)
  have u89 := (R (R (R (R Z5986 u4 4) u30 30) u68 68) u94 94)
  have u59 := (R (R (R (R Z5987 u4 4) u30 30) u68 68) u94 94)
  have u123 := (R (R (R (R Z5988 u4 4) u30 30) u68 68) u94 94)
  have u40 := (R (R (R (R (R Z6831 u4 4) u30 30) u68 68) u94 94) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s16868 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5184,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1182,Z7430,Z1182,Z1182⟩,Z2361,(R Z3315 u120 120)⟩,⟨⟨Z488,Z5841,Z488,Z488⟩,(R (R Z1473 u21 21) u25 25),Z2585,Z3760⟩,⟨⟨(R Z718 u94 94),(R (R Z6792 u4 4) u68 68),(R Z718 u94 94),(R Z718 u94 94)⟩,Z1813,Z2784,Z4272⟩,⟨⟨Z932,(R (R Z6935 u30 30) u94 94),Z932,Z932⟩,(R u108 Z2147 108),(R u121 Z3137 121),Z5063⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5309 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1218 8),Z7650,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2406,Z3563⟩,⟨⟨(R u91 Z544 91),(R (R Z6717 u4 4) u68 68),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1585 91),Z2630,Z3858⟩,⟨⟨Z765,(R (R Z6827 u4 4) u68 68),Z765,Z765⟩,(R u101 Z1894 101),(R Z2854 u120 120),Z4436⟩,⟨⟨Z985,Z6997,Z985,Z985⟩,(R Z2222 u123 123),Z3196,Z5086⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z5503 u56 56) u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R (R Z1356 u89 89) u94 94),(R u40 Z2449 40),Z3620⟩,⟨⟨(R Z612 u68 68),(R (R Z6742 u4 4) u68 68),(R Z612 u68 68),(R Z612 u68 68)⟩,Z1649,Z2663,Z3882⟩,⟨⟨(R u8 Z797 8),(R (R Z6847 u4 4) u68 68),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u37 Z1915 37),(R u57 Z2949 57),Z4544⟩,⟨⟨(R Z1040 u68 68),Z7070,(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u108 Z2268 108),(R Z3258 u123 123),(R (R Z5134 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R (R Z5747 u56 56) u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u27 Z1400 27),Z2537,Z3691⟩,⟨⟨Z678,(R (R Z6767 u4 4) u68 68),Z678,Z678⟩,Z1726,(R u37 Z2703 37),Z4140⟩,⟨⟨Z883,(R (R Z6878 u4 4) u68 68),Z883,Z883⟩,(R (R u40 Z2032 40) u56 56),(R u121 Z2982 121),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u85 Z1124 85),Z7232,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u101 Z2316 101),(R Z3285 u56 56),Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5190,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1188 85),Z7449,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2376 u102 102),Z3341⟩,⟨⟨Z501,Z5850,Z501,Z501⟩,Z1553,Z2589,Z3810⟩,⟨⟨(R Z723 u94 94),(R (R Z6800 u4 4) u68 68),(R Z723 u94 94),(R Z723 u94 94)⟩,Z1818,(R (R Z2803 u102 102) u120 120),Z4288⟩,⟨⟨(R u27 Z941 27),(R (R Z6971 u30 30) u94 94),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2157 108),(R u121 Z3144 121),Z5067⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5383,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1238,(R (R Z7693 u30 30) u94 94),Z1238,Z1238⟩,Z2429,Z3572⟩,⟨⟨(R u91 Z554 91),(R (R Z6722 u4 4) u68 68),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1592 91),(R Z2644 u123 123),Z3862⟩,⟨⟨Z772,(R (R (R (R Z6833 u4 4) u30 30) u68 68) u94 94),Z772,Z772⟩,(R u101 Z1899 101),Z2858,Z4468⟩,⟨⟨(R Z1013 u4 4),Z7022,(R Z1013 u4 4),(R Z1013 u4 4)⟩,(R u108 Z2254 108),(R Z3207 u94 94),Z5105⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5634 u56 56) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u108 Z2462 108),Z3637⟩,⟨⟨Z647,(R (R Z6749 u4 4) u68 68),Z647,Z647⟩,(R Z1653 u94 94),Z2681,Z4056⟩,⟨⟨Z815,(R (R Z6853 u4 4) u68 68),Z815,Z815⟩,(R u40 (R u37 Z1961 37) 40),(R u57 Z2953 57),Z4580⟩,⟨⟨(R u85 Z1072 85),Z7109,(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u108 Z2273 108),(R Z3263 u123 123),Z5148⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),(R (R Z5775 u56 56) u120 120),(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,(R u27 Z1404 27),Z2554,Z3719⟩,⟨⟨Z686,(R (R Z6773 u4 4) u68 68),Z686,Z686⟩,(R Z1760 u102 102),(R u101 Z2738 101),Z4172⟩,⟨⟨Z911,(R (R Z6890 u30 30) u94 94),Z911,Z911⟩,(R u121 Z2096 121),(R (R Z3076 u44 44) u59 59),Z4688⟩,⟨⟨(R u85 Z1131 85),Z7251,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2325,Z3294,Z5171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5214,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,Z7481,Z1194,Z1194⟩,(R Z2381 u102 102),Z3432⟩,⟨⟨Z508,(R (R Z5859 u56 56) u120 120),Z508,Z508⟩,(R u27 Z1560 27),Z2593,Z3818⟩,⟨⟨Z749,(R (R Z6805 u4 4) u68 68),Z749,Z749⟩,(R (R Z1842 u4 4) u44 44),Z2824,Z4320⟩,⟨⟨(R u91 Z967 91),Z6980,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2168,Z3172,Z5072⟩⟩,⟨⟨⟨Z88,(R (R Z5408 u56 56) u120 120),Z88,Z88⟩,⟨(R (R Z1252 u72 72) u120 120),Z7755,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2433,Z3591⟩,⟨⟨(R Z588 u44 44),(R (R Z6728 u4 4) u68 68),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1606,Z2649,Z3868⟩,⟨⟨Z777,(R (R (R (R Z6837 u4 4) u30 30) u68 68) u94 94),Z777,Z777⟩,(R u40 (R u37 Z1907 37) 40),(R u121 Z2932 121),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨Z1022,Z7027,Z1022,Z1022⟩,(R u108 Z2258 108),Z3211,Z5109⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5675,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1387 91),(R u108 Z2473 108),Z3658⟩,⟨⟨(R Z666 u69 69),(R (R Z6755 u4 4) u68 68),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1658 u94 94),Z2688,Z4076⟩,⟨⟨(R Z827 u72 72),(R (R Z6870 u4 4) u68 68),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z1972 37),(R u121 Z2973 121),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z7132,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u37 Z2278 37),Z3268,(R (R Z5153 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5796,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1424 91),Z2570,Z3745⟩,⟨⟨Z701,(R (R Z6781 u4 4) u68 68),Z701,Z701⟩,Z1765,(R u101 (R u85 Z2746 85) 101),Z4192⟩,⟨⟨Z922,Z6905,Z922,Z922⟩,Z2112,(R u108 Z3098 108),(R (R Z4716 u56 56) u120 120)⟩,⟨⟨Z1140,Z7282,Z1140,Z1140⟩,Z2342,Z3302,Z5176⟩⟩⟩,⟨⟨⟨⟨Z35,Z5278,Z35,Z35⟩,⟨(R u8 Z1209 8),(R (R Z7512 u30 30) u94 94),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2392,Z3441⟩,⟨⟨Z512,(R (R Z6713 u4 4) u68 68),Z512,Z512⟩,(R u27 Z1571 27),Z2621,Z3824⟩,⟨⟨Z757,(R (R Z6823 u4 4) u68 68),Z757,Z757⟩,(R u108 Z1858 108),Z2849,Z4384⟩,⟨⟨(R u91 Z977 91),(R (R Z6988 u30 30) u94 94),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2197 108),Z3186,Z5082⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5481,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1331 u25 25),Z7837,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2438,Z3614⟩,⟨⟨Z592,(R (R Z6736 u4 4) u68 68),Z592,Z592⟩,Z1631,Z2656,Z3876⟩,⟨⟨(R u8 Z791 8),(R (R Z6843 u4 4) u68 68),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u37 Z1911 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4524⟩,⟨⟨(R Z1036 u68 68),Z7036,(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u108 Z2262 108),Z3240,Z5114⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z5689 u56 56) u120 120),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u27 Z1396 27),(R Z2485 u104 104),Z3668⟩,⟨⟨Z671,(R (R Z6761 u4 4) u68 68),Z671,Z671⟩,(R u101 (R u65 Z1698 65) 101),(R Z2695 u120 120),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6874 u4 4) u68 68),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1998 101),(R u121 Z2978 121),Z4648⟩,⟨⟨Z1108,Z7178,Z1108,Z1108⟩,(R u101 Z2307 101),Z3276,Z5158⟩⟩,⟨⟨⟨(R Z455 u89 89),(R (R Z5812 u56 56) u120 120),(R Z455 u89 89),(R Z455 u89 89)⟩,(R u91 Z1428 91),Z2578,Z3752⟩,⟨⟨Z708,(R (R Z6788 u4 4) u68 68),Z708,Z708⟩,Z1799,(R Z2775 u56 56),Z4232⟩,⟨⟨Z927,Z6913,Z927,Z927⟩,(R Z2140 u44 44),(R u57 Z3112 57),Z4988⟩,⟨⟨(R u85 Z1176 85),(R (R Z7349 u30 30) u94 94),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2351,(R Z3311 u120 120),Z5180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5187 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1184,Z7432,Z1184,Z1184⟩,Z2367,(R Z3316 u120 120)⟩,⟨⟨Z497,(R (R Z5847 u56 56) u120 120),Z497,Z497⟩,(R u85 Z1488 85),Z2586,Z3763⟩,⟨⟨(R Z720 u94 94),(R (R (R (R Z6795 u4 4) u30 30) u68 68) u94 94),(R Z720 u94 94),(R Z720 u94 94)⟩,Z1814,Z2797,Z4276⟩,⟨⟨Z933,Z6941,Z933,Z933⟩,(R u108 Z2154 108),(R u121 Z3138 121),Z5064⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5354,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1228,Z7685,Z1228,Z1228⟩,Z2417,Z3564⟩,⟨⟨(R u91 Z546 91),(R (R Z6719 u4 4) u68 68),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1586 91),Z2639,Z3859⟩,⟨⟨Z768,(R (R Z6828 u4 4) u68 68),Z768,Z768⟩,(R u101 Z1895 101),(R Z2855 u120 120),Z4448⟩,⟨⟨Z1002,Z7004,Z1002,Z1002⟩,(R u108 Z2250 108),Z3198,(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z5505 u56 56) u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u27 Z1364 27),(R u40 Z2450 40),Z3632⟩,⟨⟨Z618,(R (R Z6743 u4 4) u68 68),Z618,Z618⟩,Z1650,Z2667,Z3883⟩,⟨⟨Z806,(R (R Z6850 u4 4) u68 68),Z806,Z806⟩,Z1958,(R u57 Z2950 57),Z4548⟩,⟨⟨(R Z1041 u68 68),(R (R Z7071 u30 30) u94 94),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u108 Z2269 108),(R Z3259 u123 123),Z5135⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z5749 u56 56) u120 120),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,(R u27 Z1401 27),Z2541,Z3694⟩,⟨⟨Z680,(R (R (R (R Z6768 u4 4) u30 30) u68 68) u94 94),Z680,Z680⟩,Z1734,(R u101 Z2729 101),Z4148⟩,⟨⟨Z894,(R (R Z6879 u4 4) u68 68),Z894,Z894⟩,Z2064,(R (R Z3073 u44 44) u59 59),Z4664⟩,⟨⟨(R u85 Z1125 85),(R (R Z7238 u30 30) u94 94),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u101 Z2317 101),(R Z3288 u56 56),Z5165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5191,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1189 85),Z7474,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R Z2377 u102 102),Z3372⟩,⟨⟨Z504,(R (R Z5853 u56 56) u120 120),Z504,Z504⟩,(R u27 Z1554 27),Z2590,Z3811⟩,⟨⟨Z724,(R (R Z6801 u4 4) u68 68),Z724,Z724⟩,(R u40 Z1819 40),(R Z2804 u102 102),(R (R Z4300 u56 56) u120 120)⟩,⟨⟨(R u27 Z945 27),Z6972,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2158 108),(R u121 Z3150 121),(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5399 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1249 u120 120),(R (R Z7696 u30 30) u94 94),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2430,Z3578⟩,⟨⟨(R u91 Z555 91),(R (R Z6725 u4 4) u68 68),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1596 91),(R Z2645 u123 123),Z3863⟩,⟨⟨Z773,(R (R (R (R Z6834 u4 4) u30 30) u68 68) u94 94),Z773,Z773⟩,(R u101 Z1901 101),(R u57 Z2917 57),Z4472⟩,⟨⟨(R Z1014 u4 4),Z7023,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u108 Z2255 108),(R Z3208 u94 94),Z5106⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5668 u56 56) u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1379 91),(R u108 Z2467 108),Z3639⟩,⟨⟨Z656,(R (R Z6752 u4 4) u68 68),Z656,Z656⟩,(R Z1654 u94 94),Z2682,Z4060⟩,⟨⟨Z819,(R (R Z6854 u4 4) u68 68),Z819,Z819⟩,(R u40 (R u37 Z1962 37) 40),(R u57 Z2954 57),Z4584⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z7112,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u108 Z2274 108),Z3264,Z5149⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),(R (R Z5779 u56 56) u120 120),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,(R u91 Z1421 91),Z2558,Z3722⟩,⟨⟨Z689,(R (R Z6774 u4 4) u68 68),Z689,Z689⟩,(R Z1761 u102 102),(R u101 Z2740 101),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨Z914,Z6892,Z914,Z914⟩,(R u121 Z2102 121),(R (R Z3077 u44 44) u59 59),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z1133,Z7253,Z1133,Z1133⟩,Z2329,Z3296,Z5172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5215,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1199,Z7482,Z1199,Z1199⟩,Z2382,Z3434⟩,⟨⟨Z509,(R (R Z5863 u56 56) u120 120),Z509,Z509⟩,(R u27 Z1564 27),Z2594,Z3820⟩,⟨⟨Z752,(R (R (R (R Z6818 u4 4) u30 30) u68 68) u94 94),Z752,Z752⟩,(R u108 Z1846 108),(R Z2829 u56 56),Z4336⟩,⟨⟨(R u91 Z970 91),(R (R Z6982 u30 30) u94 94),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2170,(R Z3180 u30 30),Z5074⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5412 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7762,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2434,Z3593⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z6729 u4 4) u68 68),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,(R Z1627 u30 30),Z2650,Z3873⟩,⟨⟨(R u8 Z785 8),(R (R (R (R Z6838 u4 4) u30 30) u68 68) u94 94),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u40 (R u37 Z1908 37) 40),(R u121 Z2933 121),Z4504⟩,⟨⟨Z1026,Z7029,Z1026,Z1026⟩,(R u108 Z2259 108),Z3219,(R (R Z5111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z5676 u56 56) u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u91 Z1388 91),(R u108 Z2474 108),Z3661⟩,⟨⟨(R Z668 u69 69),(R (R Z6758 u4 4) u68 68),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2689,Z4080⟩,⟨⟨(R Z828 u72 72),(R (R Z6871 u4 4) u68 68),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u101 Z1995 101),(R u121 Z2974 121),Z4620⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z7140,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u37 Z2285 37),Z3270,Z5154⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5799,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1425 91),Z2571,Z3746⟩,⟨⟨Z702,(R (R (R (R Z6782 u4 4) u30 30) u68 68) u94 94),Z702,Z702⟩,Z1773,Z2753,Z4200⟩,⟨⟨Z924,(R (R Z6906 u30 30) u94 94),Z924,Z924⟩,Z2117,(R Z3100 u123 123),(R (R Z4720 u56 56) u120 120)⟩,⟨⟨(R Z1147 u94 94),Z7286,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2345,Z3303,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5282,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1212,(R (R Z7519 u30 30) u94 94),Z1212,Z1212⟩,Z2401,Z3449⟩,⟨⟨(R u27 Z518 27),(R (R Z6714 u4 4) u68 68),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1572 27),Z2623,Z3830⟩,⟨⟨Z758,(R (R Z6824 u4 4) u68 68),Z758,Z758⟩,(R (R Z1867 u68 68) u104 104),Z2850,Z4396⟩,⟨⟨(R u91 Z979 91),(R (R Z6990 u30 30) u94 94),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2198 108),Z3187,Z5083⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5487,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1353,Z2439,Z3615⟩,⟨⟨(R u108 Z598 108),(R (R (R (R Z6737 u4 4) u30 30) u68 68) u94 94),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1640,Z2657,Z3879⟩,⟨⟨(R u8 Z792 8),(R (R Z6844 u4 4) u68 68),(R u8 Z792 8),(R u8 Z792 8)⟩,(R u37 Z1912 37),Z2946,Z4528⟩,⟨⟨Z1037,(R (R Z7042 u30 30) u94 94),Z1037,Z1037⟩,(R u108 Z2263 108),Z3245,Z5117⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z5702 u56 56) u120 120),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u27 Z1397 27),(R u57 Z2490 57),Z3670⟩,⟨⟨Z673,(R (R Z6762 u4 4) u68 68),Z673,Z673⟩,(R u101 (R u65 Z1703 65) 101),(R Z2698 u120 120),Z4120⟩,⟨⟨(R u65 Z866 65),(R (R Z6875 u4 4) u68 68),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1999 101),(R u121 Z2979 121),Z4652⟩,⟨⟨Z1111,(R (R Z7191 u30 30) u94 94),Z1111,Z1111⟩,(R u101 Z2310 101),Z3277,Z5159⟩⟩,⟨⟨⟨Z459,(R (R Z5824 u56 56) u120 120),Z459,Z459⟩,(R u91 Z1429 91),Z2580,Z3754⟩,⟨⟨Z710,(R (R Z6789 u4 4) u68 68),Z710,Z710⟩,Z1801,(R Z2776 u56 56),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z929,Z6916,Z929,Z929⟩,(R Z2143 u44 44),(R u57 Z3118 57),(R (R Z5038 u56 56) u120 120)⟩,⟨⟨(R u85 Z1177 85),Z7356,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2353,(R Z3312 u120 120),Z5181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5188 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1186 85),(R (R Z7438 u30 30) u94 94),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2371,Z3337⟩,⟨⟨Z498,(R (R Z5848 u56 56) u120 120),Z498,Z498⟩,(R u85 Z1493 85),Z2587,Z3784⟩,⟨⟨(R Z721 u94 94),(R (R Z6796 u4 4) u68 68),(R Z721 u94 94),(R Z721 u94 94)⟩,Z1815,(R (R Z2800 u102 102) u120 120),Z4280⟩,⟨⟨Z935,Z6942,Z935,Z935⟩,(R u108 Z2155 108),(R u121 Z3142 121),Z5065⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5359 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1229,(R (R Z7688 u30 30) u94 94),Z1229,Z1229⟩,Z2418,Z3566⟩,⟨⟨(R u91 Z548 91),(R (R (R (R Z6720 u4 4) u30 30) u68 68) u94 94),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1590 91),(R Z2641 u123 123),Z3860⟩,⟨⟨Z770,(R (R (R (R Z6829 u4 4) u30 30) u68 68) u94 94),Z770,Z770⟩,(R u101 Z1896 101),(R Z2856 u120 120),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨Z1011,Z7005,Z1011,Z1011⟩,(R u108 Z2252 108),Z3201,Z5099⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z5583 u56 56) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u27 Z1365 27),(R u40 Z2455 40),Z3633⟩,⟨⟨Z621,(R (R Z6744 u4 4) u68 68),Z621,Z621⟩,Z1651,Z2675,Z3891⟩,⟨⟨Z809,(R (R Z6851 u4 4) u68 68),Z809,Z809⟩,(R u40 (R u37 Z1959 37) 40),(R u57 Z2951 57),Z4552⟩,⟨⟨(R u85 Z1069 85),Z7078,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u108 Z2270 108),(R Z3260 u123 123),Z5137⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),(R (R Z5757 u56 56) u120 120),(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,(R u27 Z1402 27),Z2551,Z3708⟩,⟨⟨Z682,(R (R Z6769 u4 4) u68 68),Z682,Z682⟩,Z1735,(R u101 Z2734 101),Z4152⟩,⟨⟨Z898,(R (R Z6880 u4 4) u68 68),Z898,Z898⟩,(R u57 Z2067 57),(R Z3074 u59 59),Z4672⟩,⟨⟨(R u85 Z1127 85),(R (R Z7242 u30 30) u94 94),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u101 Z2320 101),Z3291,(R (R Z5168 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5192,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1190 85),Z7475,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2379 u102 102),Z3378⟩,⟨⟨Z506,(R (R Z5857 u56 56) u120 120),Z506,Z506⟩,(R u27 Z1558 27),Z2591,Z3813⟩,⟨⟨Z737,(R (R Z6802 u4 4) u68 68),Z737,Z737⟩,(R u40 Z1824 40),(R (R Z2805 u102 102) u120 120),Z4304⟩,⟨⟨(R u27 Z954 27),Z6973,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2161,Z3155,Z5070⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5401,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7719 u30 30) u94 94),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2431,Z3579⟩,⟨⟨(R u91 Z557 91),(R (R Z6726 u4 4) u68 68),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1597 91),(R Z2646 u123 123),Z3864⟩,⟨⟨Z774,(R (R (R (R Z6835 u4 4) u30 30) u68 68) u94 94),Z774,Z774⟩,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4480⟩,⟨⟨(R Z1015 u4 4),Z7025,(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u108 Z2256 108),(R Z3209 u94 94),Z5107⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5673,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1380 91),(R u108 Z2468 108),Z3641⟩,⟨⟨Z660,(R (R (R (R Z6753 u4 4) u30 30) u68 68) u94 94),Z660,Z660⟩,(R Z1655 u94 94),Z2683,Z4064⟩,⟨⟨Z822,(R (R Z6855 u4 4) u68 68),Z822,Z822⟩,(R u37 Z1969 37),(R u57 Z2955 57),Z4596⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z7114,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u108 Z2275 108),Z3265,Z5150⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),(R (R Z5783 u56 56) u120 120),(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,(R u91 Z1422 91),Z2560,Z3742⟩,⟨⟨Z698,(R (R Z6776 u4 4) u68 68),Z698,Z698⟩,Z1762,(R u101 (R u85 Z2742 85) 101),Z4180⟩,⟨⟨Z918,Z6895,Z918,Z918⟩,(R u121 Z2106 121),(R u108 Z3090 108),Z4700⟩,⟨⟨Z1134,Z7278,Z1134,Z1134⟩,Z2336,Z3297,(R (R Z5174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5221,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1201,Z7488,Z1201,Z1201⟩,Z2388,Z3436⟩,⟨⟨Z510,(R (R Z5870 u56 56) u120 120),Z510,Z510⟩,(R u27 Z1565 27),Z2600,Z3822⟩,⟨⟨Z754,(R (R Z6819 u4 4) u68 68),Z754,Z754⟩,Z1847,(R Z2830 u56 56),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u91 Z971 91),(R (R Z6983 u30 30) u94 94),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2193 u44 44) u59 59),(R Z3181 u30 30),Z5079⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5469 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1329 u25 25) u30 30),Z7789,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,Z2435,Z3596⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z6731 u4 4) u68 68),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R Z1628 u30 30),Z2651,Z3874⟩,⟨⟨(R u8 Z786 8),(R (R Z6839 u4 4) u68 68),(R u8 Z786 8),(R u8 Z786 8)⟩,(R u40 (R u37 Z1909 37) 40),(R u121 Z2939 121),Z4512⟩,⟨⟨Z1028,Z7030,Z1028,Z1028⟩,(R u108 Z2260 108),(R Z3233 u59 59),Z5112⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5677,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2477,Z3663⟩,⟨⟨(R Z669 u69 69),(R (R Z6759 u4 4) u68 68),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2693,Z4092⟩,⟨⟨(R Z829 u72 72),(R (R Z6872 u4 4) u68 68),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z1996 101),(R u121 Z2976 121),(R (R Z4636 u56 56) u120 120)⟩,⟨⟨Z1095,Z7164,Z1095,Z1095⟩,(R u37 Z2291 37),Z3271,Z5155⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z5803 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1426 91),Z2574,Z3749⟩,⟨⟨Z704,(R (R Z6783 u4 4) u68 68),Z704,Z704⟩,Z1788,Z2771,Z4212⟩,⟨⟨Z925,Z6907,Z925,Z925⟩,Z2135,Z3105,Z4728⟩,⟨⟨Z1148,(R (R Z7296 u30 30) u94 94),Z1148,Z1148⟩,Z2348,Z3306,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5299 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1213 8),(R (R Z7633 u30 30) u94 94),(R u8 Z1213 8),(R u8 Z1213 8)⟩,Z2403,Z3460⟩,⟨⟨(R u27 Z522 27),(R (R Z6715 u4 4) u68 68),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1580 91),Z2626,Z3833⟩,⟨⟨Z759,(R (R Z6825 u4 4) u68 68),Z759,Z759⟩,(R u37 Z1876 37),Z2852,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R u91 Z980 91),Z6995,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2201 108),Z3192,(R (R Z5084 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5490 u56 56) u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,(R (R Z1354 u89 89) u94 94),(R u40 Z2443 40),Z3616⟩,⟨⟨(R u108 Z604 108),(R (R Z6738 u4 4) u68 68),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1641,Z2661,Z3880⟩,⟨⟨(R u8 Z794 8),(R (R Z6845 u4 4) u68 68),(R u8 Z794 8),(R u8 Z794 8)⟩,(R u37 Z1913 37),(R u57 Z2947 57),Z4532⟩,⟨⟨(R Z1038 u68 68),Z7047,(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R u108 Z2266 108),Z3246,Z5131⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R Z5713 u56 56) u120 120),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1398 27),(R u121 Z2516 121),Z3689⟩,⟨⟨Z675,(R (R Z6764 u4 4) u68 68),Z675,Z675⟩,(R u101 (R u65 Z1704 65) 101),(R Z2699 u120 120),Z4128⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6876 u4 4) u68 68),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z2000 101),(R u121 Z2980 121),(R (R Z4657 u56 56) u120 120)⟩,⟨⟨Z1114,Z7196,Z1114,Z1114⟩,(R u101 Z2311 101),Z3280,(R (R Z5161 u56 56) u120 120)⟩⟩,⟨⟨⟨Z475,(R (R Z5833 u56 56) u120 120),Z475,Z475⟩,(R (R (R Z1469 u21 21) u25 25) u30 30),Z2581,Z3755⟩,⟨⟨Z712,(R (R Z6790 u4 4) u68 68),Z712,Z712⟩,Z1808,(R Z2777 u56 56),Z4244⟩,⟨⟨Z930,(R (R Z6921 u30 30) u94 94),Z930,Z930⟩,(R u108 Z2144 108),(R u121 Z3132 121),Z5059⟩,⟨⟨(R u85 Z1178 85),Z7424,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2354,Z3313,Z5182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5189 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1187 85),(R (R Z7440 u30 30) u94 94),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2374,Z3339⟩,⟨⟨Z499,(R (R Z5849 u56 56) u120 120),Z499,Z499⟩,(R (R Z1496 u89 89) u94 94),Z2588,Z3787⟩,⟨⟨(R Z722 u94 94),(R (R Z6797 u4 4) u68 68),(R Z722 u94 94),(R Z722 u94 94)⟩,Z1817,(R (R Z2802 u102 102) u120 120),Z4284⟩,⟨⟨Z936,(R (R Z6948 u30 30) u94 94),Z936,Z936⟩,(R u108 Z2156 108),(R u121 Z3143 121),Z5066⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5378 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1232,(R (R Z7691 u30 30) u94 94),Z1232,Z1232⟩,Z2427,Z3568⟩,⟨⟨(R u91 Z550 91),(R (R Z6721 u4 4) u68 68),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1591 91),(R Z2642 u123 123),Z3861⟩,⟨⟨Z771,(R (R (R (R Z6830 u4 4) u30 30) u68 68) u94 94),Z771,Z771⟩,(R u101 Z1898 101),(R Z2857 u120 120),Z4460⟩,⟨⟨(R Z1012 u4 4),Z7008,(R Z1012 u4 4),(R Z1012 u4 4)⟩,(R u108 Z2253 108),(R Z3206 u94 94),Z5103⟩⟩,⟨⟨⟨Z272,(R (R Z5613 u56 56) u120 120),Z272,Z272⟩,(R u27 Z1371 27),(R Z2458 u44 44),Z3635⟩,⟨⟨Z640,(R (R Z6745 u4 4) u68 68),Z640,Z640⟩,Z1652,Z2677,Z4052⟩,⟨⟨Z813,(R (R Z6852 u4 4) u68 68),Z813,Z813⟩,(R u40 (R u37 Z1960 37) 40),(R u57 Z2952 57),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R u85 Z1070 85),Z7090,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u108 Z2272 108),(R Z3262 u123 123),(R (R Z5144 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),(R (R Z5770 u56 56) u120 120),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,(R u27 Z1403 27),Z2553,Z3716⟩,⟨⟨Z684,(R (R Z6770 u4 4) u68 68),Z684,Z684⟩,Z1737,(R u101 (R u85 Z2736 85) 101),Z4156⟩,⟨⟨Z901,(R (R Z6881 u4 4) u68 68),Z901,Z901⟩,(R u121 Z2093 121),(R (R Z3075 u44 44) u59 59),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R u85 Z1128 85),(R (R Z7245 u30 30) u94 94),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u101 Z2322 101),Z3293,Z5169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z7478,Z1193,Z1193⟩,(R Z2380 u102 102),Z3380⟩,⟨⟨Z507,(R (R Z5858 u56 56) u120 120),Z507,Z507⟩,(R u27 Z1559 27),Z2592,Z3816⟩,⟨⟨Z739,(R (R Z6804 u4 4) u68 68),Z739,Z739⟩,(R u40 Z1830 40),Z2806,Z4312⟩,⟨⟨(R u91 Z964 91),Z6976,(R u91 Z964 91),(R u91 Z964 91)⟩,Z2163,Z3158,Z5071⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5404 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7720 u30 30) u94 94),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2432,Z3589⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z6727 u4 4) u68 68),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,(R u91 Z1598 91),Z2647,Z3866⟩,⟨⟨Z775,(R (R (R (R Z6836 u4 4) u30 30) u68 68) u94 94),Z775,Z775⟩,(R u40 (R u37 Z1906 37) 40),(R u121 Z2931 121),Z4488⟩,⟨⟨Z1016,Z7026,Z1016,Z1016⟩,(R u108 Z2257 108),(R Z3210 u94 94),Z5108⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5674,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u91 Z1381 91),Z2471,Z3649⟩,⟨⟨(R Z665 u69 69),(R (R Z6754 u4 4) u68 68),(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1656 u94 94),Z2687,Z4068⟩,⟨⟨(R Z825 u72 72),(R (R Z6869 u4 4) u68 68),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z1970 37),(R u57 Z2956 57),Z4600⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7126 u30 30) u94 94),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2276,Z3267,Z5151⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z5785 u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1423 91),Z2568,Z3743⟩,⟨⟨Z699,(R (R Z6777 u4 4) u68 68),Z699,Z699⟩,(R Z1763 u102 102),(R u101 (R u85 Z2745 85) 101),Z4184⟩,⟨⟨Z920,Z6897,Z920,Z920⟩,(R u121 Z2109 121),(R u108 Z3095 108),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨Z1137,Z7279,Z1137,Z1137⟩,Z2341,Z3300,Z5175⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5254 u56 56) u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u8 Z1207 8),(R (R Z7501 u30 30) u94 94),(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2389,Z3437⟩,⟨⟨Z511,(R (R Z5871 u56 56) u120 120),Z511,Z511⟩,(R u27 Z1566 27),(R Z2616 u59 59),Z3823⟩,⟨⟨Z755,(R (R Z6820 u4 4) u68 68),Z755,Z755⟩,(R u108 Z1852 108),Z2847,Z4380⟩,⟨⟨(R u91 Z973 91),(R (R Z6986 u30 30) u94 94),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2194 u44 44) u59 59),(R Z3183 u30 30),Z5081⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5474,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1330 u25 25) u30 30),Z7836,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,(R u40 Z2437 40),Z3613⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z6733 u4 4) u68 68),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,(R Z1629 u30 30),Z2655,Z3875⟩,⟨⟨(R u8 Z788 8),(R (R Z6842 u4 4) u68 68),(R u8 Z788 8),(R u8 Z788 8)⟩,(R u37 Z1910 37),(R u121 Z2942 121),Z4520⟩,⟨⟨Z1033,Z7031,Z1033,Z1033⟩,(R u108 Z2261 108),(R Z3234 u59 59),Z5113⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z5683 u56 56) u120 120),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u27 Z1395 27),(R u108 Z2480 108),Z3666⟩,⟨⟨(R Z670 u69 69),(R (R Z6760 u4 4) u68 68),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2694 u120 120),Z4096⟩,⟨⟨(R u65 Z859 65),(R (R Z6873 u4 4) u68 68),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1997 101),(R u121 Z2977 121),Z4640⟩,⟨⟨Z1107,(R (R Z7177 u30 30) u94 94),Z1107,Z1107⟩,(R u101 Z2304 101),Z3274,Z5156⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5805,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1427 91),Z2577,Z3750⟩,⟨⟨Z706,(R (R Z6787 u4 4) u68 68),Z706,Z706⟩,Z1797,(R Z2774 u56 56),Z4216⟩,⟨⟨Z926,Z6911,Z926,Z926⟩,(R Z2139 u44 44),(R u57 Z3106 57),Z4732⟩,⟨⟨(R u85 Z1175 85),(R (R Z7347 u30 30) u94 94),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2350,Z3309,(R (R Z5179 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5308 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1215 8),(R (R Z7640 u30 30) u94 94),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2404,Z3512⟩,⟨⟨(R u27 Z531 27),(R (R Z6716 u4 4) u68 68),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1584 91),Z2627,Z3854⟩,⟨⟨Z761,(R (R Z6826 u4 4) u68 68),Z761,Z761⟩,(R u37 Z1888 37),(R Z2853 u120 120),Z4420⟩,⟨⟨(R u91 Z982 91),Z6996,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2203 108),Z3195,Z5085⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5493,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R (R Z1355 u89 89) u94 94),(R u40 Z2444 40),Z3619⟩,⟨⟨(R u108 Z610 108),(R (R Z6739 u4 4) u68 68),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1642,Z2662,Z3881⟩,⟨⟨(R u8 Z795 8),(R (R Z6846 u4 4) u68 68),(R u8 Z795 8),(R u8 Z795 8)⟩,(R u37 Z1914 37),(R u57 Z2948 57),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R Z1039 u68 68),(R (R Z7057 u30 30) u94 94),(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R u108 Z2267 108),Z3257,Z5132⟩⟩,⟨⟨⟨(R u8 Z355 8),(R (R Z5734 u56 56) u120 120),(R u8 Z355 8),(R u8 Z355 8)⟩,(R u27 Z1399 27),(R u121 Z2529 121),Z3690⟩,⟨⟨Z676,(R (R Z6765 u4 4) u68 68),Z676,Z676⟩,Z1712,Z2700,Z4136⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6877 u4 4) u68 68),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u40 (R u8 Z2029 8) 40),(R u121 Z2981 121),(R (R Z4659 u56 56) u120 120)⟩,⟨⟨(R u85 Z1122 85),Z7198,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u101 Z2313 101),Z3283,Z5162⟩⟩,⟨⟨⟨Z478,(R (R Z5839 u56 56) u120 120),Z478,Z478⟩,(R (R Z1470 u25 25) u30 30),Z2583,Z3756⟩,⟨⟨Z715,(R (R Z6791 u4 4) u68 68),Z715,Z715⟩,Z1812,(R Z2779 u56 56),Z4252⟩,⟨⟨Z931,Z6934,Z931,Z931⟩,(R u108 Z2145 108),(R u121 Z3136 121),Z5061⟩,⟨⟨Z1180,Z7425,Z1180,Z1180⟩,Z2355,(R Z3314 u120 120),(R (R Z5183 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16868 ok16868)
