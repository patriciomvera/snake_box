import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s25181 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 10920940896786848227364) (lf 9297915703657241051164) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5436465167) (lf 8707908114877520871436) (lf 5436465167) (lf 5436465167)) (lf 140203773452463)) (node (node (lf 2214715405) (lf 1144021517937393688) (lf 2214715405) (lf 2214715405)) (node (lf 1466515) (lf 98415686582284) (lf 1466515) (lf 1466515)) (node (lf 14430052505) (lf 1044923081460154400) (lf 14430052505) (lf 14430052505)) (lf 16443547861)) (node (node (lf 85232590957988797898440714) (lf 900827139535339566) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980123829) (lf 87970862596116) (lf 16980123829) (lf 16980123829)) (lf 8265145767599913156766) (lf 140203773386943)) (node (node (lf 8191210140627843104910) (lf 1035937878545055816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 122058944790596) (lf 112713432342661) (lf 112713432342661)) (lf 128108608413863) (lf 3162395))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 1450149) (lf 8412616123096857378880) (lf 1450149) (lf 1450149)) (node (lf 6510223433) (lf 8781532962685419290638) (lf 6510223433) (lf 6510223433)) (lf 8657936489)) (node (node (lf 7748434236364146507923) (lf 1116978478823964700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 16576544810) (lf 1515699) (lf 1515699)) (node (lf 1117015867253129368) (lf 8560280132286187012132) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17249018101)) (node (node (lf 51129505521685) (lf 954870335466537012) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341883) (lf 10335420442) (lf 8523341883) (lf 8523341883)) (lf 141302345490593) (lf 70927023611969)) (node (node (lf 6509830173) (lf 1135023663659057236) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 15972810832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047258185) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 97318524477583) (lf 9933086740) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 7231916391796985692180) (lf 14832804051) (lf 14832804051)) (lf 111830139851395718072385586)) (node (node (lf 7822230220957885309060) (lf 1116979578335592478) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 78074720927756) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 8707746005082144538672) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 10805813389) (lf 900822189384204346) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705568816) (lf 129753110380576) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 57731139018789) (lf 141304224751809)) (node (node (lf 864779649745649816) (lf 1035951072684589152) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1794253) (lf 5903597691702104670220) (lf 1794253) (lf 1794253)) (lf 136904835670185) (lf 3408193))) (node (node (node (lf 352267) (lf 864774700667502616) (lf 352267) (lf 352267)) (node (lf 4362477615) (lf 2023504) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 738675006653104154) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121131109)) (node (node (lf 10330428900450345598996) (lf 1008913530189774888) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 81373390077966) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 999907975236288582) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17249050869)) (node (node (lf 122606352326811) (lf 1026927930309902400) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197695665) (lf 14898937898) (lf 141300197695665) (lf 141300197695665)) (lf 130307497435301) (lf 3383707)) (node (node (lf 15369314469) (lf 1135033559263707238) (lf 15369314469) (lf 15369314469)) (node (lf 5436448781) (lf 8117288045344570212364) (lf 5436448781) (lf 5436448781)) (lf 1941613) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 128105521160357) (lf 9150593952646429409308) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449862223) (lf 6493920524759159963662) (lf 7449862223) (lf 7449862223)) (lf 1076488969238724782)) (node (node (lf 5436088335) (lf 878294296783290396) (lf 5436088335) (lf 5436088335)) (node (lf 11363716797751741530132) (lf 1112496869630050318) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101239449) (lf 7231916400593078714404) (lf 15101239449) (lf 15101239449)) (lf 1040503)) (node (node (lf 8043492070650799079562) (lf 1026927929101942830) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1482909) (lf 108861583835156) (lf 1482909) (lf 1482909)) (lf 9371950412022486253726) (lf 9445881518900173848766)) (node (node (lf 18144022470681) (lf 1135017070347386952) (lf 18144022470681) (lf 18144022470681)) (node (lf 8412634141899923931268) (lf 140750642741316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870068535266394278) (lf 3178789))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 1941681) (lf 9371909869724328706120) (lf 1941681) (lf 1941681)) (node (lf 5839167571) (lf 5903651739295679725588) (lf 5839167571) (lf 5839167571)) (lf 8657936433)) (node (node (lf 46732801155093) (lf 1144000076588236828) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 882803945067020336) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 990888681219162154) (lf 6241869851) (lf 6241869851)) (lf 141303956185273)) (node (node (lf 88521223397517) (lf 1026919680415924276) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575583) (lf 129752707727386) (lf 12953575583) (lf 12953575583)) (lf 17248821409) (lf 8658067553)) (node (node (lf 53330676293657) (lf 1008923973604081750) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 129757136912476) (lf 44535120453701) (lf 44535120453701)) (lf 8121032745) (lf 3375413))) (node (node (node (lf 882795696851353733) (lf 3506557) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 131403519221903) (lf 16577200160) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112149942421) (lf 8560172037099036901396) (lf 117112149942421) (lf 117112149942421)) (lf 2007251)) (node (node (lf 5838725143) (lf 878297596123529256) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 90169349013516) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 990888681219424304) (lf 53332555767837) (lf 53332555767837)) (lf 9372081034554964132026)) (node (node (lf 121506572181645) (lf 1116999922454822970) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664302850080) (lf 96768029491236) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 107598678058756990325784612) (lf 1157564759124213952)) (node (node (lf 1008911880453079192) (lf 1135030264486920288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1794255) (lf 8117234002149041668108) (lf 1794255) (lf 1794255)) (lf 1117020816129196200) (lf 3178821))) (node (node (node (lf 1155085) (lf 954846693215076376) (lf 1155085) (lf 1155085)) (node (lf 401449) (lf 15570722920) (lf 401449) (lf 401449)) (node (lf 14967038151) (lf 8707655920994969059354) (lf 14967038151) (lf 14967038151)) (lf 8389566549)) (node (node (lf 88520954929301) (lf 1035935127954047016) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325083) (lf 9529802766) (lf 12819325083) (lf 12819325083)) (node (lf 9298154428528259072156) (lf 999920069864292432) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980549869)) (node (node (lf 122606352326799) (lf 1116999922857476160) (lf 122606352326799) (lf 122606352326799)) (node (lf 1597507) (lf 107763951239216) (lf 1597507) (lf 1597507)) (lf 8707908163813707907236) (lf 3293453)) (node (node (lf 1368103) (lf 1135043454868357240) (lf 1368103) (lf 1368103)) (node (lf 7315628109) (lf 8560027917512914272268) (lf 7315628109) (lf 7315628109)) (lf 139104127639781) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (node (lf 1044931881915957412) (lf 7379562412976084877352) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040714439) (lf 738668409583337486) (lf 16040714439) (lf 16040714439)) (lf 8657952877)) (node (node (lf 5436219405) (lf 864776899690758172) (lf 5436219405) (lf 5436219405)) (node (lf 101716973625493) (lf 135800424103968) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950537) (lf 8117450188125295378468) (lf 16711950537) (lf 16711950537)) (lf 2089207)) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 1135012671697354908) (lf 127553281785876) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 53332690051105) (lf 8658083965)) (node (node (lf 2214846489) (lf 1144024269602144328) (lf 2214846489) (lf 2214846489)) (node (lf 43435608825863) (lf 127556637229126) (lf 43435608825863) (lf 43435608825863)) (lf 1908841) (lf 3375401))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 1941645) (lf 9371972920119112007752) (lf 1941645) (lf 1941645)) (node (lf 14698602707) (lf 8117288049742616723476) (lf 14698602707) (lf 14698602707)) (lf 7047094321)) (node (node (lf 117108525670547) (lf 810734803673841694) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564823) (lf 1112518863486812228) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 122052099571754) (lf 16846135515) (lf 16846135515)) (lf 2056315)) (node (node (lf 10537361557) (lf 1116991672963498036) (lf 10537361557) (lf 10537361557)) (node (lf 17114325179) (lf 10737762336) (lf 17114325179) (lf 17114325179)) (lf 15772475619) (lf 8658034753)) (node (node (lf 123705863954589) (lf 1117010368419266646) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490512069) (lf 130856782774366) (lf 13490512069) (lf 13490512069)) (lf 128108608659657) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410598) (lf 2023466) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443416773) (lf 8191345242015231868948) (lf 16443416773) (lf 16443416773)) (lf 2056419)) (node (node (lf 14429659287) (lf 864783496760524840) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 108861046964236) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983244) (lf 8191246189211708604484) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 14020102025499227619436)) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 122056797306916) (lf 141300197744801) (lf 141300197744801)) (lf 130307497681093) (lf 3227907)) (node (node (lf 15235063971) (lf 1117018061242564708) (lf 15235063971) (lf 15235063971)) (node (lf 1925315) (lf 7305604284502109274124) (lf 1925315) (lf 1925315)) (lf 7315742763) (lf 3293509))) (node (node (node (lf 3154370575) (lf 1026904287253135384) (lf 3154370575) (lf 3154370575)) (node (lf 106114751783081) (lf 15973376110) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255893) (lf 1153006175592775706) (lf 15101255893) (lf 15101255893)) (lf 7852433461)) (node (node (lf 10805780629) (lf 1135014319756378152) (lf 10805780629) (lf 10805780629)) (node (lf 1581243) (lf 9530114062) (lf 1581243) (lf 1581243)) (node (lf 69825364418591) (lf 1153043558988234832) (lf 69825364418591) (lf 69825364418591)) (lf 2089087)) (node (node (lf 105014032031887) (lf 1144021520621748288) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 122057602613296) (lf 1630403) (lf 1630403)) (lf 1892455) (lf 3277077)) (node (node (lf 11745435815) (lf 1144052853146370172) (lf 11745435815) (lf 11745435815)) (node (lf 15906480325) (lf 8117360102938608271372) (lf 15906480325) (lf 15906480325)) (lf 1957999) (lf 3473751)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 9371846805035894243374) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714383) (lf 8117360104038119899150) (lf 16040714383) (lf 16040714383)) (lf 7449944113)) (node (node (lf 10134659219) (lf 963856091493089308) (lf 10134659219) (lf 10134659219)) (node (lf 466967) (lf 1153057305299779620) (lf 466967) (lf 466967)) (node (lf 1117015867253227720) (lf 990882084149657636) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 13872528070710259515496)) (node (node (lf 15944730714125) (lf 878307492533633076) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592287) (lf 90170288537626) (lf 4362592287) (lf 4362592287)) (lf 15101321437) (lf 70927023808609)) (node (node (lf 53330676293663) (lf 1026937272601968724) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 14764703824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7047274569) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060971) (lf 16577036300) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132995510293) (lf 738671708118220820) (lf 51132995510293) (lf 51132995510293)) (lf 13577380159482652917808)) (node (node (lf 7822122132367603810436) (lf 954849991749959710) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361316282518) (lf 130853897093200) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 7305793455477668479024) (lf 14967070875) (lf 14967070875)) (lf 8523833403)) (node (node (lf 14832345243) (lf 1144013270727770164) (lf 14832345243) (lf 14832345243)) (node (lf 9371810785588751483038) (lf 10738073632) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 57731139264581) (lf 141304358969569)) (node (node (lf 106113677893785) (lf 1144031966183538774) (lf 106113677893785) (lf 106113677893785)) (node (lf 127556839325892) (lf 130857722298476) (lf 127556839325892) (lf 127556839325892)) (lf 128108608430249) (lf 3522871))) (node (node (node (lf 891803995751956615) (lf 878294296514854936) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1071961176664227982) (lf 16577495108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 7305631313796454940698) (lf 121510330671253) (lf 121510330671253)) (lf 1859763)) (node (node (lf 14429708439) (lf 954855489308098600) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 127552744914956) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715324264476) (lf 1071964470836330564) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 139105067180253)) (node (node (lf 52228882915343) (lf 963877535526600768) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953460897) (lf 140748495257636) (lf 12953460897) (lf 12953460897)) (lf 134705812644037) (lf 3416479)) (node (node (lf 55528894308389) (lf 1144039659006836836) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478226382986) (lf 8559982881516640485388) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16846266603) (lf 3260743))) (node (node (node (lf 927828394254614662) (lf 1116999920173121560) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 483379) (lf 1112477078286237708) (lf 483379) (lf 483379)) (node (lf 15101255881) (lf 8560081971703559094304) (lf 15101255881) (lf 15101255881)) (lf 16712114357)) (node (node (lf 32437673631771) (lf 878300895061114926) (lf 32437673631771) (lf 32437673631771)) (node (lf 2072763) (lf 129751902421006) (lf 2072763) (lf 2072763)) (lf 140202833862871) (lf 141304358985919)) (node (node (lf 122608365592719) (lf 1008916280780783688) (lf 122608365592719) (lf 122608365592719)) (node (lf 55531042054213) (lf 140749300564016) (lf 55531042054213) (lf 55531042054213)) (lf 131407277777123) (lf 3424537)) (node (node (lf 1384489) (lf 8412616101106624823320) (lf 1384489) (lf 1384489)) (node (lf 15906480269) (lf 1062926485121794060) (lf 15906480269) (lf 15906480269)) (lf 7449927727) (lf 3277149))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 128104447402149) (lf 9371702679952213475356) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 8781695091172493295628) (lf 6375989319) (lf 6375989319)) (lf 140203773255855)) (node (node (lf 3288457229) (lf 711654512359882780) (lf 3288457229) (lf 3288457229)) (node (lf 1482805) (lf 135799081926668) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 8560280130087163756576) (lf 16711868569) (lf 16711868569)) (lf 16443547829)) (node (node (lf 87421711769747) (lf 954858787842981934) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581213) (lf 90169885884436) (lf 1581213) (lf 1581213)) (lf 9371954918371161194654) (lf 9445881521099734106334)) (node (node (lf 8191210140627843072142) (lf 1117002668079775816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 127556503011396) (lf 125908377215173) (lf 125908377215173)) (lf 131407143526599) (lf 3195163))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 11879620749) (lf 9371846814931498893376) (lf 11879620749) (lf 11879620749)) (node (lf 663625) (lf 8560181040999756775438) (lf 663625) (lf 663625)) (lf 7315726417)) (node (node (lf 1220629) (lf 1116999920441557020) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 120958292295722) (lf 1564857) (lf 1564857)) (node (lf 1117015867118911640) (lf 9445777891021384646692) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16712114409)) (node (node (lf 51129505521677) (lf 963869285632622644) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228243487) (lf 120956614574106) (lf 4228243487) (lf 4228243487)) (lf 17248821469) (lf 8658067577)) (node (node (lf 53330676293661) (lf 1135023667417153620) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466154191170060422) (lf 17180917840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047258153) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221927) (lf 12013748250) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916741) (lf 7305703368091958116372) (lf 14295916741) (lf 14295916741)) (lf 2023669)) (node (node (lf 1237015) (lf 1116999920575774750) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 81373255860236) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605909) (lf 8781532981377116962864) (lf 68725718605909) (lf 68725718605909)) (lf 17114816747)) (node (node (lf 121506840682637) (lf 954865384912748602) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 130852622024736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 59930162274341) (lf 141303956119745)) (node (node (lf 1008894837821505688) (lf 1117015862219309152) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1925325) (lf 8707502790911056789516) (lf 1925325) (lf 1925325)) (lf 1117020816129425608) (lf 3440961))) (node (node (node (lf 1155211) (lf 878307490654584856) (lf 1155211) (lf 1155211)) (node (lf 401455) (lf 14765416540) (lf 401455) (lf 401455)) (node (lf 12618104419007622332438) (lf 84667764391962) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121131093)) (node (node (lf 1261038683667218452) (lf 1026913083346157608) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9150449853405299277976) (lf 84671925010446) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265136760400524181660) (lf 1071965570347958342) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224653533)) (node (node (lf 88521357582479) (lf 1035933476740448320) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197695649) (lf 15570108458) (lf 141300197695649) (lf 141300197695649)) (lf 134705543946405) (lf 3178765)) (node (node (lf 125906229469349) (lf 1135033563021803622) (lf 125906229469349) (lf 125906229469349)) (node (lf 6241755205) (lf 8191075021639542636556) (lf 6241755205) (lf 6241755205)) (lf 8389501035) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 128105521225897) (lf 9371954881531346681884) (lf 128105521225897) (lf 128105521225897)) (node (lf 6375989263) (lf 6493947546356924235790) (lf 6375989263) (lf 6375989263)) (lf 1144045712696787118)) (node (node (lf 5436219407) (lf 783712106397941788) (lf 5436219407) (lf 5436219407)) (node (lf 93091568007182266614972436) (lf 98415820800014) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852233) (lf 792723699739787300) (lf 16711852233) (lf 16711852233)) (lf 974951)) (node (node (lf 8043618172539944263818) (lf 1035935128356700206) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2072757) (lf 9932767252) (lf 2072757) (lf 2072757)) (lf 1843297) (lf 9408965512754617893054)) (node (node (lf 2214846493) (lf 1144024264971190283) (lf 2214846493) (lf 2214846493)) (node (lf 8412670170696942895236) (lf 13288210502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076843046387410583718) (lf 3227941))) (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (node (lf 15906250893) (lf 8412724213885960978504) (lf 15906250893) (lf 15906250893)) (node (lf 14430150867) (lf 8117261028144852451348) (lf 14430150867) (lf 14430150867)) (lf 7315529777)) (node (node (lf 46732801187861) (lf 1144021518205829148) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466535) (lf 1112496871911751728) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 1071964470836232234) (lf 6376087579) (lf 6376087579)) (lf 17249018041)) (node (node (lf 10805813403) (lf 1026927929504596020) (lf 10805813403) (lf 10805813403)) (node (lf 17114341567) (lf 130852219371546) (lf 17114341567) (lf 17114341567)) (lf 6913040483) (lf 8658067521)) (node (node (lf 6510092321) (lf 1026938372113596502) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 130856648556636) (lf 57729259987013) (lf 57729259987013)) (lf 7047028777) (lf 3391797))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 12013830180) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804037) (lf 990873288056635412) (lf 14832804037) (lf 14832804037)) (lf 2007219)) (node (node (lf 10268893331) (lf 810740301231980584) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 9395585036) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 1044931877553176624) (lf 68725987057693) (lf 68725987057693)) (lf 2072701)) (node (node (lf 14832345237) (lf 1135014320964337722) (lf 14832345237) (lf 14832345237)) (node (lf 12953575585) (lf 107763145932836) (lf 12953575585) (lf 12953575585)) (lf 130307766132963) (lf 1157564758855778496)) (node (node (lf 1008911880453062808) (lf 1144037459983581280) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1925327) (lf 5903651734897633214476) (lf 1925327) (lf 1925327)) (lf 1117020815994978472) (lf 3195205))) (node (node (node (lf 9887797112474035109892) (lf 963853892469833752) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 532529) (lf 16577790056) (lf 532529) (lf 532529)) (node (lf 14967038103) (lf 8560172040397571784730) (lf 14967038103) (lf 14967038103)) (lf 8389566517)) (node (node (lf 10268893333) (lf 1116985075893731368) (lf 10268893333) (lf 10268893333)) (node (lf 16845856923) (lf 96766553096206) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976408625308) (lf 1071977664975962192) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16980549853)) (node (node (lf 122608365609119) (lf 1135012668542779456) (lf 122608365609119) (lf 122608365609119)) (node (lf 565315) (lf 108863462883376) (lf 565315) (lf 565315)) (lf 9003056068993060733092) (lf 3326221)) (node (node (lf 3154452519) (lf 1135043458626453624) (lf 3154452519) (lf 3154452519)) (node (lf 6241755149) (lf 8707601870102859120652) (lf 6241755149) (lf 6241755149)) (lf 16980484325) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 9371846801737359360040) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893165199) (lf 882783596853936142) (lf 13893165199) (lf 13893165199)) (lf 7449976913)) (node (node (lf 5436219425) (lf 878307490923020316) (lf 5436219425) (lf 5436219425)) (node (lf 12148056213) (lf 98417297195044) (lf 12148056213) (lf 12148056213)) (node (lf 15101141145) (lf 8560172045895129923620) (lf 15101141145) (lf 15101141145)) (lf 2023655)) (node (node (lf 18143888236565) (lf 1144021519413788718) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 129752305074196) (lf 1564735) (lf 1564735)) (lf 70925010313297) (lf 70927023841377)) (node (node (lf 35736342749209) (lf 963886877818667092) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630687899719) (lf 129755660517446) (lf 56630687899719) (lf 56630687899719)) (lf 7047274597) (lf 3408169))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 129754184581260) (lf 9371981927318366765128) (lf 129754184581260) (lf 129754184581260)) (node (lf 14430134419) (lf 8191075026037589147668) (lf 14430134419) (lf 14430134419)) (lf 8657707057)) (node (node (lf 99516339658901) (lf 864777999202385950) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023615) (lf 1071964475467087940) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 127550328799274) (lf 14832853147) (lf 14832853147)) (lf 8523849851)) (node (node (lf 121506572230805) (lf 1116999922052169780) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819226783) (lf 96767761055776) (lf 12819226783) (lf 12819226783)) (lf 15504007331) (lf 70926620958785)) (node (node (lf 106113677910169) (lf 1135024763170685014) (lf 106113677910169) (lf 106113677910169)) (node (lf 128106595147973) (lf 129757942218856) (lf 128106595147973) (lf 128106595147973)) (lf 128108608659625) (lf 3522869))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 1071953480082833550) (lf 12013928496) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295802005) (lf 8560280123490093989908) (lf 14295802005) (lf 14295802005)) (lf 2056403)) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 9395896332) (lf 12416622761) (lf 12416622761)) (node (lf 105180088500219139439820828) (lf 8781541999571487998020) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 14020102025499227619420)) (node (node (lf 18144022454287) (lf 954868683447631936) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526449) (lf 127554355527716) (lf 12953526449) (lf 12953526449)) (lf 125909316706469) (lf 3293443)) (node (node (lf 1017911383462019235) (lf 1117018065000661092) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925339) (lf 693631313797922828) (lf 1925339) (lf 1925339)) (lf 7449960491) (lf 3342661))) (node (node (node (lf 81605370723245044522893318) (lf 1035911486507892760) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12953460905) (lf 16577839214) (lf 12953460905) (lf 12953460905)) (node (lf 14430150857) (lf 8191345245313766752282) (lf 14430150857) (lf 14430150857)) (lf 16980582645)) (node (node (lf 12416393365) (lf 1144006673658003496) (lf 12416393365) (lf 12416393365)) (node (lf 1532085) (lf 120955809267726) (lf 1532085) (lf 1532085)) (node (lf 105785658228184424664186958) (lf 1062977062656868432) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023726687)) (node (node (lf 122606218076303) (lf 954873081494143048) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 127555160834096) (lf 1728707) (lf 1728707)) (lf 61029942616135) (lf 3326229)) (node (node (lf 15503532199) (lf 1144052856904466556) (lf 15503532199) (lf 15503532199)) (node (lf 13758931085) (lf 8707655913298387664908) (lf 13758931085) (lf 13758931085)) (lf 7449960551) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 8412616116499787612212) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 8560081961807954444302) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8657952849)) (node (node (lf 10403094675) (lf 1008913529384468508) (lf 10403094675) (lf 10403094675)) (node (lf 516135) (lf 107764152565802) (lf 516135) (lf 516135)) (node (lf 1008923978503880856) (lf 999889283538616356) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 113643749955258445950943288)) (node (node (lf 51129237069845) (lf 900818890849321012) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523358271) (lf 10335109146) (lf 8523358271) (lf 8523358271)) (lf 123710025212065) (lf 70927023808577)) (node (node (lf 35736342732825) (lf 1035944471856726100) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 14898937936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7047274537) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 12013649934) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879364) (lf 8117306064141126238228) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007733)) (node (node (lf 7822230220957885309074) (lf 963857191004717086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 135805658841168) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 882802289357127728) (lf 14698569883) (lf 14698569883)) (lf 17114833147)) (node (node (lf 88521223348365) (lf 1144021519816441908) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 120957017227296) (lf 1581121) (lf 1581121)) (lf 57731139264549) (lf 141304358969537)) (node (node (lf 123705863938201) (lf 1026943869671735392) (lf 123705863938201) (lf 123705863938201)) (node (lf 99740291233317385855844362) (lf 140753327095916) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 136904835899593) (lf 3440955))) (node (node (node (lf 106507) (lf 810731505138958360) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 13289021510) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 8117288053041151606810) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056518695862450)) (node (node (lf 7895918115861830975622) (lf 963862688562855976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 129751768203276) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 8560289157077627813956) (lf 139103322218709) (lf 139103322218709)) (lf 16980599021)) (node (node (lf 88521357615255) (lf 1008911878976176192) (lf 88521357615255) (lf 88521357615255)) (node (lf 17248559281) (lf 11811553322) (lf 17248559281) (lf 17248559281)) (lf 134705812644005) (lf 3482023)) (node (node (lf 10773348921001831055364) (lf 1144039662764933220) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436448837) (lf 7231844329804901122060) (lf 5436448837) (lf 5436448837)) (lf 16040943843) (lf 3162443))) (node (node (node (lf 927837190347636870) (lf 1134990678310223896) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482931) (lf 1112485874379390988) (lf 1482931) (lf 1482931)) (node (lf 16711950551) (lf 8191237162221244547104) (lf 16711950551) (lf 16711950551)) (lf 16980549861)) (node (node (lf 50031738707987) (lf 878304193596047406) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980074653) (lf 130851414065166) (lf 16980074653) (lf 16980074653)) (lf 140202833862815) (lf 141304358887647)) (node (node (lf 7010483411371519295630) (lf 1026930675532202056) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926090784102505085681668) (lf 108864805060676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108608643271) (lf 3473689)) (node (node (lf 57727649128485) (lf 9371846792941266337816) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 1071933684510752780) (lf 5436465223) (lf 5436465223)) (lf 8523735087) (lf 3293533))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 9371810766343270563868) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 5682263785514463297550) (lf 7449731143) (lf 7449731143)) (lf 1144045712696983758)) (node (node (lf 5435940877) (lf 711654507528044572) (lf 5435940877) (lf 5435940877)) (node (lf 11363446580124630417428) (lf 1071955127001006092) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101239497) (lf 9445777888822361391136) (lf 15101239497) (lf 15101239497)) (lf 16443416757)) (node (node (lf 102815008792731) (lf 963865987097739310) (lf 102815008792731) (lf 102815008792731)) (node (lf 2072769) (lf 96766955749396) (lf 2072769) (lf 2072769)) (lf 9371954918371161129118) (lf 9445881521099734106302)) (node (node (lf 8191210140077751713934) (lf 1117002671837872200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 129755526299716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407143297191) (lf 3277083))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 15906250917) (lf 9371972915721065496640) (lf 15906250917) (lf 15906250917)) (node (lf 794705) (lf 1044913185855504398) (lf 794705) (lf 794705)) (lf 7315726385)) (node (node (lf 29139004497941) (lf 1134992877333479452) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515687) (lf 130853897093162) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 882802288551657514) (lf 1794139) (lf 1794139)) (lf 16712114361)) (node (node (lf 51129237020685) (lf 1008905281906409524) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 122056126218266) (lf 8523341871) (lf 8523341871)) (lf 15101304993) (lf 70926889590881)) (node (node (lf 4362346521) (lf 1144030862913814612) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 122060555403356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731139051561) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155279) (lf 16577151002) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916693) (lf 8117360107336654782484) (lf 14295916693) (lf 14295916693)) (lf 2056437)) (node (node (lf 2080579607) (lf 1134993976845107230) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 84671790792716) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 8117459201921619902512) (lf 68725718605853) (lf 68725718605853)) (lf 17114816731)) (node (node (lf 14832378013) (lf 963872584167505978) (lf 14832378013) (lf 14832378013)) (node (lf 11806492703664705503264) (lf 140748226822176) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 107598678076773038304280644) (lf 1157564759124410592)) (node (node (lf 8265006124671624773784) (lf 1117015865977405536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1679499) (lf 5682263784414951669772) (lf 1679499) (lf 1679499)) (lf 1117020816129425576) (lf 3522881))) (node (node (node (lf 1171595) (lf 900803497686532120) (lf 1171595) (lf 1171595)) (node (lf 4362477609) (lf 14899634270) (lf 4362477609) (lf 4362477609)) (node (lf 14967038163) (lf 7231916395095520575514) (lf 14967038163) (lf 14967038163)) (lf 8121131061)) (node (node (lf 1261038684137005078) (lf 1026927928699289640) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1531963) (lf 87970459942926) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 8781650087062056714310) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17249050861)) (node (node (lf 122606352326807) (lf 1035935129564659776) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197630113) (lf 15838576682) (lf 141300197630113) (lf 141300197630113)) (lf 9003074085041039229124) (lf 3244301)) (node (node (lf 15369412773) (lf 1144040758518464614) (lf 15369412773) (lf 15369412773)) (node (lf 7315497029) (lf 8560009903114404757516) (lf 7315497029) (lf 7315497029)) (lf 8389501029) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 828759099802173604) (lf 9372062967922403770396) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731087) (lf 7231844330904412749838) (lf 7449731087) (lf 7449731087)) (lf 1144045712428351662)) (node (node (lf 3288604685) (lf 878297595318222876) (lf 3288604685) (lf 3288604685)) (node (lf 12416622757) (lf 1112485875721568288) (lf 12416622757) (lf 12416622757)) (node (lf 14295834777) (lf 8117360116132747804708) (lf 14295834777) (lf 14295834777)) (lf 974935)) (node (node (lf 8043618171440365453450) (lf 1116988374428614702) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980025501) (lf 120956211920916) (lf 16980025501) (lf 16980025501)) (lf 53332690051153) (lf 2105473)) (node (node (lf 35736342749213) (lf 1144024265844047944) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670172895966150788) (lf 120959567364166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351821) (lf 9371954905720602493000) (lf 1351821) (lf 1351821)) (node (lf 14698586323) (lf 6493974571253223391252) (lf 14698586323) (lf 14698586323)) (lf 8657903697)) (node (node (lf 83418980732527781374738436) (lf 756691608145297438) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466519) (lf 135801497845808) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 108857020432426) (lf 14967087323) (lf 14967087323)) (lf 16712016057)) (node (node (lf 121506840682651) (lf 1035926879670681652) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325103) (lf 140747824168986) (lf 12819325103) (lf 12819325103)) (lf 7181475939) (lf 70926889394241)) (node (node (lf 88521357631641) (lf 1035945571368353878) (lf 88521357631641) (lf 88521357631641)) (node (lf 57729796874311) (lf 127558247841886) (lf 57729796874311) (lf 57729796874311)) (lf 66527500509225) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3359103) (lf 4764852231) (lf 4764852231)) (node (lf 131404458745999) (lf 16577232932) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482325) (lf 1071938082557263892) (lf 16443482325) (lf 16443482325)) (lf 2023651)) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 8120639529) (lf 96766418878476) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556749) (lf 1062946276331094064) (lf 68725718556749) (lf 68725718556749)) (lf 70926889607261)) (node (node (lf 14832345229) (lf 1144021520219095098) (lf 14832345229) (lf 14832345229)) (node (lf 106115691323553) (lf 108862657576996) (lf 106115691323553) (lf 106115691323553)) (lf 128108474425541) (lf 1157563659344150720)) (node (node (lf 1335331) (lf 1144037463741677664) (lf 1335331) (lf 1335331)) (node (lf 1695883) (lf 6493947545257412608012) (lf 1695883) (lf 1695883)) (lf 1925227) (lf 3227973))) (node (node (node (lf 918820095354028164) (lf 1008889888743620632) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11879702697) (lf 15839158380) (lf 11879702697) (lf 11879702697)) (node (lf 14430036119) (lf 8560181047596826542106) (lf 14430036119) (lf 14430036119)) (lf 7852564565)) (node (node (lf 10805780631) (lf 1116999921246863400) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078618) (lf 107761669537806) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1153042459476590672) (lf 1826911) (lf 1826911)) (lf 16980484317)) (node (node (lf 87421577519247) (lf 1135014321366990912) (lf 87421577519247) (lf 87421577519247)) (node (lf 581699) (lf 11811815472) (lf 581699) (lf 581699)) (lf 9003074083391570215076) (lf 3211535)) (node (node (lf 6912548903) (lf 1144050654123114616) (lf 6912548903) (lf 6912548903)) (node (lf 7315496973) (lf 882782497342308364) (lf 7315496973) (lf 7315496973)) (lf 16980484301) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 1044936280432255142) (lf 8412724196293774934056) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 16040845519) (lf 78070694625294) (lf 16040845519) (lf 16040845519)) (lf 7449976881)) (node (node (lf 1204243) (lf 900805696709787676) (lf 1204243) (lf 1204243)) (node (lf 516153) (lf 135800692539428) (lf 516153) (lf 516153)) (node (lf 16711950489) (lf 8781532974780047196196) (lf 16711950489) (lf 16711950489)) (lf 2023639)) (node (node (lf 18143888236557) (lf 878304193998700596) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592315) (lf 130851816718356) (lf 4362592315) (lf 4362592315)) (lf 53332555735073) (lf 70927023841345)) (node (node (lf 53328528793625) (lf 1008922874092453972) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217821735768226848834) (lf 130855172161606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 66527500755045) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9372081006510169096264) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 6493992585651732906004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13577380159482921549872)) (node (node (lf 117108525703317) (lf 878307491057238046) (lf 117108525703317) (lf 117108525703317)) (node (lf 1368215) (lf 1153057307581481030) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 130849266335786) (lf 14967070931) (lf 14967070931)) (lf 8389615723)) (node (node (lf 10537361549) (lf 1135006071473012788) (lf 10537361549) (lf 10537361549)) (node (lf 17114325167) (lf 107762877497376) (lf 17114325167) (lf 17114325167)) (lf 8634112179769926238370) (lf 8657838145)) (node (node (lf 123705863954585) (lf 1135024766928781398) (lf 123705863954585) (lf 123705863954585)) (node (lf 15638012103) (lf 130857453863016) (lf 15638012103) (lf 15638012103)) (lf 136904835915977) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410574) (lf 16577331248) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443416725) (lf 8707854076080038838292) (lf 16443416725) (lf 16443416725)) (lf 2056371)) (node (node (lf 14429642899) (lf 900812293779554344) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 120955675049996) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726917660) (lf 1044942872669454404) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224768221)) (node (node (lf 52229017165851) (lf 954870336271843392) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526433) (lf 129753378816036) (lf 12953526433) (lf 12953526433)) (lf 134706081112293) (lf 3318163)) (node (node (lf 1351717) (lf 1135032459752079460) (lf 1351717) (lf 1351717)) (node (lf 1794187) (lf 8117261023746805940236) (lf 1794187) (lf 1794187)) (lf 16040960235) (lf 3162439))) (node (node (node (lf 96217938911367) (lf 1035935126880305176) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564995961000) (lf 17181335680) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711868629) (lf 8560280126788628873242) (lf 16711868629) (lf 16711868629)) (lf 16712114405)) (node (node (lf 12416458905) (lf 1144021519011135528) (lf 12416458905) (lf 12416458905)) (node (lf 16980074677) (lf 122055320911886) (lf 16980074677) (lf 16980074677)) (node (lf 105784551419033653416149022) (lf 1071984262045827152) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 115457138711704186634747966)) (node (node (lf 122608365592731) (lf 963880280748900424) (lf 122608365592731) (lf 122608365592731)) (node (lf 1859779) (lf 129754184122416) (lf 1859779) (lf 1859779)) (lf 108203214782563847118798886) (lf 3375385)) (node (node (lf 15503515811) (lf 9371648634557661675544) (lf 15503515811) (lf 15503515811)) (node (lf 15906611405) (lf 882782498147827724) (lf 15906611405) (lf 15906611405)) (lf 8523735147) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 10994736881380318601226) (lf 9371846808334429126708) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 5436465225) (lf 8707655914397899292686) (lf 5436465225) (lf 5436465225)) (lf 8657952817)) (node (node (lf 14161191059) (lf 1035913685531148316) (lf 14161191059) (lf 14161191059)) (node (lf 319511) (lf 108863664209962) (lf 319511) (lf 319511)) (node (lf 1117015867253227672) (lf 1044925280483409956) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 13872496543863466164280)) (node (node (lf 51129237069837) (lf 900827139937992756) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 96767358402586) (lf 4228341807) (lf 4228341807)) (lf 17248821471) (lf 8658083937)) (node (node (lf 53328528777241) (lf 1117009265149542484) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489772093634) (lf 15570108496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 57731273269289) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 16577052686) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308438262509879316) (lf 8560027921910960783380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 958547)) (node (node (lf 7822230218758660702340) (lf 1008893187278503966) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 140754065293392) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 8117450194722365145136) (lf 16846119067) (lf 16846119067)) (lf 16980599019)) (node (node (lf 10805813397) (lf 864793392365174842) (lf 10805813397) (lf 10805813397)) (node (lf 70922862469153) (lf 122056528871456) (lf 70922862469153) (lf 70922862469153)) (lf 59930430971973) (lf 141304358772929)) (node (node (lf 123708011454621) (lf 1026943873429831776) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695949) (lf 140753461313646) (lf 1695949) (lf 1695949)) (lf 136904835899561) (lf 3350935))) (node (node (node (lf 122891) (lf 878300893584719896) (lf 122891) (lf 122891)) (node (lf 3288719401) (lf 16577511494) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 8560009910810986151962) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 1253401) (lf 963877533915988008) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 130851279847436) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 8781695121958818873412) (lf 139103322218653) (lf 139103322218653)) (lf 16980599005)) (node (node (lf 88521357615247) (lf 1008913531800387648) (lf 88521357615247) (lf 88521357615247)) (node (lf 17248559265) (lf 13288128554) (lf 17248559265) (lf 17248559265)) (lf 128108474179749) (lf 3514795)) (node (node (lf 10773348927598900822020) (lf 1117019160754192486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241787981) (lf 7305631306099873546252) (lf 6241787981) (lf 6241787981)) (lf 16846282987) (lf 3195211))) (node (node (node (lf 927837191354310794) (lf 1135014318682636312) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1532083) (lf 1112496869495832588) (lf 1532083) (lf 1532083)) (node (lf 15101255833) (lf 8707745996286051516448) (lf 15101255833) (lf 15101255833)) (lf 16980549845)) (node (node (lf 85232590831888008332066826) (lf 864786795295408174) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581237) (lf 140747018862606) (lf 1581237) (lf 1581237)) (lf 140202699579551) (lf 141304358887615)) (node (node (lf 8191075032088930599054) (lf 1026930679290298440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 13153992772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407277777095) (lf 3490073)) (node (node (lf 10920940892388331929636) (lf 7084306414808068325404) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6376005711) (lf 8191345237617185357836) (lf 6376005711) (lf 6376005711)) (lf 131407411994799) (lf 3342685))))) (node (node (node (node (node (lf 548871) (lf 3342687) (lf 548871) (lf 548871)) (node (lf 128104984289445) (lf 9371846795140289593372) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302181903) (lf 5903624714399380570126) (lf 5302181903) (lf 5302181903)) (lf 1144045712696983726)) (node (node (lf 3288604687) (lf 756690508633669660) (lf 3288604687) (lf 3288604687)) (node (lf 11363716797751741530148) (lf 1153057303689166860) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711950549) (lf 792723697592254500) (lf 16711950549) (lf 16711950549)) (lf 991351)) (node (node (lf 6862900449933387776138) (lf 1008913530592428078) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980123805) (lf 107762072190996) (lf 16980123805) (lf 16980123805)) (lf 9371954918370892693662) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 1135017066589290568) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 130855037943876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9076870068535266394310) (lf 3326235))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1450125) (lf 9371900862525073948744) (lf 1450125) (lf 1450125)) (node (lf 1728595) (lf 1062927584633421838) (lf 1728595) (lf 1728595)) (lf 8657936465)) (node (node (lf 46731190542357) (lf 1135014318951071772) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515671) (lf 140754065293354) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 96762392346666) (lf 6376104027) (lf 6376104027)) (lf 17249018089)) (node (node (lf 88521223397525) (lf 1008913530995081268) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575599) (lf 127553684439066) (lf 12953575599) (lf 12953575599)) (lf 141302345474209) (lf 70926889590849)) (node (node (lf 6509830169) (lf 1144030866671910996) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 127558113624156) (lf 1646665) (lf 1646665)) (lf 8121032777) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 12013797408) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785989) (lf 8707655917696434176020) (lf 121510330785989) (lf 121510330785989)) (lf 2007267)) (node (node (lf 5838675991) (lf 1135014319085289502) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 87970325725196) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 8191246178216592326704) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699)) (node (node (lf 10537312397) (lf 1116994971498381370) (lf 10537312397) (lf 10537312397)) (node (lf 96718788228421268019740704) (lf 11006197796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 107598678076773038304280612) (lf 1157564759124410560)) (node (node (lf 1008911880453079196) (lf 1135030260728823904) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1695939) (lf 5903624713299868942348) (lf 1695939) (lf 1695939)) (lf 1049465172316979368) (lf 3547567))) (node (node (node (lf 1269899) (lf 900827138058944536) (lf 1269899) (lf 1269899)) (node (lf 4362477609) (lf 16577708126) (lf 4362477609) (lf 4362477609)) (node (lf 14430134471) (lf 7305703371390492999706) (lf 14430134471) (lf 14430134471)) (lf 8389566565)) (node (node (lf 1261038684137005076) (lf 1035920282600914984) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 11585104751532957909034) (lf 90169483231246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9298167940976811278492) (lf 8781695123058330501190) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17249050845)) (node (node (lf 105014166282383) (lf 1116998270033264704) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602264933327044768) (lf 15972810794) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9003074085041039229092) (lf 3260685)) (node (node (lf 8412526037914533249156) (lf 1144040762276560998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167947789) (lf 8707583855704349605900) (lf 5167947789) (lf 5167947789)) (lf 13429788191944845590604) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 9371846796239801221150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966972615) (lf 8560009904213916385294) (lf 14966972615) (lf 14966972615)) (lf 7449976937)) (node (node (lf 5436088333) (lf 878300893853155356) (lf 5436088333) (lf 5436088333)) (node (lf 12416622741) (lf 98417028759584) (lf 12416622741) (lf 12416622741)) (node (lf 16711852185) (lf 8707655926492527198244) (lf 16711852185) (lf 16711852185)) (lf 2040055)) (node (node (lf 8043618172539877081226) (lf 1116999921649516590) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2072733) (lf 122055723565076) (lf 2072733) (lf 2072733)) (lf 70925010329693) (lf 70927023841401)) (node (node (lf 53328528793629) (lf 1144024264971190339) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630279) (lf 122059079008326) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 3326245))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 1941669) (lf 9150611991234194735176) (lf 1941669) (lf 1941669)) (node (lf 14295916691) (lf 720657309608706068) (lf 14295916691) (lf 14295916691)) (lf 8657903665)) (node (node (lf 83418980840616371454885892) (lf 878294296917508126) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564839) (lf 107764152664132) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 120952453726250) (lf 14832853203) (lf 14832853203)) (lf 9445854497302812360888)) (node (node (lf 86322065875085) (lf 1035935128759353396) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 90170691190816) (lf 12819325087) (lf 12819325087)) (lf 15504023779) (lf 8658034785)) (node (node (lf 106113677910173) (lf 1117010364661170262) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874309) (lf 129757271130206) (lf 57729796874309) (lf 57729796874309)) (lf 136904835916005) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 855780697969049742) (lf 1466410) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832803989) (lf 1153002877057892372) (lf 14832803989) (lf 14832803989)) (lf 2023603)) (node (node (lf 10268893319) (lf 878304193193394216) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 107761535320076) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 8707854091473201627184) (lf 68725718556701) (lf 68725718556701)) (lf 70926889492573)) (node (node (lf 8117288054694580748428) (lf 900825487919087680) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197744817) (lf 11006509092) (lf 141300197744817) (lf 141300197744817)) (lf 128108474425509) (lf 3162371)) (node (node (lf 2885984291) (lf 1035953271707844708) (lf 2885984291) (lf 2885984291)) (node (lf 1794243) (lf 7231817308207136849932) (lf 1794243) (lf 1794243)) (lf 7449976939) (lf 3260741))) (node (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 16577822828) (lf 12953460911) (lf 12953460911)) (node (lf 9076798001593970114710) (lf 1071941381092147226) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564533)) (node (node (lf 101715631349909) (lf 1134999474403246120) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953542837) (lf 108861181181966) (lf 12953542837) (lf 12953542837)) (node (lf 53332690001951) (lf 1071978764487606352) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131228)) (node (node (lf 122606218076311) (lf 1144019867797536832) (lf 122606218076311) (lf 122606218076311)) (node (lf 1614019) (lf 120958090969136) (lf 1614019) (lf 1614019)) (lf 9003074085041038983332) (lf 3227925)) (node (node (lf 6912598055) (lf 1144050657881211000) (lf 6912598055) (lf 6912598055)) (node (lf 14832738501) (lf 792710505600253964) (lf 14832738501) (lf 14832738501)) (lf 1135037413930598604) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 1044936280432255140) (lf 8412616113201252728878) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14966972559) (lf 7231916388498450808846) (lf 14966972559) (lf 14966972559)) (lf 7449944145)) (node (node (lf 1812111379) (lf 954848892238331932) (lf 1812111379) (lf 1812111379)) (node (lf 466983) (lf 1071955128611618852) (lf 466983) (lf 466983)) (node (lf 16711753881) (lf 891802891542118436) (lf 16711753881) (lf 16711753881)) (lf 2039929)) (node (node (lf 51129505521691) (lf 864790093830291508) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592303) (lf 87971265249306) (lf 4362592303) (lf 4362592303)) (lf 70925010313249) (lf 8658083961)) (node (node (lf 4362346527) (lf 1008922877850550356) (lf 4362346527) (lf 4362346527)) (node (lf 98530627489893313900199942) (lf 140750776959046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121032807) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349391) (lf 12013633548) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 7231862348601457147924) (lf 1744981) (lf 1744981)) (lf 13577299093589848621104)) (node (node (lf 6641530511650192507012) (lf 900806796221415454) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023591) (lf 129754385449040) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 140746078945322) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 121506572230797) (lf 1135014320561684532) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 108862389141536) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 141304359002337)) (node (node (lf 123708011454623) (lf 1144031962425442390) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638012101) (lf 140753058660456) (lf 15638012101) (lf 15638012101)) (lf 136904835915945) (lf 3473719))) (node (node (node (lf 13356032135) (lf 711652313336627224) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 13154803780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 7231844337501482516506) (lf 134705007206597) (lf 134705007206597)) (lf 1859795)) (node (node (lf 10671546503) (lf 900827139132686376) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 122055186694156) (lf 12953526441) (lf 12953526441)) (node (lf 105181121517887267174711324) (lf 1062957271447371844) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 17249050875)) (node (node (lf 52229017165839) (lf 963875882702389312) (lf 52229017165839) (lf 52229017165839)) (node (lf 17248559289) (lf 130852890460196) (lf 17248559289) (lf 17248559289)) (lf 130307766132933) (lf 3326211)) (node (node (lf 55528894275619) (lf 1135032463510175844) (lf 55528894275619) (lf 55528894275619)) (node (lf 1925259) (lf 8191048000041778364428) (lf 1925259) (lf 1925259)) (lf 15906726115) (lf 3211591))) (node (node (node (lf 783713206178758790) (lf 1116976279800709144) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 434227) (lf 17181892736) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 792721500716531744) (lf 14430150809) (lf 14430150809)) (lf 16712114389)) (node (node (lf 828750302635278484) (lf 810743599766863918) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1532061) (lf 127552879132686) (lf 1532061) (lf 1532061)) (node (lf 105785658228184424664121374) (lf 1071986461069115472) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358985967)) (node (node (lf 122606218043535) (lf 1008916277022687304) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 130853695766576) (lf 1613893) (lf 1613893)) (lf 108203214782563847118569510) (lf 3408153)) (node (node (lf 15503581351) (lf 9150395792063801491480) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 8560172032700990390284) (lf 14832738445) (lf 14832738445)) (lf 8523735143) (lf 3244381)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 10994736881380117200906) (lf 9371846811632964010042) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223433) (lf 8560172033800502018062) (lf 6510223433) (lf 6510223433)) (lf 7449747505)) (node (node (lf 10403111059) (lf 1035935127148740636) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 12013142058) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117010369560772760) (lf 1071946878650286116) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 13872528070710259417144)) (node (node (lf 18143888187405) (lf 954862086377865268) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341791) (lf 107762474844186) (lf 4228341791) (lf 4228341791)) (lf 15101321377) (lf 8658083905)) (node (node (lf 4362346525) (lf 1117009268907638868) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 15838576720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121032805) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122137102) (lf 12013699092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308434414017740820) (lf 792714901499232276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1007699)) (node (node (lf 7822230220957683957892) (lf 1035914785042776094) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 1153057310131617900) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 8560172052492199690288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003)) (node (node (lf 121506840682645) (lf 878307492936286266) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806208975238511067168) (lf 127554087092256) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 59930430971941) (lf 141304224751841)) (node (node (lf 123708011454617) (lf 1035951068926492768) (lf 123708011454617) (lf 123708011454617)) (node (lf 1679555) (lf 5682236762817187397644) (lf 1679555) (lf 1679555)) (lf 128108474212521) (lf 3375425))) (node (node (node (lf 221195) (lf 837753102903230488) (lf 221195) (lf 221195)) (node (lf 3288719401) (lf 1466448) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856248672326) (lf 6493992588950267789338) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8389599349)) (node (node (lf 1261025489527685140) (lf 1008898684836642856) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711622825) (lf 140746884644876) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 8781713136357328388164) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719069)) (node (node (lf 105014166282395) (lf 1026926277485690944) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115288670369) (lf 655402) (lf 106115288670369) (lf 106115288670369)) (lf 134706081079493) (lf 3547567)) (node (node (lf 12148088997) (lf 1117019164512288870) (lf 12148088997) (lf 12148088997)) (node (lf 7315529805) (lf 720652911562194956) (lf 7315529805) (lf 7315529805)) (lf 1126030764565946594) (lf 3244363))) (node (node (node (lf 7600842271574514024582) (lf 1143997877564981272) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466531) (lf 891811141905858572) (lf 1466531) (lf 1466531)) (node (lf 16711868617) (lf 8560181050895361425440) (lf 16711868617) (lf 16711868617)) (lf 16980549813)) (node (node (lf 85232590957989897477251082) (lf 878307492130979886) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953493661) (lf 84672327663636) (lf 12953493661) (lf 12953493661)) (lf 9371954918371161194702) (lf 140204578824415)) (node (node (lf 8191210140627843104918) (lf 1035937874786959432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 120959433146436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407277777063) (lf 3522841)) (node (node (lf 10920940896786848227366) (lf 8412471988117571960860) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449747535) (lf 8560280119092047478796) (lf 7449747535) (lf 7449747535)) (lf 140203773485231) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p25181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x258a3ccc799092a125c6b0871d1b2935866c8898c8f33352c3cc887f0e3a21b42488d8510c91e6612d8021002636146b98799090e12444b9898d0e22261c1ac8301060e02dc6b088948f330b2c2c889770b6a16ec23f89bf13761e644d449e1817227823adcd4b1b1a36246b2875b1b1e35cc4e14d8f8b2216d42dd847f1b1e35ce1ac8d729b1f096c43689bf137626a4165879983da031c3cc81870ef70b2c0ff80e50f2e209c3bd479983da1a2c6b881ff0c361e642ba875f102d36366c48d650eb6363c6c68d9592ee36466a58d8586b236126c6cd910d7636346a58d9386b235c26c8c6ad06561a4438387051b2210941eb83cd0c12297c6a58243057235c4010801908d6364a6c8c69106561c1c38286a30d5a15e42bf8d911b2a01940318a3b146e021452f4d958042006432d82b908ca364e0b280da9b230c146c68d709b1f1a444e184a1094617242e589830e521a04215852f083e27a452f8d8b8d76196a6c4cd650eb636241958691092e12044e180cb0e521c1c35d89e89b131d6c6b282d906561a441ea83c51b12120c24780cb0e121c1c35d84e10caa362c2bf85af057203b46b883d7078a17bc0098025070e189c6c68b8512ee26541bc89ba9b17362c6c6842312ed3636394841f130d362e1e68019004a0e7c5c58b9b1732143c4d489bf072625da065c3d5079a019c0328025004600640098501019606cc0bd4d898d220f3401280230032004c4e185c90b96260c394852f083e27a452f86bb0cf61c1c382865b0afe119406582b89acb1d6c6b28493037e12546c3cd85130535f62bf82b89acb1d6c03280631aea359428c84fb1afa21dc46081919ae206445638d83810a2b926becd750656008400986ad090e12441b38d7d0172361c1148d829b0f21946c2c4231ae1360e6b884230c4e25cc44a80a7162535f603380630042004c17f80bd029d35960328d750656019c0c08d651aef019c03288771182064459e8ae502b22c5a6bac3591a95359634887070caa1c241eb83cd00420064356847b01b60ae42bf86091afe352a4f0c0a71b011d6e3488d65030e35d428f8d770eb6124423c896710ee26bc133872b058a1a3406389e90d761c1c1898335066224344a381eb04f20a7c3da87610f7e0cfa3adcd651aea35dc28f85250b220f341e280250032004c6be86a3090e11ec1c3839f1a961d6c4a7872b1ad2261a3adc25b030e1a44031825513c21cac430895312ae0b2c34680c7085203943ba877b0ec21d6c3f6879708c607fc1c981eb12c623f430083350e112786348806504ea0cd46b48709136618046a1839313c13606033806515c22c3c0ac8afe9aff1a4419a87070e12195412182b89afb259c2e5872b13d21aec6bdc67b1af317ac3774d778a4a0f341e2806700c6009400c8013092606ec24a848908fa260c1cf88a1070e108c12a8b21023a2e626bacd671aca352c6ba827496970f140098025071226544dd892512ee0de40ec8b4a9aeb35ac35d86a30d220f541e683c5066a1c1c6b48d750906123c28081ad09c535d66b58d6f861e072a6b2c6911ade0cd46b28d671ad61aec38285f10c0235d413385911aea1cd416289bf0d1607b46b881ff08461e444bb87610b7620442ba89ba9aeb256c6b9c4251ae301940318b3915e202045694d659ade352c6b886ad0d46125423d84911aca13ec6b98861129e22cc2118191167135ce3958d729acb0cd434887070caa35926b9c51909f635a4462887b130e064c2118b389ae30cd434889670e5627a435d87050e0e180428c85c50cf635a26b7c2751a9535b65b68b6b07522da26b5cd6b0e6a1ca44b54d6b92b61cac4e34d698d7608a43774d6792ce1cd44e14d6580ce01940108019066a1c240c082431ac7036c15c4d61814e35626afcc2902462f126aecd5b178e045c5e44d5b823a04546184d5980ce018c57f8b01022a2b0a6abc75d0ef935565a783a9169513f627e81849aa709f434886c70cb53546154865a9a9b21b443d872d10c10b9e35b827905cd352e03280631a9635440488d4c9aa301940318aeb1a9f02145664d4d81162b026a5c06500c62bc46a4cad301062db26a3c84f0fd9351635d87049a872e2c577c08515dd09565698acf07522b42129c253055e09526a0c52501e204fc0e54d3f815a1f3c3b8c8210ee134f625981089a7719442b34d398d2607d429985888ad315a4323856e9a6f04fc22c84e29a6b050c020806c9a671cf419587069a6304ec697c063007a01b2696c361069e0ae2695c469073d34a640d87cd905a1f32693c3f7007a05240364d038082340a1d0c3710741085e4f689c30e42259a108c211054a085a065c0cd019614041ea802c9a4b019403d4d2383ee14bc2c4421b80c2086a690c83d0f35347e26a8d1d8ece346e41087f89a330dac2a1837c8f470dac1f2854300760df23aac7550f45345e2ea83d89a2b1f443c6c8050f191e7641f879c9a17342c3ce4d138ba608e410d4d11807607ec2a081da8987130c2f347d5907a1f52687c79b107a1d8a683c3370d76341a686c83d0f01342e41f876c8f1720b43c54d0988521182683c69109f61cdc3834d058d2607cc15c4d0387e60e22680c6910c0233fe0fb858e99fb11bc06884a28a8f164c295854699f7082c10282b899f30af41a045758a5615d234cc6870d3127de15e82c713ed) (q (ReplayFast.packedGroup 6 0x31c3be89950b1a21ac475872101ca26943ba86bb0ec20bb43da8943062a0a7a3bec0c704ee19c4054877d01c526663d58288917f1a344a9895b10c210a433880a9018e038c3ba87770ec21d643f687e71a12143c21e48578ade122c24882e10d4a0b6c15288df0d1e1d6c45f88569327240c3bb48bf90e614bc1d885650bd635aa42bc0130506008c0f38857117e1cd44dd48bf83b221a62d18b5290af00840098283017a254c430895f01520764581456f85b60a94141825908ba1a3c46f875b079a0094011801900260e7c2b7848710ae1674434896310e6079c482895e90d30f3400c8025073e0a9443448738a5e162a434c3c5004a004c39a85ab137e2e445ce858b075214bc1c48b8290af253c39a89768b3b16741c98b908adf096422e83cd003200941cf801305c20b6c15288df05061a3c3ad83c5004202f424d83870ade21844348865117e21cc42b49418f82240e42287aa90e70c6433882bf04ee01940318903030e09541328d43067e0e4c3e088730eb2162c3d5852f050e0764438490380ca018c12a81971a8635c41d68b3e917f0a9c151806700ca05ec28f81848adf004c1e28025070e11741e68019073e0a9415182bf04ee1a34063856f12a6163443580e50eea1d843da829f06360c5418c89a5128622e427d88bd8d8e1c1a435c2a70546019c0328187032605ec45c458d83da07ac4cd89030b1a180438f89a48adf11741e68019004a0e7c15f80a91b1215ba42dc7610f6a0a7a2b7c0c7054e0a8c346806700ca038c5708aff0eea1d843f68d0909da05640c288b684b31a3c3ad83cd078a00940108019002622fc35782e105aa0964243847b092202f41c38993124621ac1cf897508ff02a46c442598eb61a3c45f86af05b6096423f856e84b31d6c34788bf0d5e096416d885b08ea15ba3cac8350f29216e34786af05aa0b8415382a3078a019c03280250042004c05e849b070e216c492899510da25dc05480c516222c1c4a088bc90b71a3c35782e109360b5416d82a70546019c0328999122e216c39080c5127213f4458499980260f14012838700421a3c35782d505c202f416d82a70546019c032873512a621844a780a9018a2664459494192820612408c84f102126660c28b11160e2506234894091d726843968952917f237c3ad83d5078a19d433986770cf222fc48f8923125224d423f847b1236249427085a5098e2e9a45fc0230cf2004c33a81e70cee19cc46f875b07aa0f1401088bf08fe11ec24184e1017a2d2c4758945933225cc482c1d90b4a2d4a475c8eb03b221c44ea80a9098e2c32475c85f10e221ec43284c70b4a328245fc67311be26cc45f8729135122fe33a89ab03b219dc4c980230cf2004c0f38021092a02f4435885f81522c0a12cc2db04b211d4243856f92ae1cd44d442598ade0b6c12c899312a611ec39a89948adf0b5416d8917124611ec39a892484b3008400982d505c202f412c89ad0152290212cc2db054a0a8c46f875b00ca217c45f8957128a15bc0f5890504b2180438f89b6917f1d6c46f89ad0152008400982d505c202f416d847f117e253c2d58b10917f004c00c82e108fe11ec3ad88df10be26b4054867100420b5405e82bb054e0a94151868f079a019c03280251b0e19442c58d2b030a36346c088bc90bf217c010801305aa0b8405e82a70546019c03288eb030a22fa6c3c47b135a02a433882bb1b0e36344e5c71f1395363613b81a901c21df63be82890eba1ec26c3c2a30542004c23f847b05aa1a9434788df00461c1c232865b0a5e079c39a8b4a935b0b8416d886110d611ec4bfc73510d9217e010801305aa0b8405e82db05460a8403381ed1b0e15bc42f894585460a84033894505da1b1c36089b70e2a26ca45fc873117e02a46c048eb8042004c16a82e1017a0f1401288eb10e626b4054847f08d20e1c4bf8d8996222c1c4a0c3ab161123ae010801305aa0b8405e82db05460a8403381ed1b0e15bc4a0885f88f623ac42f8d4d0d820bb2475c0a911d5250615382a305420f541e6806700ca251417686c709fe142428f817a91d70a8c150806708fe11ec475897712821c8417686c71319361e17082db12ae218423f80a9129e23ae2ce8b108adf19c413b82e10d4a0b6c15d83c5004a004c18a829f0f6a1d843d48289050e02a40ea81d910d621c423f847b070e35342f5856e91bf1d6c46f88ea9b0b0cfc4f0c779106a1f0a46fcd8513c2237a6c2c68f0e6a1ca446888ef05b6358633986ae93c3006400983cd078a0094243847b09220e1c46a839f11cf108c5be88e397160eac5ce475b879a0f14012801900261d6c47589e1090e11ec24888d9070e236c46a839f08462df45c583790726238c2d788e693c3237c6a58735084a364c4684825904e2092065c0cb0e0d1e660918c288eb70084009875b0f3227b438e871f1386259c6b088771a9636144c18485133a361c6c4851f036e06f446089e1114136260318d710c3635ca6c3cd4b07ae0f34137860a9ae72d0c0478adc9ac3124c0df8d868f331e646b08d658e6a1c744b74d618b220f1401280131ac2099c38f89cb092a121c23d849110fe0e1c4d289b7131a069406384230ef62df40f6837913ca16bc4ec4d61879a0f1401280190026256c243847b09220e1c4a98957073e253c2118b7d17160de41c9895f0b5e) (ReplayFast.packedGroup 6 0x32e0478d82816b02d418180cb0efa0c3c05ac0b511be032c0d08931057e22840c78181030e14940ce871310ed067605a83c507aa06840c781810a4a138c06588df0eb612344c185ab1306107c4e1418f8042004c22780be8303032c45080b5034224c43ad806700ca0a140c0844b08fe270c0ce818f034621dc4608967019a0ca40bd447f879a009400c8489090a11c443b8983073e02946c4418191420f541e2806700ca138c28c817d031623020bec17d05620602142c0cb114202d40d089310eb601940318285178e301c0428c2e850b0f340338063004a006405580a5133a21dc2258477091a0e7c4c1828502322f745f283ab17b50a1662e8c570756316205ac0cb034224c40338063050a120405a814f1142085c05288770912270c23f86858d0a049442bc11b179511fe03380630a2e23aa10bc06700c6217c42b40b589020a1406581a111be02d418788df019606841428481016a008400980b7060a12246b340b59262008400989e90cd602d405b84890e52270a05ac0a3057e09dc0338065016a21dc14487ab0eb21ddc07180c3018e03144d788c108e205ec23f8329042d120614288df0196068449882bf0042004c4ce8871090227a443280bd017e124c1838d6690cb019c031814f114202ac4328856890324c44ce867104ee019c0318021002624940a780a3017a124c2408289138626bc3d884c708521d743f4843c90e3032c14288df0eb6260c2d58870924b267449880210026228405f80ab099e215a438c06500c6205659f8af701022b62142c1a10196237c3ad8285138620544388481130616ac20fc41f173921c640a80cb0eb6237c0d082851ace26bc07889c307aa0f340dc81b311422304280887109de144c5cd48158196237c0d0875b050a205445089c30606259c396830f13d1205643b818712620afc0888713814a1c4c3d587590eee039a23fc33708fd1c4e15f8277051219ac4f4830503950a160c38931057e09dc38988a1102a21dc05280e70eee1d643d58285051207540ec865d0cd627444f485eb1a761bba40ac51f091206d4078899d118202ac6c04713830e0afc0dd81b1037a21dc460896704ca031418c87128343032c0d08815114113f63f9833f04b31d7c3e241a1819613f44c18259133a0f541e2806700c600840098111034202e407884931386138c2648b2315aa045459d41a1822209641ea83c5034221b618584e88343032c27e898304b22674033806310da0682475c11f02262f5242bc06700c6215a432c06700c62192436c0cb09fa260c12c899d00ca018c43684c91386124c43b80a715c22b0c45fc085161521b606584fd130609644ce886d10ee124c24088710366359a438c9af13860f541e6806700c6230428084ef18a231cc08c8bfc90db029c58641a18342219626489c3092621dc053885f9aba357a0d0c06700c61a140d089c3092621dc05388579aba30aa342c06700c62f84618811918b513f6065875b11be096427e868510ed1de663a8bff022a320a342c6850ef2205617f830d0efb259c39589e88ef3019c03188a10b562c9c56c811916211a1607880b3114216ac0338063164e2b6408a8b3e89fb0e9c06e849f094613f42d5868506122282389c33f0d9b278407245a5906a1de227ec06700ca149428c8d7701b205f212cc0cb11be1d6c12c84851306169427e468580ce018c5938ad9023a2e9a2d2c06700c60bfc45085ab164e2b6408c811d1622113c5d344fd81960964342896709fa1c7c4f644fd8eb6237c06584851306259c39585ab04ce27a45b984db1ad10966065825888ff019c03280d909f909664e187291ace0c044f440cb8eb61a3c06581a904b219dc24386af0d9a249212cc75b0196096446f847f0352249434785a50d5e1b3616d8735122d16963398729126916763f8856f904e205223fc1a9123e11741e683c5004a00640098491073e0e1c48d859d125a14e423f89288a731a3c33a8873054a1aba23fc5a506f22e0a0d4c68f0cf20b5435740cb84b2117434788df0eb60f341e280250046008400c8013050615bc35786750cee0e340f380cb092a124405e839f128a06a4438847f12f506a60ec88bf10be2192065c0230506004c3ad868f0ade1abc33a81e70cee19cc32e88df04b214e406587291341032e3ad88df04b21a3c2b786af0cba19d4339867700460a0c00981e70a7206a41e28025071a1914065872913a9032e1e283d509c2117434781d9117e1b3424b89870e26263419580ca8d9b076415f82830042004c05e86cd0e5221ea366c2770d1a031c054828b18761ea428787610ef914e61e283d509c20094009838d057e0a0c13b868d004226544dd89c70852076445f8977092e02f443680a9051630ec61e8c370f521b3429c8828835300941e28013071a0afc13b81a9132a26ec0ec82870f561d643bb88bf12ee125c6a680c70152038a0d4c857004a0f14009838d057e1cb447589d503b206a46a68497130e22fe2d28379192506a613b80c7015206a4145886b9326038242bc3c507aa13840128013071a0a0c010895312b6257c4b581d9098e32441bc894f092e02f46a680a9187520a63b088290c811df63f68d088b1b351c3ba456f84b21174012856f0916124417082db11be0afc347875b079a006442b83a5117e25fc15282a305420afc13b868d00ce))) (q (ReplayFast.packedGroup 6 0x21fc4d289b713b21a2c295866d08520e4c063837908c6334c3f686110ec2202c2a2417d860a0bb41e680b3060a067416f868f0ce61abc2db802507ae008c3da853500ca11fc304833503e205f2419c1f104e2093a3dac68f0b7a1aba3bec6330c52187467b46858d1e35822d6c4410cb511fe35d87051aa21aec1ea83cd0e0611fc382445f8e0e1c0c20fc3350c1106760ce8d6685db35944e5895a831f1a4416f86af0b6e16f429a865b05520aac382860902fb09b412740b58d0e198c684869d0efa1fb2059c0b50e5e05f418280b50166063a10bca69057106460648d0882fb02cc20f80b482af1a1410b40b3832202d4033806302ae06ec059814f09ba0c0c46f417b86620bb2059c067037601940bd817d08fa124c24480a30166117c3318665123d117e22f8013078a00941c3868700ce16b446c88d511b6232c456842901921ecc3ac87ef10623424231869d07562c7c0aa8b348f6709dc4cc45ad88be0f3400c8025073e1a1c3d988b1123e246c49180c90b5a10a434e882f10621d843ac87ed0fce3424231843f09e20e4c1bc8939125a24a42978d0111ee07ac12e81a28f671a1c13b82890f561d6441885a90d3905ee0dd847d09261224343806700c614640a780a3016603ac22f817b11b225cc48f85ad04cb09dc332869d03020a220bdc45f0d0e198c3d987b504ca16b434e882f0ec21fb40bd818b12451ed63d9866308be1a1c3d487ab0ec21d643f6883102f61a742d689748f67198c22f88db119605ec13b87f305121d7e3af87b288bf0b3416188ca84cb235448d82cd031709dc144417b885213b4343806700ca342422f8299053a03240c588b709f605ec4c6832910c9062e331868700ce01940c5817b0652222c2d6869d10621d643f3843f075235c20c5c8ad0b5a352c12d81a282af064423e8493091202d4343818b110e225c44a8899059a198c2d6869d105e1d843f6815709da147c68489770192220a0abc83304ca0644244818b112e11f444c80b50cc6221c1668687092622542d6869d105e1d843f6815701e22274438415788fa2264244889702ae1ed2419c0b50316221c16681910912225c3318687092622542d6869d105e1d843f6847d113203d416c889d1149055e06180ed019a3424441815710f51ed607b8d81036a220a0c5c2650322062c07887b4831709940c8847d0926122405a8021002620cc0c5830b017d1c0e34886bb0e05222e45688d109f61c6c47948658e36253a0c5c68700ce019410b84c10a3205f443282cd031622e445b86630b5a1a744188845117610a43f3843c82af019c032815702aa3012432c06700ca085c28c817d031622b2419c2650322122405a83d5078a008400984e9042e02fc43280b511be02d40c88217106611f4249888b0e2e198c166868713e226344db84cf0b5a10a434e843d106222a642287e6911702d40c880eb01e609ec419869106560ae41b3866304b607a42d481a284cb06441328945110d09960c8847d0926122405a8687059a24d44a28897112a226433185ad0d3a20bc3b087ed113a147c0df80f501da224438d82651a9622a40d18d7f03d6222a44ec4290d0e25ac1c9889d0d2625dc44180c91a1213b427888a90d7634cc398889092ef019c032817d019a13ec0bd88a906521c6c448496b80ce0194231845f019213b40be8882928b122400983c5004a124c1c3847d079a00641cf806700ca018c4a286850a3205f44b5811302322f045ee8bdb17c62f7c0ac897692d7019c4a280650d0a14640be848900260f140128493070e11f41e68019073e018c4b58bcb17ae2efc5e88bd3179e055c4bbc3a9116d25ae4a28067023e2c5a4a2c52500ce018c4a18ad502362b124a1c12502322c8a49ac191091202d449a81bf11bd22964528727112124d61e283d509d221c4342c0a300ce018c342806700c624d23dac06700c6356457f8ac30a4a04745864191816a06443da89430e4627c24a1c7170169062e0c5887a8f6b0c143da4935823e044c0908bd491d7029c05488ea8f6b064405a87b50e6202d2462c021002602e418680bc8f6b1c5c4b744818042004c05c806700ca05f4448895310c206244594191890202d401080130d22064435d87b50a4a146426e84db10be34cc05c88c50e6222444a9886103130624053887a8f6b02d424081910f6a147c27d8731060a231443088ef91de24960338063029e22440c48685042d23be47788fd8616245a477c02100260a0c18780b68f6b1aec3488d330e0e0c4c1988337066a231447787b50e622182477c73111a11ed606282cf1af61ed2475c891061a245a3dac6870e6216a449e88fd12be09e40f586610f69231639888b290f7019c0328c071866056461447b5853e1a743da877d909e20ba0c8c48111d61df4292885f016a1c8c462887b00ca018c0c848eb816a237e391873112d5068e1668687034506860d081fe8f2f209c3cb48658e46268242fc06700ca13ec0be42ed80ce09f436382ec8efb02d43be801300420bf418180b7016a21944388d7510bd21c639188a490cb1c8c49a485f814a085a419c72311dd1df6391887a890302d4240841f060a063a3adc7c30e2720d441944818e5e02d223fc33708ca140220fc7230e5e271a142c0e51aae20e20d1c1ff0d3a06863cb8827106d0676397818f8e62256a0c0c9031061) (q (ReplayFast.packedGroup 6 0x20d628b84d4902720d440948b18856196a40ec5191039226628e8898915b00f4097809b017d229600d80789143018c693489787de0dbc2708457088e225a3b7c82d0edd1e063c0889d907a1f2244cc6a70e890f5e25683d6912f0f6444ac5dd0bb6196a03ec06500f922461a882b90d521d32445c88719c61024670488787fe0ff4672488380520f623d5c5210f5521fe380850490f71bec305487787de34da438c3750cb521ae28784d490cb116405c4861866a094242fc3510391213669088188ed71ef43b548338896138a40ec44f09c5201625685048fdb0dbc1f980410aba0e223f3c067013634f23f2c09b097204223e5c3f700ca1f160a1806c8a131a5434885088f831a5434884fe8f670aac32c85888f5b05140e5478590421e123d5c6fb0a091b5e36b86e10cb51d8635584a08ebb03c43acc45301711c1e353874c86a30d441b182b88ddf0a0413f802c8cdb15f41d983a08a0f01141f78459070d140e0b18167057113f6402881c89e3011c1c544dd8a0e0f24281448187960f4c280447f8d220cc445e443f8d221c1a10ac2df042910ee07881ca884f0a9c151818487af146c27343d58fca0eea1e6c94103150f162f78232867f213c42642ed8d1e0b7c35742cf8956056407e42b1907e1f2a144c0fd1a1a1d8a132c76b0f7a1f4a0cec7c50f8e212a0c7c8350f590626054818a82fb07cc2c5417b8ce202a443241578f820cfa0a7c021002603c405c40b3864e20ca011c30502ae05f405983d7079a0f140128019002605ec01188b31a0e25bc38b89670b8216dc243847b0b7a253c1cf838712c618144a9895712be0e4c2fb837919a5008e0bd815702fa02cc1eb83d5079a0f1403280250046008400c801302a2053c4b385c10b6e121c23d85bd129e0e7c1c3896312a6255c0c7895f072625bc284837909e233420a7c17b0b22055c0be80b30d0e1c5c4b7814f0912218416781890a3e0a242d9895f0cc20c2c187869d122e224441880a50eb21eca0c4c48910c2136c477414f8b22254c0c489570192053c27680b5058623f20c8c54b0cb5053e4a9818912ae10a4012802107aa10d433186970d0e1644033806305120bb42d985b90cfe257c4a7849f122e0de4161869d10621d643f3843b087e130405180ab112206ec0a741898cc61aec34886870b2211e423e84f9129e2184383870305120b3c158857d0b661a74237895f1062109c1bc87590fce23ac21f417b82ae05f405983c5004a0084009818912ce1a1c38b896f0d221aec68388b302f6191c32e867d0cfe19ec4a98917071a257c161859f0d3a20bc3b087ed03221c1c14482af0b160e3c0cd895708f211f44a78861017a0de40548c48833703242148462832313b427c819112ad05ee68388b302f624f435d86910312259c0cd82a305ba1c1c43085190a3e067449285a7118a12144a7419b82f624f435d86910312259c1e28067004a004c0cd894f0b4e0674383828905520abc3d583890cda257c26e84db1122254c07c837918d50676343806700c6146428f819d1122053c18680a3122e0b0c132445f8302062a0cec06700c603e462e8bd9024631d20cdc485092621840cd85190a3e2314492419b890a124c35d86910e0e0abc336852509ba12020c4c68f08fd055e0be80b30e62067434886bb02f6066c23f8947062a117c242849308f2267443b89af058e031c346842902ae1c1c14482af066e0cd4460890d0326062413086470b160e3c27e846282af019c03185190a3e23140ab41898d2211fc43b899d0d760084009870705460abc336852509ba228405c81888cdb1aec377445f8d22066c23f86bb08be07cc33685250a3e1c1c151833711821d74377c6ef045e35a410747ab879a009400c852f10e6196c233839e8ebb260c1e2806700ca0094009867d0cf626741c389d10b420de46358c1f02b2336a336c45f130605ec4a386bb0d220f3401280210032004c42f88c10cda34ac1cf87070e0611c423e84670552160c4ce88770cb6064c33f8931017a02a443d466d80ce21cc4e885a1061e22840c680f918b9117e144851f09f213ec22f447f85be358222fc019079a0e840338065130627744d788c10b320e4c63f8c6d02a6308a0cdc6bb033619ec2d982890a3235e20abc1570cd9066e0cd8491090a16e423f82898d761a441eb83cd08bd066e1eb83d5079a01940128023004200640c785b71306066c695857d0e05066e0bd8947062a09e44e883c5002600941c486bb0336191c324865d0cfa19fc680899d126224341bc82610eba1bac144475d8d2213e438382b108dd0a2615e899d00ce018c4d7842905121eac3d887590eba1f043f4833f087610fc0c38121014619b60a788a085130af414480ab061e22820cdc9d10cda12242388877135e0b1c063830b061e24c4450866f03360294432c86b031519b64e886bb0d220f540338065004a00844ce837908fe1c1c1768337066a10d4460890d08fa098443b81930cda14946068c5702b231ea336c99d0042004c377830b04520c3c05e8931188202ac450447f8042004c28c851f06160c3c05f815711410bb635d86910e0e1c0c15485790cb5063e35d85c30ce6121c23d8435031d067638f873102fa02cc1eb83cd078a009400c801313da1a3c16f86730d5e17042db8495090e11ec3da8591071226341d0860513ca) (ReplayFast.packedGroup 6 0x1d8c3ea87690eaa05c4002880c989305dc0bc82b891d70ccc4754c3d82a201e24d5c511135530ee11a8d24986f04cc04d810c98670e1c1c4854d08a130c604a8009017e0a0c0ee4c2f8a461a9c696874c9853055425580fc9847148c2704c1f8ba6086a606c41900f125060278051057105c6202894082db05c40b64c0794d20f62602c42908c210f445487ee97ff0fc4229838697fb216c3c881fe97c703cc07582b891e70dc44794bdf80ae0ae25eec09701592f6e30886d297af119421a4bd383e2094243dc41110f52f462ab8820979f16041284bcb8afa171a479c5d511e50e8e2c083a283af075c0574bc182b20a225dfc44f01752d2e29384e6926b106449a4b0384ca0df2534c5d90bae196a167c09702320b3a520c6cb09a1258e2e981cf12c527de460865b0bb20f624f8c7db100122de1b783f107b11d660228758872f0fc42b088b6818311741cb40bb8182005405d45e981ea072a1c1c3f10aa2157c1c188c109d217a41ec49ed925209243d9816702c6140c67d835f04e927a61fa85550a96230427384e30db216b23aec0450eb927661f189d893cb104c69249e187ea277637185ee93b310e41bd49d58d4e2746294874c939714a44e3c74d0e96270e35d870a937f0cc4363870a832315540c849bb8a5e16224dbc50300f201f40278245057126ce03c804f057126be229838c935b1e141dd44518886114432d49ab894e134a4d4c7d50f9126564ca899c8f57150c0e785e7109a086a217c42f0141003e00787d28a9f1eac37d854e934b1bec27f49a181e222f629488bc933b025c08d80fc8fbb150c04b83e506d6017c2e881cf07760f543ee87850f1e1f3407e81dd01560dfa06bc0d301ae00b24cdc09701f926660398d0b043526563c0894e931b073c10d49878afa0e724c1c7c909521d5a2b3c6810acd25fe234839c8f3b1e7402e85d1046e1f6c006821a92f717440e7800f07a925de1ea87a5001e086c025823500ed25ce4b9821a92eb14a40e349738f4a0f524b7c3f3008201b24b5c3b50741153e1e9860483a307442a749678a5212824b1c23d0435257e1b2827492b70494018806a92af01141c6488b824e222a2a9c5530ac6196a4a9c4b90f55253e21c837e921b010c48649459a1a12a44a280fc928f10dc269494580161d5a080c4a9012e04024a0c573073124f604d810892730fbc0228459071924d61248d24926333ec13a492d89560a22074c0e901de0ae22a7c54f0af214d2494c2491167106403e41d783ae1d3a452c41300a601fa445c09b0171221e2e88237043921fe28d84ad082a141243dc57d0741213e029866c908b001403948438826014c03c483f8d2a33f2144c031051120f620c88b2905b105443d47ab882a1eaa415c41510fd066e346819a859f017c16748278232356a407c40f1a5508660308218843f018410f45758d1615d22bbc68b0aed0dee1b5837a843b018410e480d80c2344a1bfc36b06fd0df61b5837c88c31a3423046f58d1a342234fc6870d3d1a6e343869a8d3b1a1c34e44638d1a118a344c6890de90e6e1b6839a8203017c08040ff80be03fa1cac36d07290e661b6839881fb017c07e428784ee0a1a145c277051501ce02e8072872f0db41cb4809862a33e2035c05b00d51ef63de888a8f8f105c45247bd87f6221a336c4110cd91dfe3e3877e801f1ef400747a58f7a1e923c7c7bd0f1d1e1e3de87868ee71ef43b947db907e1f6a3f4c8090fd11ffe413880e8fc7211442147e1908a20323d3c84f0f4d1d4641687508eaf20f43ab474f907a1d3a3efc83d0ffd1906415864087771f841dd47dd8fbe0eea3edc7dd07751ede3f183ba8eaf1f6c1dd429f8f6e0a7a007c757001d1d4e3a9800e8ea31d44007474f8e9e003a492c12900da0f04084417d8d2605f2491c6911a891ed616f87b489e30dbc27845398b5e14e2439c69310e5247e0338d3c92371a4c691410b80ce042a083c067020d0436033810c821f019c08743a586e20e921cec371073901de032807680ff019403f4917859227da385c6910e151c1634887048213019c084443586e610d2357c68f0d5d0e1e1b783868e131a4438440a1850202822c5c6930b1523f63498cfe8b1f1a4c2c745878d26161a2c4c6930b110e8e1b883a2873f0dc41cf453586ea14d21c2c36f07090e361b7838c87170dbc1c5438986de0e220e9c27f03a501e6032807880db018c036446f8d2a11ba462c36f11f91ece20c88c48c9f193c3d9450786de141a011c70d004520861b78d0290072084401428980b6046404b828900d5243615c80ef052202da47ec04707de115c2b1838c91ef149441948f388220f62460c4b1118120ce1f7883280f701942928d4101e2113c1af81c30a060144120807b11df0ef41e484e2869b01940ae8d3d038e006c04f834d06be01dc475c2410571237e2a685590cb5236e1f7836f08960e3246cc4190492182246ac34d048e09d23e2c06307ee1f12468c3ef00c634d2465c209057123160328051049601ea0b6c16d05712306257865a9117222c201840519dd1ee614f87c70f7122f635384a28f0720fc3c148bb8b961724297858e914b019425c8173114922e60f08210916f0dbc02383888fcb019c3f2471992ba25c438c89688ff31fe441087ce914b2294084489d8d8a10fa3cdc89d0f3522ce37e824d0c15)))) (q (q (ReplayFast.packedGroup 6 0x1d46019875098670edc6194995807226524a2c05f128938063388e008d9b064c3664bc189562f026d0c3df1b4134ee1fa8d3a9b030ff46c0454f882a153a0c0c2c3030137fe3918dfe929f00e44a745758b2615d26fec2c31bf90e6620383989a9f149c6a74d09808a342267bc3e519ed35ee1618d7a9b0710646c14bd7896a2f5a0a4c3f7029131d60228c7492b70fac4ad495382c2254a080c11b0201372e0208dca83a3176c0e847b58cea1ed2711c5d3043d3886259812d09cd095e19382569c3f129c27a4e1d8ec61f7c27b477586b2072a079c0f30ee9203e1b8880e883f107c3024e1b81d21dd23f3c4ad0a36138a099c1330fcd38662588c7e98db12b46364cdb8242336a70bc12b05d2057c083410982c212e409581089c2b0ccc1284e1382120f2403c4e118f161e7a707c469076a261a706c0531921210625384d4905320a442086d29c17014c614487186e621c261ec04b18791b1e08986c68fcb04bc3f24bdd82262f72704c0531ad5381e1b684a708061d5a6bac60907960cdc2ee84fb087d26be02289ae9a9b12e46a648f7896604b447b4c7b87de31ea6b0c3f71ac1340e681837c8c1b11a424d4607894e31621e5c60d0796181a0c0cdfd03023282301c46b0a0117fe2ff860307b10676359819d1ae9381635b86d29c0713bc0734e01815613246e2457583de17e42ba4d71859a1a6a366c0c5058e1b346b84dff8cbe16a434d46d18cd6062a0cec19d0da137f633282869bf717ec38f86b91b1937e60428b5e9bef1efc19f868892f700dc4bd48658dce139a010c013004221926fac23504e936166c280de9be70fb4035492582ba04a4492806d00360ef403c480d839e20326f8c6eb0cb537be029802c9bdb11b42c282b89b3f0dc46cf4deb82a201f26f4c41300a6210c1cf815108ba13d263ec09318f925fe207897e9b8f11a46e347db87ba1f6a6f3c24913c9379600e8d390741378e06e850b03911eb61ac87ac9bc3014c43d4ddf973e022457c47b984f20c7c3dc4ddd8832014c2c183a09107019c25e82eb1105376e2ea83f51ace22741ec40fd8952045c07e4dd987ce00d41bd4dd7876e112c6de4dd5848a09046ac85030391374e1bd87f909a1374603c81c9009e01441a84dcf82ba210a672cce500d537360b488429ad70dc41d8880e85330b046b540e781921bd206fc0e70532037a1d1c0570745259e353896697bf01545ef4dcb87e60e1a6e4c337021d358609b8d609b8f12b420784fe907f20fc24c4dc5885210f26e1c05308260e7a4c3c411130d37063f088309107220c0864dbf87de0e326dec3ef070936ee27d83370e1136e62a98047071930162778c049b6f03340c24daf96162e7c6d78b209b0f04fc22c8045017d353e0a28d498dce1392613c78d183b1da4035454b8a962302600cd871a9e35225f9cc0117e62f0c0458bf8980330046668085183930060488083184d2fa65f48543180136d646086df089a13926d9caed01162da26d8c44d118136be1f682889b5b0ebc1d68b7a9a9f022c6a74ca18cca32826d5c713104536a61e983c91b4f1a4c34886049b4b01541d04da3808602da6d0c5cf07fe1d5a6cfc053101d347608e84a901f9339668e84d28fb7129c1fe87da89d701846724399809a0e62272c4e5078213aa26ccd1b09b1367637984f69b370b74109491f825a247a6ccc4b902c214024cec4a91339365e294835d03951ff63c387fc9b2b1d8c0354d9386f61fe42694d9187f234ba3bac28f016d18f62e8821e88c307dc2c440e1818e0b0407087750eee351c48184610c7a062a6c7c4b902151afe062819501c91af635e86bf07b12ffe02283b117fd363619286889b1316542ba4d8795822bac0488af09b0709340b3807c9b03129c1ee87b69aff0dbc1f783d89af7199434e49e580a627926bcc6b30d1135de33482c7031135d638a831b068535c618c83429ad702a4070449d8d4e14a424e4d698d7610fa435c4a710d5359e256841507b11b6646086d909c1236e02388da8e170cdc3854c838f2e1eba49ecc83127935960b481c880f704fc03d434d825a0d326b0c4b309c5357e1e984e29abb04bc49e4d5b896604326acc0f501da0ae24d2c415134935461dd8d1b09a135360938161127935160ae81c29a871a3c2e2475180b6073c03587510ec934f620b816900f134ee371852709ce0f4c2f74d3786ca072a69ac5d90bae115c223865a92f7025c254897a8f1f1e3c40f4d338df6137246dc56111b5076e3b487630f1a1f541cc859b0b26076a695c1cf03b5349e20b85009a47147c2804d1982d224a268ac03b0f360f9468c4d138baa182a3f2c1730fc9342e4f884f49a13114c1db83868013017c2e883d50f0e1e940044d039a2a076a67fc17700f1002600480fc99fb12dc25a8c7e99f312dc1ec4cf78076150c1bf4cef8ba21d5a40ec46d073d05262568149103933962e887da98eb114c63a421b8ba2086a004c009043533861fb813700d9336e1f1843913b21fe44d54cd18d9e145c26c4ca185861a6a649c3e506f532461da887a98530dc41da880e8d8f025c61443318d8e0cc43824c83865e04324ecc03913b112ee25e84bb18ff15442af865a98f7112c63ac3b1070d31ce2ae81e698db14642704c6b8ed601aa62cc4090ead23ae03c88eb1a49315e581806a98a3092c12682b882e3) (q (ReplayFast.packedGroup 6 0x1b2c3e884e51d4310dc67b4e9f81d625ac3e58e1303862e7c3d98d8308323a7c03c807d009e08d41f28b4f16be298452f8b990ba21eac6ac82030d9e2e8a74fc0eb12d61f2c70981c3173e1ecc6c1841902a205a44cac14107ca2d3c5cd8a6114be35745cc803b0a8612ac4d98d590fa20dfc4ca843716163a7614780ba9c2708b44b549259c26249274dc5cf1d33102471a489195422a7c4484e97952a2a4c4484e8f83862e7a615c41702d201fa4b5cad3038703ac0e183af075225ac5b98b6b16ea38347404bcf90be1ff44ce496b9d1e0ea41d3896b179e014c209884313ca0e840b381f704a12f3e30a8b9492d73a3c1d48c2b1726014c42189e512d6059c5e74e8f875218ac7474e95971e38345d64e8f985638345c94e8d93b21fe442f4e7782a2210a709c011002a05740948e1291231ecc6c184191d1d217e25484390236134a101c52910bd070e0758e771122070c7408b74838710646c187b316ea29545298d5913663a345b781c3002200f403c8b0502a205743c08b1c8387360c3d9841914aa294c4d98b5b124a2c7402f82a714a629546ac83db06d617440e18b711c6e1f2431186270f4627645b98b7916922c1410186ad06a20a441714e938d2a1a4426e41c38a3e05a40a081c2912318ac4484e8f9366356474648919d1e224430f8bb89d2308e46b7c5d3039e25ca448ca6f14da10646c187b31ab226cc1538633177614a41a88d6f11213a3e3188bb29d1b14940a18e8b86aa072a744c61b17753a0e1aa81c88a9f1a9c29481690df6153c26e874b0afe3a0a677c06119dd39de73b8acc9d0f04fc05c4e85827a0a4c05d4e8388d60d424b5c41312d539de3158ada923f057448f4d118dce1d32363c13d06aa0a3c0e5848501751116193825081d703ac3638d11088934a61f2837d1a52179a738c5cf080a1d5a688cd11007639c2688ce770fa22e7c5b6822d1a222d3a73fce0d119539de5cf87a31ce308b45a744458d8e2b4a04ec44501391b1e0758e711cee39fc3638e818c262dda363ce7f1cee1b1c0298c910c462dca363ce77166639fc1ed8b6b045a2d243d187c91a1a3a045b8862716f23a0c3638b6e9d072d6c03085d11c0d1b1e1fb88a10a462c143638b1d026e12cc4324e818f461f4427e854307b6188c3138b7316f222643658b5b0ba2179a26cc9d90872048426c87ce9cff39dc5ba4e7d8b0a0e9273dc09b02fd027604e8bd698b3018462c4e7988ca269273bc0931ced397e02f8e5e9cef18ac5a04e758a1a2cf2739c1e7004e02fa738cacd01262b1a737c78f0fa139b60e78d029a2b34546d84e6b82e6210a733c05f095627c427a4e638612079a72fc4a91b41340e2a18d029ca709ec13f81e6998f0fec1fe8cc69c9f1bec72740fd8f0603f2727c51d0e95392e098810c9c8b033415c4db18ba22632099c16d026529761968250915b0ea452e412f88263912075c8ad01d604bc3e88b6d173e08b46ae4d6182e601f26aecb4f007634462a18c3796be1e3e2e8878e9863105c0b98d11021d266e30a8ba0919718945ce48ad81d62b4a436c11313351e3e3aa878d1a56097c4c640eb87521e3c07548198952399a3c7ce4f186d1e2e6d88b3e8ea7024c523412f9c96394c72f812f15a50e462e88d2b0f1e179a097cb9f025e2db41bb8b8b045a355467b843711962e6421c8b0b007a21b459084a900be10dc1bb8d55028e2d7c2a1803b07ca0dac2e88615039e2e8445685e71032206c27e87570f160e446188752915b1b2c3678899174521b621b8173097235745858439173214646b0412f96da0ddc1b583e5045a04bc5c58d5517362c8401d85430806398c5af412f87ca2db41bb836b171635545cd803b19ee150c20184371cd62c2c4568283025e2e642538b5f00c217440e787570f120772097c8ad025e0fdc259886c9cd710dc21c8b991ac2148c734c6291745399e08b84d29ccb1bec28e85049cc712ac02f85d1039e38d43c4897304be34aa730c1390a46352272fce53075203aa465c51907ee12b40a684e291331bec44c42038406232a075c0eb1cbb024c5b54e5b826e12cc27444f582aa12ac27a4e59813604bc05c4da3813604c46d14e578966042a685c4a70a22342a72ac52318b538d602f8e349ca7393c7254e5181262d02727c413074e014c1d085811bc238564218e1513c9393647183af07522e42725cc37173a30ac3128b6c986f0ebc61b8db181262dca67fcc5b09c61bac4604c5b89ce36c42724c3796720ebc59f4c2b973e0ebc5d94827896630da3ccc8270f32047c0928c5a8f33209c3cc8c2a995f013c67f4c99993233ac60f8cae9c93006c08749b7936e0ad402888ea9c8f014c421816311d53916349869500a60e92721c15d02153906122816700ed2c9625484a716491e064ec8781133905de1fd83fd171d03ae1d48b3681b7013c0bb846b013203ac06d4e3f8dda139271ec541039e340a60fc1cf183d27de1fa89f69c770fd42f783d309c138e65858b210d8e2e6a71bc3fd1c6b12ac3ab4e33874e2e741d58d9f1715316625385d318b138c620b817300f1344600d8078984f0f9c01a8c271a2138be21b80ba9c5b105c0b4807c9367140c4d94e2b809630ea714c44109d1389e34a80d90571350e3498d4287af0fd4376814507ad30763aa8c1c9c4b343c10c4d038076340a0cec7150339) (ReplayFast.packedGroup 6 0x192c2b68ab90a8634a4395871106b2289255cc07b1796090a03dc611048600d41f38b570f461f4c3b5806b0c4e33ac55c8abb0a4a01ec1a68c4d023231ba70ec24302d238b4494823516ce34545ab4ca3849238b46c18da71946182a6d2caa1153e27b2651c9ed0caa10fa60aca95152627b25e5ca4d149627b246ac5430a7a328a132c3e712b609944a7478982c239ea0abc90302ad090e1108242875715f46488411130e2f2c2e484670ab61ab444a8788848730541d58ba30486305440fc6211739090e60a83ab1746305472b8e9704861da43b287cd19ee10dc27e83e716be17442f386cb0d9e22445cc4789883e2f7a121ce971c3a305472b803507ce01ac3c48af11716101c026824303f200d41f38b5f072234ac36586cf0f1a2e643e88ea11121090e08888d514be29841ac881f04ea090c6ac481f86b209d40e08b5f046a05442e881cf13311e2601a83e700d6044474b881f1c3a305472b83a7075617841bb836b0afa383c6488411130e369400d80570d2a3a3c0fc820b15e2297c5af8b9b05721744695840b048e107c3c48e3507960f4c590847f02193a3e4c386951922015c208857d1b4a2f2c46a85c90d5a1a8c74782b89d2f2d3c60ac0851829387670e8ba11c3a0eac743c6111745395e2a18b4e9c3b184c57dc08515f526b60428ae6859f016c25589ad059d0ce60af83388a0305ac28049839306276210bca6b042d37d609f802e9bdb1a441e549a98a8614f45a948918a4a224240fc9a904420f9c0428b4f16be073c40f81f91a0530462a187a30fa21e343aa8db11bea34aa4d4c221006a305460885430f461f443c68755135130561d5862715f92f2e1da8bca903f1e8c3e887551b6208d440f49a9982230546088e1d103f0d6413a439993520e6240dc68f0d221d2a1d5ce571d0e088440d83a711c60d941d58b9c903714a401a83e7193a0df43e9876b00d604441b281cb10362e6409280f11615206e01a83e7193a0df43e9876b00d604441b2843b83961b9c74f43ab87562e6474b85290a7a0f9c21d8a6114be14f42f3860f0d961d245d0443b806a0f9c40d881f0f9a1dac4a7806b08762c2a1d5c3ab171637b43078ba09bdb14a41d38a6114be0d94373874988221d343a486ab0dfa2f7c1cf8ded07413a8e75181ca9d3f3a7c2724ea597be203a751c0cd038d3a7e247874c9d3703c409e81ca8877044421d4e87810a395c734c62315ed395e1108e871d3614a472b8ea3074e2e8420685cf169e39a45cc8e9f19ee10dc6a74e698a8600d41f3836b098a253c67b8b0b086e1a9c73444c580b61f443e487d309fa1d5c3b585e7098a01aa74fc7d10eaa3a7a751ce57169e1e8c3e8875517423a7e4b18b5e9caf0d942f083771d3e0e9c5308a5f0a521a9c721874b040a1bf467d8d59094203640e4487b882215f443d8da51cae33ea74fc035169e150c3d187d10f1a1d545af85d1131a34ac11a81f912bd3a6e5788e87810a3a1a721c5290d4e390c3a64e8f8cb215b2743ce87074e08841b285e1006a0f9c1bb8ae70a8614a4353874d0d96390c0fc839115d13a1e0428e8703f208841f38ae71a06073c5744e8784420d940428ae70f461f4413a8755046a36c45744e7f8a4e0d943538d109cf711a420785009c87390c33d85ca9cd303c42514c1583f234ac60a487b882215f443d85c91b4a015c35482b91caf091c37e83ca9c87172c2e4852f0ad9387611a8db1182937d60fc8df49b4700d41f387d30ed601ac3e4805b06d6173c73884c51a5116b622685ac9abb014c1cf48358d9e20d26a4c6a70b9533d61498da2960701ac29b8b029963046474c8d94908314444204c638afa0f2a2a7c14b1a910a4670a87c88013153c5b6854f00122e7c30a8290933732c474c8c62921b1a9c294874a825b04b472b4099813239ea148ce7f174100262a78cf50012266a017c525089e1392004c02f19ea153c1f3805b083238740048d830f66298452f8d5913662d3c5c5836b1aba2d7c3e885d10f4633dc1d388e3086e1ab425185250a3e2e645cd84a708061eda0e2c0f10a4a04fc27281c5060202ea03ac12d0966390a004ce1d083233d42a7802f07ce0dac03a8d830f662d7c52f8a6113660a441538b8b0012006c09e890c801303c469e80791a4a2e6c0a8815d046a100c59084ab0012044408e80bb089e2e626d7c6ad05c5080e078844f1d0d01d670e8419005e33d42a78d830f66298452f89b31ab20a9c7478daf00ea080c7344e978ba22d7a6d7ce2d1b5e01f2747cd3d00f236be5cd815102ba36bc2558b209c3b00bc2a78d329c2b100c71a4d33811a2ce267ac54f173d331e6638cf4993f327c74d8c60993b150c29e8c9c99c714746994cc78756338a4cac28d05c51eae3538e4e8a9f00bc3d5899516ea294c3118b7314aa184c5bb862716f2153c5b88e0d198e1a9c294841907ce00d42128d830f6635644d982a706c6080c0e5874b02a2057408886f1163a01ac2558e1c9c27149427249958f5600bc4b5c08f166522460a284e48f57024401741c38d5a1282017c1c316da3a3c01781c3133503ae0298413074227940fb8e14805f03ac4b5892503862c845b681c301d625ac5cf87b31b0610647098e9f002234f403c8151132a1064075896b1d3e00446928235005e384c0e18b9f07ca14940a18e971122150c2e887ab0f1e))) (q (ReplayFast.packedGroup 6 0x1d543b185cf00b62e643038aa189522e6c590841702e62d7c0e78db10c7a08d41728e4900fd238e02d83ed06da2c2c59c88d50ec639c4252876909fa173c1f7844b1b7a14dc2f386110d96308c5d1480396fa2cd40478ace8fb31f6440184f2898b2d7c02d840506da174c03587690ec61d543ab8a93094a12a417284c51641130e261876584522e7a261c4c3169d131604d8e4a89872df43b28b39044e150c01d83e50b9e10141b68ad300b6238c5cc8123098a01ac67b87690ec613f42618e7091c7090c5af844f1576016c01d83e506da0e3c5508b21022a01ac3b18d211ce2307c71588e29543113c7308aa095770e3c1de83c9029613a43738aa18c220912471ca9301f61d423b2cb7d16722d3c1138b0b0eca09962a18ad304ca2e623b2c38f0a860f942e78ad3048623541d388e30ed21d9430884fd0f9a2e8c2f38cf70d4e148c36584370e9a1264251836101a203da4bdc3e900c225ea46ac03111a9043e1e4810e953f0fb41ef8bf4952b01846b748078f0e201a2d0c5a10b5634aa549c1cf1c4529d632f81a294e30ea41d78ce6945f105c657429182ba0a42174c6dd1be1057e18480bc825b057c174812c8a9f113c2a7478193b21f3c68d877108721e0404b885f02a2378c0564a21886e23ba50dc6e30a4e38ea50bc3b50c19059e04281668eeb04f43ba49f9845225d2306c51f0c19272e227813f0a4a38fa4d2c3d309d125d61218975133702145cf497584862be2415c40d095605646ce417582ea20aa2cec59d1c05235608f806a915b1a4c34785c8903f048c08f8b0c8e0f0d4c13a424380f61c1c121807b0c46023c59f4243848601ec383cb390e0e00d41f387a30fa21f4c3aa876b00d60454091811f16422e64585882705ca2d7c3cdc1cf0c791c1e1108b4e8487023c121807b07ce1c1c3cd81f9040e2cbc68181cf16611e6e20c824900f6291c52489350f6601f413a804f06520d4c15c470780f61aae3098b4286fb11ac4d2424386fa090a354c08f1689193e0428afc86fb01ec065424380f6084e578816781022ce203dc24302ce27941098e4d0486059c4f2821300f600d41f3824506ca1a9c29482750e9a07e410386cb06fa193c72b8da507223052327c3650e961d3435d8e2d0e160c3c0e3437d8426090c0b389e50c2631ba122cba307522e5a0b3c16704860914124824104260e9c03d86a906ca0df471988e30a52104c097884300a60e840b1864f05721aac4e3437d875e184c5da41678442090c11a8213006a1e6c0fc820b04e21c1c1be8167115a2a54549881e915b150c6d88e111a55059e105824904820e9c2f0837711aa059c40f8843115923563098a70903f082c5e5437d848a09041be8a9f0a522a846ea437d87520df42098b5c8f37084c1d385e106ee1c1c1b28e428e0f084c03d86a988462e8a1a6c15d021d0a4609581c084271aa4121834d125205741248e2d13ca084c1b2822105210df65278a5113650a4601a83e706d61c1c2e88c110f3632746308c9719360a441be479b8c462d4a383cb5f079b188c5b142138442090c03d834d0d5209244f2837707721ecc0c3825b0bc200d41f3856911aa0df450b87d30ed601ac1ac82751442084c16e82d305be0c5c15d89f9143628bc1a38665014a0f32354c243069a09243d98929006a1aa41b2895f040e082c3cd8a4f1822292a354c243069a10641248e2d1b0601ec65185dd087e0f2c3498a7513d90d361a68ba1069a1aa43118bb48d530d3403d86a90e0e081c4af8bbc8f3725d428146a9869a01ec12182450e0e2ef41b2879b0d5229cc5388243069a01ec5e58bbc8e0f0d3403d803516ce2ef41b28c1116ad0d361a6864d8c1e184c5ce434d8442090c1a689e51c5a1ef44cd836504ea07e4102820b0a5238b440d864d038e0c3c383464d87ce0574281881f1cda292a0b3c16702c6140c68286430c9a1a3c2b685c29337173c03d8243006a0f9c1b58b5914ea150c3d186130f92131455e8cf11d3233b455d8c70869b08841a649758a52206a3cdc365040e00d41f38d3d02d2148400881c7157204445818e528d531aa44e5434d848608d403d8b4712ea150c3d1879b0c261f4454f8cad196e2a843aa8da31572326440f8527069925d6121826f048a090403d8b590c262a4c54a8ab917962a54153899b02ba04ac4ba4bcb86ca14a46ea4b478486091412082351b9a04bc421815d02c6207c3cd86131337173c01a83e706d62a4c64d8c610572327c65887c91872324c074813d051e38ba3cdc7a30f36307a40fc5cf07ce0dac5a387a30c26266c3e4407b8c4e01ec40f4a258c4e18445d0407b8486184403d8ba114be29844f6407b8c2201ec1d3859104860ea45128bcb07fa31bc2098e0d025e210c4f28d5d189a29c40b382411c4e081c6ac835f0d5a2652637c3a9172a22b452d89ec989b090c1f3805b06d6383442189e516ce2d5c0ae82350ba2073c59584ab12e5289628f8a2497973a545d84ab99c5a091428f81691d2634f40288417157128961d48d3d1c16105c7168caf00a222b452d824505723564512407b844201ea55dc52506992ae66ac89b3144b0d7c6b2407b848600d403d86cf0c2228942a18d290c4e17446d28cb4944b090c3088bcb16ad01ee38682430bc200d41bb86111c3a01ec12484191b06328c2e685db0bba10fc1e5869313da) (q (ReplayFast.packedGroup 6 0x214e2fd87a18d1218e441288528a67346c3d041f583ea14cc0e94a17828e3642280c36f19fa301a22ac469081e03c428f809d076a30a450b897f094211542bd86ad0cb62f7c25b85009a4f175420a88b68f13147c25c8788900f26744038e1e99f3010464f83f3082a33e2638c89518e1348604b8039023234fc6ec4d1f809a25ea688c3c119f30dbc67c8c32993f0f0c64f49c3828225ba409c81310450d266d5863884bb07ac12e81fe868b16bc4dd431f866a270a173c31f05cd0a561a482950689117e332845f1941342e1a0875b1941340e1b7855113ed2f3e1f18bce86c714a41b14b4b87ea2d2a1c1c187070533b61b68e1490bf0f8c42f4ceb87c63a32673c0911a6525ae048896a838b113c0e24c31825e30c249ec09b12790a2e338828a99b70b346ff494f87c6253a547c753151d2ade5368ab692ef01844bb41d7806e075a3eec0390fb925ce0308972996f1b0c1ec4cb5876203c4229860c82e712e40b98432911701140788453111517a620c87b31b0626ca1b1c3630bd132be3b187df1bd132b61b68e70938f01044e34ca38d4e0edc2e44c9f8bba30ca43dc3b510f52fae094896e97d300e43c04bbf824a347c4ad4001800234722fec3331b6d14f61938333039112f65f4853d0a822faa132c5fd03ee0992175c4bd05d52d2e3718b4a805f350409f8bbf060200ba520c4371481257e124895e993b14bc1d04c9b8a5e114264cc1350f8d325e0a38d2e992707d4299858a990716a46504c738e4e0602145c2c101520a2a067c0cd019e01e2217c5d70a69034e23a848b073d02c60698103016210ba638c36f07de359a637cd25066601e2618c4131c8d10ce20a8e6481ab10cc06a80a0985f148c43244d9808e081c26c4b47810a28ea536cb47012229b45294c1f878e3492536c22914d92f46029841307412efe09f80f1177d2eb61f98d30968f29b41188a3695430ed42be85c8953f07ec71e43f987f234c213fc06504fe0a041b88dee948f17541fa8d66938f0fc44e347ed876e1fb24e3c55707660e22479c3f10aae17ba420c5eb0ad91d4e3a98841148e023c51b4841844e294a307c06306de0104377451188a6372a27ac3b717a1136613f827b18e511f621b8aba87170fd44794155849210642ea8608826712e461840fd8cd63812068c4c50aa902665c083af1759002e30984c5171603440298ad301fa0fb42e785f117361024099800b008a014c209837100ca114c1d8838b01320e82005c04500a6104c1b88065076630546ae83a1173211742bd858100162c8404d8841005904ce5cd83ed0826173c5be8243074e357422e8155173204cc26c415586d6102402d8e771a1504ce029841316fa090c1d383a10b0215ec6ae836b173610241f685cf029611745cd8a5f025e119c22782e909ca142c23e8e6701762c84147813281fb03f46b58b7c81fb014c614860e801714440aa8e6709ea002c07e880085d7026c1758e4a908308840e9460f9c66090a04ccde51376246c01682af01322292068c61301a21362132c5310b11034613284c516162b4c5c583ed023e0ecc2098053138e35743b1876708ba1f7c68d80d11732183c6b58b9a8c1f10244208511094e184436584f317461bc41ad86a70e8d03462628b8b00a6104c1d983a10af6297c53085f101a23a1a303c6830cb503461d98c7b07de375c22580150ab20342132c61304c915560478ad084cb099426cc60f173909962628b8b09b201242aa85cf00ca0dc4097841300a61bbc5858ad316fa2d3c4e3824304ca150c3b483a70c2213f46ae83a11746179c2c086cb08da30ba26cc5550b9e13145858ad317162df402d836b138e1d8c26c8b990c0e382c5cd44d9898a2e2c26c8b7c938f047c0188df289b3090c1d38a5f14c217c426c8e868ecb320c14344d980a6104c1d0857b0b023574705846d08ce13622aac3e5153d13661038d2d1a921a9c291855b0e96271c37c865a898b0e0c59c8229168d130e1f88d088707089c2aa84c309b22b4c3b28b9d07062e64091860f173e08945a78ad300662e641f584c509b10e0e5ce8a5f14c201943078383173d1d9656984c309b2307c5cc812318de2d3c3b2803307d6016c1b685cf00d61da43b187551ce2381c2528aa098df157422c4c1f983e130a630c613189b08a456d44c3898615561148c4c8a9715542a54c4d8c26023c56d49398752090a261c2210985141e1f98d0888b3011422983b707150e0e1f8836f02961bb4283845912720e0c1e484e88ac315841f889ae983f136460ac3b70a0d3046103855d1a912f5e30b8b8289b3089c26c4bcb88960edc6e544d9844213625b1c4b902e6349a5a3c6131681200e2ae83b70b951366401837709862d8c5a38bd716c6200c1d484d90c362b7a26cc6a709b2148c5e544d995860f6c56a851519b6136456b86cb0a3a0d6c3a64bd7958e2d8e0478b6297970d6c6884b6390060ea412182291681200e4018b4f165e023c56445c7876e171a5aec4af1c31034646085230d4e138425184990daa034432d80f717ae0a8c16c89c69007200c581c22916052d6600a8bd6968f185c56c4b03957a2bf63098ada957b184c471c08f1681200e40188e30ec92aee1f883b70aae0e12471cb3915a62c2c02d836d07da23543b18e711576238c30783b717392aee2528b0b15a62ce41f688d50ed2) (ReplayFast.packedGroup 6 0x3140c9817b144e121c23a8a2d145213bc0708a350e5a1b32070c0e1014a0c3c503417b83522874160817a83131ddc4818188818b031406489fb090628a2021c1a9143a1a3c19382db05261a1432586770cea289c0218a1304e207c41b382b9041e35640c380c303aa19544fd40439462289c51a8327143a07e40ec85a316a609bc1b383030086224450384cf0156314a170c2e1092a1a14516872d14691d0e0cf82948da31c343a18741145a28d4335830305e2281c50f84cb1c0a211c0c786d102be02944fd848f144d0c5e18b83408eb70b241a3875b0f9918e62fc8575102618e2540c4ad09cd1a7622584e4850b0a1434e4941928201fa53fc2c10da1299634581ef06451ee606287b894c71a4c0fb82b886fb18140fb860a86c3324c2c5837500590d3e37d87ab0a3a20b41e5834f06c20f4c2bf837d0571293e2ea8604948b00ec695423b846e08ec65547598eb22c82521c1f10f7913a625886bd09d11d663ac808f162d1d663ac8229149d1d660488b1d14ae047c57f8b2900f62c7c1ac8111148a290c0428ae301e2114c68481c10eb202ec1de816300360a3c4754a5b81e2114c53f4a579652188c593411f823e046458b89431642293c52b86ed0dce2cb43138b2894af08a4594807b163e294e2258890949f024458e470b8e16071a432c52710c9292e5a5854b1a7528fe4d98d591d15110662d8cff08820ba251dc6950d260e724f4c35d0dca275229ac8df1bad00761f784af0962237c1c2845707920f4c460857b003a14d2217c3f50dda27a462d84e70af60f24217801d803a0e82223c8c1088e22546bf415f8156062a082c2a3054e06c4082817e8173057c05c4a3799fa349a22fc2c308bd247e24889508dd31b6c37488708d6b247c0ae801b00ed190625384091aa114b633386b50a5a1902506c73b0e09282e16b81f1041928264b58acc89e315741db84f0909731bc1284805900a28343908a08900b1c6c3998a0a8f9731bc0bf458580ae16141d0453183c2170a197c3cb0c1614c42c541b5806a04742548d9283070cbc06684fb036a26fc3d9818285270b6c35740438526010c73947bd8666391232cc66b050d19561458993053118fe25b84fe8b1b1ffc3d744d9818a065414c40e3818e10a405484630b1a038a268c66903161ec43af87e9109610f431f86d2869b01641558a56855b01842e9840507a90aae4028a5f14a6089c5298aa50ea50a061f38e3c842f0ea426840598f960aac15482a1055a085c52984d91496294c02c8a3714be136451d875314da0f7c1a68a4305021da43aa865514b6014c49a8613152d0a0653683df0ea609ec140806b023a28fc6c38a628cab0fec1b68a6d0bc21d4c1ef806500b2016c32c86550ed21d8c3aa87bd082e346471685df17ca08d43ab8db1094a12a46bf8aa28f7b293c3b1836d14da0f7c02d85d11c6e29921a6c05b04fa0a046e78133069a05741e484a51252041c03e87bd022208d40358be50ed21d8c3aa87571b620db454e4a37946e294a51fca43023228fa53fc3b7117928ee0198a4a946f0164492cb4714bd0d3613e828106991f2e52f862314d91bbe0a8892c80b301641138a8080b3089c02c8a6d14fe28ec02989350c262a1202cc059008228da02ccced00b228dc1b780650dde012c3a983fb06da29b449287cb175a28fc5278a4314c625ec5254059871e0162676c223146d31760db8078900b29b452f451b882e146c0b48804954b01ec51b460f87622f4202cc2ab055a01643078a3a952f09fc4f28aa5008e08d46d88a9697ef33b43b14be58ba2173c5524be18f861c4c34f4bd9811a2a025eac36d080e347a51dca3b010a28da5e7ca53130f297c0488a36885719b400883b3130e0f0c2ee8387071210ac46f43238646031442d40fb81f618f2280c55f0a012a365b78acd024a2c1253cca8d14f12f261b9836f077e139c22d4bc783da07fa42bc0cb17ed1e66195873b06cd044e3cc885717aa2f240898be0978b105c63c4aad80123002548c09115bd2a365568a8d01222a4242bcbc510ae2f1a5e2c121022e2f125e6c11b179925ae4b58ce716d92ab6046808f155929ee03c8c008ef31de453d8bd902463172541c159179d0b3e20582ce94f72f943bc4a7994f229ec0498a8297cb045c08e8be499030fc41c64c7980a201e263bc3c100d917ee2fd8d8c984b2b1c673896b18ed255e1f88956983716a46b84c0f8012306c607808701163202607cc250126303a60dcc79183602246654da595e6022c5cc4da39642022c5714d9d877a0f042824c0d849e3034128421380ae104473e40cb8196084a6c8c4c5166d2fde5608ad301122b1a4d2c3c3134912f625e8bf69adf33ec2e54d658d1e1a443a24d5f8a6e167c6af4bf997f202245e14d5f91da168c4e94d5d899e132c4cb4d4995ee021456c4d3f80a2090403b4cd999b2330c3098cba99b318ac30a8cd89a67117440345e3894e143469944d1894e14341f1843913b21f243e78e071a36178c2684cd187d23342435c6cf10d534ce09283e100620ea421c8d929a630f8c5f441c39ab2070a3e6c6610b3e1a6a3cfc79f086e1f3467b4d1780ca106468b4be982362fa2697c3c31abd34b632b8651097d21362e881cf0bce213410f46458c8a19442b64d298cc6068a1a4c3490d3530a62db817c8f431e84603c5f111f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba2352c30504520794478801f078e1c8c388872911da23d447082db0f3206dc1188a7a8cb31964478468d8e4e1cb44e246858c960dbc5c14683803e307a338c33517a5196639188ec8cab0dd41b8896502fa234a2cfc9df0b3e273a325c22906de0794317862d197506be1e88375078e0dc40d7464794da2aba321c6910c731aec438459d84720a1a066c0cd11fd163633a856a8aeb0ee446b4573921e1c8c488453b8542192c357452d930a16a446b450190ae0c8c00f83c704de3492277c4d9138a1c8c4e444df914e1c8c45144d98e521cbc4f544c792f21ca44c4448389061c7c39889ee89331c7c39589f2890725c438b896886470c8c4b6872312d10c8e398872b13d50b5639889c483cb0b5456f81e5064612645bc4323864608a45dd43238646120c2638371048a090a0ccc2d70331065642f8bdd032a2672268c30f07a20efc01580170b7216c473183c4899716441ba836f09a223a42d185a9139e132c4ef44d186ea0dbc2cb859b0b2623b426588e4899b165c2cd88ec899719d40d544c783ca2de42418499811a2d12241c2d515bd10d63548ade85ab0b545d1432991ca16a44e942d585aa089c5bc4325877e005c181806c85ab07940498b4483cb0dbc5c4832516f2089c56f81e506520b545db837106ea161c1b783b913022e5c2b98bbc85ab2e8c1928b79003e24d432741e5877e10d40f2832516f20ca44fc8ade83cb120c00f83c71a4a08d41928b7900f2058c194834d03ca0b5424c8abf153234545534499803e0f1c692824106ea0dc449a858f18de23ac67d86ad0b890b5600f83c71a4a09041ba8371126a163c0158017040e350c0f385c505aa23aa0f2c48317460c941a68b7906ea0dbc1b884990ada088c0f28a87156a24e455f41e5803e0f1c03c82071a4a09040b18c6f11d60d7c0f28d591b5d126600f83c71a4a090403c816318de190c341867511d633ec1af8d5905c5120e192822916f10c961928adf077e10d600b838b828201b2194c36f06e209145c4432581222e8a191c36f17110c1e1f8850086030fbc22583b107090bfe03384b307150b860b08d8e85332eac579893516dd0a4e008801508ce10d41e4839e850f330c11d8c2083df1a3c24c41af855e162c20f41ab8ad608942b2419b9592090c5aa418d85ba290a0bdc943179a2fc20afc32504c6214a0abc2c30f9903f60af818d02ad03364888727121d010e16d817b01fa010c50c832704de0d9a021c04301fa0a4c2c880cd13f6066c50981eb04be0b2c182830305fa28d45038a1d014a29fc3d7879703fd066e02180fd052605ec06689fb05b609cc3da85b706ce28c451982f105fa0ca434581ef0aea287c50e8a0f102e0b043dc4199864e09c41b340fd81fa03344fd82c10da105ee0d5819b143a05ec0c380cd13f606bc51684cb033106be160848708f6289c5148671018a264c0af419b82f60c0451a82ff140e132c2678a2d090e289a0c9c42516d905ee1ae80cd13f605ec0de81af145a283c212819305fe28740548a2708ea28a426e84ef19d233c426f87291469064e0bd81bd145a10940c9813d1895064e0a2817b82f610945168487144e11ec5148a07019a27ec053819303330c1451a417b82f628b42928b988327061c06689fb0cd2371406fc7eb0efe037a0c5c271141505ee503835d019a27ec0bd8305146a1ca462780a501f905ee0178b98819b03340d98a0f0372281c24a8a2d0906123c5148a2705fa380c50e87ef11523802066c0cd01fb0bf450e40cd81fa284c15f80cd092a28b42478483144e28a4338818b0f621fa47008dc5140e131c1838a3481fb03f40218495145a0b6c149848f0f6a16dc2418a27146228cc514817b04e60d9a0bdc32706522864507859d0ae903f60668741146a19ac3868495145a120c2478a29144e10a4263843d0fd2212407e82f1143d033624780cd144d03de143858d0a8d03863958267068103160638298808719dc51386730d42010c062817b1445031633c8a1d008627ec1608677144e02a435086a304ee19d45188673146a03846bb87a90f621d7c6a387e9032611ec51684c70e5a1342021c6a10d4619e450e8677144e12542418a2d1452010c5078e030fe609640628a23057a0c6417081990685031633b8a270cf228740218a0f0ce628d424a8a2d098e120c514865d018a3014066c0ab0355010e3508495145a1a9433a8a310cf2287433b8a270ce628d432e864b019a03dc0218a190336288c19481b306ce096c19182bf142634145198729084a164c31c432382be06ae1818a06833719dc51380f7090628a4214868d0ce628d435086a3092a28b42638679143a09dc33a8a310cba0af4170865902be281c17b81ad143e1adc0d588290a763212021c677144e03dc35286a10d4619d45188679143a19cc51a864b0d1e010c5218a2314260af40ec865881ef03342418a290ce628d424a8a2d098e1a9433c8a1d0cba1ec43f48e011b8a281c05181ad01ed05ee3518043143219e450e82770cea28c451a866913f602a4160818b0f521ec43af8d471aae1fa40bd819308f628b4263872909a1064e4fd8669086e262c4c78a2909361a3421480c70dea118c6e2850b0a5a100c25384f7099a27c20bdcd470cf2287416086a304ee191c53284d9146628b423d8a290d1a066c191838f03d2162a070c1a9143a) (q (ReplayFast.packedGroup 6 0xdbc0c486110bca189c4e98bfb0c1216c41108568814b031413780a4831327e456d40a5808603140f2832901be0cac053836705a224cc1b883751a02277c16b865903da0b6443c84cd05760c0c45180a514fe1ebc3cb826903fd039e02180c5014e0ca40f2837506de0dc406f832b01ce26140dd836705ae19642d580e30312243a071c043018a079419480df0656029c1b382d112660b6443c82d70cb20aec12f81eb03fe1e4c181890301c6228a0ddc0c50086079405383250a01062668085c911cd039e39181e481c7029453f40df8e4627ba05bc4910d09010e05b8491016e121c062832900fe0dc406f82ef00861a144d3893b0f6a14e423d849511ea279c4dc8881057e0cea06fc0c5064a029c06282db0f3209bc00f83c7047502de06280df016e0c0c15b40b7818a037c24782fd002e00a418180b681bf079406f84c7014e031416d83290d1a1e6411480e304420c2a071c07f03ca1ca4341899681bf125c062848b03ca037c17e8729124d037e14180a7018a0b6c0f283290d1a1e6411483cf077e005c01484e1017a1ca44cb886f0152037c6ae83031135037e62a85e50c4226f42dd8c52819b07ac0f6890a818b099c0f2864b0696099c0628919123e099c23d8959090e255403f837912c21ed407388d3092a0afc0718862818b0d2c133807f03ca0dc40d485910e522574243847b092a12444aa895910c625441bc8429018e25843da853901ce234c4b28463059607b43f8856f0f2e15dc30e81fe814f099c0f280cd0c96099c066849908f62564053848712aa06ec4318669030e0c2448c82c103120312053c0cd04ce126424389550cd211ec4ac81871126133c24a889312aa10a443180a701be10f2066c2a906b206f400b83bf01990aa61ac849906060bf415482b7079e0efc27381e50e52226c33b8d5d189618cc622468d8e52273224cc49906b20d2a24cc1e509320c8a26fc1df041912660f2849909de07940de84de8933079427783bf002e0444066c06d019a3002194c1e506521262345c79704b916761928c0089331c5c38889ea86531bc40f283290932121c2ce82ef0d1624dc03f837108f6124424a89b5131221f41bc82c113ae14e419d89e285df09ec177468b8e2207922cec71113451266388871d13910cee1c980e285df1a3c1e883cf0cf221c417786c88653099c0f2871112d9099e0f282670de21262133c33b03ca0c8c2ce89f303ca0dd41b983710d1a1ed433a853911e2354c4f18329058a099c0f6894b0d16166c23d849504f20c544da887d018e2ff2346c59d00fe07944eb8329092226241bc848713451a164c889db06f2269a341c379137919de49380ab132d151632385448c971ca44ae43298e560ca22f5c5eb0e31191e39a871f139918e639a82d48bd717ac4e6871b138917ae399872113dd16de1ba837305d1167639581e48a8b1c744b8434b86460792185c37506de0c2a194c73513910c2e33a856c856f0f3c33b8bc88553079400b8029016e02fc0df848f09dd0a5e49a885680ff079403f862706de2df203fc07f06de2e12130c3bf002e01b211dcd2510ad08e600b8029016e122405f420191e226244eb8905126d07f66af8328819b007c1e38c5c80ff0334134807e81f3080414b81fc81cf25b40f28371064614e4394896512ba0e4c23d8958819b08a41b78b6880ff17841b780cd00fe1a3c354407f8472033403f86850c9617840f2837506e208ec07c8d01066a170c6b4830b0e6213b44e989df12661cd4295866f138a151468384f91016230c4d88d47090a039c4cf40f981f2120c0f2423b81f2079424180cd0d0a17841b783730d221aec3238190847303e4469868503ca0dbc1e383710472120c4b885c10b6e1c744a88a4f12ca25742fb847b19a60e4c4ac423981f2033418589190bd62584337807f0c9617841ba836f06e21a4468086bb12ca14ac2a287e1106235ec4b486730c8e21c2066c0f90d0a079406682870645033607c81e50472234a03fc0f903ca01fc46980cd04731cac47840cd83ca08a407c807f11a6033434788c906de19cc38f826111ea2aa431c40cd91a61cc4476407f81f21a140f2807f11fe08e414380cc8473079438f89130d220f441e386e90552248c30487310b6e243a03fc0f9045207941e8836f078e01fc11d84830d1e1ba43058aa9153608e4559423b8bc20dbc34886a880ff03e4342822903ca0dbc00f83c7056e0a1c11d807f069616744f587330e3627246dd89f28b3b079434687270e2a36ec4f7434b83ca25b44b4870f0e4a25c46dd895c850f0f441df85bd0bdd08ee143834b047608f4652434b982608e460b42b384d623fa07cc6850d4a0c1411481e506de08bc07c8c8914160adc30e8c9481f300a434286a5060a0bc41e78303021a08bc114836f06e20acc65c8ca518ca073c50582b7198603e43418c1681f310142e9804d047a266447d80f911190ace3528231045e08a41b782b317da282c1b786830106304a15bc3d1077e0f1c30485b30bdd0ace15986850d4a0c1417882d7045207941e883cf077e0dcc15b836705520cac36481910bdd0ade1e883bf003e0f1c1a582b70bde16f42d984ef0c1206dc0f88c0c856f0d2c1e883bf06de2f4c341859d0bde16f42b942b3846208a41b783c70d260acc15b86911556293c1288a7d0d06020c54446a98c8e) (ReplayFast.packedGroup 6 0x34942ce432385660c8c0538b3316da0f1c00f8d250663022457543298b72162a159c26305650c8e1e3801f1a4a029c1df801707163002179c66b0cbe24ca0d9c1b314f20632165c84b04a50a7e65d8543199909ce1b7826780122da20d3c9d712c2274c639892a81bf099c021896c814f029c1ba837101be16440be81a704e6164414e82710b2e038c4c2429d86e23932139c1a706e20dd405380df0b2205f41368e4d0b2209c42c980e312f909c6071898084db07840d44205884a27020d3c37106ea029c06f859102fa0dbc07188e704da26041e383d106de1824179890081c70dbc1b883b881bf029c12d81a701c6081c102827104e609b414e80df07a20dbc1e385e512da2444165860905e6278a06fc07f0e1a0f441df85ef078e275c4b08909064617c430480c30b72037c4e9829f12f90c8e1ba836f06e2163c4e782f38bf22e1a14ec1a704e2038c053820704e60f1c00f826d1a4a089c42b807b1592150c4eb89d5008509c6053801f078e089c14e82711a4a0d6442b429d85e6038c1e883bf034e17bc19185c3053a1a9c1334323844e029c07183d1077e069c2f785c1064607943a6852916822b6c0478b9e85e7089c05380e3040a0dd400f83710186163c191893503ca275442b42cb84ce1c341ba83710186163c2dc89eb0be22624330829f8592108c1a4429d85e62542071c3d1077e069c2f78bb3078e0f441b88375014e05f41368609034e0efc2f7829d139e242411380e2853b0dc41ba80a702fa0dbc2f289e3122217e466e80e3044626a20d3c0a7034e1c34133804304e625b20d3c1e5014e0dd41b7801f078e069c14f82070b7a16cc2df81f70596349442b822b0ada197414e82f388462e7a165c26d014d0a7e053836f003e0f1c0f0827304da15a40d4874d1a4a08ac2948814853b26144c0825b04e609b44a88901059217e434d8dab0c69069e0d381e4850b0c5c48041a7814e09b42f080a7003e0f1c69281a703ee089c42b41f786ca27520d3c36f03c215a2063c5f11af1029e053804306b6031a072c2cb053a07ac483890f034e0a1206fc37506de1974333865f0ada274a063c0e501be029c021837106ea09d43a38d010b921d34063859106e20dd4680804304b6007c294851d090a07dc13c896912ca25540f68d2884f30b1414b87c304f20a6c18a8a7512910a5e389879519b607fc0f689de84f30b1407041f7937e089c14b40e5814e010c35380de818f029c02180df03ee031c137874c818f029c02180df03ee09d435388d30b22010c386837506e223b43a3865f0592340434d85c9107211e46ab849311ba216406381a501c909be353804283ef0d6c02140df81be06ae1b7837111ce15d206fc0a700861c3412d83d1077e0dd41b78371035607540fb85e101be17bc2b581a90cba239c1dc8985059a35c441b8797104a18d42f88587178e26020fbc1ab014e037c1b781d50ad20dc447383b912fa17945d941ab84422d4c06fc0df099506a61ba836f0b19037e053804306ea0dc42c581f704dd029e47880df13ae08840d588690356088406f89d7014e27ac34788f107a20f3c1df837506de0dcc1e3837103b224dc13d86790352196c1848229044e30bc44182f3114e1b2437b87390b0e27242658425097a1de466a807b19e506ae06f89d7014e27ac47886a704ce25b40d581d905fa24da0d5c221014e27ac0d58491139210945a741ab84420dbc1b889891aaa2d320d0c59101f1038e1b7801f078e0dc411a85f91a4a337407189751805037e05389eb06ea0dbc33a81ab0342088c05389eb0d1e096c1b7801f078e0dc42dd82250b5e26244f1834d08462e2c5be8b9f0726037c4da86ad00f2036447541a1814e27ac114830a814f029c0d0826f86b609d20d0c0a711e20b3434b825b06ea0dc42d4826f0e8e34044f181ed034223c42d4870d059a1a7a053c26712da09bc488832913e6029c198894b063a09e4133896d06561c2447881eb03ca0b34343869709de36ec27c85a9118e26d4064868b053d0d9e28585448697051443242ad86da0ab219dc3e910d50bbe1958a0c807b00f472c42db88221612168c2ab1551010e3658042856f046c3c042a990361d22141c3e31305098645683aa84bf00c4658425d895e38a211dc0611d2106f61f18d92837722b445d418987d62efa005c1870015039e1f4883481c729c466340c581e21b1a053c04311e2099c4b685f107a20efc1b783c706e2029c2f085ef04de2444304853913d60b342d480c5084626242d883b8818b096c31b88230f2a0972053c0a7173e01fc05380c5003e24d406fc85700f62b4a062c04304ce0c944b640a780860314488801f126a029c133896d00fe0794313842312ea037c13081bd1bbe2d0206fcbc317f201c45f381b7118d0316021826704de25b2053c04304ce25b4137825b03ca010c4e484d907a20f1c30480c3077e0dc429c85ef014e2442061c37506e230a2053c043084a0dc429c89d704ce25b416d807f05560ca44f9832b0d2223c40f585a3014e16d42bf898905720de406189a3091e21f40d3877a814f01fc0158017035233cc0f389a8814b0024127404383ca1c8c06281e50652010c06f832b014e02942b980e706ce0a9416b80e306ea0dc42c884cd0b16277a073c229018a0c9407383a700fe007c05283c71a4a25d402181e507a2))) (q (ReplayFast.packedGroup 6 0xdc43a384930b9225446808284832706042c880b3001e051c0a9819905e635c441b8797059a219c2d88bc710e9033e0c080a70166003c0a3815303320bcc0f2874d0e8a1a4419580cf032621ba067c5911ae220dc3cb82cd014e0dbc16883c705b20c940ff81e90572033c60041998302003c0a38153059a164449b8989190616c441b89e30f2e2f1a0a9c5910e1a010c49b89890cca16c44f181ed0345051e053836f06e235b2015cb6b07522db200fc03518ad003e0cc8111014e029405981810b8a15c42e583a70056005c0f383d1077e17bc1ba836f003e0f1c1b8830301be1d1c3a68d010a163494268814d028e04d40a081a9001e319c6328c6918160e643d1400f86de0da41b8805f02a632f46628c45199e32a460c803b0f46025c0e7804d001d054e1b78371036231046218c47185a30fc60483e50f4617442038153128a1f220d8c36f06e233ac6608ca519722f5460b41a99912317c6468ceb1869066605380a5077e005c036802b002e079c1e883bf0789060605281810331069e052826911e1068613488888333029c5b981990166169c0d04199814a02cc47685ab03310686052819981c614b20c8c4cd11d216a44ef418b87162db20c0c2690355055e5cf80c381162be2059c0b3018500961e88017004a007c1e3802906e20df41b0860481ef09a413588d28187029405383d1077e030c2f781a90b7609bc478898904d20662061c0a5014e0dbc1b8830b01860ee447381ab01ee0802061c30b04de030a07bc97d123a09a40ec85e5191d030e05288f1126e275c13482bf0cde07643b281a08167029405380b311e209a4116822f04e63002059c0a50056005c0f3867506ea0dbc137822f0ac9029605383d1078e0c8c0f880a5008602cc07b815703aa062c19381e10302030c39d860504a10606021870d06ea0dc42f289d3125606042c8817d82fa065a0c5c1570166029419181f1014e0f441e381e10316030c0c686050646029405981570316010c39c833505be06440d985e103e2029c1b783c7049e00240d3838b155e2fd44d9896a834f0c8c05280b302ae062c0f880a70b8208520c8c22d02ad063600f83c70595062e021837506e21d1c6808197036d055e191818b014a010c19181f1014e055c16f86a7041d055e0c682a701ee0c8c05280430e8e0cd43a680b30bc207c4053801f02ad063619181f1014e083207bc32303e2029c16984de81670c8c052804301ee0f441df818d0bde09b43a383350e9a06cc05981f1014e0dcc00f8c0d17a61bdc0c881b1062209f40d341b186ea0dcc13d8606832308c41b78373036206fc107819105a22a3c5368bd8837f0dcc15081a7832222e20c6c0f701660294021832303e2029c00f818d054e0a8c16f82d30e8e1d340abcc0d09f6029c0ab8233062204d40a0817e831b0c8c0f880a7016608320abc3bf002e0bdc036823281ef02cc0c58322816707840528043016606cc0ab83d1077e17bc0ea832303e2029c1e381a703be03dc06182df083e063412740f780860dd41b887471a02065c07b41b38d1e1a443a341a786de094c0048cdf19ae187c22240b387a20efc2f7832303e2029c1b782d70166095c0048ab1031902ce16b83d1077e17bc19181f1014e0f1c6d380b3031b2adc1b7801f078e01e40048503198231f466b415787a20efc2f78323014e007c1e38157064a063403c8bf2831b0c9455b81b282af029402181570d4e0f1c00f83d1077e17bc55b832302ae1a3c0c6807903e2029c12781af04a5055e1e883bf0bde2adc0528043064607c4053801f0e8e1a4419a818d181903de0d3866700861c3407b896512d224642a38dc102ad03de3338917037e277c07b8932837f199c021870d0d3631cc41b892f0ffe151a0dbc1d503be17940d341978b3e164c2cb89d2814b06fc1b88375064606dc68089e3032e09ac4b6832703e2029c1e883bf06de0a1c4f585970772062c2df81d503be17bc4eb89371af614ac33088370ffe02942a4428786de0dc42e083b8837f0dc41ba8323036e34044f1819704d625b421480a706de26242118599037e239c14f873b050e079419280090c522fca14fc36f06e2239c298818a837f0f1c1b883751a020f446d3836f06e601fc5578cd50dee1cec32d85c30ab6062a0dbc323032e09ac4b68327078e0f4421481f1014e0efc1ba836f06e218142c581bf0b6626242f7842316fa07c4052419788520c8c0f880a707a20f1c0cb8605037e06da0cbc0a7032e06de4c4819988462db20cbc37106ea0c8c68089e3014e0dbc16883c707a210a46d385f1077e06642c885bf0b8217bc4eb89eb0cc206dc386819712da1cf44e48425053e0d2464582c30879065e16487cd105e20446c4829b0eb606940cb887d031a231a0dbc33503ca13bc23c81b683330dc41ba83231a02278c19a80a706de0b441e383d10852369c0f8832901be066416b89b3049d0ca61b782d10be20dd41b9870d0dee196c32e86a113d6165c34c8cbf199620dc2128825139218d429485e1181d06fe1ba8371065106de0f8801f0052037c0cc82d7037e06dc6b14445801233646604429814e0c8c1ba837111fa278c21485f70ce227ca214c32303e2029c214826b088a25b221ec1df126d10a60538b7684db16f4136438b884610944bc432387160c8a1d5c0a716d90e2e05383c7003e) (q (ReplayFast.packedGroup 6 0x2102067c0ab001e0dbc1b9867d09b6116c1878238818f003c33f827b0c8602fc03f81e50156029c1b88483090e11ec24880c70e3e1a144dc89910a72108c4f383931715031e05580bf090e01fc053837112aa25644a8842306f22e2c4b083930a72259205fc00f01561cfc06380e30cfe04340c080bf019e0b2438680f9063604141a0410d8ae20dd41b78591099a065c0f1856a820b1f0c38980bf020a033a07cc0e3017e033c16480ab001e1cdc386826b01f2043441d8259068e067c18688aa821b033c0638597021903e600780e3017e02ac39b82f502a5038e06780c7017e02ac00787370e1a038c49d859704d6328441d82591012253417d87431155038e00780ab01c6029c07b825b078e0f4439b80c70ae2181407c82b281c702fc18d80e30226033c05f831b0592031c38685971a15044e05f80cf0592031c055800f0e6e1c3448a85970226051c31d869b107609641a3819f05f6223a089c2c910a2215438982590d360d1c33181a51242122442e40e3817e0c6c06780c70ae202ac007873f0e1a1ae40af80e30225057e164837506de202468587c30b22065c0c7867b0ad607546fe40e38592214442a871304b220241a381a50b2e217434d848902bd033e06380bf0156003c39b873f0e1a27bc13585f70636033c49980e312921ae46fb880881c70be400740cf8156003c39b873f13de031c2fb80bf04d61c3406782f51291033e18d86b90d12215412c830d019d031e05f80ab001e1cdc39f870d06ea0dc407189ef13be09ac18d80250b22062c35886c1018e252421189850b7223b416281830681062e055800f0e7e038c4ef869306ea0dcc0c5893304f619fc32d418b8156003c39f80e313be1a4c05f826b0e6e27bc386837506e6062c4a4827d0dad062e18d837506e2202435c81838f7e0cfc6fd8689180e243a071c0e303021a4c007837506e60d3436b418184d602fa086c0bf020b0b2408640e381c602fc16480ab001e1cdc38689e704d60c6c082892f03022f841a34181833e0c3444f410d8e1a1a7a082c2c91a15038e055800f0e6e16442d3802504e102fe00780ab0e6e029c38689710e7e25a407180bf04f609f448c893f0586199408288510e26306c34d85910b2e1952082c6b906420dd41b885fb0d12041447f40e3814e02ac007873712e20f441e386931b4e25942fb8a728157003c05580e303ca1b5436f8181014e04344ae837506de005c1b9881b084a196c55782ab04b62f3c00487c51516021c54740e38e1a01fc0c080e3156e18a4155418181561bb4007410d83021c3403f810d067a0aac071410d821a060407180ab028a2a3a086c1810e1a01fc1df801700da04344c382aa821b003c05580a7030204342db418183ca02ac373800e8157003c1df801701560c3c03640f983e20632055c0ab04b6029c007837506e60d3407180f903c9051e49d811386ea0dc42fd868911f217c42fb88fd125d038e053800f028e038c089415f8cc624820a9c31b062a2532089c63902262572055c0ab061e003a0a3c3670c8e2572082c5f10bee23f44b240bf86ea0dcc36b40ab814e003c00b8029020a19f437086730cfe079405f81530e6a224c4aa8919099202ac5864105814e003c082895d1136067c0a381e500fe04345e786e91559054e05382d512b9051e053895d001e0dd41b783730e1a1b945e786d70c861a4c34789cd1382271418d82c906861f0c3898147137a15942c8869e828f19842ca869a82271cbc4b44105814e003c08281e5179e190c1b3410d8d1e1a442f54105814e003c1ba8373179e03e640d86d681cb215c564807b16a9038e339864281c3021457040df85161ebc3cb80f8819b0dd41b9819103fa1a4c012867b1b1500961ba8371004a161a063c37506e21ac4360815f1292243c19087a0814f0c1400740a581262cd2021c00902ad003e05280df0086029c007874d0d4e038c0c5400f814a037c021800f014e0efc00b852914120c2403640b386622cca052c2fd001d010e00780a505fa03da007c0a5001e069c0c085910166033417980f7064a010c13488cc80870bc4021835d0606031c0d040cd84d223b2063c029079e0434021870d077e328422f883101461f8c08984c109ce1b4c702873d0d662532007c00f018e0294478804306ba0c940538a08818f06042c880a50166003c47688f10e46233416182f30d3620ec12c8043014e0dbc16881b30e8e1d344698d0b052a0c5c4048319033e069446488cf115e222442c818309f604143de400f801e06042c880b3028e031c4f58933130a0afc2d880cd12d2010c386829704f21f0c17b80cf852a067c45140cd8166031c0c0800f028e26142d889df014e0f441e380cd13de18142fb8b76819b02cc06389eb00861cf44e284250755031e0a3800f0302164405980a706ea0dc4166815303ca06641798d71105e20dc41d833f0f2e096406781ff053607ac0f680e1018e1cf40728b6d1a020812063c1e9001e060405980a5014e0f441e380c70b6218140c680cc81c30dd41b8874701c216c46808900819f06042c880b3001e051c0a9819905e635c441d8259059a029406781930352068a070c0e112c906a60c08591059a02cc007814702a606641798d71106e1e5c0ff8193019e20bc19f81e5014a1cf424980c7853607a41b88991018e06ea0d1c1e506ea) (ReplayFast.packedGroup 6 0x2dca0cec3db153d043605a82390f66360c20c817b0462043409e8211179e05544d980e906aa057e14782e30396121c05d415582aa2982086c23104662b4c11982390832175403288b7046205ec05a8d830f662f3c530826913660aec585835503f608440c3836d0bc2047c10084af09621bb40a2810d18fe28044fe815f13fe199c0ce8a02846702d4118823902f6094c1198263012218c456c4263846210642ea8065116e12941b68118849f1bb45294119963a2b345ad8b490232025c1f0824e846702d41188bcf04721ecc6c184190baa08cc0ae812b00fa01e411a801b020e0b941348263012228e2134c15d00f200441f889b3040a0d541c48c81091a0a42131cacd16de2d6c5a4895b039e389212cc0911691055651c809114a902d611c87b31b0610640bd838f0baa096c12481551a3224a405a834d1b4e344c2c5815d13661944696835f087e062c13a85ed05be274211cc2290471007e2a083e7003d04361f8810d16ba0d2a0bdc22f02f5095e0488ace82f708a40bd8219846206964b58c251412024c569417b82f60fe40bd8d4b071e17546008bcf0832360c3d980df1b4e03a44d9828f06aa04f405d82910382072c21b81690a16095c12c8219163a2b345b78b69034a00ac0da421981222b245658ad5158a12a410c425991e622dc22486db097d08661ee81cf01220954567803b1ba60dec36587d106221d5417282630431095e2858ad3169e2c845cc803307d612a408e8ce482f708c40bd85d518022f3c20c8d830f66369c12889b284a72c140488ac284a30d5407a829082f708c411c85d50832369c3d98d8306da2f3c06f89b304a2094c582817b159a0f8458e8b5b16922dbc04b84a9049f093c3a842538baa02445648ac3158a2b5401b835504a62b3c47986e50c662b7a129c3dd07520ada128c23908322f3c06f836d16162b4c100c05b04022d3c5908b5f1732256c0e7809707d612a43b1874f049f30f4144423984623002119c3f50966062a10acb6d010e2ce2107cda51991075e3b781d682432e6459c81211615083620c8da713d908060198031187102d60328249083205543d98d831a2621cc086815e804b10641248d130baa369c1f8818b02aa019451b8205040202d4439889d056a0a944af8024840b019c25d811283f72e745b681fb169d08061578873083d068e0328419034507f612486b483cb03c40f241a387de096c02c8047040e15746a181a283e70edc60841df8a46077a0f8c11d0eb107be0788cf483db1b5461141e988a2079e37f863e821b0fd408641e588a63a120f1c3b7072d039e08b84a901cd07862948d3683bf1b9c34e41bb8a4e06ea0ecc3b7094507560788774837f0d3c28e80fc817b0a3c05e41bb8aae096c1a683651436278440d8d34836f092406689ec83670fbc20c8065070e0e2422b854d088d06c6373835d13a906be1f8855711e629041c241ab88a22aea0d4c35d0f55069e2378966834b0f741ed8b7e834723140e8855d088e0e320d0c525147d067e2ed84408333145406341978b9a051a0c9c6e31aca292a0c8c415096e1774089418f927a0ae20c6cbc514b90536324844d107d037e20c83f50baa062c6d3854b01bd04362ea89dc820b0fdc376814d150103f620a8da90f81031e0638b3681bf1bb42f740c7821a031c59f86231681031e52480fd018e041406f875310ae1ecc1248419126a01f4008804f193e182c19b80cf0571031e07e80c701be215a007c00f09d1035e00780d68317003c68b4183801e291a0c0c00f13ed05f600785fe82bf003c6ed4153801e1af20a3c00f1acd044e00783d8805b003c01641058226041459a893901222cca089cb41021b08a407e410581be2b1a07ecc2501bf089c06f40a9807602a206fc0df01f72b940458b3281f339546da86d50b5a138a07bc43909a5037e11380f712de053459b83fb06da03dc1f980df166225bc20c8b3b07ba08c41168c97026a2d045978b01162e17440e7897b0952012c61d897281ef2cd4118800881c7129c28684d481bf2ccc30f8b42819f082c38340cd8d2637b2064c4a301561282063cd91168502fe007809b008a00b205bc601063d02d60f985b310e502ae34088b081530f942e881cf0f461f443e487550eae03ec3a740a7829a25ba03fc00f113a32dc21f40298062047c035402582fe250200bc69503dd003e01280170b2202fc03f81e5014e003c1ba83710c5e120c1558643019a19ec0be4025802e164405f807f0156003c33984910a760bb4321829d035600942cd8980802f02fc03f80ab014e005c01489610152121c4aa8379123d02a605380c70052246413b801712c202fc03f81e50156003c1e883c7090625a435d8d070d0e0b0c06788b512aa0de44a8847912b2032405a84ed1af61c0c21f882f06260cd40d7841f10b623fc2dc81eb11a500a600b80c7017e01fc0f280ab001e1cc413582ab0052341c32180cf0cba19cc4cf893311860af418c80fd061e228a014c0bf03ca1c7c03f80ab014e120c24380b6802f031c05f807f03ca02ac053800f07a20dd41b7801706e60f1c01483710cf6038c155864309061a3c24384950a721ed432d80bd0c0a03dc38f893b134e220447a80a901be075458282290c8903de00b8029017a25c448c895510c6259405485f71629038e007867b014e0dd41b780f703c2)))) (q (q (ReplayFast.packedGroup 6 0xfc0bd40438a8639bc67b403f974600140d888ca800b034c0028b850086001631580d316fa0024107800902f6002457880f9029a00fc14e83e500120dac0028b5e80e715f420881d1076a0a84353826105060b6c2e182090ab60552002c40b00ba129c2e884eb046e1edc3b689730eaa0014443807305ca05440ac8da3025231dc085414d80122bc414e840b094e2d3c5af854300760f941b5814c81f303e40698091155a2b3a07cc0d3155a2df2069c29f04c60a7c10680f917760ec46e588210d0201041f9806301a6030a0f6c3b318f6112c149844b07de148c0f680170a690a7e07c820d04ff024456d426381f2024c4e180c6841b18ac07c41b9827a1d720d6c0650762011c1c483870ac6034a05bc74d016e1d2a0d3c527028a0d7421d40f9973e03e446540d3825e09fc06941219b86377423386d681a7104c0298dc317a2034c23884770a5e098c06440ab808209fc05540f981f21fb407c829d13860edc6e58437104214dc2888bcb0241053603085d10f1e1eda090cb4f16722e64585812107d200dc4d58c370ff503e60a680f882ab14a451d865b053e062a0a6c3b31802213c07540f9834a03e452d820c81f30edc0d2829d18022f3c10681550d4e14a40d383ef0896375c0a68387117a153400880f5118203e42f48c23035a06e403b831f1219069e1068155179e300458583b7056e110c15282a701ea069a15bc155179e300445e80f5054b17a45698b8b17320a945d042b588a222f2159c609023235f214fc351053d0a9625383e900b632b43b1895a853f1be43a5429d96e22e6c04582a517360a744e1829e855f20846e58bd10a5e159a155c3b113ca0c0448d8bd0854b2e040048af485470ed44d042a1876a03b42368966853f024456b429d9736024c59e40ab80c60fcc20983b31b96208402983a10af6370c05584770ab21604427834504c7054c23887450d86098c089429b8a46153a14cc6e714a506ae2eb85d903550a2e1458b76852f2bec56e4295811e2b92142c2850c3a0a541148b6c852b186c142428f874e03ac0154285850a007c143c28704620a2e0488adc850f007c1148b7684f70514292827a850b007c5d0428388ce0e72140ca39010a28f213ec51d1cf109b6232826c84ef017c13b426d882e09b20f6c4b103d902ae34a80aa817f019c05f427b876a10ba0cac039032909e60318cf884ef0dac1414261876a098200ec3b3003906d61f581b4830b035c0c2427384a22e2a138c47f065a0f2a136c1691a45098e34886c50cb610c4216849e84b30e9c1cb88e6803f08bc00f423988220b6c51d818a841b2a445d1418b97be207415c418181aa00b203fc33700fd057e1388ad882330cdc199860a81f7193c56f40ef808231ea00fc231003d02ce059809301f5038e5b483af16e5037e0b5870109b902ee28a8e74816b0f74071401f803e2d3c05d801f016a2e2a05dc0bb1c1a057a05dc01f15a602ec06f86ed0452294c4b540df803e2b4c1148c0101760fc40198229003e1044029812f0316129452f8b9916da0fac06f8b21023a01ac3b18d0d19ce1ecc4218c6f136605441448d1d16160254022813d1c35037e00f822916da373c67340bb803e2df400f8ad301760bfc00f83e7164208a45b68c011a96339c421818302a22e6c496802f161502ee00f8ad3003e2e745cc822916da3004673884302ba2d7c11c8b20803f02d400f8b4d003e0464564401f816a007c56882290419007e00f85e114da02ec06f815e8177046451c8411003e17845368ad901760e9c1d780ee817708a46008119003e08a45668ad903022b3c51c83f50bc229b40c584b1095e02ea0c0c3db153e2b2a077c0ef159d04661148c01003e0fd42f08a6d025e062c6f384b1095e046404880bb16d1046600f83f5031612946f382ff08220dac0488a09023200bc12940ef860231ec225855f0aa2004c1498180817731fc180401f816a007c5a68ac904b22b246f389ac803f007c13180bb0be20244042829900a62bca05dc15f04c600cc1f0801f082217845368053025e09b428684a71bce024450487b3108631bc4d9815102ba2c7408e828900d6094c3b380ef027a0a3c68d8947017509c60488b7284db098c00f8de704da02446e68a0884db02445b8426b827a3a72131c01f02be098c7068ad884c7007c0af8053126a18c45664055992201545ef8cfb0d5a2a8200fc0b5171a09ac131801f04d909be45b84a5035d09b605a820d81222daa00fc0b5003e2e3c68c8024803f17542f08a6d016a007c5c8820d004b023c063401f894e143412484190bc229b405a8591004a2dec6d6801f011e047403e80c702ba1d62012c0b50baa0fc401285ef135e1b2c0c48b0884d702d4568426984b63002131c0b504a32bbc5684239823a073c61342338f9601e210ac3fd0403143440340f787c603da0dec1f5074903de4a787f901ed02d605a819d845208620bdc21515e102d611780b482bf08a4600410d887200e40de40b582f60e3c11c84191b061ecc05a810d0462084447383b9179e05544d9835502be07ec508826b19762fbc6458ccb0502329a0afc17b021a0e3c473823102be02445658ad915920674567415f816a08c41c7817b047210646c187b3021a08445e781551366057c12988e704a22da41008b4882bf0d5409e80e902bd0806566811f003e) (q (ReplayFast.packedGroup 6 0x4ac0e387c71a7e0a441a680fd024a03a403b8617021e122408340e994ce2c3c04d8e1701d101de0ae83dd094e03b415687a500ee293408740fd869a08a409587c701fa0464533810e823305741ac812b038e142c1b683dd094e03b462c87f50c2e134c21b810f020f13c453540fd82561f1c0ae83dd069a03f45b08b510066307403b40fd82ba0d6409581c706da0f740768c590fea043c2948a6f067629da076ca51021d01c651c810e804b019c1a68ad100e2009405ac01f172606dc3118b9080e32e5411486131725019e113834d00ce01c412883fb06da007c1ee80b5010a2b8c57c84a9023a2ba467787631be600cc1108ae6816b215c00f8ac1158a2b6c05a81af06b22b2c28f8e9b01fa2b0c5ea8ac8816b007c56d8ac515820a0442b8ad706b2081406480fb0d9e02d45618045027a114c07881b91a12327c0a781c1004e0ef404fc119030901c6033834d00e209440428857013e03b457a409f803e021457c885707f60db41ee84a715d233bc3b181aa80e32b4442b80710a26143407d895315ad01c61108857159201c40768ad680e32b2c0e7801f15b61744560805d0802215c0d7836d14720f7425387db1b0225cc4008755046a01c410f84f705ca0d6409586f1067209d467d809f02b6041a0d7c01f0409019e03380bf052e070c04281ae83cf1b2c36781f701f5070e05f83dd04e6021457184a9023a08945748ae703170ab40198c6a817f318456e4067869a019c076885680cf215c20d829704e60a041b680bf00b6021457a84a711162b84092803100ce2be46d080d280cf14341b6806707ba185c57b81e715d231643fa40bf85020a5c1ee8ac115ae1434253861715b22bf41db822503162b2205dc1b1038601b40d881c31bce06c40e1834d017602fa0facadb00162b1a05fc2010762083a05dc1b10386014c71881c3069a08046b98201017602fc1ff82290762081c0058ac7167a2c040fa84a7006232bc6f941f58982207c0928b00817f014c11080bf03ea183a103c8e315b508062608dcd1862373c4f28843054e05440f480a108ba080458a8bb1042a2caa100cdcd1b9e210c0a884c1186207a44f282a7014211741ff82290c262ebc5948201162507a622980b08387089c0e1834d03d20a5c02a8207010a39a457c420795ba0154102cadb01bf188c56c401981be00620f4c01f052d070e1138c61010a08a40d7c61315f106ae4ad888b15c1001e2e7823d039e25cc0038998831706ac56581af0a66258a089caf9010a2b6a02bca3b00ad01b61d8806c816330c407a826a8143104c02980651b860e941d984611a72099432b8d2d022602841c0802c80af0fc42af80b0803300641d8840f1ad611a428f897f1476004402b89bb0b120e2432883c11cf613fc0b587051d4a35643b040198766103c6b584690a3e28ec02b801902d6070c0c5410f86b205741488d3f1ab2390400d8e1680ef174c4c68a93046a0b9403b807d0036043a058ca69040901b65e8805300ca0fcc02082231b9601b40fa80b11085079e1db81ab04dd07461d88dc28033103c28f8d6b08d239ec008801909023442076c3590a3e0442064c52906ca206c1db86a7121a1bf437b81d10a9a03240768d5919f615fc65141d186ca243437b86fd0d4e0edc294881b1ade170c0768579056903f620a820703a213c407e880308a211d40f340df882a037c1d88a3a816b046c05a40df87620b6c208851f08d225fc06f85831ab207a4306405588220ec451d857d0856107c02a42618762372c41083f300c625fc0c88c9a8413383c104420f9b86104c029846d08d208ca0d8c227036108262088209041b0ed451d42098afa1044648805510f6006c1238271083e0f2c1e98dc883632b3c1a6808f010a2cd457681b103f308a45c241b18362184c5c341b194b2007c4f68b850c462e0a0d6c5291d3506065eb8b8682bf397c06941558a1e129c3678188829b33bc06940b1816200b2080cd0f12b502d60ac899d0ffa02d2057c4a9012e267408084d7015a02bc17382c10f76169435f4043873e37940c0403b8076010a088c1610256071a07cc3d304fa2252075c03300d502ae1b684a70fb61f5c40083950bee13ca039c00516ea03e4039814d01d602ac5e586230f1502ae075829d029a03e4039800516f2044405580b282230f7c1fe896f0222031c5b78e5d094e0db43118b73076e372c21b89ab0fea33bc5ad40ab87e602ac1d881ad055d05360028267000a01cc0598cbb001205ea039c0f9138600145bc8155053a00145bc80f916d20d740a08b6d0a1a129c0a6852907fa0d34039822d038e2d240a887a30f921f7c27b86f10c4624345b9407386ba050429483df01c624344ea86bb0e160d744ea86cb0d4e01cc5508b4903f200ec2a1839116b505360a68155834e2dba0a6c52906ba206c0a08b6d069a05346d983630bd211120a6c22d06d62db428684a706ba05046b6852907be0ff40a6890d0de2071c0a884f710020ac427587a3190d05361dc8569135228aa085ccef0f9103e60d28005159a0a74075800516f203e414c8b7906ba14a474d8b6f04a6129c286862302be2754365818881f32ab45b440eb800a2db2069c7631be502961d880ea807f0ef41e4834a800b00fc0698005014a034c01f8b7c800b001401f80d3034e2e2201fc00902ae18ac00481570012) (ReplayFast.packedGroup 6 0x2bac2008b7507b60dac1168b4916b6042c3d140798462015e0d28003155a000c00f8c01051e015c1428b7880af015c1fa8acd00061b8c2938e21163a37d412981451a9e365c21b80dd1a41014669e851b1c5a01444304057803e2ddc03c801f16ee2dbc02b8c0114aa000c1bb834d01120e9c01580e317a2279435382a10a5216041a880b681132dbc00f8b7700ae2dc4253850d18022b340018089151a04341294089803e2ddc29480f1011202ac58e81271a8902ae5b5850d003e2ddc001805b036a10dc253850d07fe185c5b9849d08ba02ac2f985f50fb20e52044c50d0006210c0ae8b1d036a10dc15180ba80af0ffc02b80798c362de202bcc011a7a0144025800306ee37346b68b6b145e05a420b8a55069a14841a88dd101e2094c4ec8d310f922c743ea80c116c500fe207820d08a9005e0298413108608cc06c81bd01ad000e00b800316de00fc0538b68807f005c0d2803f00062dbc02b84191b061ecc52a834d01a5015e00b81a516d2000c5b78057049e2dd202bc0171d01010e02b804280db1ab40ec403f802e300200ec1450fcd005e1138003002e2dfc52c834d159e0f840478085166a2bb400e89291a3207f42f4815117022c7c1af892d1a822c1a00ec181010a2bb40478b3514b227b45c3861303f1005e1138003002e00741a6803f003e01b406380bf00f20924066893500220edc0d9407990ae01b6076801f022601b403c80851cd101e60d7806d803e0324089403f8006005c00e806d007e031c0688d72807f005c001801d00da0d3404480ef15ba2e545dc836d11b62ae45ab8bb1020e2ed40178b1516ce23dc1f08b2b023e025c496875102a2012c03c862d007e2ef2083c1bb050a2ef2077c003002e022400e806d01de3134114834d15722d945d7802f162623dc2e983e106da097c59440ef849e2e4a044c01d00da0d341ef8ab90c262b745ca8bb116ce174447b8089005e2c52044cb2b17ee00a2036c857006e093c08940378c260a5a012c08515f1007600e8227003e2ea41a68ad5010a023c5798b3b036e188c5d3401d803a08a45d4401d8c262eaa00bc017000603bc03689c316760224579401780060d3400e8de710ae005c083401d869a000c08381170232009400e8065082604bc01b401d852a0072012c0250233007400b8857055607b455e8bb90c4e2ef200eca3915820194209801d006e2b6a00ecadd0bc207d400e80de822f01bc1a68003020e215c1a6801787de0ec463d844b0602004400b4109958207d456e41078212041c6f38af282132b541f08109161a041c579808f022d04260848bff175104265d58ad507c20424586808515e6002c08bcb3b1b9a373c5d288430dde2c8a084cbab020e2bcc00581e91675041e0428ad481fb112c1f78c3316b214d2076c93500221ecc0db844b0a4a36fc43988d9028a34ba064c0c901d3189c07d40d3828a068205cc4711b85028628c8dc6806f31ec1d8830108960a4c2af8d02803b0ecc5e8857b08260194097801d1afe0fbc2ef815314a500962258c7b07620c0429282930049005e0a28525002e11044778c9c804b15442af844b07e2005c36c8c7e80070f740128b690142007c5ba800307e6034c0768b1d00be12a405c8b6b06da0fec5ad85d107761e144e18c97045a2ccc5828b49012e21b401b81cf02a225da05cc0b901d103b60748c9901a502e652a834d04c1000e01280a1003e2dd45b483dd159a02e458e84a9023a30040d280ed1b9a38b45b5823506da0fec5ad85d119de25cc3b180031be503b601280a101d3007c0278b7481732b3402d801f16ea0f742608c01083206940ae884300f201f45b5801b046a0db41fd8b5b021217445b884a71c0e25cc3b180031be6222c54640a1804a2ddc05082310171034e4e180b2814300945bb80a10173184c5ba40a1804a30045bb83ff07ba0694050841702d238b463c80b9163a12a46e68b6b06da38b411a8b5b152a08bc5a440b994ba04ca050c02516d230045668b7707fe0f745b880b9163a02845b5836d01a6094c5ad85d304bd034e0128b7716d2130c05dc61716e5028628681a509822794421815102c62ffc1298d33014102e6253850d034a0f74260815d10862dac1b6888b151a2d6c62c87f50c2e134c23e8b7280e3011c6dc855308e60e22035c3b711be0e12033ce2d031a04ca027c62700e500960d880bb044e019c1ee834d004a0db41fd8071003e106412489350f6601f400d8011009e054403580c70332023c51c8adb159601842e880d3158a12a408b894507761fd43c2881901ce267421b843515860d6c11082750172366c16e8c9f0565034e00f808f1472092420c807d0f6605b406780bf811e0812035c1b7035e00060db8249083201f40ae8d19164a054449a804b003e088402d83fb06da0f7452b811d017e01ac67785d10ec60eec6f98785000101ae1fd83dd17662d541d68033039e076c03540bf879a2d92038c02500ce01c42628d7280e300940338071017e034c1148bb9165603a41108b5681d3047425483fb06da0f740198df30ec633bc5b340d380ce0d341148ab901a6184c5d740d386da08841ee80d301d2184c5aa40e9823a0f7401980ed01d22d92076c033023a057a069cb1916361d64594803318b2034a074cc591b2901de3098adc80e30d34038807714e6043a03bc15d06b2))) (q (q (ReplayFast.packedGroup 6 0x1bc047822d0076052409d851f003e034c0548569042226a450a89ff0096132406440d3835200fc068c6290091033628f81d4807b000406780070112007c037808f007600f4017804b00ce2c941f2836b011600fc03c840b02b2033201ec03b01e200f421b801f03de0244064c03f019200da067c227003e0314000c06f000e089c00040cd8ba208dc3ce89730eda211201dc01f0075021e0b7860280c7383c36586cf1132091201dc089012200ec041803b019a00fa01dc007012602640428227010e010c0678063009610e4033803f00760342031c51f07ee050c0cf8062819f089c0674087844e021c01f40d1845a00da067c073007d0336055816680c7018c1fb814680e718a403940c98076019a063c5d100cd01765a9880d00b9023e0ab808e800b1df400240c58156001a061c22b007d02be08d80ae80e31a54038401780ca005a060c12f024102fe2938192800b096c00240bb896a09b205cc439032902de08f808b00f20b3c0ac8884816b020c01f40b3847a2a52058c10112c502ae048807b01110006000817a815300040fd40a1800238e204cc00114bd024e0008a60812300045cf408f80023332045c001173502260008b7c810b0004585407d80022e8203cc001164101de0008b9c80cf00045af405d800232ca027c0011715012e0008b98809300045d1404380022ce201fc00116d900de0008b4e80570004578400780022b4a001c4b504f9000600380010c56000a008c0111855001e0008003000e00fc5c280930122031c4e18ada800f00040018007018608c4003800104d2000a003c00700022e14015800313863942003c02b14da00dc00f8041138e001a01bc0010006007c30f8b8680570004001827f0056007c000800304b60292015c00104ae000a003c3b11b86119c5ff83f100a6104c032804307110006003808b0001001e000803f04b600243158af8800300ac1138007006e031c024817710ae023c5658061000e00ac00080371ae61064124807d126a012c1bb8255147200fc56d87b3069a0dac10280cf02da088456280a903350126003802b000200dc6b980c7069a00fc20a8857011e1ecc517824915b628e403e817918920d4c49880de8003187c024803f00022c0c5564001807e000412d8aac807f007c01f82868093089c015403f846200fc024804e80af0574033404f818e069442b83830aa9012630f8000807f08c401b825b003e0a2c30f8037800e00ac114803710ae08a40478de70d562d0201bc85700de379c08440078056089c000c00700560d64001834d00020514292822900920ea46a081cb01ea00dc05d8112806f0d640a281cb01ba071c0ae803714722b6c2f48076806f01ec5378b13165226dc5108d2080030d641ed8001007e044c027804900f60ea4560805d006e022410b80b9158606b407d40378a3e00da01fc001003e0a5c30b803e806f3a6c08880b680030d641ed8ab90452013c02480890752000451c8adb021e02dc09e861315ba24d405585e8800301ec0008037177204f407881e11d110126568807b172500de03d8b130bc62e4a000c0010169001e0158003069a089c003402580be018458d400786b20f6c1b580b3074e0ebc20e8421000e14940a287ad038e3a8c07a8c310502352413d80a10112009456d8e7f01f600dc0968d5917be16041d183a108ee23ba01bcac10bfa2b146db84ab066e01e46318adc800f02cc210841d075e0f6c1bb836b009200dc6a4803f009e02240128adb15820174003805708722a0c5628209052e173c0f38640800f0ddc05983af083a10840248037007e00945608adb009e02242538d49074e0d641ed836b027a03c474d81c103c2054407d8085041207bc14b8acb000e0392042cac1084e2b1403c8add082208e42be82471ae901e602e85cf13e220aa01fcd4913d200fa01bc37701660ebc20e842100920e9c1ac87890a3e203c74d804b00ae01e40128adb15b2383c01b407986d6021456a8ac1158a10e408d885f00ba01e2042c36b00b6021408f8af315c610e442f8079844a12a404b87f50fee01e40eb80f680930e9c1ac80651b9a373c02989e5108630c40588dc317a209040a880f508ba035404c820b0d5a15ec4ca81d3009200b204cc099174e2c444038b26816708a405985250f5a03d4618897515b602ee0d380e8814303d4050846902d63a9415c848d0426353c4918890816708a41ed80b3050225d456d861315ba02e407d887b040902e64ba862715b502ce1ac8dcf016202cc03d80b795aa2b145f48ac281672ca45d48d31162502c661883591d36031405c80b08157006c00880f281132b5c03d8bae80f326b4564405781c22b0a012c07b0049013e56a807b175100fe14280fa8057000c02b802b07ee00fc58e8137045a2d245ad81cf00f22dd467080151ab60b9417c863d0f3e396a01fc03f16e212ac1fe8057005608b45a48003114208c4582800916ea2d6c57581590fb900fe001804f007e00ac02b85190209013e01584ad00ae0fdc1eb834b16ea189c5bc403f801202ca015c07916ea013c0018079001202cc5ba8b6f06ee0dac1a680890056038c2108e0f0f1200fc5bb8b1d160a397c3fa885e8113000c03c800901662dd45b7805701122c740948d4d05c22c1417289d90fa21d541168b5b0f362d22044cb6f0952015c00180790012) (ReplayFast.packedGroup 6 0xac0018089000a022c021800d0432007c0138d9f074e27643e487cf1a1a1dc468d80b91cd601e2006c0850452285c0d240058006012c033808906d6007c03e8409094e0f8c1178037047608a401f4003800a000c1148090800b00040018091003e012c00280850056029400f807d0462001c037803e8007001402580030002021400b80070062049402d83e90116129c01580650132019c2e88df30ed21d8c3b387551c0e346c027833b00a6104c4f28843076207440248c6f046a05445e880d91b62086c10e828914c600dc00681cd05ca01e41ab828d008e3164016807d02060304188401780020fa404584a7005601044b78141045a04d40218067004a005c05085d1009e1e1c1b6840307a90016001804b00ce00040458005044e001c01783eb094e00ac04c801d003607a4027401b808a02441b6840300360532022c01f0ac22ffc03e80370316013a00ec001000a00ac00e8091003e2ffc013401d8002010c0458005044e001c01783eb008a129c049802b01321784005824900aa013c029866d0762074463a846d114a01dc16d83c107860074310817f107a012202ac36d08060534019804d844200da002c03f000a007c0398090805f048c0f8888b0085001601f800500fa00fc261802e800700040158065012602640258417000601f4704806d00aa114c04e804d01220c1c4ab404d800200fc0158e09009e10141b683e90b9e01a403c805f095232b41ea87630f4a017400381f100990176283822d00b9013604680eb009a010a034c00100561f9444581a480ab000404c802b00063824036803f00fa01a40008085013200ac0018e0900da0154003804b007e01f4037c067024a0fac027802112b600dc0f1825902e201da036cab9004d015602a80038096007c048807b010200fc041800301a1006e019804c800700040338079000e00ac04980990a3a006c11a824b049a000c042845301b62f8c628806d00de00fa001c0030df61474254801f01220fa404c895b05121da40a887550866338c6ce8db1096e01c401b401b8002007c04880790952001c01583e9082e006c0428deb0511006e000802b082e024c04c8453008a22cc3d98d2502f231245f1801b0179020e000801f012200fc015817301a10206000802b082e09246b080670002012c03c84a900563464021807b000e007c048824907d2024c04c85d10102012428b86cf01ce06243fd808509fa179c310853708b201da040c35b105a393c35080f880f701ac04c809304f201be03b801f0c4a024202ac227007e01f4034805500f9017630c805c803b026c09880f3031d0006000801d000d0006000806b844e00fa000c00100fa1854118809080d31854048405993b21f3c68d87710f92343401c843907c633ac13b85d3015d015606184f5005f186403b401d803a22fc0178083010200fc0668042809b079401b402f80f610342f8801d00de022c0428083007e0204065802f01e2012c1f584a7027a0d643ba8d970382142c6dd804902a21bcc27b88010f06013444581ef0112019c01b836b0165013603c81f101fe28144fa82c7062a361200ec167003a016400f807d011208bc01b824f009a012a00ec07b0122173c1f685f1016a096c1a6805900de02240498055009623dc225852507de047c043804906b2051452986dd0dd6007441980b70e06022c25784270de601ac3578068810f016404480550532012a02ac07b00aa016403d80b50122022404381f30c22012204ac14d00cd021e03d864d012101ee000807c80d320145024059816a01ec04882290169015601b804d8162019a01dc51f057235640b2846b0942126c0e484dd0d46116c32982ee80170244005807c804f01f4262804e8043203468780ea80330b944264001803e024401d800100b2008402a804d004e006465a804b00f204742548037009e019c01980c880330164000803b00de0154013892500320084025804d00f200dc042804f17aa019a013c0010076079401380590042015404c804b010a006408e84a90062013c064806680b3022c01381590076000402c81b9012a04f4078802100aa012c08e8d1d1a1a1fd46cb833b0091009e02680788043000401d83ef08960074010401387de112c63686cb076e375c1c385370026065c2f3402180760004292804d00de016402280f110ee04fc101802107920f4c013809f03890166026805500f20fb40428bc101150156003803b13860002011c3ef089631b407e80230321013603780d300d23004069801f1336015420a800102c2147c25c85050dfe142401d80cf1b32119422e808712a61e2406988f71116012c0248085009e256c203804d0ec61f541cd8571011e096c02c8cfb11be171a02ac0d3003e266c01d80550762035202ac0d3003e266c110803b04b60164069800111ee222c06f852906ca012c042895b0ed213f406b8055018e0aa206ac00111ee034c44580d4818f1b2c1f6803700ee14fc06385e681ab035403340df81a600ec000888b01be022c04281550091037e47b804a81af034c6fc80d3000200ec47b888b01ab012c027808b010a129c01881250191034e01d800117d6001a067c4b902e903261f6836d080e0532054c049011f188403b400182ce000201ec37919a100ee00f803b00d201bc600803b0156059c01dc001007a033c0038089003e)) (q (ReplayFast.packedGroup 5 0x2c002804301560fbc000809900ca003c0088419036e379c49482490f6601fc1974011944a0122007c00f0021002e00d800b000a010c04c8003050a01240a280be8017000c0028043049e00140218077000602242a089cb0012001c1f380050086000c376814500660214005837f0fa21f4c3aa876b0052007c03e80050086000c000807505ca2a4c0334009801201aa008c00500850026000800304b6002404488d1003a010a004c23104b60022007c0010006004400780508023096c1a68ab8801f000c68c806503060024044809902d2147c74980bb00ca12b443f83ef001e05f4008400f882e0194256844b18e2225c33d8dbe801710dc7094005803a005c00182270122001c1f6825b0982003c04482430016021446a87690eaa019c002804c8017005c048801d000600041138007001e0224121803506d6002c12483ed01260264227829b0092004c045862100ee3834110804f006e100c2a1801500f204542558094802b000c0a58001083212cc49e882705d6019c21f82e50c16213436589a48027113c0a583a70a3202746cf8d2f09ca393446c857905d1003e00b80030122003c14d8c150151003e00b8091003a000400182270016001c1f680930132021400788d502721d8c686802101420124011808e801f000c0ef8049010a112c1f7801d002e0244000806501260264003800b07da106446a800f0ed21d8c27e8d0d0c4201dc0d18c330a6a004c6eb8037002a097405085371ab61b2c00c8066803b061c00e81a48043000c37383ef08963984636829b014100760008017001202240538002802f061c0ce400d8bc201ca000c001005500163c6803307da1684000878d09fa150c2e881cf148a086c31e85e703ba0afc18e81eb0d6e19ac0ff87910f261e9c3f18bdb047d000e00080050122019c2e880610056000c044800900960f8c04c800d002e001c0628243006a010c1d3800b024609246f08df3009e1da43b187671c0e13f468d808b037e018c024803d0bcd005e0028003000200ac044822700110036000809101120034021802b0012089c003824311ce00040158de700150036000802b0112002411380c4800b0004025800301120f8c0158099003e01f4002808b001a2ae401f8017010a35341fc8079000e04740338021003708bc01b401780020014045802b003e02640068ab9002e015c03c40178002007c03e80030112012c002808b001a006c027840500b20e9c00b80970952046c01c8439014600ac0b4851f07c6024c04c8e2d178a007401d853d00ce037415687730159007607a8e82803700046e6802a802f022402788e7080a0162006c0010096) (ReplayFast.packedGroup 0 0x800b007e0244007800c8003002c0488003000a010c0d38009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25181 : (runProg 6 (evenMask 217) (s25181,get4 s25181 0) p25181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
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
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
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
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h85 h86 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25181 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1015 u4 4),Z5086,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1962 37),Z7031,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2850⟩,⟨⟨(R u8 Z355 8),Z4120,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6070 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2258 108),(R Z7464 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z643,Z4384,Z643,Z643⟩,⟨(R u94 Z1539 94),(R (R Z6749 u4 4) u68 68),(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2430,Z3257⟩,⟨⟨Z774,Z4572,Z774,Z774⟩,⟨Z1751,(R (R Z6843 u4 4) u68 68),Z1751,Z1751⟩,Z2630,Z3441⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 (R u86 Z1132 86) 94),Z5711,(R u94 (R u86 Z1132 86) 94),(R u94 (R u86 Z1132 86) 94)⟩,⟨(R u8 Z2029 8),Z7135,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u56 Z2870 56)⟩,⟨⟨Z455,Z4178,Z455,Z455⟩,⟨(R u91 Z1378 91),(R (R Z6420 u85 85) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2274 108),Z7553,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z684,Z4436,Z684,Z684⟩,⟨(R u27 Z1566 27),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2471,Z3274⟩,⟨⟨(R u8 Z792 8),Z4614,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1814,(R (R (R Z6861 u4 4) u68 68) u104 104),Z1814,Z1814⟩,(R u56 Z2659 56),Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,(R (R Z5963 u4 4) u68 68),Z1180,Z1180⟩,⟨(R u108 Z2144 108),Z7228,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z511,Z4242,Z511,Z511⟩,⟨(R u27 Z1397 27),(R (R Z6713 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,Z7649,Z2329,Z2329⟩,(R u121 Z3138 121)⟩,⟨⟨(R u94 Z711 94),Z4474,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1628 u30 30),(R (R Z6790 u4 4) u68 68),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2557,Z3303⟩,⟨⟨(R Z824 u72 72),Z4656,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1891 101),Z6886,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2693,Z3615⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4078,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u56 Z1210 56),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2193 u44 44),(R Z7312 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z588 u44 44),Z4288,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1430 91),(R (R Z6731 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,(R Z7771 u104 104),Z2376,Z2376⟩,(R u94 Z3197 94)⟩,⟨⟨Z754,Z4532,Z754,Z754⟩,⟨Z1650,(R (R (R Z6813 u4 4) u68 68) u85 85),Z1650,Z1650⟩,Z2586,Z3341⟩,⟨⟨(R u86 Z922 86),Z4702,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u37 Z1909 37),Z6940,(R u37 Z1909 37),(R u37 Z1909 37)⟩,Z2753,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1030,Z5175,Z1030,Z1030⟩,⟨(R u37 Z1972 37),Z7041,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u8 Z362 8),Z4128,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1330 u30 30),Z6132,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2262 108),Z7502,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z666,Z4400,Z666,Z666⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z6755 u4 4) u68 68),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,Z2434,Z3262⟩,⟨⟨Z778,Z4584,Z778,Z778⟩,⟨Z1761,(R (R Z6847 u4 4) u68 68),Z1761,Z1761⟩,Z2642,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 (R u86 Z1136 86) 94),Z5767,(R u94 (R u86 Z1136 86) 94),(R u94 (R u86 Z1136 86) 94)⟩,⟨(R u57 Z2067 57),Z7173,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 Z2874 56)⟩,⟨⟨Z475,Z4186,Z475,Z475⟩,⟨(R u91 Z1383 91),Z6454,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),(R Z7572 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3096⟩,⟨⟨Z699,Z4446,Z699,Z699⟩,⟨(R u91 Z1585 91),(R (R Z6776 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u108 Z2480 108),(R u56 Z3278 56)⟩,⟨⟨Z796,Z4622,Z796,Z796⟩,⟨Z1819,(R (R Z6871 u4 4) u68 68),Z1819,Z1819⟩,(R u56 Z2665 56),Z3563⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3878,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1184,(R (R Z5972 u4 4) u68 68),Z1184,Z1184⟩,⟨Z2152,Z7253,Z2152,Z2152⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z531 27),Z4260,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),(R (R Z6717 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,(R Z7661 u104 104),Z2342,Z2342⟩,Z3155⟩,⟨⟨Z715,Z4504,Z715,Z715⟩,⟨(R Z1632 u30 30),(R (R Z6794 u4 4) u68 68),(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2565,(R Z3314 u120 120)⟩,⟨⟨(R Z828 u72 72),Z4668,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1895 101),Z6911,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2698 u120 120),Z3632⟩⟩,⟨⟨⟨Z247,Z4086,Z247,Z247⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R Z6014 u4 4) u68 68),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u108 Z2201 108),Z7340,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z592,Z4296,Z592,Z592⟩,⟨(R u94 Z1476 94),(R (R (R Z6735 u4 4) u68 68) u85 85),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2380,(R Z7803 u104 104),Z2380,Z2380⟩,(R u94 Z3202 94)⟩,⟨⟨Z759,Z4544,Z759,Z759⟩,⟨Z1659,(R (R Z6819 u4 4) u68 68),Z1659,Z1659⟩,Z2590,Z3378⟩,⟨⟨Z936,Z4722,Z936,Z936⟩,⟨(R u37 Z1913 37),Z6955,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2784,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u68 68),Z5363,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1996 101),(R Z7087 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2861 56)⟩,⟨⟨(R u8 Z369 8),Z4146,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1347,(R Z6320 u104 104),Z1347,Z1347⟩,⟨(R u108 Z2266 108),Z7525,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨(R u94 Z1549 94),(R (R Z6760 u4 4) u68 68),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2439,(R u56 Z3266 56)⟩,⟨⟨(R u8 Z782 8),Z4588,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1772,(R (R Z6852 u4 4) u68 68),Z1772,Z1772⟩,Z2647,Z3508⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R u86 Z1141 86) 94),Z5778,(R u94 (R u86 Z1141 86) 94),(R u94 (R u86 Z1141 86) 94)⟩,⟨(R u121 Z2102 121),Z7196,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u56 Z2878 56)⟩,⟨⟨Z492,Z4202,Z492,Z492⟩,⟨(R u91 Z1388 91),Z6560,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R (R Z7607 u85 85) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3105⟩,⟨⟨(R u94 Z703 94),Z4458,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1592 91),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2525 121),(R u56 Z3282 56)⟩,⟨⟨Z807,Z4640,Z807,Z807⟩,⟨(R u108 Z1846 108),(R (R Z6876 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2676,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u85 85),(R (R (R Z5980 u4 4) u68 68) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2157 108),Z7278,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z548 91),Z4270,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2350,Z7736,Z2350,Z2350⟩,(R Z3180 u30 30)⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨Z1642,(R (R Z6801 u4 4) u68 68),Z1642,Z1642⟩,Z2573,Z3321⟩,⟨⟨(R u65 Z866 65),Z4682,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1899 101),Z6923,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u37 Z2710 37),Z3639⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4098,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1232,(R (R Z6022 u4 4) u68 68),Z1232,Z1232⟩,⟨(R u108 Z2250 108),(R Z7376 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 Z604 108),Z4308,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2401,(R Z7811 u104 104),Z2401,Z2401⟩,Z3211⟩,⟨⟨Z764,Z4552,Z764,Z764⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6824 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2594,Z3417⟩,⟨⟨(R u91 Z967 91),Z4730,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1937 101),Z6976,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2806,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1063 u22 22),Z5550,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z2000 101),Z7112,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u56 Z2866 56)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1365 27),Z6400,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2270 108),(R Z7540 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3073 u44 44)⟩,⟨⟨Z676,Z4428,Z676,Z676⟩,⟨(R u27 Z1559 27),(R (R Z6765 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u108 Z2462 108),Z3270⟩,⟨⟨Z787,Z4598,Z787,Z787⟩,⟨Z1788,(R (R (R Z6857 u4 4) u68 68) u104 104),Z1788,Z1788⟩,(R u56 Z2653 56),Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1152,(R (R Z5956 u4 4) u68 68),Z1152,Z1152⟩,⟨Z2135,(R Z7207 u104 104),Z2135,Z2135⟩,(R u56 Z2884 56)⟩,⟨⟨Z507,Z4218,Z507,Z507⟩,⟨(R u91 Z1393 91),(R Z6622 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z7643,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u94 Z707 94),Z4466,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1603,(R (R (R Z6785 u4 4) u68 68) u104 104),Z1603,Z1603⟩,Z2544,Z3296⟩,⟨⟨Z815,Z4648,Z815,Z815⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6881 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2683,Z3579⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4060,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1200 u85 85),(R (R Z5992 u4 4) u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2161,Z7298,Z2161,Z2161⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z557 91),Z4278,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),(R (R Z6727 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2355,(R Z7746 u104 104),Z2355,Z2355⟩,Z3192⟩,⟨⟨Z739,Z4524,Z739,Z739⟩,⟨(R u94 Z1646 94),(R (R Z6805 u4 4) u68 68),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2581,Z3331⟩,⟨⟨Z898,Z4690,Z898,Z898⟩,⟨(R u101 Z1904 101),Z6928,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u101 Z2734 101),Z3647⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4112,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6044,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2254 108),Z7430,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z621,Z4372,Z621,Z621⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6745 u4 4) u68 68),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,Z2414,Z3241⟩,⟨⟨Z770,Z4564,Z770,Z770⟩,⟨Z1726,(R (R Z6828 u4 4) u68 68),Z1726,Z1726⟩,Z2621,Z3434⟩,⟨⟨Z989,Z5015,Z989,Z989⟩,⟨(R u101 Z1941 101),(R Z7013 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u56 Z2813 56),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1019,Z5087,Z1019,Z1019⟩,⟨(R u37 Z1969 37),Z7032,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2852⟩,⟨⟨(R u8 Z356 8),Z4122,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1307,(R Z6072 u104 104),Z1307,Z1307⟩,⟨(R u108 Z2259 108),Z7475,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z645,Z4386,Z645,Z645⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z6750 u4 4) u68 68),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,Z2431,Z3258⟩,⟨⟨Z775,Z4578,Z775,Z775⟩,⟨Z1752,(R (R Z6844 u4 4) u68 68),Z1752,Z1752⟩,Z2632,Z3443⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1133 86),Z5716,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z7141,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,(R u56 Z2871 56)⟩,⟨⟨Z459,Z4180,Z459,Z459⟩,⟨(R u91 Z1379 91),(R Z6426 u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2275 108),Z7563,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3092 108)⟩,⟨⟨Z686,Z4438,Z686,Z686⟩,⟨(R u27 Z1570 27),(R (R Z6773 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u108 Z2473 108),(R u56 Z3275 56)⟩,⟨⟨Z793,Z4616,Z793,Z793⟩,⟨Z1815,(R (R (R Z6862 u4 4) u68 68) u104 104),Z1815,Z1815⟩,(R u56 Z2660 56),Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,(R (R Z5966 u4 4) u68 68),Z1181,Z1181⟩,⟨(R u108 Z2145 108),Z7229,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2930 121)⟩,⟨⟨Z512,Z4244,Z512,Z512⟩,⟨(R u27 Z1398 27),(R (R Z6714 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2335,Z7650,Z2335,Z2335⟩,(R u121 Z3142 121)⟩,⟨⟨Z712,Z4478,Z712,Z712⟩,⟨(R Z1629 u30 30),(R (R Z6791 u4 4) u68 68),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2560,Z3309⟩,⟨⟨(R Z825 u72 72),Z4662,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1892 101),Z6898,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2694 u120 120),Z3616⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4080,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R Z6006 u4 4) u68 68),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R Z2194 u44 44),(R (R Z7324 u85 85) u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4290,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1446,(R (R Z6732 u4 4) u68 68),Z1446,Z1446⟩,⟨Z2377,(R Z7774 u104 104),Z2377,Z2377⟩,Z3198⟩,⟨⟨Z755,Z4534,Z755,Z755⟩,⟨Z1651,(R (R (R Z6814 u4 4) u68 68) u85 85),Z1651,Z1651⟩,Z2587,Z3372⟩,⟨⟨Z924,Z4704,Z924,Z924⟩,⟨(R u37 Z1910 37),Z6941,(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u56 Z2755 56),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1033,Z5177,Z1033,Z1033⟩,⟨(R u37 Z1973 37),Z7056,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u8 Z363 8),Z4134,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1331,(R Z6138 u104 104),Z1331,Z1331⟩,⟨(R u108 Z2263 108),(R Z7504 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z668,Z4404,Z668,Z668⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,Z2435,Z3263⟩,⟨⟨(R u8 Z779 8),Z4585,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1762,(R (R (R Z6848 u4 4) u68 68) u104 104),Z1762,Z1762⟩,Z2644,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1137 86),Z5768,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u121 Z2093 121),Z7182,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u56 Z2875 56)⟩,⟨⟨Z478,Z4188,Z478,Z478⟩,⟨(R u91 Z1384 91),Z6456,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),(R Z7595 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u94 Z700 94),Z4448,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1586 91),(R (R Z6777 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2490 57),(R u56 Z3279 56)⟩,⟨⟨(R u8 Z797 8),Z4626,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1821,(R (R Z6872 u4 4) u68 68),Z1821,Z1821⟩,(R u56 Z2666 56),Z3564⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1193,(R (R Z5974 u4 4) u68 68),Z1193,Z1193⟩,⟨(R u108 Z2154 108),(R Z7266 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z541 91),Z4262,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1402 27),(R (R (R Z6718 u4 4) u68 68) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,(R Z7663 u104 104),Z2345,Z2345⟩,Z3158⟩,⟨⟨(R u94 Z716 94),Z4508,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1635 94),(R (R Z6796 u4 4) u68 68),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2568,(R Z3315 u120 120)⟩,⟨⟨(R Z829 u72 72),Z4670,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1896 101),Z6917,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2699 u120 120),Z3633⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4090,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z6016 u4 4) u68 68),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u108 Z2203 108),Z7358,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 Z595 108),Z4302,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1483 94),(R (R Z6736 u4 4) u68 68),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2381,(R Z7806 u104 104),Z2381,Z2381⟩,(R u94 Z3203 94)⟩,⟨⟨Z760,Z4546,Z760,Z760⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6820 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2591,Z3380⟩,⟨⟨(R u27 Z941 27),Z4724,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1914 37),Z6956,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u86 Z2797 86),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1039 u68 68),Z5381,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1997 101),(R Z7097 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u8 Z373 8),Z4148,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u94 Z1350 94),(R Z6370 u104 104),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2267 108),Z7527,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z672,Z4420,Z672,Z672⟩,⟨Z1553,(R (R Z6761 u4 4) u68 68),Z1553,Z1553⟩,Z2449,Z3267⟩,⟨⟨Z783,Z4590,Z783,Z783⟩,⟨Z1773,(R (R Z6853 u4 4) u68 68),Z1773,Z1773⟩,(R u56 Z2648 56),Z3509⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 (R Z1144 u85 85) 86),Z5782,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u121 Z2106 121),Z7197,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u56 Z2879 56)⟩,⟨⟨Z497,Z4210,Z497,Z497⟩,⟨(R u91 Z1389 91),Z6562,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),(R (R Z7608 u85 85) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z704,Z4460,Z704,Z704⟩,⟨(R u91 Z1596 91),(R (R Z6781 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2529 121),Z3283⟩,⟨⟨Z809,Z4642,Z809,Z809⟩,⟨Z1847,(R (R Z6878 u4 4) u68 68),Z1847,Z1847⟩,Z2677,Z3570⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u85 85),(R (R Z5982 u4 4) u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2158 108),Z7279,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z550 91),Z4272,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2351,Z7739,Z2351,Z2351⟩,(R Z3181 u30 30)⟩,⟨⟨Z726,Z4518,Z726,Z726⟩,⟨(R u94 Z1643 94),(R (R Z6802 u4 4) u68 68),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2577,Z3325⟩,⟨⟨(R Z878 u85 85),Z4684,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1901 101),(R Z6924 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u37 Z2716 37),Z3641⟩⟩,⟨⟨⟨Z326,Z4102,Z326,Z326⟩,⟨(R u86 Z1238 86),(R (R Z6024 u4 4) u68 68),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u108 Z2251 108),Z7383,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u108 Z607 108),Z4310,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z6742 u4 4) u68 68),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2403,(R Z7812 u104 104),Z2403,Z2403⟩,Z3219⟩,⟨⟨Z765,Z4554,Z765,Z765⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6825 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2600,Z3420⟩,⟨⟨(R u91 Z971 91),Z4732,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1938 101),Z6979,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u56 Z2807 56),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1065 u22 22),Z5611,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z2009 u104 104),Z7114,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u56 Z2867 56)⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1371 27),(R Z6410 u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2271 108),(R Z7541 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3074⟩,⟨⟨Z678,Z4430,Z678,Z678⟩,⟨(R u27 Z1560 27),(R (R (R Z6766 u4 4) u68 68) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2465,Z3271⟩,⟨⟨Z789,Z4602,Z789,Z789⟩,⟨Z1791,(R (R (R Z6858 u4 4) u68 68) u104 104),Z1791,Z1791⟩,(R u56 Z2654 56),Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,(R (R Z5958 u4 4) u68 68),Z1158,Z1158⟩,⟨(R Z2138 u44 44),Z7209,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2915 57)⟩,⟨⟨Z508,Z4222,Z508,Z508⟩,⟨Z1394,(R Z6624 u104 104),Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R Z7644 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z708,Z4468,Z708,Z708⟩,⟨Z1606,(R (R Z6787 u4 4) u68 68),Z1606,Z1606⟩,Z2545,Z3297⟩,⟨⟨Z816,Z4650,Z816,Z816⟩,⟨(R u37 Z1888 37),(R (R Z6882 u4 4) u68 68),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2687,Z3593⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4070,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,(R (R Z5994 u4 4) u68 68),Z1201,Z1201⟩,⟨Z2168,Z7301,Z2168,Z2168⟩,(R u121 Z2945 121)⟩,⟨⟨Z560,Z4282,Z560,Z560⟩,⟨(R u91 Z1427 91),(R (R Z6728 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,Z7759,Z2367,Z2367⟩,(R u94 Z3193 94)⟩,⟨⟨Z751,Z4526,Z751,Z751⟩,⟨(R u94 Z1647 94),(R (R (R Z6806 u4 4) u68 68) u85 85),(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2582,Z3335⟩,⟨⟨(R Z906 u22 22),Z4692,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1906 37),Z6936,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u101 Z2738 101),Z3661⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4114,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6056,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2255 108),Z7448,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z637,Z4376,Z637,Z637⟩,⟨(R u94 Z1536 94),(R (R Z6746 u4 4) u68 68),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2418,Z3245⟩,⟨⟨Z771,Z4566,Z771,Z771⟩,⟨Z1734,(R (R Z6839 u4 4) u68 68),Z1734,Z1734⟩,Z2623,Z3436⟩,⟨⟨Z1002,Z5020,Z1002,Z1002⟩,⟨(R u37 Z1959 37),(R Z7014 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2815 56),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,Z5147,Z1022,Z1022⟩,⟨(R u37 Z1970 37),Z7037,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u8 Z357 8),Z4123,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1328 u30 30),Z6094,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u108 Z2260 108),Z7485,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z647,Z4390,Z647,Z647⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z6752 u4 4) u68 68),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2432,Z3259⟩,⟨⟨Z776,Z4580,Z776,Z776⟩,⟨Z1759,(R (R Z6845 u4 4) u68 68),Z1759,Z1759⟩,Z2639,Z3446⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1134 86),Z5742,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u56 (R u8 Z2031 8) 56),(R Z7148 u104 104),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,(R u56 Z2872 56)⟩,⟨⟨Z471,Z4182,Z471,Z471⟩,⟨(R u91 Z1380 91),(R Z6442 u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R Z7568 u85 85),Z2276,Z2276⟩,(R u108 Z3094 108)⟩,⟨⟨Z689,Z4442,Z689,Z689⟩,⟨(R u27 Z1571 27),(R (R Z6774 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2474 108),Z3276⟩,⟨⟨(R u8 Z794 8),Z4618,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1817,(R (R Z6869 u4 4) u68 68),Z1817,Z1817⟩,Z2663,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R (R Z5968 u4 4) u68 68),Z1182,Z1182⟩,⟨(R u108 Z2147 108),Z7232,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z518 27),Z4246,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),(R (R Z6715 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2339,Z7654,Z2339,Z2339⟩,(R u121 Z3143 121)⟩,⟨⟨(R u94 Z713 94),Z4482,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1630 u30 30),(R (R Z6792 u4 4) u68 68),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2562,(R Z3311 u120 120)⟩,⟨⟨Z826,Z4664,Z826,Z826⟩,⟨(R u101 Z1893 101),Z6901,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2695 u120 120),Z3619⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4082,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u8 Z1218 8),(R (R Z6010 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2197 108),Z7333,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4292,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1447,(R (R Z6733 u4 4) u68 68),Z1447,Z1447⟩,⟨Z2378,Z7789,Z2378,Z2378⟩,(R u94 Z3199 94)⟩,⟨⟨Z757,Z4536,Z757,Z757⟩,⟨Z1652,(R (R (R Z6815 u4 4) u68 68) u85 85),Z1652,Z1652⟩,Z2588,Z3375⟩,⟨⟨(R u86 Z927 86),Z4706,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u37 Z1911 37),Z6942,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u56 Z2764 56),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1036 u68 68),Z5191,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1974 37),Z7072,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u8 Z367 8),Z4136,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u94 Z1344 94),Z6304,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2264 108),Z7506,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z669,Z4410,Z669,Z669⟩,⟨(R u94 Z1545 94),(R (R Z6758 u4 4) u68 68),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2437,Z3264⟩,⟨⟨Z780,Z4586,Z780,Z780⟩,⟨Z1763,(R (R Z6850 u4 4) u68 68),Z1763,Z1763⟩,Z2645,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 (R u86 Z1138 86) 94),Z5773,(R u94 (R u86 Z1138 86) 94),(R u94 (R u86 Z1138 86) 94)⟩,⟨(R u121 Z2096 121),Z7190,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u56 Z2876 56)⟩,⟨⟨Z481,Z4190,Z481,Z481⟩,⟨(R u91 Z1385 91),(R Z6464 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),(R (R Z7597 u85 85) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u108 Z3098 108)⟩,⟨⟨Z701,Z4450,Z701,Z701⟩,⟨(R u91 Z1590 91),(R (R Z6778 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2493 57),Z3280⟩,⟨⟨Z804,Z4630,Z804,Z804⟩,⟨Z1824,(R (R Z6874 u4 4) u68 68),Z1824,Z1824⟩,Z2667,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1194,(R (R Z5976 u4 4) u68 68),Z1194,Z1194⟩,⟨(R u108 Z2155 108),(R Z7270 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1403 27),(R (R Z6719 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2346,(R Z7664 u104 104),Z2346,Z2346⟩,Z3161⟩,⟨⟨(R u94 Z717 94),Z4512,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1640,(R (R Z6797 u4 4) u68 68),Z1640,Z1640⟩,Z2570,(R Z3316 u120 120)⟩,⟨⟨Z830,Z4672,Z830,Z830⟩,⟨(R u101 Z1897 101),Z6920,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2700,Z3635⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4094,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u86 Z1228 86),(R (R Z6018 u4 4) u68 68),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u108 Z2205 108),Z7366,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u108 Z598 108),Z4304,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1499 u85 85),(R (R Z6738 u4 4) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,(R Z7807 u104 104),Z2382,Z2382⟩,(R u94 Z3204 94)⟩,⟨⟨Z761,Z4548,Z761,Z761⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2592,Z3384⟩,⟨⟨(R u27 Z945 27),Z4726,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1915 37),(R Z6961 u85 85),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u86 Z2799 86),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u68 68),Z5397,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1998 101),(R (R Z7099 u85 85) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 Z2863 56)⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,⟨(R u27 Z1363 27),(R Z6372 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2268 108),Z7529,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z673,Z4424,Z673,Z673⟩,⟨(R u27 Z1554 27),(R (R Z6762 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2450,Z3268⟩,⟨⟨Z784,Z4594,Z784,Z784⟩,⟨Z1786,(R (R Z6854 u4 4) u68 68),Z1786,Z1786⟩,Z2649,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5788,Z1148,Z1148⟩,⟨Z2112,Z7203,Z2112,Z2112⟩,(R u56 Z2881 56)⟩,⟨⟨Z498,Z4212,Z498,Z498⟩,⟨(R u91 Z1390 91),Z6600,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R (R Z7610 u85 85) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u94 Z705 94),Z4462,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1597 91),(R (R Z6783 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2537,(R u56 Z3284 56)⟩,⟨⟨Z810,Z4644,Z810,Z810⟩,⟨(R u108 Z1852 108),(R (R Z6879 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2681,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u85 85),(R (R Z5984 u4 4) u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2159 108),Z7280,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z554 91),Z4274,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2353,(R Z7744 u104 104),Z2353,Z2353⟩,Z3187⟩,⟨⟨Z728,Z4520,Z728,Z728⟩,⟨(R u94 Z1644 94),(R (R Z6803 u4 4) u68 68),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2578,Z3326⟩,⟨⟨Z883,Z4686,Z883,Z883⟩,⟨(R u101 Z1902 101),Z6926,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u101 Z2729 101),Z3642⟩⟩,⟨⟨⟨Z343,Z4104,Z343,Z343⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6026 u4 4) u68 68),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2252 108),Z7384,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u108 Z610 108),Z4312,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1533 94),(R (R Z6743 u4 4) u68 68),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2404,(R Z7813 u104 104),Z2404,Z2404⟩,Z3233⟩,⟨⟨Z766,Z4558,Z766,Z766⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6826 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2616,Z3432⟩,⟨⟨(R u91 Z977 91),Z4920,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1939 101),(R Z6993 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u56 Z2808 56),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1066 u22 22),Z5616,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u8 Z2018 8),Z7115,(R u8 Z2018 8),(R u8 Z2018 8)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u65 Z441 65),Z4170,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1374 27),(R Z6414 u85 85),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2272 108),(R Z7542 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3076 u44 44)⟩,⟨⟨Z680,Z4432,Z680,Z680⟩,⟨(R u27 Z1564 27),(R (R Z6767 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u108 Z2467 108),(R u56 Z3272 56)⟩,⟨⟨Z790,Z4610,Z790,Z790⟩,⟨Z1812,(R (R (R Z6859 u4 4) u68 68) u104 104),Z1812,Z1812⟩,Z2657,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,(R (R Z5960 u4 4) u68 68),Z1164,Z1164⟩,⟨(R Z2140 u44 44),Z7211,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2917 57)⟩,⟨⟨Z509,Z4226,Z509,Z509⟩,⟨(R u27 Z1395 27),(R Z6628 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z7646,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u94 Z709 94),Z4470,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1626,(R (R Z6788 u4 4) u68 68),Z1626,Z1626⟩,Z2553,Z3300⟩,⟨⟨Z819,Z4652,Z819,Z819⟩,⟨(R u101 Z1889 101),(R (R Z6883 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2688,Z3613⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4072,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1207 8),(R (R Z5996 u4 4) u68 68),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2170,Z7303,Z2170,Z2170⟩,Z2946⟩,⟨⟨Z565,Z4284,Z565,Z565⟩,⟨(R u91 Z1428 91),(R (R Z6729 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,Z7764,Z2371,Z2371⟩,(R u94 Z3194 94)⟩,⟨⟨Z752,Z4528,Z752,Z752⟩,⟨(R u94 Z1648 94),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2583,Z3337⟩,⟨⟨(R Z908 u22 22),Z4698,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1907 37),Z6937,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u101 Z2740 101),Z3663⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4116,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6064,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2256 108),Z7450,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z640,Z4378,Z640,Z640⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z6747 u4 4) u68 68),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,Z2427,Z3246⟩,⟨⟨Z772,Z4568,Z772,Z772⟩,⟨Z1735,(R (R (R Z6840 u4 4) u68 68) u104 104),Z1735,Z1735⟩,Z2626,Z3437⟩,⟨⟨(R Z1012 u4 4),Z5077,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1960 37),Z7022,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2845,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1028,Z5156,Z1028,Z1028⟩,⟨(R u37 Z1971 37),Z7038,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2854 u120 120)⟩,⟨⟨(R u8 Z361 8),Z4126,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1329 u30 30),Z6100,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2261 108),(R Z7489 u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z665,Z4396,Z665,Z665⟩,⟨(R u94 Z1542 94),(R (R Z6754 u4 4) u68 68),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2433,Z3260⟩,⟨⟨Z777,Z4582,Z777,Z777⟩,⟨Z1760,(R (R Z6846 u4 4) u68 68),Z1760,Z1760⟩,Z2641,Z3449⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 (R u86 Z1135 86) 94),Z5760,(R u94 (R u86 Z1135 86) 94),(R u94 (R u86 Z1135 86) 94)⟩,⟨Z2064,(R Z7149 u104 104),Z2064,Z2064⟩,(R u56 Z2873 56)⟩,⟨⟨Z472,Z4184,Z472,Z472⟩,⟨(R u91 Z1381 91),(R Z6448 u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),(R (R Z7570 u85 85) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u108 Z3095 108)⟩,⟨⟨Z698,Z4444,Z698,Z698⟩,⟨(R u91 Z1584 91),(R (R Z6775 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2477,Z3277⟩,⟨⟨(R u8 Z795 8),Z4620,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1818,(R (R Z6870 u4 4) u68 68),Z1818,Z1818⟩,(R u56 Z2664 56),Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,(R (R Z5970 u4 4) u68 68),Z1183,Z1183⟩,⟨Z2148,Z7235,Z2148,Z2148⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z522 27),Z4248,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),(R (R Z6716 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,Z7655,Z2341,Z2341⟩,(R u121 Z3144 121)⟩,⟨⟨(R u94 Z714 94),Z4502,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1631,(R (R (R Z6793 u4 4) u68 68) u85 85),Z1631,Z1631⟩,Z2563,(R Z3312 u120 120)⟩,⟨⟨(R Z827 u72 72),Z4666,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1894 101),Z6902,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2696 u120 120),Z3620⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4084,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u56 Z1219 56),(R (R Z6012 u4 4) u68 68),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2198 108),Z7334,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4294,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1469 u30 30),(R (R Z6734 u4 4) u68 68),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2379,Z7792,Z2379,Z2379⟩,(R u94 Z3200 94)⟩,⟨⟨Z758,Z4542,Z758,Z758⟩,⟨Z1657,(R (R (R Z6816 u4 4) u68 68) u85 85),Z1657,Z1657⟩,Z2589,Z3376⟩,⟨⟨Z933,Z4708,Z933,Z933⟩,⟨(R u37 Z1912 37),Z6943,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R Z2778 u22 22),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,Z5276,Z1037,Z1037⟩,⟨(R u101 Z1995 101),Z7078,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 Z2860 56)⟩,⟨⟨(R u8 Z368 8),Z4140,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u94 Z1345 94),(R Z6318 u104 104),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2265 108),Z7509,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z670,Z4412,Z670,Z670⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z6759 u4 4) u68 68),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2438,Z3265⟩,⟨⟨Z781,Z4587,Z781,Z781⟩,⟨Z1765,(R (R Z6851 u4 4) u68 68),Z1765,Z1765⟩,Z2646,Z3496⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R u94 (R u86 Z1139 86) 94),Z5776,(R u94 (R u86 Z1139 86) 94),(R u94 (R u86 Z1139 86) 94)⟩,⟨(R u121 Z2100 121),(R Z7194 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u56 Z2877 56)⟩,⟨⟨Z484,Z4192,Z484,Z484⟩,⟨(R u91 Z1387 91),(R Z6538 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),(R (R Z7606 u85 85) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3100⟩,⟨⟨Z702,Z4452,Z702,Z702⟩,⟨(R u91 Z1591 91),(R (R Z6779 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2516 121),(R u56 Z3281 56)⟩,⟨⟨Z806,Z4638,Z806,Z806⟩,⟨Z1830,(R (R Z6875 u4 4) u68 68),Z1830,Z1830⟩,Z2675,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u85 85),(R (R (R Z5978 u4 4) u68 68) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2156 108),(R Z7271 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z546 91),Z4268,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1404 27),(R (R Z6721 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,Z7675,Z2348,Z2348⟩,Z3172⟩,⟨⟨Z719,Z4514,Z719,Z719⟩,⟨Z1641,(R (R (R Z6798 u4 4) u68 68) u104 104),Z1641,Z1641⟩,Z2571,Z3317⟩,⟨⟨(R u1 Z836 1),Z4676,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1898 101),Z6922,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u37 Z2703 37),Z3637⟩⟩,⟨⟨⟨Z300,Z4096,Z300,Z300⟩,⟨(R u86 Z1229 86),(R (R Z6020 u4 4) u68 68),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2222,(R Z7375 u104 104),Z2222,Z2222⟩,(R u57 Z2955 57)⟩,⟨⟨Z603,Z4306,Z603,Z603⟩,⟨(R u94 Z1527 94),(R (R Z6739 u4 4) u68 68),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2389,(R Z7810 u104 104),Z2389,Z2389⟩,Z3205⟩,⟨⟨Z763,Z4550,Z763,Z763⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6823 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2593,Z3415⟩,⟨⟨(R u27 Z954 27),Z4728,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1936 101),(R Z6974 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2800 u120 120),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u68 68),Z5545,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1999 101),Z7108,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u56 Z2865 56)⟩,⟨⟨(R u1 Z411 1),Z4154,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1364 27),Z6394,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2269 108),(R Z7531 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3052⟩,⟨⟨Z675,Z4426,Z675,Z675⟩,⟨(R u27 Z1558 27),(R (R Z6764 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2451,(R u56 Z3269 56)⟩,⟨⟨(R u8 Z785 8),Z4596,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1787,(R (R Z6855 u4 4) u68 68),Z1787,Z1787⟩,(R u56 Z2652 56),Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1151,(R (R Z5954 u4 4) u68 68),Z1151,Z1151⟩,⟨Z2117,Z7205,Z2117,Z2117⟩,(R u56 Z2882 56)⟩,⟨⟨Z506,Z4214,Z506,Z506⟩,⟨(R u91 Z1391 91),(R Z6618 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),(R (R Z7611 u85 85) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z706,Z4464,Z706,Z706⟩,⟨(R u91 Z1598 91),(R (R Z6784 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2541,Z3293⟩,⟨⟨Z813,Z4646,Z813,Z813⟩,⟨(R u108 Z1858 108),(R (R Z6880 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2682,Z3577⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,(R (R Z5990 u4 4) u68 68),Z1199,Z1199⟩,⟨Z2160,Z7297,Z2160,Z2160⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z555 91),Z4276,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2354,(R Z7745 u104 104),Z2354,Z2354⟩,(R u94 Z3188 94)⟩,⟨⟨Z733,Z4522,Z733,Z733⟩,⟨(R u94 Z1645 94),(R (R Z6804 u4 4) u68 68),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2579,Z3327⟩,⟨⟨Z892,Z4688,Z892,Z892⟩,⟨(R u101 Z1903 101),Z6927,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u101 Z2732 101),Z3644⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4110,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6028 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),(R Z7426 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z612 u68 68),Z4370,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z6744 u4 4) u68 68),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2406,(R Z7815 u104 104),Z2406,Z2406⟩,Z3239⟩,⟨⟨Z768,Z4562,Z768,Z768⟩,⟨Z1712,(R (R Z6827 u4 4) u68 68),Z1712,Z1712⟩,Z2619,Z3433⟩,⟨⟨(R u91 Z980 91),Z4988,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1940 101),Z6997,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u56 Z2811 56),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1067 u22 22),Z5671,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u56 Z2028 56),Z7133,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u65 Z443 65),Z4172,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),(R (R Z6418 u85 85) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2273 108),(R Z7544 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3077 u44 44)⟩,⟨⟨Z682,Z4434,Z682,Z682⟩,⟨(R u27 Z1565 27),(R (R Z6769 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z2468 108),(R u56 Z3273 56)⟩,⟨⟨(R u8 Z791 8),Z4612,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1813,(R (R (R Z6860 u4 4) u68 68) u104 104),Z1813,Z1813⟩,(R u56 Z2658 56),Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1173,(R (R Z5962 u4 4) u68 68),Z1173,Z1173⟩,⟨(R Z2141 u44 44),(R Z7215 u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z2924 57)⟩,⟨⟨Z510,Z4234,Z510,Z510⟩,⟨(R u27 Z1396 27),Z6708,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z7648,Z2325,Z2325⟩,(R u121 Z3137 121)⟩,⟨⟨Z710,Z4472,Z710,Z710⟩,⟨(R Z1627 u30 30),(R (R Z6789 u4 4) u68 68),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2554,Z3302⟩,⟨⟨Z822,Z4654,Z822,Z822⟩,⟨(R u101 Z1890 101),Z6885,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2689,Z3614⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4074,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u56 Z1208 56),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2191 u44 44),Z7308,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4286,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1429 91),(R (R Z6730 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,Z7766,Z2374,Z2374⟩,Z3196⟩,⟨⟨Z753,Z4530,Z753,Z753⟩,⟨Z1649,(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),Z1649,Z1649⟩,Z2584,Z3339⟩,⟨⟨(R u86 Z920 86),Z4700,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 Z1908 37),(R Z6938 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R Z2748 u85 85),Z3665⟩⟩,⟨⟨⟨Z352,Z4118,Z352,Z352⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6066,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2257 108),Z7457,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z642,Z4380,Z642,Z642⟩,⟨(R u94 Z1538 94),(R (R Z6748 u4 4) u68 68),(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2429,Z3251⟩,⟨⟨Z773,Z4570,Z773,Z773⟩,⟨Z1737,(R (R Z6842 u4 4) u68 68),Z1737,Z1737⟩,Z2627,Z3439⟩,⟨⟨(R Z1014 u4 4),Z5082,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1961 37),Z7023,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2847,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25181 ok25181)
