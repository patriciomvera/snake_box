import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 10920940892388331929608) (lf 1135033563021803622) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 9445602264933595545776) (lf 98415686270988) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361578709332567638062) (lf 8191020979543525720078) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 1071961176731410598) (lf 6346436651858344083484) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8043744303020015894674) (lf 16577708126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 108861583835156) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230218758660702340) (lf 954870333990141982) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 8486276985408123666472) (lf 1515671) (lf 1515671)) (node (lf 14832853149) (lf 135805658841176) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653533) (lf 108864268189756) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 963877534721294388) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 8486340042399976734772) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394278) (lf 7305604284502109274124) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293453) (lf 8707709976285125509168) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 7084306412609045069848) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681115943859833552900) (lf 1153019920293822476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 70926084202545) (lf 129751902421006) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 3154370575) (lf 3473791) (lf 3154370575) (lf 3154370575)) (node (lf 7583703085) (lf 8486276978811053899804) (lf 7583703085) (lf 7583703085)) (node (lf 48934106587207) (lf 103358119960618) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621122649) (lf 1062930883168370708) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 48929945329673) (lf 878304193193394216) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639541) (lf 8486466136592473571368) (lf 8120639541) (lf 8120639541)) (node (lf 17114587355) (lf 6493893499862860808200) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711704186634616894) (lf 13288276038) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122608365592731) (lf 1116994971498381370) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472885) (lf 1144019866925006912) (lf 139101174472885) (lf 139101174472885)) (node (lf 13282196226605860044840) (lf 846753699786473484) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162395) (lf 8560289146082511536176) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 810731503327019032) (lf 59927477723179) (lf 59927477723179)) (node (lf 876623) (lf 1071938082557026324) (lf 876623) (lf 876623)) (node (lf 2023669) (lf 8707655914397899292686) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 1135014318682636312) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510616) (lf 135805658841130) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8389615675) (lf 792718202718519322) (lf 8389615675) (lf 8389615675))) (node (node (lf 85232590957989897477251082) (lf 837764098019508268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622809) (lf 7084360466799689891884) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 129751499767816) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841393) (lf 130856648556636) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15369347235) (lf 1144019867797536832) (lf 15369347235) (lf 15369347235)) (node (lf 4362592303) (lf 1144040757645934694) (lf 4362592303) (lf 4362592303)) (node (lf 7449960491) (lf 990868890010025996) (lf 7449960491) (lf 7449960491)) (node (lf 3309867) (lf 1044956066809086020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025420) (lf 8486529178191163850776) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6241755149) (lf 12616958003) (lf 6241755149) (lf 6241755149)) (node (lf 2007157) (lf 8707854072781503954958) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 1116978478823964700) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16443187381) (lf 9371972895929856196636) (lf 16443187381) (lf 16443187381)) (node (lf 14967070875) (lf 1112519962461585468) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 14898937898) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069845) (lf 878304193596047406) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026797) (lf 9371900847131911159852) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 8117206980551277395980) (lf 15906709733) (lf 15906709733)) (node (lf 141304224751809) (lf 103358656905258) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1368103) (lf 1117010368419266646) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 12013600776) (lf 17114325167) (lf 17114325167)) (node (lf 110016824868412175078228012) (lf 9445723834631716569100) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178813) (lf 8707908158857985982556) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 138547794247792) (lf 11879653543) (lf 11879653543)) (node (lf 1153027620096901296) (lf 98415686483980) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140203773485231) (lf 693632413846421518) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 1071961176664227982) (lf 8412471988117571960860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 16577790056) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443416757) (lf 127553281785876) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080579607) (lf 1035935127282958366) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 9150395800859894513704) (lf 1466519) (lf 1466519)) (node (lf 16980353181) (lf 1112519964609069148) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 127555966140476) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873428) (lf 107214464221236) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557187765) (lf 9371783757939645825076) (lf 106115557187765) (lf 106115557187765)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841)) (node (lf 3326223) (lf 1062946276330995760) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3178845) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 756688307798474776) (lf 58827026571307) (lf 58827026571307)) (node (lf 12027736546106338197510) (lf 9530433550) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926084153393) (lf 846754799298101262) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 86871016292486) (lf 878287699444989976) (lf 86871016292486) (lf 86871016292486)) (node (lf 7583834161) (lf 9371720694350722990108) (lf 7583834161) (lf 7583834161)) (node (lf 122609976533143) (lf 108856349188138) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643491687329514818043960) (lf 96767358402586) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84122774184073) (lf 1026913083346157608) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 1026913081534218280) (lf 3825541145) (lf 3825541145)) (node (lf 17114587295) (lf 8781316786604770230280) (lf 17114587295) (lf 17114587295)) (node (lf 141304358887647) (lf 129755660517446) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 999886538786652302) (lf 1144021520219095098) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103915996946589) (lf 1035944470044786772) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608659625) (lf 1062926485121482764) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293467) (lf 990895278289092668) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 8486340027006813945880) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 1112485875318915098) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 8560136005003482988558) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 878294296783290396) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 837755300114546716) (lf 417811) (lf 417811)) (node (lf 6241869907) (lf 135801497747504) (lf 6241869907) (lf 6241869907)) (node (lf 16980599003) (lf 84668301475866) (lf 16980599003) (lf 16980599003))) (node (node (lf 120407194837147) (lf 963877534184423468) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665770) (lf 837764096207568940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8634112179769926238370) (lf 1071931485487185928) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743041) (lf 130856782774366) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15369347241) (lf 1026937276360065108) (lf 15369347241) (lf 15369347241)) (node (lf 4228341791) (lf 9372081032898448162936) (lf 4228341791) (lf 4228341791)) (node (lf 16040943843) (lf 1071933684510654476) (lf 16040943843) (lf 16040943843)) (node (lf 3440943) (lf 1062977062656868420) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 9150620972045170425880) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181903) (lf 2023492) (lf 5302181903) (lf 5302181903)) (node (lf 8121131061) (lf 9445732842930482954254) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516339626131) (lf 1144000076588236828) (lf 99516339626131) (lf 99516339626131)) (node (lf 16443154581) (lf 1134992876326748188) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 120958292295748) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 17180917802) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 1026916381881040942) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 1035922479812231212) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 120952453627946) (lf 3162371) (lf 3162371))) (node (node (lf 11745435815) (lf 125353654616164) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238779568176) (lf 1112485874110955528) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104127590573) (lf 8781695091172493295628) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 9445795936206219739228) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 128104984289447) (lf 1135043458626453624) (lf 128104984289447) (lf 128104984289447)) (node (lf 680003) (lf 990890333708189708) (lf 680003) (lf 680003)) (node (lf 139654017663150) (lf 96766553096206) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3020136461) (lf 3375485) (lf 3020136461) (lf 3020136461)) (node (lf 35737416622121) (lf 9297915703657241051164) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 16577822828) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040503) (lf 8560081965106489327636) (lf 1040503) (lf 1040503))) (node (node (lf 10671562903) (lf 1116999920575774750) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 9150422822457658785832) (lf 1368215) (lf 1368215)) (node (lf 52232909938719) (lf 1153057310265835630) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872513900345131196) (lf 13288128580) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 864793392365174842) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 1035930176393625658) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642343) (lf 9395961868) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 8117459201921619902512) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3342685) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 7895981166252251250712) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1908935) (lf 135799216046094) (lf 1908935) (lf 1908935)) (node (lf 13577380161132188991536) (lf 999877188910399502) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1006739465) (lf 878304192119652376) (lf 1006739465) (lf 1006739465)) (node (lf 106114751783081) (lf 7895990175650529263644) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 120952453488682) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 10335485978) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165338640532) (lf 92368305782824) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622761) (lf 1116985074618597416) (lf 12416622761) (lf 12416622761)) (node (lf 17248805085) (lf 96766150443016) (lf 17248805085) (lf 17248805085)) (node (lf 140203773386943) (lf 14898937944) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1335331) (lf 1026927930309902400) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 9372081013107238862932) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16712016101) (lf 7305703363693911605260) (lf 16712016101) (lf 16712016101)) (node (lf 3408169) (lf 8781641074365243818044) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 9298023787849274884120) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 1112518860668239898) (lf 1925339) (lf 1925339)) (node (lf 2023603) (lf 1071934784022282254) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 837755301926486044) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 9298023790048298139676) (lf 1466515) (lf 1466515)) (node (lf 8255135771) (lf 1112511165563125808) (lf 8255135771) (lf 8255135771)) (node (lf 17114816699) (lf 8707854079378573721626) (lf 17114816699) (lf 17114816699))) (node (node (lf 6862900449933387776138) (lf 107213927350316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 864785693971841068) (lf 138001394393243) (lf 138001394393243)) (node (lf 64328745918533) (lf 846751501300236296) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926621089857) (lf 140753058660456) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15369412781) (lf 1135023667417153620) (lf 15369412781) (lf 15369412781)) (node (lf 12953575611) (lf 16576610355) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 9445624755439914237964) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424565) (lf 1153051255569743940) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 9372080980121890029592) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1466456) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 84672327663636) (lf 7852564565) (lf 7852564565))) (node (node (lf 117108525703317) (lf 774706006654812190) (lf 117108525703317) (lf 117108525703317)) (node (lf 466983) (lf 9372080982320913285148) (lf 466983) (lf 466983)) (node (lf 12839492372788973043788) (lf 135805256138820) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224768221) (lf 11811881008) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 86322065875085) (lf 107214061568046) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 1144008871808729132) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118798886) (lf 8117234002149041668108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 140746078847018) (lf 3547567) (lf 3547567))) (node (node (lf 11745419399) (lf 1135032459752079460) (lf 11745419399) (lf 11745419399)) (node (lf 11806492703664571351088) (lf 1153057303420731400) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1135037413930598572) (lf 9445804899425009385484) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1204357) (lf 1204357)) (node (lf 12416524425) (lf 1144052856904466556) (lf 12416524425) (lf 12416524425)) (node (lf 11953940565911115702338) (lf 1112516660705427468) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 70926084202605) (lf 9530179598) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 94567463469188) (lf 3539325) (lf 94567463469188) (lf 94567463469188)) (node (lf 62126769446959) (lf 6862963500321660567580) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154714497172) (lf 16577839214) (lf 134154714497172) (lf 134154714497172)) (node (lf 2089207) (lf 990873288056537108) (lf 2089207) (lf 2089207))) (node (node (lf 14429642899) (lf 1144021518340046878) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 864783494948585512) (lf 1515577) (lf 1515577)) (node (lf 12913148743045081579550) (lf 9445363544462503018504) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 9445872510601273245884) (lf 15570108484) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 87421577519247) (lf 1026922978950807610) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 963875880890449984) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454227497) (lf 129751768203276) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375385) (lf 8191345257408394657840) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 9297933715856727310360) (lf 33538393350187) (lf 33538393350187)) (node (lf 647245) (lf 1112492471986126868) (lf 647245) (lf 647245)) (node (lf 958515) (lf 792711604306575374) (lf 958515) (lf 958515))) (node (node (lf 149536802717708) (lf 1035935126880305176) (lf 149536802717708) (lf 149536802717708)) (node (lf 97318457409704) (lf 9150368772665060474908) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526426882073) (lf 127550328561706) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521933496) (lf 129752707727386) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 7822203208151649861676) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 9127526408) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 17180917848) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1859747) (lf 1116998270033264704) (lf 1859747) (lf 1859747)) (node (lf 9298010295745849426076) (lf 1035953266137808996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1117020816129425576) (lf 846753700323491852) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162411) (lf 1153030364848504900) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (node (lf 12684992653) (lf 9150539907251877609496) (lf 12684992653) (lf 12684992653)) (node (lf 6241755205) (lf 11811577904) (lf 6241755205) (lf 6241755205)) (node (lf 1859795) (lf 8560181040999756775438) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 954870333855924252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741530132) (lf 9298113862040845713436) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16846135515) (lf 891816085010481203) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 557098) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539877081226) (lf 1135014320024813612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 7896161321232462676012) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 130307766132963) (lf 9445795890026731372552) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249067257) (lf 846773490995822634) (lf 17249067257) (lf 17249067257))) (node (node (lf 1026915284316078212) (lf 1035945575126450262) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 12819325103) (lf 140754065293363) (lf 12819325103) (lf 12819325103)) (node (lf 110016824881924623630630988) (lf 1071933684510818316) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424567) (lf 9445795924111591833670) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520453) (lf 3473779) (lf 11342520453) (lf 11342520453)) (node (lf 131403519221903) (lf 7084261378811794538524) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 14764925020) (lf 14698586323) (lf 14698586323)) (node (lf 16712114405) (lf 9932455956) (lf 16712114405) (lf 16712114405))) (node (node (lf 117110136348821) (lf 878300893987373086) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123072213014) (lf 1116979577060458526) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105181121517887267174711324) (lf 135805658841156) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139105067049149) (lf 129754184122416) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 1144009972192886830) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221912093) (lf 837765195719196718) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407143526599) (lf 84671790792716) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178765) (lf 1062970465587003434) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 126453166243942) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 9395658764) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856897071) (lf 6936642382528994508814) (lf 62129856897071) (lf 62129856897071)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 10920940896786378440712) (lf 1144040762276560998) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1153027620231151800) (lf 135799081615372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332299202606) (lf 9445399576558056931342) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 122891) (lf 3408249) (lf 122891) (lf 122891)) (node (lf 1071953480082833550) (lf 6420223628153316507676) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 15570108467) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 9932832788) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957683957892) (lf 1026907585788018718) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023609) (lf 774711502401011752) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 1112516666074136668) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 12617187388) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 1026919680415924276) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 837768494254080052) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076843046387410583718) (lf 8117261023746805940236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326221) (lf 891809487940780080) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3227993) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 7822176175558769311768) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 1153057303689166860) (lf 1630279) (lf 1630279)) (node (lf 70926084186217) (lf 130851414065166) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301985295) (lf 3539327) (lf 5301985295) (lf 5301985295)) (node (lf 4362477609) (lf 774704905331245084) (lf 4362477609) (lf 4362477609)) (node (lf 52232775721031) (lf 103366105989162) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926621024345) (lf 8707854076080038838292) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10330428896601853558792) (lf 878307491728326696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 963862686750916648) (lf 4362543145) (lf 4362543145)) (node (lf 14967070879) (lf 8781289765007005958152) (lf 14967070879) (lf 14967070879)) (node (lf 115457138711701987074490430) (lf 120959567364166) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606218043535) (lf 1116999922454822970) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 9298276011418640646208) (lf 106115557073053) (lf 106115557073053)) (node (lf 13282196226605860028456) (lf 76970377691148) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195163) (lf 8707908134668730171440) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 9150395792063801491480) (lf 59926403964941) (lf 59926403964941)) (node (lf 647179) (lf 10335182874) (lf 647179) (lf 647179)) (node (lf 2056437) (lf 8781442890692871716878) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1144021517937393688) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 9297969746852769595420) (lf 434227) (lf 434227)) (node (lf 1549304248486494232) (lf 140754065293354) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 8523833403) (lf 8191147086930162090010) (lf 8523833403) (lf 8523833403))) (node (node (lf 85232590957988797898440714) (lf 878304193461829676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 9297969755648862617644) (lf 1531963) (lf 1531963)) (node (lf 15772475619) (lf 130851011411976) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841345) (lf 140752253354076) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15369412771) (lf 1144021520621748288) (lf 15369412771) (lf 15369412771)) (node (lf 4362592287) (lf 1135043453861691504) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 999876089398984716) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 1062970465587003460) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3260783) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1026904285441196056) (lf 1433647) (lf 1433647)) (node (lf 7315496973) (lf 12617441340) (lf 7315496973) (lf 7315496973)) (node (lf 8389599349) (lf 8781641049076476379150) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321931657363) (lf 1116999920441557020) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685058197) (lf 1035913683719208988) (lf 12685058197) (lf 12685058197)) (node (lf 14698569883) (lf 135802974158916) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 15570108458) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025421) (lf 878307492130979886) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 963864885774172204) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 8559928838321111941132) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 1044938474622779434) (lf 17249050817) (lf 17249050817))) (node (node (lf 3154452519) (lf 1135024766928781398) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 9127780360) (lf 17114325151) (lf 17114325151)) (node (lf 110016824881924623227781164) (lf 8560289126291302236172) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3277117) (lf 8781695135152958406748) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286727) (lf 3342663) (lf 286727) (lf 286727)) (node (lf 11342766217) (lf 138551552344176) (lf 11342766217) (lf 11342766217)) (node (lf 1597507) (lf 135799081828364) (lf 1597507) (lf 1597507)) (node (lf 140203773452463) (lf 8191048001141289992206) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171595) (lf 3539321) (lf 1171595) (lf 1171595)) (node (lf 1450033) (lf 8486258964412544385052) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 15838576691) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040562678857908) (lf 129752305074196) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838675991) (lf 86870747643934) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 9297969753449839362088) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 1112518865231642718) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 129754989428796) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873420) (lf 1116999922052169780) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187757) (lf 9298023803242437673012) (lf 106115557187757) (lf 106115557187757)) (node (lf 62129454243941) (lf 103363488743436) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440913) (lf 1071953475719954480) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597579) (lf 3244381) (lf 1597579) (lf 1597579)) (node (lf 32438613270563) (lf 9297915701458217795608) (lf 32438613270563) (lf 32438613270563)) (node (lf 15503909063) (lf 16577052686) (lf 15503909063) (lf 15503909063)) (node (lf 111225898279995991999184944) (lf 78069889318926) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 95667109314694) (lf 878294296514854936) (lf 95667109314694) (lf 95667109314694)) (node (lf 91882494649641645491191848) (lf 6862972507520915324956) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1108007568553951430) (lf 135802974158890) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 103364428267546) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715094446217) (lf 1026927928699289640) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 9150611973642008690728) (lf 8120639529) (lf 8120639529)) (node (lf 122610245099679) (lf 84671522357256) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887615) (lf 130855172161606) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999903581552459926) (lf 954870336271843392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 1117009263874408532) (lf 139100905971885) (lf 139100905971885)) (node (lf 16712016103) (lf 1071933684510441484) (lf 16712016103) (lf 16712016103)) (node (lf 3326235) (lf 1044938474622844988) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1155205) (lf 3408231) (lf 1155205) (lf 1155205)) (node (lf 59927477723149) (lf 837753101091291160) (lf 59927477723149) (lf 59927477723149)) (node (lf 99740291233317385855844362) (lf 846761396367941658) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 2056439) (lf 891790796243107854) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 774704907143184412) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 9297996768450533867548) (lf 1482931) (lf 1482931)) (node (lf 8255152219) (lf 1112497971423395888) (lf 8255152219) (lf 8255152219)) (node (lf 16980598971) (lf 990876586591420442) (lf 16980598971) (lf 16980598971))) (node (node (lf 102815008776339) (lf 1026915282369413164) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 9150422824656682041388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1152996279987814408) (lf 1876069) (lf 1876069)) (node (lf 70926889590897) (lf 140752387571806) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15369412777) (lf 1035944475614822484) (lf 15369412777) (lf 15369412777)) (node (lf 8523341883) (lf 2023475) (lf 8523341883) (lf 8523341883)) (node (lf 16846282987) (lf 1152998479011282956) (lf 16846282987) (lf 16846282987)) (node (lf 3326257) (lf 1071984262045827140) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 1116976278525575192) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449862223) (lf 13288128563) (lf 7449862223) (lf 7449862223)) (node (lf 8389566565) (lf 8781695092272004923406) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136283283) (lf 1144021518205829148) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 1144000075715706908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718605909) (lf 135804450734148) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 103365904662576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 1026927929101942830) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 9150620983040286703660) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029942616135) (lf 6936642381429482881036) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195139) (lf 127550328700970) (lf 3195139) (lf 3195139))) (node (node (lf 15503532199) (lf 125357412712548) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 846751500763291656) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 138554371817700) (lf 9445777877827245113356) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408193) (lf 8707908159957497610334) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1144050654123114616) (lf 12416589993) (lf 12416589993)) (node (lf 1630403) (lf 1112510063635562508) (lf 1630403) (lf 1630403)) (node (lf 139654017630382) (lf 103363622961166) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288719401) (lf 9371702679952213475356) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206549) (lf 15972810803) (lf 134705007206549) (lf 134705007206549)) (node (lf 974951) (lf 846758098370002964) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 1134993976845107230) (lf 10268893319) (lf 10268893319)) (node (lf 2023591) (lf 9297996775047603634216) (lf 2023591) (lf 2023591)) (node (lf 69825364451359) (lf 76974940848136) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345000124) (lf 720964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882915351) (lf 878307492936286266) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665309) (lf 954868681635692608) (lf 103916399665309) (lf 103916399665309)) (node (lf 62129454243881) (lf 120955675049996) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227925) (lf 990888681219489840) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 8412490000317058220056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630345) (lf 9932529684) (lf 1630345) (lf 1630345)) (node (lf 1007733) (lf 1062927584633110542) (lf 1007733) (lf 1007733))) (node (node (lf 3288457229) (lf 878307490654584856) (lf 3288457229) (lf 3288457229)) (node (lf 106114751766697) (lf 8412499009715336232988) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798001593970114710) (lf 135804450734122) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 120956614574106) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828746454143238280) (lf 107213658914856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 1134999473396514856) (lf 12416622745) (lf 12416622745)) (node (lf 2105567) (lf 103363220307976) (lf 2105567) (lf 2105567)) (node (lf 9445881521099734106334) (lf 15570108504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2886000675) (lf 1035935129564659776) (lf 2886000675) (lf 2886000675)) (node (lf 9298023808194401697964) (lf 1035945569556414550) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136904835899561) (lf 792710506137124876) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424553) (lf 8781695117560772362300) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 8412670144302153367576) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794187) (lf 417834) (lf 1794187) (lf 1794187)) (node (lf 2056419) (lf 891790797451083790) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 7896161312436369653788) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 1112518862144634928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 9445777885523826507802) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043492070650799079562) (lf 1116987274916986924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 9150449846254446313516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678076773038304280644) (lf 8781496930589865377800) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14167680482238152966208) (lf 130857722298476) (lf 14167680482238152966208) (lf 14167680482238152966208))) (node (node (lf 15369412741) (lf 1144030866671910996) (lf 15369412741) (lf 15369412741)) (node (lf 12953575599) (lf 135805256138803) (lf 12953575599) (lf 12953575599)) (node (lf 62129722662957) (lf 990868890010189836) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473717) (lf 8560280150977884684358) (lf 3473717) (lf 3473717)))) (node (node (node (lf 92919001325703) (lf 3539313) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221927) (lf 6346391615862070296604) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 2023512) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 6936669407425293664276) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190661) (lf 878296495940796446) (lf 99516071190661) (lf 99516071190661)) (node (lf 417815) (lf 9150449838557864919070) (lf 417815) (lf 417815)) (node (lf 12839352759550854397980) (lf 129754385449028) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 141304224768189) (lf 120958090969136) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 103914386186389) (lf 1116999921649516590) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 9298276000423524368428) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407277777123) (lf 8559955859918876213260) (lf 131407277777123) (lf 131407277777123)) (node (lf 3383707) (lf 1071965570347876394) (lf 3383707) (lf 3383707))) (node (node (lf 15503581351) (lf 1135032463510175844) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421873) (lf 806225706555179020) (lf 106115691421873) (lf 106115691421873)) (node (lf 138554371768492) (lf 5682263785514463297550) (lf 138554371768492) (lf 138554371768492)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 6346382606463792283672) (lf 15637881001) (lf 15637881001)) (node (lf 11953868503918561476612) (lf 1112518859728715788) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856946225) (lf 120955809267726) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 94568470126730) (lf 3359103) (lf 94568470126730) (lf 94568470126730)) (node (lf 7583703087) (lf 7084324429206577840156) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653364884) (lf 17180917811) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023655) (lf 1044916484390289428) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 878296496611885096) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 9150449844055423057960) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357382577569822) (lf 5682236760618164142088) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 2089087) (lf 15838576708) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076311) (lf 1026927929907249210) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021021) (lf 1035933474928508992) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500738601) (lf 130851279847436) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408153) (lf 8560280138883256778800) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3293535) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 9371720692151699734552) (lf 26941055131661) (lf 26941055131661)) (node (lf 745549) (lf 98416223354900) (lf 745549) (lf 745549)) (node (lf 1007667) (lf 792711605648752654) (lf 1007667) (lf 1007667))) (node (node (lf 149536802717704) (lf 83572212760600) (lf 149536802717704) (lf 149536802717704)) (node (lf 105564995961004) (lf 9297942725255005323292) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865689) (lf 135805256138794) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315186360) (lf 130852219371546) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 32437673631771) (lf 1144021519011135528) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 783720900679024684) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 120955406614536) (lf 7181492323) (lf 7181492323)) (node (lf 9408965512754617893054) (lf 122060555403356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611218083) (lf 1116999922857476160) (lf 11611218083) (lf 11611218083)) (node (lf 9298023808193998979228) (lf 9150621013826612281444) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925227) (lf 8117414146134136815628) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 120952453791812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 9298113859841822457880) (lf 15906349229) (lf 15906349229)) (node (lf 7315497029) (lf 12013928496) (lf 7315497029) (lf 7315497029)) (node (lf 1859763) (lf 9445624756539425865742) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 963877533110681628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685090997) (lf 9371900838335818137628) (lf 12685090997) (lf 12685090997)) (node (lf 14832853147) (lf 990895278289027123) (lf 14832853147) (lf 14832853147)) (node (lf 70926889607277) (lf 13288128554) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1286173) (lf 1144008872681259052) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 954857686519414828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241507) (lf 5460875833932270125068) (lf 15638241507) (lf 15638241507)) (node (lf 141304358969537) (lf 96761587040298) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1026919682362589316) (lf 117655261069323) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 12819325087) (lf 806221308240166920) (lf 12819325087) (lf 12819325087)) (node (lf 110016824881924623630630956) (lf 8560280119092047478796) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522871) (lf 1062970465587003480) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11342651529) (lf 3506547) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 8412426952121298173980) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 16577691740) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 96766955749396) (lf 16712114389) (lf 16712114389))) (node (node (lf 6641530511650192507012) (lf 837756401438113822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515699) (lf 9298275992726942973982) (lf 1515699) (lf 1515699)) (node (lf 12839492372788570325020) (lf 140754065293380) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 141304224719085) (lf 130853695766576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730843) (lf 1144021519413788718) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 954858786031042606) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143526567) (lf 6493947545257412608012) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195149) (lf 1153042459476590634) (lf 3195149) (lf 3195149))) (node (node (lf 57727649128457) (lf 126456924340326) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728433) (lf 12013633548) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826572574767) (lf 7305577264003856629774) (lf 69826572574767) (lf 69826572574767)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 89464347826477860678582280) (lf 136348770959472) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1153027620231151792) (lf 846775145632071692) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 110621361574202983892762670) (lf 84671925010446) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 1071961176731410574) (lf 7084306414808068325404) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 48933972369477) (lf 15570722920) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547861) (lf 120956211920916) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309060) (lf 1026927928028200990) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 9297933724652820332584) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 1112518865097424988) (lf 16980353237) (lf 16980353237)) (node (lf 141304224522429) (lf 120958896275516) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 846763051944411276) (lf 1026927929504596020) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570745373) (lf 9150422829054728552500) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266164902) (lf 9445426597056309575692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162383) (lf 96762929381424) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 8412471985918548705304) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736550504854511682) (lf 9529876494) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722695729) (lf 140747018862606) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 81605370723245044522893318) (lf 3309953) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62126769446953) (lf 9150359765465805717532) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151126) (lf 12013043754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 8707908119275567382548) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10330573028832560988180) (lf 954870334661230632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 9371909852132142661672) (lf 4362543129) (lf 4362543129)) (node (lf 17114587351) (lf 81372987424776) (lf 17114587351) (lf 17114587351)) (node (lf 141304358985967) (lf 122059079008326) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122608365592719) (lf 1135009370007896122) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472877) (lf 9372062987713613070400) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835916005) (lf 76971719868428) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244315) (lf 8781695110963702595632) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350157) (lf 9297969744653746339864) (lf 33538393350157) (lf 33538393350157)) (node (lf 745539) (lf 12013748250) (lf 745539) (lf 745539)) (node (lf 2007267) (lf 846754799835119630) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 711654512359882780) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 7084387479601361141788) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 846773490995847216) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 846761396904886298) (lf 17114833147) (lf 17114833147))) (node (node (lf 87421711769747) (lf 878307491996762156) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064422427) (lf 9371756731943835041836) (lf 33539064422427) (lf 33539064422427)) (node (lf 15504007331) (lf 140746616209416) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808625) (lf 127558247841886) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 12148121769) (lf 963886881576763476) (lf 12148121769) (lf 12148121769)) (node (lf 8523358271) (lf 1144050653250650224) (lf 8523358271) (lf 8523358271)) (node (lf 15906726115) (lf 1044912086343778316) (lf 15906726115) (lf 15906726115)) (node (lf 3359023) (lf 1153042459476590660) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 9150611964845915668504) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375989319) (lf 16577429564) (lf 6375989319) (lf 6375989319)) (node (lf 8121131109) (lf 8560289127390813863950) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190675) (lf 1134992877333479452) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443220149) (lf 9150620974244193681436) (lf 16443220149) (lf 16443220149)) (node (lf 16846119067) (lf 12013207620) (lf 16846119067) (lf 16846119067)) (node (lf 68727329366077) (lf 15838576682) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069837) (lf 954870335063883822) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 9150548925446248644652) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 8707502790911056789516) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 1062952873400696874) (lf 17249018049) (lf 17249018049))) (node (node (lf 6912548903) (lf 1144031966183538774) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 16577003528) (lf 1581121) (lf 1581121)) (node (lf 139104127639781) (lf 8707863078881247084556) (lf 139104127639781) (lf 139104127639781)) (node (lf 3309885) (lf 9445777921807710224476) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 139651063988336) (lf 15637749927) (lf 15637749927)) (node (lf 565315) (lf 1112497969007476748) (lf 565315) (lf 565315)) (node (lf 139654017663206) (lf 9445426598155821203470) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 26941189365801) (lf 756690506821730332) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 15839158380) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 130851816718356) (lf 2023543) (lf 2023543))) (node (node (lf 5838725143) (lf 107212987826206) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 8486340035802906968104) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703452) (lf 1112519965682810988) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104127525053) (lf 130854501072956) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414155484147122316) (lf 1135014320561684532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 864793390553235514) (lf 106115557187741) (lf 106115557187741)) (node (lf 66527500755045) (lf 9395798028) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457297) (lf 1153018270220582960) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 6641602569237720039448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503777927) (lf 78068748468238) (lf 15503777927) (lf 15503777927)) (node (lf 13577380161132323242032) (lf 78071231496206) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 95668115988618) (lf 878296495538143256) (lf 95668115988618) (lf 95668115988618)) (node (lf 97318524526761) (lf 7084333436405832597532) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951382) (lf 5905997866) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 10335322138) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828746454143238280) (lf 1035920282600914984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639513) (lf 1035920280788975656) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088606) (lf 8191047997842755108872) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358756543) (lf 140750776959046) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 999903581552459918) (lf 963877535526600768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100905971869) (lf 1135023662652325972) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904835915945) (lf 6936768482219049484300) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 1062952873400762428) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (node (lf 12685025453) (lf 9297996766251510611992) (lf 12685025453) (lf 12685025453)) (node (lf 1794243) (lf 98416626008090) (lf 1794243) (lf 1794243)) (node (lf 2023651) (lf 78071231709198) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 7822284264148849655836) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 135801497911344) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 1044919782925172762) (lf 17114816747) (lf 17114816747))) (node (node (lf 120407194820755) (lf 1026927928967725100) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124557991190806554) (lf 9297996777246626889772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 59930162520133) (lf 792708305771692040) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590849) (lf 129757942218856) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15369314437) (lf 116561319690324) (lf 15369314437) (lf 15369314437)) (node (lf 8523341871) (lf 16576307242) (lf 8523341871) (lf 8523341871)) (node (lf 1126030764565946594) (lf 8117459182130410602508) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375413) (lf 1153049056546455620) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 1134990677303492632) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6375989263) (lf 16577511494) (lf 6375989263) (lf 6375989263)) (node (lf 8389566549) (lf 9445777878926756741134) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321931657349) (lf 756691608145297438) (lf 86321931657349) (lf 86321931657349)) (node (lf 466995) (lf 9298275991627431346204) (lf 466995) (lf 466995)) (node (lf 68725718605853) (lf 135804584968260) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 11811717168) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569877) (lf 1035935128356700206) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 1116987273641852972) (lf 33539064438813) (lf 33539064438813)) (node (lf 61029808365639) (lf 666609715228344332) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227907) (lf 129749620391978) (lf 3227907) (lf 3227907))) (node (node (lf 11745419427) (lf 1117018061242564708) (lf 11745419427) (lf 11745419427)) (node (lf 11806492703664705601584) (lf 98415418048520) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 130307833233580) (lf 8781713105571002810380) (lf 130307833233580) (lf 130307833233580)) (node (lf 3440961) (lf 8781713156148537688168) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 11879653513) (lf 1144050657881211000) (lf 11879653513) (lf 11879653513)) (node (lf 1728707) (lf 1112511163147206668) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983726) (lf 9530015758) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 774704907278172292) (lf 3416479) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695688745) (lf 6420241642551826022428) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184283858) (lf 15973376110) (lf 134155184283858) (lf 134155184283858)) (node (lf 974935) (lf 8117414150532183326740) (lf 974935) (lf 974935))) (node (node (lf 14429659287) (lf 1135014319085289502) (lf 14429659287) (lf 14429659287)) (node (lf 2023575) (lf 7822284270745919422504) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 6493884492663606050824) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 14764703812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882915343) (lf 954870335869190202) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 9298113881832055013440) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500754985) (lf 122055186694156) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 1062946276331159600) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 774702706307989528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1908873) (lf 16577101844) (lf 1908873) (lf 1908873)) (node (lf 958563) (lf 1071934784022069262) (lf 958563) (lf 958563))) (node (node (lf 3288457225) (lf 1026904287253135384) (lf 3288457225) (lf 3288457225)) (node (lf 864788446912544936) (lf 8486285986010308657180) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526426882133) (lf 122052099334186) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 122056126218266) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165338640520) (lf 1116985075893731368) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622837) (lf 1144006672785473576) (lf 16711622837) (lf 16711622837)) (node (lf 2105565) (lf 9127362568) (lf 2105565) (lf 2105565)) (node (lf 9445881521099734106302) (lf 15838576728) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6644129827) (lf 105562445316160) (lf 6644129827) (lf 6644129827)) (node (lf 9298023808194401697948) (lf 9150621006130030886998) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15638241449) (lf 8191147079233580695564) (lf 15638241449) (lf 15638241449)) (node (lf 3457321) (lf 108857557303364) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 130304812916909) (lf 8486457120597125791768) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925259) (lf 1466410) (lf 1925259) (lf 1925259)) (node (lf 2056403) (lf 8117459183229922230286) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 864776899690758172) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950966136882) (lf 8412670146501176623132) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967087323) (lf 1112519961656279088) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 11811553322) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618172539944263818) (lf 1116999921515298860) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 9298023798844391161900) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 13134604257418583777378) (lf 8117459179931387346952) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 17249067261) (lf 140753327095916) (lf 17249067261) (lf 17249067261))) (node (node (lf 810742502202294404) (lf 1026938372113596502) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 12953575583) (lf 135805524607027) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930605) (lf 1044912086343942156) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522869) (lf 8707854103567829532742) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10268778631) (lf 3359091) (lf 10268778631) (lf 10268778631)) (node (lf 105015240155279) (lf 6420178592157042720796) (lf 105015240155279) (lf 105015240155279)) (node (lf 102157552558725185994768402) (lf 14764703795) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852433461) (lf 693635711039127572) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235077) (lf 783713205909569566) (lf 117108257235077) (lf 117108257235077)) (node (lf 516135) (lf 963857189192777758) (lf 516135) (lf 516135)) (node (lf 12839492372788973043740) (lf 135805524607044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180253) (lf 122057602613296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 1135002772938129454) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977629) (lf 9372062976718496792620) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407277777095) (lf 8707529812508821061644) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211529) (lf 122052099637290) (lf 3211529) (lf 3211529))) (node (node (lf 15503515783) (lf 1144039659006836836) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 806229005090111500) (lf 141300197744817) (lf 141300197744817)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 15637749897) (lf 7822122132363240767512) (lf 15637749897) (lf 15637749897)) (node (lf 11953940561512599404548) (lf 1071955127001006092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 70926084202601) (lf 122055320911886) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 7822194192156302082076) (lf 3288703017) (lf 3288703017)) (node (lf 134155184283796) (lf 17181335680) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023639) (lf 1062930883168206868) (lf 2023639) (lf 2023639))) (node (node (lf 14429708439) (lf 878297596123529256) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 9298023796645367906344) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357382309134366) (lf 78074452492296) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 70927023726687) (lf 15972810820) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014032031887) (lf 1035935129162006586) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 1116998268758130752) (lf 106115557138605) (lf 106115557138605)) (node (lf 66528037642281) (lf 140746884644876) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 8707854091473201627184) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 7822203197156533583896) (lf 59926672416811) (lf 59926672416811)) (node (lf 876621) (lf 135799618699284) (lf 876621) (lf 876621)) (node (lf 811091) (lf 8191147080333092323342) (lf 811091) (lf 811091))) (node (node (lf 149536802701320) (lf 107212585173016) (lf 149536802701320) (lf 149536802701320)) (node (lf 105564995961000) (lf 9371729701549977747484) (lf 105564995961000) (lf 105564995961000)) (node (lf 1549304248486510676) (lf 135805524607018) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056315) (lf 140747824168986) (lf 2056315) (lf 2056315))) (node (node (lf 85231410240267290920763402) (lf 878297596391964716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416524441) (lf 9297942734051098345516) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 122054918258696) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 127558113624156) (lf 2105473) (lf 2105473))) (node (node (lf 12148088995) (lf 1135012668542779456) (lf 12148088995) (lf 12148088995)) (node (lf 1564735) (lf 1117018059967430756) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 8560136003903971360780) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 122052099637316) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 963853890657894424) (lf 15906218125) (lf 15906218125)) (node (lf 5167947789) (lf 11812134960) (lf 5167947789) (lf 5167947789)) (node (lf 1728691) (lf 1152999578523074574) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840614172431630340) (lf 1026906486276390940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 9150611967044938924060) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 1112510066856788028) (lf 14967070931) (lf 14967070931)) (node (lf 68727732019261) (lf 720938) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944730714125) (lf 1144021519279570988) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 9150539918246993887276) (lf 1548349) (lf 1548349)) (node (lf 15906676963) (lf 5682236762817187397644) (lf 15906676963) (lf 15906676963)) (node (lf 17249067201) (lf 96762929217578) (lf 17249067201) (lf 17249067201))) (node (node (lf 1026919682631024772) (lf 117657073221718) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 17114325179) (lf 806225706286743560) (lf 17114325179) (lf 17114325179)) (node (lf 110016382146554406048989228) (lf 8707854071681992327180) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359035) (lf 1062971565098647640) (lf 3359035) (lf 3359035)))) (node (node (node (lf 756688309476966532) (lf 3539315) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131404458745999) (lf 711654510547943452) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 14898937907) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 103364025614356) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822122132367603810436) (lf 864777999202385950) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 7084324435803647606824) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 1112518863621029958) (lf 14832853205) (lf 14832853205)) (node (lf 141304224719069) (lf 140749300564016) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386137229) (lf 878304193998700596) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 1116988373153480750) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407143297191) (lf 6936669403027247153164) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244301) (lf 1153052355081388074) (lf 3244301) (lf 3244301))) (node (node (lf 10920724719606218145800) (lf 1117019160754192486) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 141300197695665) (lf 9396215820) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826438291503) (lf 666610816082149390) (lf 69826438291503) (lf 69826438291503)) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 90119) (lf 90119)) (node (lf 10920940896786848227336) (lf 136352529055856) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1153027620231119024) (lf 1112492471449255948) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407411994799) (lf 693632412504244238) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 8781505959783715618958) (lf 7822176177757792567324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51133264076869) (lf 15570231400) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547829) (lf 122055723565076) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 1035914785042776094) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 810740299420041256) (lf 1466535) (lf 1466535)) (node (lf 14832803997) (lf 1071977664975962163) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527069) (lf 122058407919676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990878240020267148) (lf 1035935128759353396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 95509714830349899919622172) (lf 9297996781644673400884) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076870067985174806694) (lf 9395585036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211535) (lf 1044931877553078320) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 8486258962213521129496) (lf 32438747504683) (lf 32438747504683)) (node (lf 12027664488512300269574) (lf 12013649934) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 70926084186161) (lf 792711602964348942) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 96217938911367) (lf 85771235647516) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583703081) (lf 9297933718055750565916) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631495) (lf 16576446506) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950943288) (lf 10335109146) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330573028832560988168) (lf 963877533915988008) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8120705081) (lf 8486529186987256873000) (lf 8120705081) (lf 8120705081)) (node (lf 14967038111) (lf 6493920521460625080328) (lf 14967038111) (lf 14967038111)) (node (lf 141304358985919) (lf 127556637229126) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 855771350710796430) (lf 1135014320964337722) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472861) (lf 9372081002112122585152) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257893) (lf 999876089398771724) (lf 15638257893) (lf 15638257893)) (node (lf 3277083) (lf 8781713125362212110384) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122437) (lf 3539301) (lf 1122437) (lf 1122437)) (node (lf 59927477755949) (lf 8412553050711841521688) (lf 59927477755949) (lf 59927477755949)) (node (lf 876611) (lf 16577151002) (lf 876611) (lf 876611)) (node (lf 2007251) (lf 846754801177296910) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 756690508633669660) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 8412553052910864777244) (lf 417827) (lf 417827)) (node (lf 6376104027) (lf 98418102403120) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 8117414153830718210074) (lf 16980599019) (lf 16980599019))) (node (node (lf 102815008792731) (lf 954870334929666092) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624059232299) (lf 7084387488397454164012) (lf 67624059232299) (lf 67624059232299)) (node (lf 15772442787) (lf 792708304429465608) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808577) (lf 129757271130206) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11611218053) (lf 1026937272601968724) (lf 11611218053) (lf 11611218053)) (node (lf 4228341807) (lf 1144052852273938544) (lf 4228341807) (lf 4228341807)) (node (lf 16846266603) (lf 1062926485121695756) (lf 16846266603) (lf 16846266603)) (node (lf 3408175) (lf 1062971565098647620) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3309935) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060971) (lf 1035911484695953432) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449731143) (lf 1466436) (lf 7449731143) (lf 7449731143)) (node (lf 8121131093) (lf 8707863079980758712334) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108257235091) (lf 1135014318951071772) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 1116978477548830748) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675162) (lf 16576610372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 15972810794) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569883) (lf 963877534318641198) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 9371909854331165917228) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008067021611234) (lf 5682263784414951669772) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157564759124410560) (lf 5906137130) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 6912598055) (lf 1035953271707844708) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 98415417835528) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127639725) (lf 8707908114877520871436) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 8781713149551467921500) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 1135043454868357240) (lf 97318121824393) (lf 97318121824393)) (node (lf 581699) (lf 135799081992204) (lf 581699) (lf 581699)) (node (lf 131407344877742) (lf 9529802766) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 9150341751067296202780) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 15838666860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 140747421515796) (lf 991351) (lf 991351))) (node (node (lf 10268893331) (lf 1116979578335592478) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 837761897184313384) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 1153057310131617900) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 140750105870396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282651824268) (lf 1144021519816441908) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139101174472891) (lf 9298023806540972556346) (lf 139101174472891) (lf 139101174472891)) (node (lf 57731273498665) (lf 108861046964236) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522833) (lf 891809489148756016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 7822194189957278826520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 98415820701710) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323209264) (lf 990869989521440782) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 783713206178758790) (lf 878297595049787416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 7822203199355556839452) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108003719927611542) (lf 16576610346) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238713) (lf 108861986488346) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84122707067016) (lf 1035935127954047016) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526453) (lf 9150620980841263448104) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 9127149576) (lf 1827037) (lf 1827037)) (node (lf 140204578824415) (lf 14764703832) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999903581552427150) (lf 1026926277485690944) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905906333) (lf 1144030862041284692) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257833) (lf 792710504794947596) (lf 15638257833) (lf 15638257833)) (node (lf 3375401) (lf 1153024867290349628) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 864774698855563288) (lf 11879686285) (lf 11879686285)) (node (lf 1925315) (lf 135800021352474) (lf 1925315) (lf 1925315)) (node (lf 2023635) (lf 1044913185855406094) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 864776897878818844) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 1112510066051481648) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 1153006175592677402) (lf 17114816731) (lf 17114816731))) (node (node (lf 120409073901723) (lf 1035935128222482476) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 7822284272944942678060) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930430971973) (lf 8781442887394336833544) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889525313) (lf 130857453863016) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 12148121733) (lf 1117009268907638868) (lf 12148121733) (lf 12148121733)) (node (lf 8523341855) (lf 135802302988339) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 8560181039900245147660) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 1071986461069115460) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2751668233) (lf 3457393) (lf 2751668233) (lf 2751668233)) (node (lf 91277957943850287122137102) (lf 1143997876692451352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 720947) (lf 7449731087) (lf 7449731087)) (node (lf 8389566517) (lf 9445804900524521013262) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339658901) (lf 878294296917508126) (lf 99516339658901) (lf 99516339658901)) (node (lf 516153) (lf 9372062967922403770396) (lf 516153) (lf 516153)) (node (lf 68725718556701) (lf 127555362160708) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 108863462883376) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51131384569869) (lf 95666840666158) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 1135001672419770412) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 130849266237482) (lf 3318163) (lf 3318163))) (node (node (lf 15503515811) (lf 1117018065000661092) (lf 15503515811) (lf 15503515811)) (node (lf 11806492703664705568816) (lf 990890333439754248) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 138554371817644) (lf 9445795892225754628108) (lf 138554371817644) (lf 138554371817644)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 1144052853146370172) (lf 15637815465) (lf 15637815465)) (node (lf 1859779) (lf 1044933529236733964) (lf 1859779) (lf 1859779)) (node (lf 62129856946281) (lf 108861181181966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85771370446980) (lf 3441021) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362477615) (lf 6641602571436743295004) (lf 4362477615) (lf 4362477615)) (node (lf 120960574963860) (lf 15972884590) (lf 120960574963860) (lf 120960574963860)) (node (lf 2040055) (lf 81369766592532) (lf 2040055) (lf 2040055))) (node (node (lf 10671546515) (lf 1144001176099864606) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 7896071247040891846696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913288357382577635406) (lf 8707493781512778776584) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 9335178535360133824700) (lf 14898937924) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777367054) (lf 963877535123947578) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399599773) (lf 9371900858127027437632) (lf 103916399599773) (lf 103916399599773)) (node (lf 66528037642341) (lf 127552744914956) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 1071953475720118320) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 9150359763266782461976) (lf 1417261) (lf 1417261)) (node (lf 15570878600) (lf 81367283351572) (lf 15570878600) (lf 15570878600)) (node (lf 958547) (lf 1152999578522697742) (lf 958547) (lf 958547))) (node (node (lf 3288440841) (lf 1026927927625547800) (lf 3288440841) (lf 3288440841)) (node (lf 864788446912544936) (lf 783712104586002460) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 48934106603545) (lf 135804584968234) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284664) (lf 127553684439066) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165338624136) (lf 1116999921246863400) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526441) (lf 9298275998224501112872) (lf 12953526441) (lf 12953526441)) (node (lf 17181688028) (lf 108860778528776) (lf 17181688028) (lf 17181688028)) (node (lf 9445881521099733975230) (lf 15972810840) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368227) (lf 107215269527616) (lf 1368227) (lf 1368227)) (node (lf 9298023808194401632412) (lf 1144031961552912470) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16712016041) (lf 8707655913298387664908) (lf 16712016041) (lf 16712016041)) (node (lf 3522857) (lf 990900775847247940) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 954846691403137048) (lf 130304007577741) (lf 130304007577741)) (node (lf 128657491771530) (lf 2023466) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056371) (lf 8191246159524894654478) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 878307490923020316) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 9150539909450900865052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853203) (lf 103366106054716) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 12616957994) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618171440365453450) (lf 1135001673426501676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 9371810775139363586092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604255219359170628) (lf 9445723832432693313544) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304359002305) (lf 140753461313646) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1026919682631073954) (lf 1026938375871692886) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 17114341567) (lf 135805658841139) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 1062926485121859596) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 8707908146763358076998) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10268778629) (lf 3391859) (lf 10268778629) (lf 10268778629)) (node (lf 131404458762415) (lf 6862900449926877265948) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 14765416540) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 8117261028144852451348) (lf 16980582645) (lf 16980582645))) (node (node (lf 117110136316053) (lf 878297595452440606) (lf 117110136316053) (lf 117110136316053)) (node (lf 319511) (lf 1026907583976079390) (lf 319511) (lf 319511)) (node (lf 12839492372788972978204) (lf 130853897093188) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139105067180221) (lf 127555160834096) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 1135014320159031342) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311925) (lf 9372080991117006307372) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777063) (lf 9445399575458545303564) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326217) (lf 1044956066809085994) (lf 3326217) (lf 3326217))) (node (node (lf 8486285992611741450374) (lf 1144039662764933220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 1112473779751305228) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826572574823) (lf 6493920524759159963662) (lf 69826572574823) (lf 69826572574823)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 101716705222793) (lf 6862945483724127797272) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910645915652) (lf 1112519959240359948) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856913457) (lf 127552879132686) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080497671) (lf 3441023) (lf 2080497671) (lf 2080497671)) (node (lf 4362477613) (lf 8412490002516081475612) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 17181892736) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 8117459186528457113620) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 878300894658461736) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 954855487496159272) (lf 3825639449) (lf 3825639449)) (node (lf 14967070935) (lf 639585916695986184) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711704186634747966) (lf 17180917828) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606218076303) (lf 107214866874426) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 1135012667536048192) (lf 106115557138589) (lf 106115557138589)) (node (lf 13282160193960349040680) (lf 792710503452721164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473689) (lf 8781641067768174051376) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898317) (lf 7084360455804573614104) (lf 33538124898317) (lf 33538124898317)) (node (lf 745551) (lf 1112518860265586708) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 8560081961807954444302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 105564995944616) (lf 6862999529118679597084) (lf 105564995944616) (lf 105564995944616)) (node (lf 1549287205854937112) (lf 130849266098218) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 8523849851) (lf 990876586591207450) (lf 8523849851) (lf 8523849851))) (node (node (lf 85232590831888008332066826) (lf 878300894926897196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 6862999537914772619308) (lf 16711622825) (lf 16711622825)) (node (lf 15772459235) (lf 127552476479496) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841401) (lf 129757136912476) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12148121763) (lf 1135014321366990912) (lf 12148121763) (lf 12148121763)) (node (lf 4362592315) (lf 1117019159479058534) (lf 4362592315) (lf 4362592315)) (node (lf 7315742763) (lf 891789696731480076) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 127550328864836) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 9371909843336049639448) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315628109) (lf 16577331248) (lf 7315628109) (lf 7315628109)) (node (lf 9224480056518695862450) (lf 8560280120191559106574) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840616371454885892) (lf 107212853608476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622741) (lf 9298185919634883772444) (lf 12416622741) (lf 12416622741)) (node (lf 16846151899) (lf 1112518862949941308) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 14764703786) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025429) (lf 878300895061114926) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 9298113870836938735660) (lf 35738222026805) (lf 35738222026805)) (node (lf 134706081112293) (lf 78074720927756) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249050873) (lf 1062946276330831914) (lf 17249050873) (lf 17249050873))) (node (node (lf 1026919682631073924) (lf 117660831318102) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 12819226783) (lf 9127223304) (lf 12819226783) (lf 12819226783)) (node (lf 110016824881924623630434348) (lf 8781641047976964751372) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3391803) (lf 1062977062656868440) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 855780697969049742) (lf 9150296715071022415900) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698569875) (lf 14899634270) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 9932668948) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957885309074) (lf 878307491057238046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515687) (lf 7822194198753371848744) (lf 1515687) (lf 1515687)) (node (lf 16980353243) (lf 135805524607064) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719037) (lf 12617023548) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572181645) (lf 878307492533633076) (lf 121506572181645) (lf 121506572181645)) (node (lf 33538661785629) (lf 7084387492795500675124) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266394310) (lf 693631312992616460) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260685) (lf 846773491532791856) (lf 3260685) (lf 3260685))) (node (node (lf 10920940896786848227366) (lf 1117019164512288870) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 869299194305118384) (lf 16577036300) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 110620845065368920025317422) (lf 8117234003248553295886) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p36598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4a298c089002e009c045815b12ea415c29882dd01f604ac6c490ed1c2114c64ba835d110a022c50786b70e7a14c447e891321c60fb43f4889d11361fc448589170d221afc38f85f50bf623d2298c6b712f202240458e1121d606542988ef48d6f283c4bc88851dfa1adc856813b13721f544c889a50e9a26824dcca13137226f439f89c08d6f415c4ba815b002e009c34b86b705ce19ec0814a0f92f2022486f90ea93731d1c3a68a16936b26d44dc8a0f0e9e2812875cd8902ca3bca86cc08d011606a282bc08920ae3622856c8fd12261d34487505792f2057473d4979811a3aa240bc817089525d60468ea9011236240b18eea86a70f6c1a9496f8d2e1ada4a0c08b217d241e34b905691eb0a0c47a46bb8d2e1aea476c8ed11a20dbc46548ed86e20e144a04885910a1d9462f808b1c22023475480891b1202c4698853303523bd421a8433032a3bdc485890f0b3a16442cb88ed21b2241a442d0eb1dfa2214856896f1226245c3a0890a92df022c7088efd014225e44ba874112dd43ae0458e11011236241eb875d080e43ac876c0b11a6143ae00b801f06720cdc03e4a099412226a429c88f10a5406e34b901aa19f023404590cea1d3421416b50e78682406a872c53d20d5435e046808b07aa04740d350ad81160f4c856434b858a04ec1a548fb858a0d2a44cc08d01160c0417e81a6910b023404590d68fe3438c39e87d50eb223ec485890f0d820d9434783270cc60fac3f687f1110e1fcc44288990d4e1ba42ce85970baa23b448181c911e1438e1df83c511f61f5448b50e1913a226a86fc08d011614bc0d450dd899e065409f50db861a101a3fbc88f0fed43660f590871205435e1ea84070602069a86ac13f21a740443bc50578b6e415a868c7830fce1ffa867c3df04fe0c440d347d1910e1f42866c0d505ad1f7644e87dca197059473a50c9811a0e5483750c782ca34aa862c1eb0b0542fe1e990bea187156432f4e9b81aa3a6a860c1ad05ad21be34b833f10dd42fe0f482b104fd42f634b85b30d6942ee34b886ea1730f5420350958d1e0c8484a50a78caa1c4a806c3e10c1d20763478667201a1aa4504881ca02b0be480a87ae9b0705b46c147d587ba429a3b8c7710fa90b5e16182d6a16f1a643628732a16b078c84f481b912a206a859c0b11c0942c616583a1065e1a0c1754a09913a22024daca090e9a1d2c4da4a0994121d444de509d86561a3c84e50afa13608123dac8710f6942b620382ff04fd42ae046808b215314a40d450a7811a429616686d106b5428e4438884a14319fc389509f81421f22845c08d059a422a84ec2050d52426e3da8871111142661b1813b1d55425e195868f058619a484ac6a905aa06b63e78882835306a418681ac9d2b05846bc4e739ce6059474a50939d6a0d1477050918d061c4a847c7710fe1423629e85668f3b221c3ce508b87a20d4a844c6970cf2421c17f86b490eb1a5c33e83350d691dce3b988750c7d421e29e8582a10b1fac3e7c8950f9d420e36887368faf1dcc3eb82f8a1031fb43d9c8870f65212644e884890df19dc35a479f90e221ba32bc657062d049e1948205024e1ed4438879ea0ff1b1432f507d82ca3a1283dc2cd0d321b4432f5079811200a400b81db03b20eac1304a13941e284c3a189b89eb3092c7ac4349858a0d2283bc89d10390a16362873485070a0c1858284a0eb41cc06d41f7836e07da839c7fb0f2b21943ca507189b6054a38cc2cd06aa192c18b47158e32190c38a506f859a1b2c1ac506d859a0d4a824c69720d92c6e3408716962f1a5c8244b158d3607bc2a2858088132c6c58b84b5162904de243848b1bfd04be09b8301025d101620482fd080941b619f867b0d712e765ce8bc30e862f12835c6850acd41a63ae83d70e6d419e19e8224a0cb012c81f50638112012404b484f867204d21fac3fd07ea0c5a2cfc7fd0b3e1dbe3b7884e8133022412e804b0131418642a87f990fe1fe282fc30b08014176024817f012d416e19d86ba90431fdc44788208f9309bc17c87c9110e1f6282cc69720af0cfc35d449d8a9e188c5de4497892e191c24e50558c86195424a5053849e0262828c1eb0b09413e19f86b8a09b03dc24c504b86821aea824c3410d71411e04580aaa08b07cc29e8580a08719e435950418c4a40d281fc089013108be043822ea07b22343dc503b881a1de43fa841b0906024c0ad850ca073162421b5037881a116c2a7803b083940d622d854f0bb940ce1978402a0631dfc817c865105940b633f865e8f831dbc3e0502b806200a4814c5c308ad409e2a585eaa04b137432f5023822a04d2810c5c30bd91eee44787baa03f138422b501d8b82099c117501b8cee1ada80cc339080d20064468800a02f0be43e69015913a1f5a805c3e30d8a402a809c2510bd91e164468784a02322343d047a38f46223c3c3500f90b220f43c0500d88e21292805c6990a521d5439b40ed81c603b401950098d3607ac18b500787ba1b441ab47238bf61d2439150058ce2174c7fd5003867204c2800c6990c163ffe0f98586965f3ffc5df8599165d3ffe2c5858f16613ff60f585809ff7162c29c85549ff30c6c161837305a93fde08a84ac9feb088410883169fe7019c2174ff186360d7c1f54fef8a7215c20e3c1bb038e00ca352c68f0d49290e18d83251485) (ReplayFast.packedGroup 6 0x46061ee86d10e75430e2af90c2a2ff14f42c0517d80c20c5a23bc477095945ee3d3844aa2f313340a15177898e13ca8bac42722e7106c8b8c8010fe945be0db8288a2db15842f6516b8a3220e440351698d021c4a8b3c04b049e02528a8c04122a145960608161027d0d5e36a8356a2c70c5c8b0c117023600ca8afc0c1027d4576342849aa2b7117c36f86270bc545663fa84cd0ed5455e22f86df0c4e177a8aac7bb010616fc132880d002208ba8a7d14f045d454e89c807ca2a3177483090f0a29f1f0c40b4975837225d2421c843109545362638816a297121c20d5149836e00ca8a3c4cd028144de0b5803d012543c62468420a1bb219c2ff5095a022133484a813ea1ab40442668143212b003c3b550838ad610a283ec42920a717fc826c867101140ee023821500f9407606281529fe309e48234fef9fea0af24bac55b0ae61522452c237057d227600580a4912b083c10f831691270194054488f88ba40ea2cfc40d0b3d223601e90d4910f091c6d0487f8cd2425240ec4b510391c8e1e2872290fb172c841487b810a437243cc69312e921de0ae907c90e31a2482648658112414a116c087045908ce043823290bb1a4c7f745718d2615c220dc40d083508d604382348463021c118483f810e407220fc40d083d108620684208833103420c441d881a10721a6c2c50699129634a84a48d4f1a3c35346a98d1e1aa2390c6910e411c7e348871e827b021409e4143810a050a0a0c0850281109620784248853103c214413f810a04fa16ac2c305a90b6616182d8814b020c0524427881e109a3f9c3bf1fe1024e04080928fcf0b3487847b78fe61eda3c7c7f30f1d0be644382f88f871f9c3e147ab8fce1eaa3cbc7e70f2d1e263f38788901b223c4064013911e004a269c83f09a5211643888448f1b21c43c64843912a21da41ec895112520ce44a88428fbf22543ef47c5913a1f12413c83d11491f9641e87e4904b2194412476d90fe1db2411c87f1045201643f880488eb223423a476b911a1daa3b4c88d0ed12066446885c902b2234419463f90fa18fa409c87b0c7d204643c863e89a7209c2694475903211d2225c8130895203e408844a901b203c22547d9902a112a3b5c80d08950be63ec82f880271dac009476d8eda004a3b4c7690025439e206854f0076431622d9136a17b1a5c873489b879a226a844c69b2189242e23e890a850b1a641425087867e42f22d2c5a5211141c634d9086a0d31a64834505b811a41c2821c6972085414634b905aa09f1a5c82750458d3641127ffc69b20a10556046815482a302340a84157811a055a0acc08d02b110be209842e815f022c0574ff388263fca399c6990e65290e1938a4286b70b341ad4359859a0d6239dc6990e751cd634c873482a702340a94481882a120204dc0890135025604480948d731a5c35c46b58d2e1ad2359c6970d651ce634c8738819b0b4406642eb85960baa2c1c69b0b053ff634d8ffe8b0f1a6c2c3457f8d3615fa7fcc6731ff13fde34d8ffc8b031a6c2c045858d3616122a4c4170a9102a604580a8812f022404b49bd8d3a3fda255c69d095512ce34e84b2895b1a7425644b18d3a12c2328c6511379438e1e190e2a28b180428d886390c620e64328838a1ab02040ae80c121aa024a3bac7f70ee9450e38e8bc4a25f136489751418946112c213880f111e200a89fc271062d219e41e8866a27b1c74300513b84f2183a89cc05d00be0c5a89bc41d220b41842ee47778fce1dda807c44305324412221c443087e403a0efc21b062d075e0ef801b03ad02ae045806304f602aa89ac67f0e2d44ce23c84e6a263066418b512f89ae197a896c339065e0402895c7c10f511f6e17c87f30fb544a613081dea20f022c270819f220d449e6c591259e0a05947554da1849236823bdc88f0ef5448e20a84569f5f3ea436f8fae9b4308f46d04a0f811a283a803c2cd200d20b641688650ff5441e8838152a2431b3c39b50fd8dce177a3dcd0fd0f71447e02d804500f94476395827d0c21446e19c910302590d5e16683db06ad4436886816f02ce35e2886cd9302c63aca21cc441087e10e4373910ca0971a5c8255119859a0d5a88bc3451dc90d561668354a22b197c87c841708ad444e37086e71e8512be34e84ae909b221c42647cb8fce1f2a888c4770cbd443e10c812b00f9443682b85dea2171ac43b3487790ee18fa882c443087e4412884c02303b1441e01080a8a0bb022482e5105870e050480887e0a2070c341ff51018222213a87fc1e905011e4e43f87928f431e8487ec88d0fe943ee02d9046a1f3172c2e4865e815b022c056500fa01e0d143df87a7028143de0ed82df062d43d60178456a1e71ca430850f18d960d52877c4170cbd43b619c83fea01f110c220900ea1bf0f8414050ada07a21423f1c857070e21943f147838fce1e0a841c7250c21415e42b902f09ed403e1a28230942f023406290709427022c02d80a8941f0314270815293831a7434c852c937b0c1c32d85808b3f167c20e47a790ca1e9a379c6f30dfe197a4dcc917105d264616882cf006525e680785de90b320f442c85de92eb07947f74917907a2162489c33d0269242e08c84ac91fb1a641ee90828e6f1a6439b48f5867e089244dc6bf0d221d042fd871e8fe30b2c077833305d51ade0468353859a)) (q (ReplayFast.packedGroup 6 0x111e021903e888b1b8c1c3400f888a003c22392ff068a1ea4980c7c104654bfe1a2816702854bf617181d4a5f705cc50752f9841606dc0ea52f78aca157432f51458152411c0c8826322894bd619082d883fb0ca403781fca1eb0234272835121e948a62df9228a5e7170c26a912108ad4bc6172865ea5df02142df8241068a112c3ec87a70f82050c0069076a5db014c251916b084d4bae808903d028208b40c89236a5d3117401f841a836706cc42e442980a610a2973c41b105a13c2972c3d305014b8e48b85d8a5c3047425652df8ac217ca253c4e1094e4b760658480a5b720ac96cc7f90831434e8698140a3830fdc10982be80cf019c8e052d7833e056296ac1691e154b4e016801b02014b460ff92cfa1361aa2966c1ff24920b62965c59b21394b262098456a58f0ce420152c5822a12ba961c30d05fa04d2419c833110543d687a8156a39300548e452c1809a040401681daa57f472403e520b808a482c03e528f88d24a3a95ec70d0e16159a59fc5050d021c3a54dc52907c61ce207ac1830129039e07a80e700650dfe1bc837f06da2dfa54bcb3f16822a5c1af8a9a96832cfc1b1836916814aee128925c9b67434c0494b47895a10ba59fca99167e0dd45a34dad847e09147ac8f5e9b3f3d646d682411b3d36c66d98db0969b4aec5aa8b4306be2d3295dd2bb168e0dac5a052bb86ca0ddc59f4f5984863d6295cc10d1039178e089810f0065176e2ed843d0bc52c162e88b04a56f434404952b58f02024a959c559225d4ac62bc842e9473045c0194a3580aa11a40524a33947228d42e88a32a55f11442f552078cd2481a956d0a310d94aae2ca8ae2a5531144953c69b0d321832952c04d01f54a8e2d586b8a543169c838522f809a03fc07e82cb245d36ce6da84a31b654a7e0cf8a12a42f021c90b529d80aa10a294dd02f09f547560cf91d5004a02a294cc04304ad4a5e0ab924702a54a5640a87f4a5271e0c434497988c625e4049529189464a3e02a8426a51b1b9c27c5165899a4592945c48922ed4a2641684f8a50f0d1440b87c304614a163bc8092a507121c940c41b105a13ca93fc2ff02650b7609582dd01f541de2df8232a09f014c2134811807646223cdc7b510211e6602d8ff08c6f16dc82744a58d8a1494834412582160c7c09287990f3641dc3e784a50c6e0b5a93ec4e102a949ee019899103da0c5a840d08107dd1b1e36386c908ad49e61a08134a4ef0f3438f52758b1a2172939c01500460772938c267046149be36287550e1d49b633486a8a4d70e7c201526980ca411a933c6bf0e3d499678a86df1e35498e7a68f510dbe3cf2930c06f1a65497e34187f0a4bb170c2f7525b8d8a1cda26ac4d508ad48d62079234a4b31ca4309525787c61cea92ac481234d494e3b584f924a316ec36c85eea49f1dac926c8510bbd21960258864836706cc0f3822ea497170c2f551bf8b8646fc22b52498f6a1f4a8ffd1ff2039490e0ff92430aa9491e1ed87e6a48b11442f6524390661ec2920c06107e948fe024817f012948f60b8901ca4771a5c2dc51a78be617b436391a6a47319642e6523784c602b291ad0830b7a486a8cad19521f14316206854f0c4a4312919c4e1035d48c62e18610941f067c507522f81860c5a86ed0dd0fb148b61aa86d308ad48ae1339226a453189487351198d964462913c0850b7e205c3d587c3027d410611e9040a337119c8cd5225a2e21072911d13f2443068c054520b8042040209fd20b027d487e2df876aa43b41541aa521b900a203a90cc04902e2025a90bc5bf101948562df823d045d484e13292118b7e08ba907c6850cbd48360219208a4170034117520982f2025a903c3210d4d1ee63dc841ca40b116c20d5203902a20a2900c6d107ba1cd28ffc3db02ad460e020918284af095c81f51fd904a201a8eac19f09c202a40568457004209d48ea8158a3f720143d251f380b644fc44a91f2a3f340f444751f78f06024a8fac31723e704ac88f51f1823a12c2410c41b104212fa820c5bf208147be26791ed88d61daa8f0c05b23c2479289fc0a9227e411a8f5c33305d520c68d580928f2f1e5c41851e984f609f418b51e7892246a28f2c05b2075478e0d181a5062d47860549047025604a489fc3df227d477e23e84aea3bb098c82351db82ea47660628156a3af115c0ab91d58da60d528e9c1c30065474617e81aaa39f01840318316a107119c8415131833a44c28e6c157033a1f9a8e5c3dd0da20d528e4c02303b5471e3d78204a38b104c81451c382520c5a8e0c069062d46fe20b918ea37b1c1c249850ca377170c80fc08d203d46e61998134a36f010c04b51b584ba026a3c9c7930f49465e33e9196a367065444651b1894646b28d7c0fb0d1203f28d6c4670ad610928d5d0d1083946a62e391a78b8a197a8a1c6a3228546962f784570db2131427c51a38182057443d40dd83aa07642b282ea817f00b405f81d505a603728d0c8051055467e2518426a33b1a0c2f851938116170c2b09192a337170440651998a9610728cbc33512dd46560638480820b00b40ec40ff820a006407f519392ea463a8c8c4e30cbd212e42588330aa9463e2f591238e0e1bd489791230cbd46361ec87e6a2bf05748af518b8b86404a8c1c45923054626245841aa30f002c21451858e0217aa8c1c48d0835) (q (ReplayFast.packedGroup 6 0xca4e3c4ff08ad26be22b8999882a43ba4c1c17909b6022404b8019003a416c0ce91d692d319ec359494b881e131c232876a9283183c30983e30b9614a439b49298e3618321abc14f06ad240e26391ec91bb0e648c641ad872606b490348d1818a0542034c41300d2452245ac465233d182630484568dd319ac36085d10dd1221633982d690bb0234044883da21a449a3f5c68901ee47aa391c0ef26711bae0f385f910b91a46332859b0c6f0cac35345318bea1c7a173c67b0c6d027e331859d0d4d01fe0f181fe804f19bc16b401f80fe007c4f6802708aa1d7c2f54027803e27b403f84550052005c8cb85eb20360cfc0ed401f80fe11542f5801f05ce02348378999011627a44a080271dfa1d8c3aa89af13ea0c9c1df86c307de1fa487093510e3e25a42fa8282804f1cf43a88405135d007e173807f08aa027c00f89ed004e27a42f58941074a3bf43a889ae804f1154013401f80fe115400f80278e0617aa00fc07f08aa17ac8cb8983013e0b9c00b801f004e0ebc1d2901b217a27a446e80fb135e0cfc45a807d05520344494806f1a4d0b9e03f845505ce17b21c9c66905a90b9e128807e84571d8419d901a813f01fc22a85ec80ff0e4c145809f00fe260c17389af063608ac156853112d227a448183c121b242ac28789f50d221d2499d87228a63022c156896901420934709935b06ee26649a089f08727027c9a4807f05ce26bc046808b1d5238441c9890321c6065484285331de90e4e86c90cf0a6625a41e0908485cf01fc014801703ba01fc17382b3074a4d2444242e7811208ac1598260845700a400b81dc80ff022c198807f135e42fc115896913320b9c0e2935d1296240c11383d508061d8c4f489f10baa0dbc7b242e78456266404590bf12d202241ce83a1073e252c4f888dd0122089c6d485d513d101fe03f81c5129501fe17388dd0a6201fc04493450122362410a82e3025e344c6b4812111690b9e298835d00fe0ea41c983ad129626644f893450dd60b9c07780f9116a271c25d89ed0b6e2342375c6c1077e0234044818709d223ec45a832507d21fac41e89e90baa1d3c37548fb80f604ba35bc0ef026114c60e2894b0d6e14c244cc0ef03091ade1bd836113e243244cc45318112362c78581fd84863b5a04fc08d011224a49ab81fd135e0a8c19186b71206438c44c901513e214c404f80cf030a23741be8d8b02ba3aaa298c35d07220ea41f4899911ba1fa4360813b0fba23ea04fd35703fa26bc80a89f10a6227544cc809f0579275604689d506ca3aac73e813b01de237280ac08d26820eac4cc89d524be426446e46b7a6ae00a400b81fd135e1adc0ed48998052005c0ed46b7a1b2143c494832305461adc1ae83ab072227c44cc83bf07d21fa4870934f215627d235bc89921b2023404486b713322754088813101de23741b18d8b0a5e44924eac929011a005c00f88b500fa01bc9308d2b068a34ba0fec929011a022401480170116076c1ce822b04c2266414582af058a25a40f183c726ba240c86b83d5034e275408381110d2a22d4194901503f94d76115899901424d6e046808b26b3383c70983451c094d5e014801703b14d5610a81d8a6a719dc359453192520a8c29853518bf61d243619276813f023404f534f8e864d3635f8720a6970f641ad5085811200a400b898306364d2c0ee826106ba0fa484282d4a697198433489ed067e25ba9a4c9e912830a6c15482a7128141e61ec86108a6302241308029002e076c83c83a90a6223729a3c029002e465c82c81daa68b0a3c14f829d128325a44d7894112514d0e0b29226a68302341cc906ea67f1fa4870871ea67b40f48088231045a11240068142a677228c99ad08f07dd01fe044807f1b214cce1888288a11719f4468508187aa100a474c323210207fa46ac33505d5234619a86b880ff4cf40588d3901663bc403f801f2075229e75881651e5d1f560b18eb084570e2484540d98e0617ba03fc08d1d6202246c8807f01b20594046808b035214bc797407f81b2044403f80ef011a022c0d481a704560f8c1ea88e511d223543a185331e71036699d807f011236443ea816301b11f5699d807f01de022c46293370a5e14cc7978f390456239437180d884573b7403f80ef219223441a280d985c63c0a04fc3d920d901fe99a93330666047c169845300fe022c098811502224cec76e933d1d0600f4060815d01b2229c46287910f2a4cdc04f877f0a5a14bc3b487d51e5e2344230822b226d4cf60458e18a67702347585335a66a4ce6046808903094cd61cf83ad011a02240979335030d4cde70c81951e614cd629a843510ea26d479c533381123642998c70d0bdd4cbe121932d88c6024a995c7f9101d4ca6209841525891e8e0ca887b0f4628d2895c4cd068a4bfc8959270a64f0c441405325920e412c03e532387461012990c04705b608640ea531f83064c4a98ec70b0cbd086e16d821b03a94c4e0259312a637012c98cc259207d4c5e0258096a5d713341a292ff001a4baa30ac44f0c294c560ce80c523ad4c4e12c8094888b0f9c22252718b8249c28eec04f23b94c460c880aca61f015484150d5810a0d142e090d4a61b122425f530b889e00ca984c27924d13eb67b68dc7047e3eb2884c0152211414e233905308514c1e2ff93058f8621a2981c53d0afd) (ReplayFast.packedGroup 6 0x31bc2588c6b094625248eb42dd843201f206fc2c101be316405b8c7517be2fac87d826305d90b0616e870d09d2173c22e803f185a02dc5ef8bd7142643ec1318bd318860b04176c7a518a50b061ef80b717be2f2c1ae82f305da18ec31c82c10586056c048815d18660b8c1dd929d16861bb444b879d024628b419c91c297a7284c0cf90ab18fa120c29a8c9b18de1a8c20d87fb104a12f425192608f4b0b14163845d007e2f4a16ec45d007e30dc2a58c2d18ea0b7462190d90f4a1fe420e42dd816e2f7c87d826314260f7c16282c708ba00fc0cc8ca100b62f2c04582c302b602440b58c33018a011416e927b05c624fa61bc45d007e30b463a8c37188643643d287f9233d30de05b8bdf21f6098c50983df058a0b1c22e803f033230dc650cc5317a708ec5e9822c986f016c5e5808b0582056c0b58c33018a011416e927b062e00c40f481d8985b037c62c4beb82de31825ecc0c502e60134171810297af32846414b8989ca46425c2c08b142e05d498a4b4b8d46130a06fc01301be30925a4c01d006207523b6c2db03ad046e062815881bf0b045eb80df16920ae415d833705920b04163803f081a0204056904707aa046c0278063062e1db45c48c9296930b045eb845d007e098c5f5827504c6037c1608bd7170a17cc3f382c508ba00fc6498c8318a631845ec823f169218742cb8c9b0ebe2d2a06fc2c101be0ae415d833707e62f2c823820922f9037e1608bd708ba00fc13180df17d7152c5ecc2c5058e324c62985c10f7208d206fc5f301be0afc1d081d681bf09d413882c117ae2e1406f85ed0b8a3fdc109843700ca224c5e7842e97af09e42e1913b1fe2184415c82bb015a046c1f1833720112f3e34e811d062d2f361d9814707752f0634d923a970b2e1415c82bb015a0f541608bcb1fea046c8234b898f7a2f345f58bce970b0b045c280df04c60b2416282c7007e10340408c5317be324c2e0823508621ef463580530ed92e1613c85c3254e3fc430882b9015a046c1f18ff481bf004c16282c708ba00fc06f8b85192630b42e0821505720afc13182350f7a1fe41e9841d0512152c0f690d6970b004c06f82c9058a0b1c161845d007e1034040925d2042152c20e87fd0fea1f043b4804f185a085481d82b9057e098c13b8763045a4b1c048838f07420e9c55f4b8388d644f206fc0df00b6411c05483df170a14d48f28215258e0afa5c0c56b0c3a1c745e040df80b6411c138826301520f7c21a8b850f320b14163845d007e10cc5eb858501be170411a87bd0ff210742a585ed0be6171c3f3900b17021a0c3898763042a0afa5c0c2c505862e245c185f7170128e602d808b112a01e451c40df85822f3465880df23c230da5e9c7c125692f463f3888e970b10d422e803f170a1e6402d82c5058e1c342f985ef0a9616ec8238263086614bc20e87fd0fea1f044008235197e32e46548cad236232d25c2c43500b60b0416282c30152411c1ef91e5042a044415f83fb07ee414429b913f02624a7c3258bd317a22f64171835b0d462e12620c3f7057d2f5e3cc82c117ae341c06f91e118814c06094911ea5ff044409852ed85c6075a86ac16721a9455611e9154a2a3117c8a85095810a4252895c23922552d0623292ec86ff0dfc5a051b3899e46ca8cdc087233527a622c89e8835b0c840d652f9899a4bfa97ad043268d027e3a5809e801f0044007529188d24a42935c03b229548a611e92289b5b0d746d64f5984923d6216ec04505b94636197926a88eb09448b64411882211d2878c04121e121fe161887e8a8f151c8c652a387aa4b1a375c58b0dd50e4e1908392a53b011c97c526d88d24a728bcc66925e9452633d92a2a26f0c84936512788c244da43cc58f10f1441622d91050839421e3af90bc92eb17244ba490b8d3a242a662c679210d004e0098cc504aa02c45ef8013224e31d438684350bde49742dd8c930a6a10cc6418c9b18a631ac30e856b08de0b14163826b260e08d2009c013198b02cc62c4013a29209440094beb8b82312a009ccc517d6498401f845d081a020c16482c5058e01543b4876d00261fd43de880322f2324c8418cb9047e09ac1165179a332408266dc7810b824c0266cd1970b7133160588ca1886a2f7a625c2c5058e08fc1194beb816633141288ca1224e336c99c8c4b09b6023401f845d081a020c16482c5058e45e466c91c51926170413582350f7a1db4028843317d545e6206808305920b1c02a876d0f7a45e42a59340a2f30b1416385ed204216ec8bc8c92a68b04440d75341881a020c16482c700aa1da43fa841ca6734bf4893803f081a020c16482c718ea4ce463580550eda1e9443d852f18f94ce6058843317bd4bf60b18c60a4bf1c348555127881a00fc04182c9058e497c3fa876900a22f7c92f91270fe949862198c6a8a33131c28c525f807e11748cfc41b090e31ba8c6c6d30b9945e61358234a29302c45ef5127886600fc206808305920b1c89340df807e05ac8c1907301bd449e3b4805518d543660b290d8a1df121c97450e38d0e159a86cc2c9058a45e2806d00d0c19435e0239354a193013497e40df85920b0c24680de942f05d450b50ab89b605ec286509984be40fa842c5c30c1d405650990fb1a4f0f7c14049f58ac207624f8c34112dd27b623590dc93d3121c8bb49d581ca)))) (q (q (ReplayFast.packedGroup 6 0x434487854038f4a2142a00c46d0ed503863fd879501c1112e22591a3a05e13e28bdc081099e45ec8d153ff8c4640d28acc263146912a68ac918280cf019c254842e8d5312ec35453fd8b7a18642ec53fb8b7a185c2ec45db8c461b842ed476981821da29fcc6990c254fde1ca8156a7eb00b400d810298d700fc22e8c6aa7e7465c0ed538b8c324e2a9a0c61926814bb612692eca3ef1ffc0ad91f6a1cf16f430b90e6a7e3128c28c44ed81021ff43fa87ff122e1dac3c185e109da024a9f7c80125214ade01f845d21de05bc95b53eda2e248129d2c7f927494cf61a28163267a4a129f5c5630ab6197a9cfc03f08ba1ffc3c180930fea020420685bd273e13b49d553e99d06121c74253e79d1e2e0c74351ed85c647b291dc17524754f8e9f19046a357024c2a591aaa7cb114424090f8a7c7098c90853e1868644f29efc34526794f760ba8a0ea7b7058c78553d98b7a185c81a53d788ba00fc2a7841ca51b1234263928ca71f030c9c753d588ca225a9b7c26326dd4f4e20b81b900654f461658100a79f07cc2c253cd8b7e1782504ca090e3d4f2e197831693db021426789eca79349a40f991daa78f121c944939ca7874e7426693c2a31301048c453c58242058406d53c3a73e1fd29e0c34524e14efe30d85bd2306418495a53bd8b7a43729ddc121104113ce8c1882d099a12340b084f2a7730b7c07f53b78ad627ea9dac4cf2767203442f521f810e487a9d8c6e702ce13da3abc75705094ebe485842ea75b0f4c20053ab88b610749d4d0610bc14e9e02988b4a74b120c90253a38b7a240a9d0c191142d4e7e2de84670ed54e7622c926aa737091c373924e90270f5c39c44d389a6204a975c16725d54a6e94d87faa7331b4c1ac539783ca212a9cac48d09163cba9c9cf3d23063a229c8cf2f0dce3c0a51cca3924d62044742538f818a06aa811c90b020603f419990228bbf16fc11e85de8f4b021c3d2538d890e34e29b2c04b26c91f8e1f387e2a71716f42ef487d90fa197a9c4c03103b51abe35785b8a70f040c01681dca3b305c48ec484b8a72212c2b853858e2e1d9a9c1c2a7136d41063129040a703067c449534f82564d3a9bfc7f5000a48129bec4a313bd4dee25c89dea64f0c34993537987aa0e8c1ff5377853a167a9bac6590acd4dce2b58edaa6e30ddc0d6536f836248429b6d09b0d4d4dae16582cf03b54d9612c9364a6d3200445a48218082122c41053678ad6474a9b2c17d01294d8e16582cf0c92196c2b381daa6c3011409480c301f94d7e18581aaa6bb0864105831690871534421535b8926197a98ac17302ad443e0d1910f26294d5e00588b4a6ab044418b534f85be4a929a4c8012105052e08b814aa68f210c0d950418a9e16fc11e9041000a44129a0c5bd22094ce6266816725dd4c5698081aaa15b3ccc2438f3ca08341048569214a5fb0f6414041a3808e016c0d192fca21f011c02d910f2261474e2e091d2a443011c10c9220a60f00b40ea52fda21e0c5a95ac24721f90b060cf82c102b1493e2de861b249d1f8e12386270dc21f8c2ef526180964822064c1110192416a0efc20d03bd48ee26d850c8aef15dc0fb522185be07528f7c71d174147b606281732549225e0428896a3bb138408d51db9126349c93451d384ce17fa8e6c3d507fd052e1ed814b0355467e0bb8094a3230d0c1dc4b8589b62e1289ec4db23b54496045805b008e2642886c05b00ca10da86cc275015a0f5415d487790ee43640b58eb2a1b321dc738504f83a6474a813c1d721620afa082c01902093fde16582cf03b936ce10982df03ad34b67fe84310b01341e7708ee723de3a9a66dc2c902ae032c8d44cbf811e44348924cb9831e046c0c54cb588ba00fc0b28cad2062024a658c061244132b6266816509ed32a622885ee9943018c89f4c9b84ea02b263ec69b0d3a31d6032842e98df31bc0b7816b1cf931be78281691d0931ae0b4848b1887024c61bd0d1083530ce22e803f02c60d1466d8092985b13342638d2c8f43460c3d0916497d7095438685f297af349469d8bd3a30643448934a399d06460c79742239e7a05ac744421f843e49a413a82711126104c02d808b008a4c0488f8991025647cc5e7869b085d087e03c821f044649a413a82711126104c3cc805b011626445e7842f0d362c5451c4bd19d0605a47814bcb84aa4cc25a1c467209d28b606291cd2039225e267876a8f4b131c2e091ec8edb014c84146ed84261db2176c2cb059a0ee2164c2d1059a055a163c11702224a9206fc0a9033244fa009c01301be3092116c7af0f8a09ba06fc0df046e0bb43d280b70dda314c01f845d0102103416382c50592225c049815b18c22f7c97e8169142643ec6218c3304c60f7c26d80c5045a055c81e8bd0912f1e043bc87c10ed2477411647a581be094462c463b8b76409a176c63b016e31d45ef90fb04c61bb45f582ec8ddb096c06f463b8c76037c11b82c9058a0b1c22e803f081a020463a8beb01261e043bc87c10ed2013c8238263045a314a31dc0df04aa316231cc19f01510bce1548aa281bf004c06f8c248583008405440df85820b24162845d007e30b405b8c6117be0914509819101be310c97e8db30279037e61680b717be43ec1318a130582318412280df011606640cf82ed18fa136c1ef8c6102b605a461980c50866) (ReplayFast.packedGroup 6 0x4a4469e4bc184c61f6469785bf178209343dc4bc184c634bc01f80811a66058c695913d09b60d0c1ec87e723f208c23dcc03f08ba1ee25a1cd25091634e2519c2431a5e1f663ec90370ffa245c5198b43007e11743ff878301261f041db926920710ede0ad940d0a9e098c13c8bc10b7e40d49d582310c461b641a183711eae0edc7864b43846e090c1258b431782411c031806118aa315c76b91c121b20c5a5e0c2791dcd2d0e1258243046e40dc3fa880108ba0204206876d168649a476d4b438b7a17d41388c5518ae3b5c76d8893238244c48f18d06946740dc3ff87830ffa245c2a7803f0162383c12185bf265e40d49d5815b0c461b6471285351c362f4c0b78df51c260b8c12694188fb302c43ec8e1f10323224642803f08ba0204206826304f209c413a8ee31e9e090c2df8a331e7a2f4c7448b430a9610749d587f5273e1b9c4818f271e123d14449824d2382478a5a1c2431e9e32246428bc11e4e119c5a18213062e018465880a901be3d140c893431d6d2d0e64490f725da02a45a18f08978301347a78c89190a224c5a18f09049a0b8ca0481dd062e2f3c58a8ff296874cf49428eb7033e3d12519cee30b7e090c13c8f4f04c6117421b853511263d442978a9b0c323d1438e8b8316e2217c126885327163c2240cd269086d1f6601f845d081a4dbc04593b5042e10c43ec8819015a411c15c82bd00420054011802500c6018412683d51472152c0e8841d0ffe1e0c049815b168614bca184819842e103422e936f276a00fc13182791dce16fc40c8f4117a63a34519854b083a4eac3fe86e70f823c34908824d03624322519c279081a11749da8f4117a628cc746481984f23cac01f845d0a6a14bc79b8f49274e128c40193bb0fee3a3420e854b19b11f6610b840d08ba4dbc9da803f0fb22064056904705720af401080150046018c030824d07aa28e42a581d1083a1ffc3c1809302b62d0e637910101f528e65e0941e90331f642de85f526de103422e93b5086200fc40c8a330a9610749a087f50ffe20043c1809328564e7c5a18f2f1e86128c8ea4819a6de1f64206845d276a10c401f942d147220643fa939f268220047978f43274e47562998f3a9467085c5e0827504e200fc22e808f25da43dc0548a330a6e47541808111033232fc0c58093245e4e943be51d5842e2f04138827521ee02a4026936b011644fc0d586b1018a16e49e98ffc946714cc5194819842e103422e936f276a00fc40c4a339962085c5e0827504e2022c01f845d011e013497690f726d6475465f818b015244fc049852305be1df49c493a50205206651c812f0ffe28cc3c1824d18de024a3ecd36f081a11749da8431042e50d42a58bc10fb202b482382bd002a008c03194208fb34dbc206845d276a10c4a1a854b0a5e14d42fa82170116023c1318cd9025e28cc12687d9098a4b040548819060206640c293f2a5830054011802525811f6629794330a6a16f401f845d010210343b5880f0fb21de43fa880510ce024c902942917a2122c30c93e6a867119c2358f24a7e72c142dc8ffd082e150c22b4b05a03625bc33d850c9467152c8138a3300de2c145814819a6de029c13a827104c6103422e93b5286a152c29785350b7a17d4045803f010206ac26d93f302b605ec2848093111e1e044008819122e50a430c938b17063c1a9f9c21717820b2418b940927e6006400e91d6a7e74e249e991d71ffa00c49f985b8a71300b401792c183b6115c8cb85b90a863ff266cc27504e2085c5e0808b009a43dc05493890a0e05d40d580c302224f4c9608ffd19b143de026936b0046018487b5389842e01349b592ed04ea2f0404580a7286644fc0d582df09b603149c491d6a86b00fc22e841d26821fd44009428a867013410b830101860b1c9e982e3232e3ff420185b903a20afaa18c2b9057a0f540d584db08ae055c369838b06a950be1fb82bca85b3a045e98f22a857056c0408f23120605947928a0f1d5d50a629a8f2d0a5e2d0ca13cf3909463d2a9dac081046e090c12590d9042e0ae415f826304f209c462b8ed718aa3b9c8e083fb0b7a0c5c77480611962186406f8ee1276a3a9a9b7c0b108ba4dbc6fa942917a6386c2188e17284a200c3fb9426a85302c4a115427a31238629b7c0b1007e1174a1184311c2e085c9b780930ef21df440087f9284a386c8778e18a84b14bc70c93a71c394dbea1387fd0f8250947118e0f0b7e4dbc7078e1302de058c70d8e05142e44f41a183db23960d5411886d304c61842a12d4270ffa1f0448b8e0f284a4dbe126941326de4322a12c45d1c2605bc9c59424a84f00fc22e841d240a152c24192ed1c2605bc0b18e1b1c0a491e50b913d248e48eaa12ce250a6a386aa11c2431c1d508603083d5283f076c9e5c2cb2795507626d821703ae04140ab8389057d506e02682e325da432401681b920d6040aa0cc3fb0775505e126817b020a416aa0ac8010ef11ee686492ed0362152c3dc9210876f09341fd83b6a827093415c4721a1c21c82a08cd3318d634e22bbc0630aed503e3af9196a3331fdc8cc53858c82192c34c9384a687131c9a1540d8b7a153c30b9104a50b1e940b79284a76b11ac9da8b82a817133c0b192eea7171b849c55409849a1bb28fbd1f708394b4619592d0a80f16bc15e54058fee4622868c45d224e)) (q (ReplayFast.packedGroup 6 0x117401f8e17218e38742a59225274d431e2188e17184e30ac22e803f17d6384c8638e230b8650942f5880309fe1dec8df8093011a058c70250c79c1e117420684311c2e119c29a852f1c4a38749d384a30e3a200c403919b1072133c28e93a11c0940d62f58c9588a2143263ccc4b086a028c7a64c4b814607f42edc0a31c410ede1db823f0bb63b8a5c2d0d7204245ba421c54b2315176e21a83b7047e176c70746e5a2e24a4215bc0c5204249142f993150e060d3c1c782b705120bfc37243b7876e210c21a8f0890870edc69980b11c251b9681085f30512406c0f985b8876f0edc10a8045086a08dc6428c8905720afc1f983f722a604a418b81ed21910ede1db8e1f09a702c469f43b7876e134a2edc0b11a5d134e2ed84d28dbb3cfc0b28eb88bb7028c0fe44d3814638841dbc217076d1286922925488e704a48a943b78ac24bb21a3c6ef0cbd07f60588d40836b193c24a411b89221432064d0c71a75028e05183b721f609d4509879903fa032401f91e50222046ca068c99192a3c3479b91f32681046e1db80a3142607f45c291e5022243ec13a80c91e1232146448f3323e631ac74440a3876e046c06481fd0a9e00fc22e841d0ffa245c3ff878301260d1c21987f510021f04206808108e605bc0b191f90b7e312c9d586e10dba1b941b89077046206d4051876b0bb63c8c63c8f2f251e4a4425084d28bb714d42978f2d1e724a447a54473823603241db81fd0a9e00fc22e841d0ffa245c3ff878301260d1c3fa8801081a40d476b8f0308d216fc94884ed1e0e14bc78243479c2605bc70d85350bb6389208dc1fd170a03247848e1f268e2e141db84331e4e11a410a8c83190e032478481fd08ba00fc20680811dc616fc9b780930f021de43be87c10fca1e14400876b0ff249b494784c5083611cc08d826304d60af41f28347083a19c40d9c84303650d1e36e8347070d046e22e803f04624cf451a83431d6e064408d536f9e1200fc040816f02c63cf475b84db227a285c1ed87e70a5e223c79993ef1e8907f6064824b03f94d1e7448c6b1e654d0e51982b9057e0f4c1fa92c6a68331ac74652ef98d638628fbd1f702054b068cb896f0cf2076a8eac3170f720af48d5c3d70c2140d62198f008f7309cc3dc42db85a24f42064c5cf05b62e141db82150dda093406491e5142604443b4d1c102611bb6126845d007e506c976810f82b646aa064c03f08ba0b6c376841d0ffe1e0c0498b850b9e0edc12687fd122e08540ad941b25820afc1fd876902ba2f4c1f991c108661fd440080471466475408785bf206a188c75e8c9f1e86454c06481308ed33a2473c8e8f0b7e4ffa376d2c1170a09341db8215008e0b6c22e803f081a02042a5854f0dda44240ec92ed00fa06c47448433026204445e98f271e663cf402a9189282e1fd43b48eb6a5832e1412683b7042a0b6c22e803f1c3e153c20e87fd122e383c2df90350c460afc1fd8e24a3f33b6c76e8edf00aa22d42978ee0a3ab088c7938f33252246462978f4498ab05cc80e449d8d4612725e0c5351dd12e1621a83b690330fec15f42db876e173c11b881923ca43ec509843504ea044416d8b43808e085451992ed219247842a0857485b704c499082db07ee1bb42a085670c8619fc5e6835b076528e618a8303026128ce16582cf03a920661218237076e117401f88190a9e10743fa8801021f173c2c48433042a011c76d8e0f18aa315c02a90831dce470415c82bf04e609dc1fd83172272454c774810f02523b743118e7909161a8c8258a05093a2eac9e9906a945b141c24b481984860edc21a8ee28fb3122c70c47b984ee0c5a2bac6410acd153603083d51471134602682bf21b24b1c20182df03aa4b4c016850701f5121620e841b0a96120c26843b78fb2117401f84850b12153c20e87fd0ffe245c3e087830a9a34bc121932f076e20622a6c03f08ba12142a7841d0ffe1e0c3fe87c1122e1f642068d1d1466024c0ad8d2f0b7e40d49d586230db2351429a8d3b17ae13b40b780a31a6608c412682e3232112163ec845d081a121469f8217276a34bc2a68d3b17ae1ee469992b71a7115363ec84851a7e34bc2df840d08ba4ed45f08be5086214bc69b8d391a7a11942a68d2518d6462469987f5049a47044008897116a34ac02780de8a9b1f6469f84851a7210c469b852f1a7a128c23285351a8a085c697840d08ba4ed43dc8d330dc2502c69584db02ea285c5c28a2d033212c44f144858fb2121469f44d1809a09341718181270d121651987d9007e117468e8bc101261df43fc9205258200fc22e80930efa1fe490287d916861f6469791f9007e1174049877d0ff210742a685510a9648143bc88010f021f042df8be317be085c20692ed1a6647541358d430aea184c8e58431227a34dc69c8d2b08d249b424292ef09a24d1a2bac5690aea49b469b51d584620d0c8ea51f9807e1174049877d0ff210742a592050f021f042df87d904c608c41a191f925834e3469d51f9842e00fc22e8b4323ab4bb489e8d33267a34aa5e0c7d91a5e085c5e08bd71a7605bc69987b9849a504c13187b897831f6468e821723aa34945e094131a66058c695913d142e0f6c29781af060214d420182bca3ab056c3ec803f08ba05a40ae8d331a560934a0e8d078a9610743fa8801086214bc69b8cd99a72) (q (ReplayFast.packedGroup 6 0x134429b9081253e148c17192ed21922d242a5802d08ae107408185bb0fea056c6238c7b193231b4233909489a3043c11b8215057e43ec0cd8045146609d41388a13221e0fec2ed410f8336011411a90fb04ea09c4509845d007e479410a825114660444095910f057e19043278495021e14cc84082e325da43242a5802d23ed043e22e803f271e14dc0d583fb0ec632a42f9810f0e31121636c8cb48337284c0cd8237135d066e61b82351426028c0cd823110ee479412681990ed108d621a90fb04ea09c450980a30cae08dc63c8045046a08545a18a33197a443a11acc79008a087c32b82370a6a10d487d827504e2098c509845d007e1e6429791e5042a28cc088910f09a206ac2428bcb219244f43fe87f50b7606c41a187c1100208d46608cbb195632dc8d88cae98f3195c11b8a13135f479410a89ae8caf10d487d827504e2284c8538c7923ca0854088812b0dda195c1aa913d1d4714bc0d54c79a14e10d450990fb04ea4794088813118f20934a049321037241ac95e852f215606aa63cc0a308ba00fc63c80930efa1fe4751841aa14f14d421a90fb04ea098c509845d007e14bc61b804523ca08541288a3323c2047c08884d103562f2c24290c917b216ec3fe87fb0362120c3e08825045e32bc65d8b4b198530de50991e5042a09444d7c11120060afa0fec6f50e0e179c4d7419b88ba00fc0fe8093033630da65eccbd047e337a73bc647214d2d1e32e8651168d39ce739816302de39da8d6c4a30849324698091f4991b32346488316a337095440c5159a72a4fa2869c11103551c660cc871902ad431e3fa88012359409e29384ac8df31be498e4c6582b2054c1c68397057d195e325865698af19142e64c4b9a6608fc69747e7a336386a2edcc65047e315a108c23f1c1d046e051811b0422176c6258f3501463c2c22e803f010231ac74584331e523b9402a92b71e7e409c26d913d142e0f6c3f3852f111e4da47a350279e16321475c8fdb81264cf41a287810ef202843e09011046704f40a0800d089208ca751ce8b09163cd2642d3db1d71084608d80bf0b12028c2ed8c4b042a1bb4642821117a63cfa642c4330b12085437680a308ba32147454ea1a466055a0fecea117a63f6a0cdc48b090e3a8a08dc0a30336046c11b80bf014607f42ed8c911d1632348138f3f230612343fd8825008e08548e082bf07e60fec8a98f551e6a42b608f8b4aa04f028c745845d086632167948f3523121fd440092910a5e3d1a0fec1fd1c4131e696a8e8a8a23075c08293f689a7084c1048316823708dc05f85890146176c0588d4108663ca4234811b03373c2c11f8ee48237085479a8c8d1922013422e840d01020b8c0cd811b21924a7479f8eb91dca008c87784cd00fa1fe44078129025616ec2e091d51ea508c6785816f1e7d046e0b9811a8337060408dc215283502fe08d8231215a02fc7448bd31e7902fe81390ad18f208c408d80911d12134c79e93930fea1fec3ca902f017e3c2411f8ee2817f117411b848d10021e146428c89007e10340408215008e10cc8e082bf05723c9c1e9826308d228d4947915324a60644288811f098a13347a280bf1d6e066c1c68158a15b08c408d845d204e42b4744852f1e8a3ccc8c487f510024a442198f26a15b409c11884d2a04f387c118c4350461352e18882ff02612f5e11f8edc876f49ec0f88316846308c42b0811b0462352c05883b7204e2f5a372c6e52311409e5f594111a490ede118811b076d352e2b08df5076e2f4c70d8df5076e2fac9778e12876f08dc1db4895847e352a1dbc2170ac2409c96f42b785fe4dba118c435189508460518e8a8237117401f840d076e31e410882b7270e08c42a5841d0fea1ffc3c287830126056c08d8f3d02de05947848eb704aa0314771819b1e8a1e947a7925d0e0614da0cdcc89190a13840a984330322066c0d08f27112a456208dcc89190a14bc08d8f0902c63adc89e8a1707b606bc02e8129207508c622e803f218e3cf411890ad083508c6771845d007e1ff43ff87c10f06024c0b781651e123adc12a80c5248a40842f693151e9e16ec1a1826b0461431e2978beb218e117401f8ee31e8a3c2475b8195099e058c1a290d3012510fe1a2843ea70f0adc26982109a0f4b2421b42b7886a0ada66cc5f30bda408415f82b90b8a08ac7fe85b8856f31e410883b708ba00fc9c38d07056e152c20e87f50ffe1e1440087830126056c2188d371a7605940b78d2b1a66031412a8cd909c2054c2da819122b3456415c42b788ba00fc69c8d3b21de4adc3ff8d330f06095404981651a56085c15b4d0784224e1c22e803f1a0e0edc63c8211270e117401f8beb218e10c42978d371a5634e46998d3d02c64a44a0a8092a70f02c4108536f85fa0a229a3c4871a754d0633b8712a4d7469c06384a084230844220c4351c3d046e12a81810e1a2fac5e58ca90b8e046c97b443f887e110492ac143001a08ca912c5050bd508461088e1ea3f309542f98709234d08461088e18a33705bc70950c7a27a285c1ed919a842331e41db8431218e34742b0845d007e385c70d8c2b184e4adc9358e130fea1ffc12a88010f0649142f985ed274e024c38491a91c3a056c0b280c71c0a4c5415b8153069e0844110819b062d431e8638d1ca3372fac1aa87e70b8e17aa863c52f0862) (ReplayFast.packedGroup 6 0x153c2de845b081a214c3fb880d09d64fea5cbcbad175e2e5c3a78bb0975f1d043a48b94975b2eb45c98743175d3e365b0809115b53e267c68fc91fa218a47c44f8d9f9a3e1c3118f8c9f9b189c3128fcca6d3465c07d504d848a4ada2ffd30f209a17fa990c61f0ad62ea22ffc6170ad616f423385fea63b47cc14050dd836a43749ae5315a62a37042448d6ca62b122c2438d70a6032f1c5ce8bc9978e2f22977d301173a2f1c97753018e8a1d243a08ba297931d3c5e44bc78ea21d1c5e352ef8e8a1cfc5cf4bc78e9a2f1a96ac3090cba12b295ec2b1066e4eb295ac7450e922d4a959cb5116de1d0c5b852958c0e07cc7634519894643bc94a8518a0631394818529389c20234964528f82ee441a942d2fd015949fe2de845f0c364ad292ac67b0d71494e381925ca133010c84c4cad88c232b291cc177262515160f785450b0548d608780bea2d711b4251916b251d48ce2ce9206822b0454215813523be160c03a807703de00ca90dc33b0cf21d944b751f7819e04ba657c74d26e1080e16a924904050b6618f80d505b12a5e24b80c5269e02340da90dd20aa011c89c8a9701ee04a418b935d036e076c019868513312a5e24b80c520aa46bc8f6849508f232ba0dac64103690dfe54b837f23ee2afc1b08ac0a3ef0dcc1b38ac49afb013417181dc8227044408980a89ad736ec6b581611af915262e28548a3eb0c4493f51f3a08e0f7c05442238446365a8f2c6c3069147862908456a30f1c0492e47c38cf625ba3d5c7ab0f864952651c251042e15840eb4c05859a0b2c12a9186856b0a2415a46578cae08ec1228ca28caf0c1c18282fb0612195c11c8c048ed3093c3b442ed83020bb28c3c7030765449e1288769842a1da2176c70d05d9447e13c908485831384160510f86360d7c87487f2a1bb192432e849495a32b441b58ac4a18f05ec86350d585f60c2409a50c789b60b22855c0fd0666040a853c23f250942568d387070be510fe808845f048210fc86a5031818a0d4498a4fff895a3f1e32a92389d8f150c2c04d6f8d0e197a670d24905a9337e1218ed899b300040494cc1a81a4f64000934910a132f62af92b299773ffc9818cb7962a0762657c35502ad32ae10b856119b132a61fa82be81c3038420d4c79833e02b2620cd8b0482361a61bc71d1551306e23384a3274e1c7460cc8071072145a60ac4e1033e054a607c0c52629300e02984672469300620784c717ef486c9d34bf5a06e2ece8b8876c935f1b7c9fe48a584a605dc04d485f865607fa3ccc16d0dce13ea087c10f176508d62de84670bfe217c43087bb100a461c908410f846a043c6344235846a043c327c8651b19176e00088b4846b08d408784331e2108d611a84630f32085402391e5021e26bc2c488a521f6284c131864f25fe30dc19c85da8c9f085432742358f32119c10a8047021e2fd42c4856b21f6284c1318191114a478461b8e7f1e2e3b6478d803d253e090c30b82351d592296519825126c5176e7e388a50bb526be10a810f21f6284c21a827104ea33bc7e4910f186d1e66287842323ca043c1188bf51e26108c3cc858921f609c42c291e5142604442b58215008e016c04584a313b2264489f8341135d2fd60878bbf886a3c625dac16b224e40c49454bb3821e1e6478e4b6b88ce1c745afc4a30a39193e13882751921176e74e8f6d0a5e3f0c2ed9126846b22340ae84490469176e2e087810ef21f04400822f0016420a11ac093252617fa118c1150961087e12a8c40821f1e6408782350462085410f85db17661904325864f183e3434680905d26ca093c38b84951a12338466084870dce09045af45db90ca307210fc23123ca04ac0948215008a087c11a810f0f3210d487d886504e2176c2c29363176619043268c1b181a159c5b54bb38462016c88f9301025644fa275c4eb08312dae2b5854f0c2e2ee2118c8650462043c3cc8d9a8a83010c11b903e8463219487d8263086a08d408784331b32116c2de82311ae635bc2a7861708ce15ac2ff885f10c21fdc402841d0002420a118c10f046a10d410a84331426479487d92ff1b32116c19c8333008e064413a804104624a7c6cb854f281a107411b87fd03ae075448b85410ace4fec321867f0a5e0d6c6c983b30f421b9c6be42319b2a36446cb8d8f0a9e08c25a1c4a3135d2c865fb8bf5062d195e6018c01062d134638e8bb6846b085487d82710f3230dc10f84350b0a09d4131805b0152195c11b9299021e103488f93010ed204ac11a84d123e6176c5e780870b821a5c6078c0d08ce15ac4d784a3182a067c297853317ee304c61184cd08b2187486e49af96422ecc2ce8bb48ed3011c51947198ad61a8c30e8bbe8ddb14d46c94657842a43ec1388799186e087c21a85852532043c88f93010256176c94c930109a2011410f82511466478434b8c0d0ad62dac580859d16d1176e02d8c17183244fa268d0fb04ea1e6460f8c1d23e508d687d8275180630048f942318082122c25190c7083d066e0ae8ec6821f028c21a819b008a043c10a8231046e2d0c5198cbd23c108c610a810f0336011411a84350146117401f86ed0462024c3be87f9083a152c9b591e119fe341495b8cde821f066c022821f046a284c0c890fb04ea09c422e803f0f32022c087823723ca0854519812b221e0afc320864f092a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6426857081df04b40778865030904b606f8333025a039407788d127a205424fcc1631d5926960db81d890bb32146cc419b90ba2694739816b0335269642e8d6a92af078c968493583c6217c1958667259d24c66cb8eb702c63c22496c92d1f5e3c2a496c6e30dc23f0a476cae915da1d1457848e5847e092c7b647f1a7ca18423dcc345047e2a6200dc5892116006a2bec57d0b8600a4308448189021ee4545859115191ee62ce92aa89032a3c573859315c905461ea8150885b23b44ab89a506da23920d3c4810dae197a014c69907ae4f2a00dc01b0052069c3dc82b903a20ccc59381bf039e007c21681f5125a1f1c3f882ea925b24ac2ce89ea8fe30ba4096442d8d36162419993cb07aa10b409880e527a61f1c2098582885b01d421680ad00d51ee60d3802901be0ccc15783d3126a2c9c34382eb0fe203948b387b903e24f2c496859d0b2a2e445b48b2b15c524b6496859115162c045958b0c925b2a345878b2b16051ee63dc892d0b2224c4499904e925b24bc496904e8f7316742ca89fb13f2413a0d3c029034e24d43dc8b26926b0f4c34d81f327951ee60d380290b120ccc165868705d603943dc893513fb01d409a493593fa2cbc2c98935126e413a597ca05140e413a4fec9fd13fe413a3dcc69b0f7241120d3c029165e0ae20a8c151034d2cbe014801b0b120ccc16581bf03a2007c4f78b270d3604b45dd87c7085a160c2c285c923a92cae048836d180d006e00d8029842a46e200dc0290a96006c0df82af164e1a6c470812d0f8e2eec03a842d279601ac1ea80ac91c3152c5978b2a825b0ccc098401b91c2006c026812c91c3152c0ec81b711c24b1c18793429b0703bc8014d679b7209046d148e18a960b2c1fa869b164d217642e88e11ace059c6b848e182be360a42ec1691ce51c8e1758647019900a62a587eb002e00a42298723118e07641288b2711c242c4286885c91c31a6c391845508a616243f5833305960ba442e850d0ec64b1c388830b0ca647542c048c791c2166c46341519d4205425decadf158e0dbc54f4bbb83de44e2597c59b0b2e24ca595c937140e16644f74b27964e2cbc5de8b2b177544e60fa87c681bf0f4419982cb28724a0c1aa864b22720f441aa9439250641b4325833307fe4b1c165833301be14cc0d75139a2724402a1cd4390fe14a0ea1d83d1250640748365283889a4a0aa1ec063015150ee19983d105d650e63218354a1af35340588e3893ab117c2318dc08fbf17e4425412d86660bac096868721ad1f1e07989d486931b0c3ee90e123ca099c93b426d878e0a3c113826d06921f7c3e351a193d2468445a53c5807212249e2520ba0b225a490554378c3a1a8c5e254358bce1c52656c6df195950ce22e841ca86302fc6de511f8b8602ac13c911f254202b4308900b0bd550b635990430cee17aaa15c6650b2e1a9aa14d1f1121612ac23d8158a84f1b343995425894612f2a10c40d08b21e92a0fc03f02de20c2143c1e9050d507634481dca053022c8145419912602a403084b0a66f4cdc758541791fa0f8c0d481af2242045c0ab5415a84e3cb2a09c6430caa418c24c51a98a120e9c38a4347868e46a437d855f0be50d1e2f685ef0abe15641a354118a7e159c32185cca817104c21b4ecd9ed60d1476654098a4e47c29fec6590ca6139a8d1d1a310ad445e78591171d714b6e22c848725b613ea9fbd26904e2443444982790a4e148c2178ec725914fce39e8536980316fc2328c00a7df1d9429b53e98cb2191424a509d822214a40d54bb98cce01bc25d909c9657164c5954b2980da10da593cb2717722ca42c68b2c9773166c2ca8bb8a55b4ab43534b278b3a16442cb8b26a7cf16bc30953dba21a3fc29ecc6a7266b4cd444553d59d7206547a353d1821e04d29e6c5f727414f1e9d093b58bea3ff29d2c5fb27431c7c317939f8f3e228231ac62f10da213485185710c6a1a9a941d06d06aa031427291d6a45b48b482e8f42a45b3c7c77e922d1a8a00ec02484592432025c75e815b099a4a0c79c539588b24f1a916d1b720ba48649b2815b1e863af47878f3908b2133424380991eaa1b9c27c882f122e48b4312923d886a3d42916c4590dce177c7744baf8b822eba42dc7ab10b52ebe30f8bae8343138491e91d9034248e491653938c2218340f98582a7174b0c8695389899e2d029c3ca571446167452c40db8182057c06d5075818201040ae907525d14dc648b93cc84f709ec89852ef909a21b2956d2ad0c5d45fe1658331062d43061ea81ae87e3169c8bf43ed87e20bbc1f64b7f87020dbc5bf4bc78cd243049034ba18e8e1d245984b8786c20dec1b98b86973b2ed45ce8bc717413d6617f8311026936b66d68f58976b1c6c97749af88be26ba2bbc461176908361068576a6df103c9ea44f388b213ca8e0c24d238134b60f98d2c8a9315742a451ff818a47fa16cc67505b147961e591e4980b0fec60251df84a24b7a04fc32b013d43c622c90f0901b047440641198232477a8a2c46b2289475e04691d6911f0204447514f810e453a920c6cd08ad414e06291ff152d146623285189f031c943064f658a663c1a7accf591eca08ec7c04579883a20b427b4549837215e42a44fcd9fe202ac9204bb184ba17b25d7c56b04ce414a5d6c60d201a4482429d05522d12036293847689d7) (ReplayFast.packedGroup 6 0x3a9c6228251188e2aac13c8ebb0b82098c087803f08ba14bc29a8eb51d7a256c2ac871d1566152c2b0841d1d6e1ff430e886717052ace6238c45212a17cc32385050a123e342458e71009a408c9354ab1807e05942669280955f508c710454d84a232aa106c279041a085c7f880ad057a0054011854c9557411c03082b921b2134a553c08328012a9655282a705462b3a552ca8d05522a1250dca8100de286a551c2c30786405c5494aa187a21d8c1c78402953f0cec35a4a9d86761d943e14155880642041e8815495330f7c8b14a9587be4d52549c66f06ee0b52548c67b13e1235633e88d49513051c1a948a185664c8a44bc8450fa50e6e1cd91188ab321946c88f370a5e14d42ac895b0a6a14bc79888970e1a2f5c78148979e721c7423585f30bde152c2dd8edd047e3c0c8e091df0aca25bc7998f130c3a103422e803f178a107404881510fea05ec44b8eb08ab322842978f371e7215644add427216e17ba2acc52f1e621c744ae895b16e21874799855916ee1d2c2d88b748ab331c42af8c730ab244bc53dc5e508ad22862978f3110ca364479b85f30a6a42dc28285091e72228461b4a75847249c24fec0b51a71232e00c81529143056c450870d206922867818bd1248e1f5242ec0fd02020b8c0c5481b90362fec4328c5a9037228462d82cb19462174045881a91432284183830505f60c24646481b8ed2316c21b93f71035231e2828494902f021c2e08467102d228662d8865114121763b4885c9143316c0518bfa9133085c0eb48918b224ab23b4cc5b18ce22443b48bfa9123043c893811a85a30b3416884e125ad217661380b117c1206e18480651fe22d1a3f8c4c722d50b3e2b58b4284630c1c17d822526c501ae32d8307059e0c24168858300d608c430747eb976a4c045d34723807e5032374c73f13851ade30787348c7b1b5c4cc45f1992a4cc2136c6c304d915f63a08aee8aaf0f5c39b448189023632247c877091e364a29ec6cf204905866bf8dc102c235b2099c0470265123e74a8d6889033c540b58e7e869b0d34779434b86963bca229c8891106211440d85570c7a123a1e4cd3b0162386a1a6cd93016e34ea1a5c0b31c35006e00d833305c604c2118c4552615082e229844d0065069e1e9927a8267082c4d2407380e63ada08ac46d22f503ce0598e1e80e701cc79e40e5850202b206fc313194101ce0b28d96803f113c2f8401b8666006c00f830b07fd00a61e4834a803f01cc2c4908b00e6006c00f858900f6419a00fc0730d6e217444c81a715ca007c3438230803f069c35b885d113201cc00f84810b120ccc01482eb0c8a160c219813280530d3403985890d6e1c8c580830f15ca00a406f87eb066627f4072401f918e007a072c2e901e60ccc16580e527a600c458a81150fe10d3600d8074846316240e5848120e214f42c0857d2119070e2fd829b274101ce00d807500e5064e2fd927680eb1d8c2024073866601cc0e886b710ba22640d38b0107aa0ef457280290036037c3f584050e7a1d9403a8193155e29d455e8ab915662adc33881c5150618dc44090e1269a499c28785150bee2ac455a842b0461064e19987eb077a074403a81c3158e29ec5708ad515ba2cbc0c981c51511070e19987eb077a074403a866b03862b9c5648a7d15d6064c0e28a8c83271b04162868f03c60cac31b88810fba43843eb934d24ce064c75482670699070e19987eb077a074403a866b0666070c57781c51526078c1958637052a22243da8205069301b409a41c38ba217ec44d88a10f3e0a6c315407595962bc455d8ad915be2ba457686c30ce217ec38f889f214618dc548807b026901ce35b885d1132069c57280290036037c03a854b00e62aac0e184050be61cf41a48acb154e2ba411385d31ebd0d261a485d71b5a36da1a4caa9154617ec44d85d1273e18aa0e1c0df15ca069c35b885d1132006c014807500e62aac147807501be069c35b885d1132006c0148ae500e62aac14d8aa280e7152c775807303862a9c5548a99152a2a9439f834911221ba455141c38be63bac6d08f0a80e73bac2a580731b4217cc7854073866619f417587eb11962a9c54e8aa9119a2a543368293150206f43e38073044a16b45508aa30bee079c2e8884a80eb1adc42e8899034e2b9400d80751dd62a7c0e581c316762a5254fcab3051e2a7a0e1cda11e1615846de823b1ec501d635b885d1132069c06f8bbd06661a1c17581c300e910b62d8908a80eb1fac06f86b710ba22642168b01061e00a4199813500ea039259dca81052a2a8a555caab15760dbc54a4b2f8cce19b4576485d9b062172595c59d0c6d2c367858db7047236a235bc3330d6e037c58083d506662c320d3cb0107aa037c199815b034e2c364688130834f1fac00d802915ca10143b181a702b6217658091b72585069e0ad883d192a18440d3918503a217ba0d3c26110ba2c340d38ea702c6361a0d3c24116563aec0d38ea8965709040b18d89034e366a586ceeb1b423b5c78681a78c36099c59d40e585d2039407982cb0f8e4f4c226844f2652069a580c33300360ffa572c01b06662b8e1e983fe951f02a413f4a8b847e4cf20f8c3d5035506161e981f1279503be0878436803703bc8b38333026a006c21a81848e470ccc0728722830b3c6491a8d9682a323b43a5873f15d5)) (q (ReplayFast.packedGroup 6 0x17aa5c2c25b1af9177670a8e21155e38442ee8e1f0a9e18944f54aaf823638522eece110842177437ec2a9126517761518e10884308745c243a99c2a00c400e894d03b2153c70f82170bb907f62278417082a30ac61381fd0dfa31146238d5f177a37d42108bbb05ca197c55789450752235c87a87d982ba09c2210cbbd1bea38543ec8420978f0c845e34bbd8dfa32140c08e1b188e357c6228e1505c62eec5de8420977700c400e8bba990b311c6af8c450dfa00c400e802f05c6040c2418421177707740ed824d0bbb08745c28e10884338546238d5f007e1bf40fe8e2108b6152c21087fd122e383c55785bf128a177412681c917763842623cc450dfa3854018801d082a4c7c98982591c3605f46fa848d1356126c2b1941c988b1bf40fe8e211c2a105c70f854f136241ac4d58c451abe4c7c9898e1b02fa12346fa4c4583fa38547108e1f007e046c7088bc59676383a5c2c0b71a391bf60fe8e211c262e145af8e1103fa388470a8c2b184e26dc31386250c36389470f8e231c322f5c4d885d1137e2f144cc86810dfa26ac2438e1a978b105432186f11c3612545e289aa97af113c20b84150ac6169c7c0865e96bf2d7c70a41fd83fa113c6158c2717ae30de5b485ee97af384c0fe8b85928a0074707823f172907f60fe82511c2107f65c2844d082a00ac6158c2703fa386c5e289ab17a31a0424a4bc59c2a2ef62438e18970b096c5c28d5f046e3854226802b1856309c7098bbd03fa386c95b8e188ddf1bbc37d8998977b113c2f589b703922eee1538922970b1ba42098e17003a10546158c2704ba0d1c92e8e1f1976388c2b589b28dd32e145dd86e91c26389470883e7080a0dac4c991cb138623563a089b68dd338947098b850dc238843748bbb1c220f9c202897f089e07442f546e99c2638945dd8e1107ce10145c286e31c362514099838507020dbc6af88d712fe264c0bc923f11aa401c37489ba977738947098b850dc2388422782510bdd2e167098e15170a2eec5af82511c412eee00e8959172238841258b95a07e357a5c8c44f0bdd2e167128e131c2210141f389be96d31bdc384899896bf028c1278d5e842308440494b4786160bf41124b4388b217bc2f686d90a9615e259dc5bf047a4312597c52b25c12c0633292ca95e3170ca164aa7898e2a9a577c73d03592bb606093c495d705e426d92090032416c94b81570a1a0f6ca09835495cb13840a94ae188621532360c6c100512b7e0488d8895bb0e8c2014ad5826608dc8328d98958f04cc6cc823700962b1c8cf8270958f04cc6cc82371e362b1c710903f01364d9400a81831d1602a479f87a183221e82563c0b5088e3502099c249026608ec77240c7818e2b1a564cc2b18fa31b2563c04d03020b8c24881029577137422b4aab88f64bda099c1330a9608ec2b08ee31db22aac773861f007e117411d829d016e34bc21993730b3d2aae11d81330a9615847718ed9007e11741228ed7046e170c2f787031dd218a420e87fd0ede0a742d186a31db904ce11d823720420a2c05b80b31a5e383c0998aab00b64c72559c451237a479a555c0b321f6383a138cad504e23aa45558e05016635e45648ab31d7609748104ab39556381455d8eaf08d22acc75b82711d52187c987856b1012219c5634abb955638141388ea908662aea56cd1f303552aae04c8ac904e23aa46bc8aab204202dc69590fb142604cc6934aab84e23aa46bc8aab04e23aa4756825b1d56022c5648c47188a43ec5098eb1209a3acc56c85c30bd613fc8df4ad987be09c49938ea295932b246bc809915ab3ae47538ead15663adc1388ea924524104695826304ca43ec7024ac99d5a2acc75b82711d5202dc0598d2b1c0a43ec1318ac91d7241047534ac984e23aa4756854b016e34ac0598e05142606442198eaf1d6200fc22e841d0fea20545598ac91d76170c05590710c1a1c6c2948eb508ca2d7a564cead08ba00fc2a5841d04e23aa405b8d2b08663abc3fe886715663adc30f856b08ce2b1e8e98ea6957b09948204abb816a34aa11ac56b04ce08d255cc4c722ee0df42784ab39d5a10d469582711d522acc21a8d2b0096026475c906504b2025c755815b04e23aa47588ab51d66417429a85090a0e39c475e932309161b841f38b94956b116c373939d090e4a6a41fd305107d2ace05b8d78955702dc69545e38bc604c250dc5bf048243f24a9c5c31795210e0d583e30c26156630885430b0509c64328d7904e23ae40518eac84e3156475d886504a235e41388d2b021e10cc10a84351c0a3ab475782b9057e3adc22e803f261e0f4c4019199170909c64328d79108638141388eac908721940588d788fab09e4934911e8ab321946bc8ead007e117413888430ffe1e0c3ea8eb30ab23ac23eac8651af23ab401f845d2316157495d867f0b8611d475b8ea704a2311c6228bcb230e1bd48978eab1d7a266411f845701264bd43ea86a312a5210e421841c8ab302fc70285c3188e311427490b3090e34ac97487f50ff610cc40088251d5e49b494885691d6a403430685330e5e3af435184c3023e011c10a92bb2316454c33f91c10e2509c6128808f188e31140878d2b1d4e4364555827104f23aec2ac8eb315663ad465884d3062e0afc8e083391d5620f40c5823f14352ace22e840d0f4a1fd49ce8eb08ab3) (q (ReplayFast.packedGroup 6 0x8fc3fa90110cfe17a42f2856117b6007400b80150152115c0c884c522be32cc1088ebe99bb152c33f85e90bca15845ee8bdb0a3e1c0c00e80170fb205a466e8faf8422115a7c6c48d0ff640bc8d246c988b2131c97342118d92084228fcbdd0a3e14da7c0c7d921963a6260ec45925cd195e0b58c348a3f2f74023801d002e00542b085e50bd219fc2a58657183a115c21b851f085d3dce0258bdb1811394662290710c191d863b08a9e983b1a6c00e80170bca115c36384dd25ed305e26f92f697e73e2c5f7cb851ca12fb627f8509252d2f9e71f80bf1c9d2f762f28017003a271a32bc04717b62fb432b8eb297b70134023804b1036195c5ed8be717ba2fcc5f74c1186fe0afc5528eea97e708ec868465d8616160c806465780da0a2c32e82fb060e02641128a33009a02dc60b8bf3181207ec60e865726621c0c24d8c11184212343148b1e983b30245f9865d1606187c3148c1d1842461c24d8c11091a2bfa555c69d0d922aaa7b6c2510acd3d8e233907c95670cf455941c3879a070a7afc32128553aee06a831e9d67206c6334c6f98de3acc6b4816d1b253ae66c3823d1b112b1e5638ef89d6f25dc3a689729d6b4884016934e9d6731bc6c54eb1a6da081a407d2d9101d11e623c84949d5f0cac1908b0a9d5b0f541e980ac9d5743a41f646a98cce1aa2754c3d30562101a03fc66f05aa492403f4ea78ba63c2a3efc67303ce1f7a750c33b12dd3a563b289f0912f0b5444b8ffa9ce70f448764e718e9e0a941f54e05823a409a6dbc64726e936a6445908f07d936862f491348a17142c58d4d838f3e18c21cdc14707b60e6a6bec397151135e619b82b307fd35ae197839d07fd2bbe19c90ed080e0d745774d2b87a60e9415783fe851b17e437592ef0c5d01fe146807e9a4f473c057431f863e009a655c7dd0d81328e73f87d91b193286197839d0801321634d81f3062d311630681f30c2115162a28583082e00ca615c5c30c191246248849322292f16042845b081a4f0a5dec053024201c25ddcf8704ca3daa5cad0fb03d240525c2c26504d23dba5afc041167517762de85bf1ee50ea62ee83a896a7170c9538999225e40a2559c1e9152917c63869331156617c2557c2e327ea2e124b0c6a3284922b635184c090fb0c0417e81ae8dfb035c16b46f78a7e159a374c2fd0602051c0d545dd8bba2d5439f8b528bbb1d1c3a18b7287532ddc5ab874d16e9093e38685f08423138c97b40f59c2a084471085dd1c2203d46af803f016e347421a8bc51c3d03d61d482590bba38441d4824f0422388470a801d082a025407a817d1c3637d42468e0f047a45744a343a98422388400e83a9155e2d7c5ca43a99c22007c202824f089e113420b8415005e104c6158c271c1e1ba41ff830b07a20f541e9815907524d64711826712c11ba67078e11049e08447108413089e105c20a8c2b184e0bfc17e827f0752388c30d826712e10ea61d485830c1d0ea62b1887c849f38541088e21003e1774708824f07520e7412c8d5f1c1e00fc5dd8b3b1c3d093e2ee801d0062007c210824f07fd17761088aaf10ca357a210c32f066e076a127c24f003e113401783d107aa266c0ac9358849f007c2268031003a00bc21081d903b6093c1ce832f1c220ffc1e883d507a605649ac892112c20a544cf44219c2a0844710854f1c3e007c227844d005e0cdc10b8e1108420ffc1e883d507ae0f4c0ac93591c1e258413386111c4510861088e211c2a153c70f82171c220ea412c84211abd0ea61088e21003e00c400e81dd073e02547078d5f047a0ea2220c2591779084670a81fd1abe117401f844f082e00ac6158c270bba10743ff8783088217b42f5918f046e2da410844418bba38540fe8d5f08ba113c20b84151856309c22085ef16d219fc709865f0dea386c707823f283d110670a81fd1abe117401f85dd083a1ffc3c182370bd2024c3748e11016e1bdc2208d1c8dd307f46af82550dd214d43f346f78b12385422e803f083a1ff4413801f089e105c2098e190dee4e4c1f2871b0eba389431486a30ea51bde2c484131c2e105c711857f0c3e4eda2eec54b003e113c6158c270bda17ac1d286ef04a21012108c7e7012507f612e8bbc803f07f400f821103921bf4127c251049e2abc6af4211803e152c0fe8e150826385c22784151856309c5de8d5f007e117420e87f5100222b468e8211039602dc7088aaf0412328c05f92f720e21db42f78e230d8a1832108c54b1c2a2ef46af845d007e10743ff87830fea20042098e17082e00c400e84151856309c0ea85dd0d0e384432f8aaf017e1db471192bb0dee1bd470987e7042122b600f8bbd1abe31142a58e1508ba00fc20e87ff0f0600bc0e582151c2204cc49f809300f6056c45692a501a237d2622c1fd177a357c2ee82bf1c21177609982a31235007e0fe801f1abe311412e85dc988b07f400f8d5f10ca388462286fc988f4a5c83746fd9c220a8c37e4c45803e357c5de88651c22096470983e71c4a383c70a8c451a3a087470f82972081311670a801d1c32025c29a815b156a386a5dec01d207d177600e8b95003f1774622844f0062007400f8251233a077200fcc271856007c5de8e12988b17746138c2b003e384c6228251177b38445de83e71c49311620a91a6803f2da412d801e977b113c6158c270dde) (ReplayFast.packedGroup 6 0x416e50389fb202f16544994f6b9f963dac1358e4e99af25c44b9874b12ed01ae23a8cd700d63c627b9c44f0bde0abc5f84cd7889e50b249fc44f21761ad433c85ea80d7113c9538fa900d615a4307913b0c1a472c66b85930b22162c4f7893713460ab485f925d12aa24fc4dd4cd780d615a47d4844f0c1a472c89d860f254e281c4cf858d0b2a27ac49982ad217e49744a889b7127f413c1b08cd680d7113c9538fa908ea06fc20b841300d627ec844858311c20c1c17f830b188a419c4f5406b8faa3ea423a828b082e00742098f7305960b3417d8305060e335c3b4806b0b06100c80b893f13393dce22792a7037e105c2098f732112160c47082ff0616311482d89ef20cf413c2018bf09ee7113c953860d1ee649748279020a0b706fc3a5859d125624e4827c44f082e00ac89186c521413ea623a81bf089e3ea4822ccf1208a4a9c67c50458826338c34d90358ad618744fd4fa985163ea223ac44f08e93ea67598bdc9efb30845068a070e8e26da765c6c518413af6963830d02612fc65f88a0b140e1d344db4ea9804a0abc8234def91ce237c3a588e29ab31b146abcc21141a1d1c5034d1992ba25443a28954984330843a48751142934463a2897a996716c45084c47988e1d243a78a18988f28343a18a0a9843270c3a289ba97e32fc44df874b13752fc63a8874f14212ece54d80a8912b1134017815b112a4a5c7d481651d892256226802f02b605bc0b192971d9506fe78f8cb31eaa06fc2278d1122d907f69e6894e837f06fc0fe88951a3200ec6f58cb31bde308c6108413188e34442278417082a00ac2f685ef0a964bdc89186c51bc2394422c8df117661072565c6c525ed22560df88951d523bf244acf5119663d54623828b1036355c44a8053007e104c688844f082a17b42f7854b28661fd4400908315962f7497b8f0f0d8a08fc7288f7c912b32cc0df8bf11ab22f7444a8f0e9aaf0a2c40d845d037e32cc688844f082e00ac7a88ebd17e235642f685ef17ba152c8918f0f283e355a75ecebd016203d275ecc471a22105c0128413208e3fc47fe894f0ad63d5a659cf1f1966028c0fe8d9d1dfa06fc754c0b71a8906fe2098f2d037e3ce261bc44f186d08ce1a28232993b0cdc75441bf9e3e32cc688844f082a104c0df852f282a12ac4a480910266236c77e8509021e17bc08d41bf99663c7c22e8f430a6e43bc24387f51562200475e929f01ea06fc07a8f1f193a327c688844f082a104c05f843502364c3c2f68f571ca21cbc97b5027899e45aa688c1fd1b3a3c7c6888025204e411c13190351dfa02dc6a284351ea2411412d8f54a08b4104774503584aa028c7aa50279e3e344407a80b31dfa095408d5025889a4ca42965023a18617aa688cf1f1a2232cc05182511ea93ebe2c4940a9d7f162420b8faf125e16642ce89e71d7e27fa80bc417003a009420982ad04e6160c7b9904b1f8701f4a054faf882e16442c9858b126e3afc4954f8d8b22164c49b4f73889e183c4ff82ad1ed316744974ebf8cf23db2688cd11080a3bf420b841305520a9c4918907137632cc05b8d45086a422475f8f509a233da46888f1e9ed307f42098efd080a26dc6ce82a3016e02cc4998d451c4a01ec4838a13117a281c79c940926f5344678781fd004a34448238263055a24cc6ce810f046e117401f8025015210542098ee91a8a4cf40378ebd117a067c962941513bd34466598251023532ce0fe8d9c988f104c796477583d6161a220c68303b5095e00e903f012e095c99141fd83fa1dd468888651966110449193831df91106688886519663bf47aa877508823c3c1238945038a25fc623899306d60da44df88d70a121c52623cf0f004a311c54480a91c4a02d46a24c47889a00bc46b8383188e26fa659c44f089a00c400e8405262609641cf838d074e2d240ee8337080e0c3c18283d7168e1b5c2b189988eeb3d5478f841310ca3bf47968d111a8a00ec659845b05463ce48c4877517793afe2c889b29a23111c12e88651dfa111c11b8f1f1eaa3ba465985bf0082431491e4ce992fe0dac4c94cdd8a0e03c424b4cb3a45a3a3a61cc9eb125616744f7493f927e25141b3897e927f0d841af893e9823007481f83a3012d2b2e2278aca97bb113c12a8c3695a30cac7584acba54e3442557c9bf131a0d7c4d346a58cce1a92555c0b71df91ee600e80252649073e33f8566837f02cc77e4123837e073c01941098212048a28fc30121b50d5e8fe84be84232b441af83771595074e0c08aae839b023426d91c4831b15846cb40178f720d5c2a5867f0bd217942b08bdd031a3dcc28f870303a601340e6804b002e00549648aab085e31bc0c7869b1822084483747b98ac2011c21b43578ec6147a0c6c51f0e062f740e9804d039a012c00e8017002a17942f4818d08ae02a41ab8c6f031e1d8c608418d831a1ee45edc0b11c291ee60c680471a6906362f28017031a118400e87b902d617a42a580351f1a50ca3dcc035031a007400b85e50bd21ee422b84c516851ee62a5867f0bd217942b08bdd17b6063428f8703009a012c00e801702de066c61c8fae831b2f740268e850a3e1c0c5ee804d0096007400b85e50bd232cc6748ceb1f5205a422b821120de3da40c687b91d9532ce5ee80470792152c01a94330ffe1e0c22e8cdd01262f7428f87031e0a)))) (q (q (ReplayFast.packedGroup 6 0xa16018801d0ac2076a10eca93043a19dc34b8285089e105c00e8415005600bc80d9197217a0bec19f88ab16d2448c48f86f5092a2484492810106be0354749421d850a2a4c10e861507be173c0df844f082e105420982f70ae240041f085ed0b72496c46e81c50a1e154c19387512016149448689df021a2074339c8c71399154e20a89ef13fe268c4c5853906360d7c3398553108e1dc444280cf1082273c47dc6810a0a126a420c0cf01aa23ec45f4571837e0a145198d5685ef0a1451981bf1aae2a4c30a84150d321b1463390c2850b1854227916d1466248c54981bf136e0a145f78c20850b28cc5498923038a25fc2f489b10ce608741ef85cf082e104c80083e113660a1492d85390bea154c42088490ae20bc417b8bf317de26ea5f9c50f082a14944d6881d1356231e34088c6952728cc30a81bf15262fcc5f84c2f942a1d0c5084a93946633bc0df421d946606fc10e8923152624e43a78932952706fc0358a33043a248c6178697123a19dc4998749053224ec6638a92985f248c49b875112651bd634b844f082e00ac3659123268116b661089b68b531d1c506421d946618540df821d0b52258c2d68bf30de916b60df8c2f12f61a642278b69060a0a144b8860f0ea216b44b94c2f8e9225c22d4c21d1466185403581bf089e16a46178f7d0d2e2da43088cc7194a099c67b4c2f80d6009434c8cf116d202bc6638ca504ca30ba678c44f19e216bc3074cf187c60a122d4ca330c2a01ac0df80250b522fcc5c280af19e235445088747153628626a8c1bf0e9a1d0c54d8a1499e306fc4df89bb0e7e2a6c4e14bf3889e16cc2f54b8597e633c45c2826b1eb533c671582671c712fbe19f901a8fbf258c1548970843b185451983df00d606fc00e821d04ba40fa10ec5610b9e113c2f681c517de08742d787de843b087467883e721ae36ba678cf7f1aa202dc6dc4c3197763bfa3efc9b712fe258c4d887df13652eee1f38eec9723113c2f54a338c2a01ac227844d082a28cc19b8bbb17221004187830507ae0f4467845a9889e183c2d485ea972330c430a8a3317762e441c5833700d6113c2268415080e0c141eb8cf18dae408a618cbbb1722097c035869b061e0c4c34c8cc918560a046058bef016630c25ddca33066e18540358bbb08020e9422785b50bd92eee035830f060a33c2519ca3312762eec0df8e9b92661d14115893694673a6c5dd806b003a1a641eb840116d20e945194e9b977601ac18182fb19e32da42024bbb837e24e422789330bd61d2c90d89368c2b06fc30a8bbb19e20f9419d83371c9f24fc727893899e306fc5f88ebf19df24cc491874f12712eee30a8bbb07be01ac7c38cef19e206fc2278417003a00ac017912316d23eac1f3893f0c423f2c30686c5212245a475b892312fe26ac19e8e9b11653ade00e802f066e0ce448f892511563a6e0808e9a927f24cc19b89b68c2b2eec30a81bf07be01ac7c38cef19e22da47d583e7082e113c0159123217624fc4db89bb0c4230847e586c50cba1cdc8b4852513563efc25a89ac927f0f7c7d5806b1f0e06fc227844d005e4eb4200860f07aa0f447e581590c423b344cf461597760f7c0358f87037e113c49f85ef0bd62fc475b81c90c292fbe01290468c2b24bc01283d307ae0f5448e893b0c2a02bc2fe8bee9c9f1d2c49b4bbb882e104c844858303e624741ef806b004a2eec8238e4e9ed30bfc82f4c37882e104c4d99089124524ae20b841313ce42244954acb8a4a12aa1efc589089e50b403581bf186e18a46638589202e0f7c20b84131ed22fc46108b69209e3dbc84488e1159626c27b7c9ff0b2e279a7b4c58900d606fc61b86290c3a3e2c32e83df082e104c75b82ff066e160c7b489fe8cbb113c20b84130cb93ade0358406986f16241ef806b082e104c4fd90890b060bfc185893f11c22b2c20389b687bf3e0c8098eb7037e162480b8f8320263e342b4806b089e3dbc3148591198e0f7c4dd89ef201a0cdc20081c9186d3dbe0df8589202e3e0c8098f8d13d6281c4db86a3206a33947b75035889e07242f75017889e41127b7c5e912a219fc227841316d2266482792bd0d96394450689711ede267a7c6cf8d202e281a809c589127e3afc19d89b70b26248a7c1c589089e50b47c14fa98b16163c4994f8395963ade2c6858b140d2b2e1f2806b037e3adc5654ebf867e24fa565c415140e2fc44f786291842331c6648aca9d6f0f940df84150d3e1d44351874717e227ac50686990d8a339497b4ce38d322a4e3628998912b0c6c54946f59d6e258a1efc4131f1615ac7c1406b85163acc2279013089e06fc23a806b1d7e17bc37a8fa9082a4bdc82783de8deb104c20b857f19c633c481a8cf887bf11d40df806b1d7e165422785ef0dea0f7a2cac031003a21d466281d487bf113c0df847500d63afc2f786cb0826105c2bf8fa9089a00bc68c85951842419c44a8a15135216447d58fcb06da0d9c76685f911d6263c0ac897b07be463244ac745112a268c1588f6f12e5419e4ff8745140522563a285f7126e164c7e54595837e11d40358ebf1a32113c2f786cb0826105c2bf8fa9003a281c4fd8a0d133e1d1c4db8f6f12e20f4c1588b49126640fc8c68595031a225446f4f6f844e17f47b74ebf8826105c2bf8f6d0bd219e45f88f7305663aa466b8f6b1d7e) (q (ReplayFast.packedGroup 6 0x234c3a48e9d1d3239d43e6823708be13343ee84f723ca20bc2df885891b702bc46b88db037d255e42388e3015e235c0df908711ce236e3a788de908f02bc46b8847037d007e050801e8abf02bc46b81bf0abe238c423c75111bd157e05788d70842421c454850511b200bc00e80fd089a10542098b05232e0c0446784af01aa236c25b8e96884306fc226801d082a00bc473850d0e9a238c54891970cf60b5e07d8498843b281c506873f1415041e61d86f8815f0874226801d005e02bc083842106ba157c1ce83a307160e9415982531312237c0ab899f141624cc18e8ca30cde10d406780fb05ae44043e68cab1219157e10b89f5089a00c40178389073e055c36088df2192328a210c10700d600742af81070842282c05782af12e20acc499828b043a16240df8415082621f4503873f108e283456589de90fb00c400e833b2581211e0df873f0cc6255c50684b907ae4b1c45e4421820e02bc1578971056624cc145821d0b1201ac20a84130e2a14bc11585050956281c4e689df096a24d2083c0af020e21f4519842105660abc03581bf089e110438886c50c22211a220c031003a19fc220442180d61c5421081bf1a320f5c297925a9467041c057821d074a0e844fa487d8456041a164c3a12065041e0839197020e0b241cf82e310f90b260df8107065e105c209840306160f4c1eb88e10b0e335c83385f91e39041e057821d00d606fc08382c914663c6c30c84210d6e0acc157844f006200740ed8f1d0b4e183a549c06f09722c02210c01d046e40fc2104a33874627d610b8b4891c3113c1e991aa9133268c3a589a685930b2419d821d12de190c29785571132113c2d5860c85930b2408380af043a226419d844f089a0074017896f0f86190c08085b70b5618348068557080630440c3852918c9226603581bf108f3c6c30c8f1c85930b2419d8107043a211c0c08403086a4b0a423c1070676211c1d180af043a3a5433c8898910b17444a64847889a05540578865031505560b8817302ea100c84083d11971041e0838155089a00bc0a9821d086a4402083c155015e06fc20b801d082a00bc16481031522041c24988850e961d044238a14910b06fc20b841514221d1450c884787ae41ec963824d0771041e05786c1037e055400e802f0592040c5488def06720a2c10e806b107a415429b83f3086a440409a9025020e1cd42fa835b07720acc1578cd724ca269c508891512723abc16283c70d1e42d2164c21d086a04ba0aac6c100d606fc226801d005e03ec43e81551946239c46788a9153a143446c80d51d321b7c74e415586761a5c227844d005e0b240ab815521ea0e2c4cc8679108d21f605786c100d606fc2268417082a00bc6f78ca309023c6c0ab81530a1a21f435b85d30baa27cc50886850e8a41ec50c487d87a20e2c75484030a5e21f2360c01d012d02be0df844d003a00bc20286c126460e741c583a502ae02bc203833b067237bc07d88e0815f113c01283d307ae0f5430880af170a25c44bd874112ed1b0603581bf089e105c01284130d82101c18583d307ae0f5430880af170a161c4b8897b12da17dc7c586271f9d1b06202821d0062007410d46b792b2175e4aa874b12a1154e09d8270843b154c60886c1043a0e9c2eb895111be02446c6421d843a175e2eb8f18843b113c3608553110a0e7c828806b037e105c01284131416281c423821d0e7e159c17280a9141a190c84490bf07ae1ada10ec553110a0e7c0df90510d8201ac20b8a0b140e211c39f8567141a190c10e4885837e4144226802f110a055c0a98f190bae282c503873f141a239629488fc8baf01ac2eb81be910b06fc8288def0aa601ac20b801d005e2384472838901f6040c835940b00f62212472c6c10aa60b8c1dc46c1a0a2154c1ae806b037e113420b801d005e0e741d1838b074a055c6f788e1019e03ec081833920d61b047c482b3110b0bdc78c46c1837e26245058a07133e27ac39f8321110a28343e683d70fba101c3608ea921522432470cc111945211e018801d03b9154e78c81bf00d6154c2ebc6231e35154e20285d7055e25c475482b3082e104c142857f1ed6154c4fd45d780d600742afd03f084225422a9cfa91f1a27ac33c8a9e850b113c20b84130cba183c142840288433eb46b3824311ca3d821efc9eb0bae282a17bc8e118710b9620b8031003a159c17281d485e3105c20982ff066e160c82d41619f020582035c3df00d63c62142c2ff0b050876294855680d70bc4227821d0bd6157c750844f043a17ac2af82f10aa601ac0df8415050a211c17b842121850bde17b8404908f0bc40358305080d1086227830f0626329c9538cf90502099c66b42f7889e17bc1c5844d0dae0f5c2034285889e17bc178806b037e0074017830305f60ce41978999080a0e8c12f90f501f6328c6f7421d843a07e417b82f1045601ac17883a51ed208740fc85e9082e00c400e84130b720a142c3923108424eb2420c681093518564e789cd0e8a274a142c21d03f20bc403583d719420a1217bc031003a27d2178c55305ee4e0c10e420782763b12100c20705e208022a9c06b1dd90bde1ef806b037e0f9417b85531f0e18543b8c5b117e1185617b8b908ae30f7485245538546087217bc2f718d2319c5b442f7843a01ac17b806b177606fa17bc2a31efd) (ReplayFast.packedGroup 6 0x490c46787ae85af007420a802f152219ec3e183ab066a0b5a083c499020e081c210849b037e1d3c20b8413188e27344f58a33200219b44ef89fb120e1a542388fa90a72465c4c482c3112a1f343e98773108a1b6c2aa449b837e1d3c1f28417082a104c66286790b4a27c462389cd126622f44fd8a3320f619b4191869303ca277c4cf810b058a0efc1b287d70f9a43344c4877110e9126610381bf0932311c54d81610b562502210c4150cf60eac21084948933081c0df874f188e25c44868a3313be1a5408681bf0e9e241c49991970646078c55189888757105428388a886c70e5c8e54107837e0f940838bf102b6007401783631522465c081436382b60074017936885f70f8c84e4107837e0f940838bf082c31ee4a054107820e056c1b18497037e1d3c0b0815b06c63a12083c107232e081e0df83e517e10576344849a820f056c0df83e5020e0d8c5f84107837e1d3c24b80af939a035c4c4406b837e05740358c4700d6057405781bf1386025646a89be80d701ac04a8677020e1a5c2af815b089a105c00e8415005e2c1404b82fb13321be43658157040e1f646dc815f1afd081e7498e7502c635b2035c0950cee041c2af815b00d6113c00e87150e1e43d44ab4107820e02542af815b003a00bc103415d820e02542af815b003a00bc0ae820782062a4407d415d815e081c0ae897f137e02542af815b00d606fc20b841506c624b41da907b0cf626ac2778594840f02542af815b00d6113433b86c519c61c3c17d8b0482c313bc4e6415d8abe056c00e8107005e02540ae8a91020611342868453040d05760ae855f02b60254083801d005e03ec1b1806b037e1d3c0b08e9d1312034445e4363889a1054286867b093105860df86df1e2905762af815b020e007401780fb118226340688e7e820f465c04ac0af037e2fc404a855f02ba041c4d1836302c200bc0ad844d02ae15c480589110276313467185ad0d061d32083c09502c2236c1d5810705961a0c6714095815e06fc5f880af1376058404a806b037e23ec671867f0d0626c437e859b0b1a30da1d5c1610abe056c0df801d005e27e437e81030d461a046728ce282c300bc2af815b089a05740ab80af037e16a44dd89c30e7e26fc1d588e515962fcc0b04acb815e16a4472897f137606fc4e1873f137e157c0ad801d005e14140818b9091cb06fc05785a9075626ec4e1873f137e27e461c43ab8756157a2d4c1bf015e30842d488e493eb3fc40d448e5837e02bc6108a068e9b10545e88aca8b5b157c0ad8417003a10540178b690a0a1be44c58103139e035c61e45718abe056c035801d005e1c545b485051316040c4e780d71d2505762af815b015e01ac0df801d005e15c461085ad02ba1b2c5c28b3f0206041c50345ad837e02bc2d685718abe056c2298570812b06fc04a89f488a71134017815711ca054a0aecc2f0e9a1d1c50c40958b12157c0ad806b037e11340178b010dfa0b2c3418b8502ae338c4fc80950e8e0eac0b0815d0a0a230c4e984bb01a63a5a1d5c15b0d810256341855f02b602bc035801d187202540e283ab12461c548f5832b09d214140e888b3135626c425d86a90cce114a61cc02f0abe056c226806b170a055c65149f980d62e142af802f02b611340ab82e302b6418c77f89f91b191bf62af815b003a00bc37e81030a0a2fce2af815b003a00bc08188418d02105424a46fd8abe02bc0358415020e25fc190866917221c541ae8bf311061f3c37e884113552fce1909137092e26ac3548bbb896a22cc99489ac972302bc2af85051356035c73f48fb99e626dc3138eb2820f06fc20a87470ea223ec083855f02b600744ab806b0e2a157c0ad844d003a00bc0ab8399012a1202103c15b003a255a083c55f020e39fc0ad844d005e2e448058153200e2eec103897d01ae2652103c363040d2eee47c80d71201041e226815b082e1054017870b020e2e4434c900b20f61be40a98c4d121a04ec4cf4b9193a6035c4c74107882e105461e81069603157c0ad80af082e007420a802f13762c0428289cf16d2262c081837501ae30f461d8b9096d3157c05789bb0a0a273c0ad806b089a105c20a802f05962e140ab89a306c62da40ae88bf01a630f45c8c6f91d25057634182cb02b6105c20a91eb0df24c4c6278c3d02ba302a5c2c6830d960e543884b6993460d8c1718efe960310545e8806b0e2a06fc2af80af02b6113400e802f140e3084937900b0d06054c0818acb02c20e6404a4acb82b60074017810302b6113400e802f02ae255e04b81608b2b035c74c455f8b2a157c284895690b3105c87145958abe02bc03581bf0062007442c8595137e1c541d683af03aa077433f8cc50e1e3b2c4db4595837e1b640578bf1037e01ac49686d9232e02bc4db806b006200745658f89049a16540ee4acb837e00c400e8771153f16dc0ed4a33882a104c56549f5815e2fc242cc55f015e01ac0df8031003a21644ab8715075a0ebc0ee867f1ab21c3a4abc85911b702bc46bcbf1037d233e424861910f122a633d849490b301ac20b88590cf216c42b34859806200748cb8847920e076a2afc84711c6157c8cb88ce8abf211c471855f015e235c03581bf089e007420a802f05a60c6c4ab88a901f6236c47387150cee0d7424d870f24de236487a86cb11d619d406a90cd0762))) (q (ReplayFast.packedGroup 6 0x1cf403f897703c6282c15c859d03a2263491988890f6a1e7c102806d2816169c50085f90c5d01fe01489390d3e0a2c20b84131416167403f82af0ece400450081e50ec224e4505859d0e7a0cac20a86a70cc2199c4e88535092901fe0148939089e17bc4ac801d207e282c2ce873d032e0a2c5a4885900fe2744333863711121ed442f85a703ca280203fc0250756057481d88c111ce01bc0488d128053065c49c828b082e1054012841300d6041c04a881b137e286434c83d700fe0abc8008a0b12b228042ce81e510be1ebc3ee8b490d0e463432f907b11ce114c35e89a706da00a448a852913ea2a6a03fc977012a286403f9201134e0f1c1628107137e0f5c39a86430e7224e40f1819706561a3c145841714160ae454d85251eda24544f180a1021a1f242fc85a71401065e49c832b0d1e1a444bb81e30b36041c03f8095137e28641eb87392402143c4d382c5078e2a6c292891513c6028408682f90f5a065a2cdc9390d2225dc0f189f30b361d5a3b0c8890e9b1ed442f4691927227cc2cd869f0516105c209874d0e7a1a44444879f0ec207840f28a010b0e40042fa8a0b0ece18ac15785d312b11d864f989390b361d343abc73d0d2222243da828b10bd1d36018801d020e26fc15781d8887f059c21f40678612019a18fc16d063d10861eb84208dfb043c5ca46db84724f02360c41515751ade22f8a1a81b3095406c46a9881e205a29ec6990a790dee1bd8b7e8ce31d245e4463d807e50ca2ebc32d0d5116b619c92fe8b53116c4ea45958ec646a22b8c6770ec1157e23d8b2e8aab0f5c3ab40278db2009a276c45f09d9068e0d281a2895311642544553a0224baa24dc03f111d038602080e0887f40f421f447188b24a02201c461214d0e3603190f680cf0c04033431f88be4a32178c45f277d0a1634b93848407114466d40d1847e30ca03fc027020e26fc04a8a19051628cc4f1893907ae113c4bb860f0572078c03f85ab0b4e28444f98a9311820934963407f804e041c4df806b004a3fc403f811b1272282c8288a11050a16746088d9680ff009c08389bf012a2864035828b10361a6422785ef0bd62f74157860f0b4e0a12013c555093602540df80250abe0f5c519807f0e96277c1018027131211c48c6899f1bde114c2a9890d153614a47f89416804f06fc03f874b012a15542af80d1117a28cc4ef806b0936080c17883d708061a64145881b17ba0c7c01384b5139a337422982fb121a37bc138813b071a267a013c32106ba44dc44187cf004e033c09792351822364218fc44f089a00ac2c48d0700f60bdc12682e481a301fc19081bf012a15542af8a330e96277c101849b07ae0bc4201835d023e12e406887cf110644dc2c4844f089a00ac012903b1a0d03460138ebb019e03444e68a2d1bdd0bc603f81bf012a15542af8a330e96277c101849b06720cbc1fb88bd131212e4781836b2396267a101c1bf0e96126c04a85550abe0f5c0838405080e0d7419c832f127e22f44c484b9212e1624178407f893606fc04a85550abe0f5c083820319ae0c7c20382ff066e0ce472788bf0ae201bc03f4571882e104c2c48f8d0b0627fa18fc2030aaa281c0df80950abe126c035844f004a411c18f85950bde046c2b8459580da0f5c159893700de22fc19c92c715ba44041c688e308a624442a989a28ae300742eb903f0baa366218fc06b0516206c0df85550406335c503849b012a157c1eb8699089e00740128413063e17bc2f58bdd0566100c96391cb05fe0cbc03e89a32542262c1b5860f13fe17e46a9431f851606fc2aa820319ae02542af8a3313c21a54503849b07ae041c00e831f0d82304481f8add231a228496383191c9e262c45f836303c60b0c08589a306d60f1c78587d70c46471a18fc06b004a080c823811b0aaa06fc66b8a07012a157c24d844f082e104c18f85890c4618746b28ded0142183c48885830a520c44860431f80d6009410190470236155450381bf012a157c24d844f0ae21b7c37086190ba217544f786b7063e183c2d3824d1b790c7e409852f1bbd080e2aa8a07037e02542af849b00d6105c00e8025082640044ff820305620abc7b989371f1a175c81f85d5063e15c47f88bb28ae302fc68b84351bcd0c7e036806f117e0ce409a8113017e3662101c555093606fc04a855f07ae041c20383370672393c45f806f0aaa126c0df80950abe0f5c203832f131619bc2098417200227fc08383371c9e07947c68319080a0d74101407f8aaa126c0df80950abe0f5c203832f13160ce445f8107066e393c18c840506ba281c14a81e300fe081435b87b126461f3c18f88e2871b0f5c368835b071a114a18fc0d1063d157e50a874b1419155624d890710f914360f181e512d9126e46b8107093625fc33781bf136e058448385b10b1216ac49189b113660c740f285d10a72490c310884a832b0654138449ba32e235a0aec41501f2141c0ae4499924201bc4584371893223341b8894289330e141b788d2843b04ec0508d5d0fb237ca04ac1bf0e360254103821c88e30cbc1e8838908051086227844d061e0f4431e43ab882a21c2103c7450e82284204ac031003a02548cb921b108d02560838095037d041e10381070b620582083c107037e27cc50582d713a219c40b089070b1216ac49c8a0106460a940f2853903fe) (q (ReplayFast.packedGroup 6 0xff601484131dde14cc5198ef11dea128c4f143df8eba0cdc0148406878f0c041888224870b07a4972436f8166344a194c66f0cc6262a17ac58d195d0bbe2fe927684a74c741414205a63a411a0f0c9f3136227bc6578984820f041c01389be812b009c04a8a18832f009c39e88b7139226c44c2866d064a0782085c44f082e19e40e48196805300a410a810a83c30ddc06a8eaa82173ebc01482170215049e19392ac8217113c08585eb1e9a00a40f081271416219415689710826105c844844f0c1e00948238f6b056626dc0e2824d13120ddca184127889e104c20b802921120784156860f004a411c159810b024e1cf410289f313ce26c44b585f91f9639ac050890504a602fc6f44253803a025c1298a891f660d944cd42058826105c014908905161744500828d12ed0786085844f0bd63d340ecc1d912b222144a841d987be17542e989f2824f104c20b9089089e17ac0838027141626fc4f98a0105660ac44ac89770c1e174c2fc8fec821700a408585b50051042e10a940a805300a4013810b06de07642c4873d0516105c00e80250826049c03e87650eba14cc0f0806f117a22fc461832b0cc64ab435f81c30bea17dc4578ffd1171078620984150956081435f81e113be281c19488bc840b104c20a84ab1186285419489e483c3009c39e828b082e104c0e18205279a4e840f085f5113e428c04f89731ffa27fa102c0270e7a0a2c17782f505f608144b987b7055e21cc4aa85d50c610786013873d082e104c38f93cd0bea0e14696858712e6078417d438593fe22e44ec8329897234e2093c029004e042c3b2802903b20dbc0858435024d0bee1958690824f009c3ae932907fa16248808f59026a0c2418a81fd004a02a401385890e7a0a2c22784170826219409382af0c22161c17d862f065225ec1a3c5f914050ca6013873d0d7e070c2fb896c85f721b443590a321c2027c4b9889b1429049e013828b082a0d1c09382c483fb009c39e89df140e283448686630c6e1afc1e785150e422202093c589004e1cf42ea85d111e625744a683cf0d7e169c0fe410b86de00a401381d90b120a2c20b841508260afc15e84350a6a14cc255847502160bec09387671376400404f89b3111207943a642fb8b12009c20b8413116601bc17d87672002149217dc8b30652162439e87590b6216ac4e189b30bee0f1a085c28b00520764013836f057e0af421a85350826105429984ab08ea162439e844f05f60e1435587590b6216ac24a85eb021622e44f3806f0ba23502085c32303ca0f1c2fb88c313ca042c4e943c783ca18bc436884d0f6621e4102806f116d0e161918589004e1cf420b841508261d9c1c2900103ca16e41e3907b23021a142fa863513c2273c08588be878f0f1c24c42fb851600a40ec802706de0afc15e84350a6a104c20a8533095611d42c4812705f60e12093c5ab024d0e1619180270e7a105c2098767200227fc331809f255a222c2fa908f23020e144ce42fb83b200a40138535082a15a417d84950d0a19ec2dc42fb8ad207640148027086a4b0c86a836f05160afc15e85350826105429984ab08ea0bec368859a8eaf1a5c4e746d1804e049c3b389cf0da2027c3ab899485f715a40ec8029004e10d496190d506de0a2c15f82bd0a6a104c20a8533095611d42cd812705f61d9c4f086d1013e265c3abc88b211e0e122cdc417082a166c3b386970d56197a2cdc5690d321d6439d8bd70b710bee0ec8025086a00a40138f59025e4b0c86a82bd024e1d9c39282fb01520a2217dc6d10c9619b406780270e7a0a2c17d8a9520620ccc2cd84b51e061ac61bb836512f9166e4d1910f1315049e961844f0d621d6409a860d024d11d62c48027089e113420b841513be11d434b86ab0d621d642d584950c1a27ec4e681e51d66197c36b83d9021622f409a81278622044c144410b80de12dc085812688eb26dc19180270e7a105c2098767140e4004331863713f6222444581e50f6a423c102806f117a04bc067859b08ea267a2cdd1cb06ba0e445e3898889330c8c24c87ed070a166c4d18691840a426c04f438586460e122cdc32305ea07947388365133914964dd89b30656027c0f290ae8933428c3d9809f040a07944ff43c780de22cc45f8323013e222c8478499070b0efc1b28e7086df00a40ec83c706de248c01389330b121cf41458533070a24dc3b38663064e1a9c956888b0bea423c8c0892108eb0efc1b283ea870b1624013873d0eb216ac49d892f0d7e0f149e6436f804e1d7449d86bf07f624cc2c4873d003a00940e1891d055e246c81f85d51e160b141b783850152248454488c8878f11d40ec43ab923e0ddc49141d9889e00c400e83ab03b207542f78858875721940148027082609341288535086e043c16283ab1dfe1b9c78a43ab821e046c1b6cd930dce362a162cf1b0236366203fc8e30b3a237a014c029142200c403f801d03b619f419a893903b24dac12682c512de1cf42c48697082e105432f86bd0516282c1b689bf057a0f1c1d58a18878f1cf420b84132002472c50089a703ca0efc47443ab882e104c1e293a1279a17d47fe8a0086db1cf414582af0eb625dc50c82f9879a4e92162c029142200c403f801d2116076a03fc0291422113c20b867900fe3db40cbc5ef0acd01fe659802992720a2c19581970052) (ReplayFast.packedGroup 6 0x14d4994841300fe378c6e78dd50946249c15389de80ff009420980f31e323ccc7938f451e7a02a40c88518803f00a477b801f0052316c13f80f5089e105c00e8415005e104c29c807f0d36160c2bf81f30156311406b8a0b004e16d4392865f0d0a040c0578df681af14542278417082603d413f85390b0615fc62280ab0d36007c03f802918b6007420a802f0b3a16dc49c891f004e1c9432f86850206249406b8df68a2b113c20b841301ea09fc29c85830afe311417f83110d36007c00e802918b610540178a11004e14541b145b5889e3114055830b0622282c4b880a1004e16d448645b7889e105c20980f50a72160c2bf8c45015607cc18583110b3a24e448e80a1004e23bc2dac729035d01fe03f88c8803f007c07a82e502b608dc2a5931b005236240148eed0b6711742cdc03f10610b9622785ef05c9007e014801f09650da61b490071131007e00f83628a2b04c4392920f0205007e0148eeb04fe03d422784170826145429c85830afe0c4418581f3188a1ca405590ed035e007c1d5859d141626241bb89b687570eac49c401f92e6007c48845399f1a24bc4fd859d13fd14560148ef686c703d400e80251f85049e3b38363024e2aba259c405020d11d607a83dd806200740ed43718ba23e8a17cc44f003a00ac012802f082631142a2860c85b70b6c49982a3136d0b6e15382a9124509fe07a8031003a076c33c802504fe502c58b807c84ff03d4018801d0b62076a129d08905b5081e4a88381131107860128252825b105c20a82cb1add049e3588ce882171a5c34c876681eb042c01380f503d200a40128413024e09fc21b85b70ece1a641f0812d21aa2acc547412d889e042c013841304fe10dc2da85eb0b6e162409384150a6612ac07a81e9025a081c0f08a0713be22f425c8f3483c3042c07a81e9025a049c013841304fe10dc2c485b50b6e081c29982f9038a0dc40f042f9889e17ac2098415095600a417c89bb135a22cc4a284b905423e521b8c66b004e1cf41b889b3137625fc7fd88331ebd0dc63358a4306e227fc4c58377112d0dc633580270e7a1a9c6578889130e21147fd420783b2071410385d103c10be61548ef885eb45647764197832e0b6c50342ef93de22dc25c89d685b7065c4fd858d13d509fe03d8435024e03d40f4812d0216009c29a85330052113c20b801d004a00bc16d92a7201a18343928a8f0eb2064413f931b05de17bc17a81cb20d60eec5e6885d030d0bd620b8031003a10540ee8ff725e10bbe20981c50392096c103819703c217447e48fd71fc2379c7f585191fbd0b6e80a828284ff10d409380f503d204b40858027089e1d9c13f81c5039217ac103819703c20a1e2e88f4c84ff03d40f4802500520f84547827f21fe472c34c807b0216009c29a844f089a0074017903f0bde0b6c0ab8287107a237a16dc219003a062c0c7819904f6437416d4287889a00bc1b881571e1620f42ea88cc840f27ec4db8a0713d60bd44c441979ede162c2c889ee824f042c01380f503d204b4014844f07a61d743068280821703d45058197055226fc085875d024d042e07a844f021607a4096860c832f113c08580f503d204b430683fd024d04b620b84130a29049e64e8106821703d420b84131ffa2804505810b0bee28640938621055206fc3ae89be824f009401480f5082e104c7fe8a011416042c2fb8a1907c20a1c05483fd1535042e07a841708263ff45008a0b005204b40858a110b22049c0968a0b054207244ac412d941603d40f48029025a0aa497289be825b03d420b84131ffa280450589f30b16113c2f581e900523e9c7d281d925fa269c0e2898d0b6e284409690df143104b610383cb0d86282490340f5889e03d43088499012a1cf41ee810b08ea113c1ee810b0bd603d43088499005212cc14b812d141a280c4bd85d313ed04b607a844f0c2212641ee810b09660a5c2f580950e7a00a435f859b032e27ec4f581e70bfa0bbc29c8f8b1f4e227c2a7812c832f00a422780f50c2212641ee810b0bd612cc14b859b0d7e025439e85fb1f4e174417c85891f5e4124845807b032d166e4b8896d12d617dc2d944b38eca02521eec0f5012a113c308849900520f742f584b30b362834501897b13ee0a6c2e9c5f90b65166e39e859b12e225b44b585f70ba23d4a2cdc6bf0b3627ec4f3829b0bf616ce2e88fa68b37079c2fe82ef113e21342cd8a0724ea27aa2cdc2ef113e213437589ef0b22070a259c0950e7a11d65058977140227cc14d858b05190f7607a802907b90f7e0508e4287bb113c308849907ba25c44bd896d0bee3bec15081c912790f76227861109320f744fd8a0d0bfa3bec14781c912a10f7624c829b07ba17e477d43dd8536280c2fd8efa824f16d47d2410b8b66042a07ac0f507ae041c34c8305082e1054393865f0cc2104c186872d09661cac1ee802f089a0f8c0ac8029052e1d6424c873d004a411c1ef801f11fe243448489110bf2164409343df882623dc4b3933708ea3bba07ac3df004e1d7407a4499882e104c3ba40f589320a5c1ef8027004a411c014801f0a6614d407a84131dde3bd477887f11de514960f585158b5e160a24cc2970052104c777829707be009c0148533082a104c77a8ef1094612ac4b3447589463bd214bc7df052e0a6c4db43df92ee0f7c0838a0b0536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aa41648b4881eb0a9c0fc859d0cce1d142208ce3012a419c0f28bb925a2035e46184b52652279204ac41708260be42bf407f882e104c35e86cb0386268c4b983cb278d00a62278417082600a439e807f012a035c15885250c1d035e4708337080d025639e801f0aaa126404a80d7070a03cc083873d012a035c34f801f0aaa1cf407a8d19074a101207ac28f1df5035e34f8499003e155400e802505660ac481f8d19208e049c0798107042a035c113899f0e8a26a2079cd1112e1025600f801d004a025415982b1207e411c07a80f3024f1b2c1e8838f06a903ce15880f312e6085c43740f3893215540798107820e0d1c50641078bf617f44fd40f597de2552079c215042e15c44d1822701af352471a80b11b5502561c2801f012a0e941c7835d0932155406b8a0713fe28544b989a312aa17dc0f3826c81af08ac00f40958932007c2aa8337004a4eb4200904707aa08ac50389ff142a25cc48885f705360f7a03fc01f00fe24ec80588ef094a249c08683d700521cf492d850f0d8a1a640358417082a24cc164822b123e24dc190881d0c520bdc40d902c80ff00a474d801e8053007c3b181be804f0efc1f5401f80fe041c013801f0052105420985330a6a12ac04a80d701e607440968ef101ea049c0ae85d113c612d4508415d940e12d44ef412d882a1a2424a412793a217444e640f5882a27bc4eb82ef096a21c44e440f380fe041c29a8533004e007c0148413082a12ac2278eed1dde3be47788ef51de6121c2f584a30d0e12544e240d7812a01fc08385350216009c00f82cb0052113c2268417082a0cd433e842d0eb2422c32f85eb0b1216ac36b83911dd60bac06b921920da0ef41ec8ef31df201fc083873d004e03d43738939137e143447440d7889e17ac130409580fe041c013801f0052113c2f780950ece10b40ec8ef8812b113c2f7801d207e01fc08385330e7a009c07a80290eb2025407980d711be2b7c4a840d781ae246c4aa88cd128a027c1be8da881e7025403f81070eb2113c2f7801d207e104c20a8533095614d439e8027003e03d4014840b02ba03cc48d895512a225244a289470646198c2ce8db1096a4ab47ca8f931f1e3e1423385bd0ba218f401f84ec81e7009c03f8107012a113c2f785330052035e209841509563bbc77c8ef11dea17549be409580fe041c01383fc80ff007c014832f00fe0f5c3ae840680ff113c00f807f073a17bc1c4802f089a0e7c0ab80270052104c04a86d70a6a3be40ec8859025a10d49538cd51892333c6668be919962f14664407f803e0cbc16580f50052105c20983ff061a0c2c21088e100361a1c33e85870b720d8a013c01f01ea00a416d802712660a84172891b07a635aa013c01f01ea0b6c1978029053a0a9c149895112e20e74571401f81ea00a4227802500fe0b6c07982fb003e0d741c1836b01ae049c1538293040e267c0138970824f03d403f80f305f6007c1c180d706d60e041ae82db0052113c012893312362484172802787a2049a00fc0f500fe0bec07980270e7a007c2c4827f035a07f217dc91f054e26220fec937054e281a093d1cb1afa02a45478c45050501fe23a801f0b1209fc07a802900fe24e44c68a110b4e28040f2885f0f621edc3e7888b0726481c1ae873d080a2fc203fc475003e09fc07a82fb004e1cf403f801f0b1209fc07a8127126624dc9038d831111049e013873d04fe0ca403f8475003e1624093920711121ed43cf885f03ca16242d3863113f5049e18e80270e7a162450385a713fe07940ff87b10f6e1f3c43982d50c560d741b585f71346472c50a407f81ea09fc00f847500fe0bec093873d005207f217dc589123e26244c6898b013e22242d387b5130e079442f41fd80da16240fe8937142201bc18e8329117e169c4ff812f03ca033c96641fd80da16240d6920706ba222444187b50f9e45e406781fd0756446c45581211de107f6036858900de217c0f2812f0b4e22e2093c01f0b1209fc07a8029004e041c04a8939131a28441eb806f15de230203fc0f504fe007c2c4807f03fa0bec01380291dd600740ad809708ea316c01881d50ac6049c21a85350192345217dc939131a284475782010cd23382093c44f089a105c20a802f02ae43d41c5810b0cbd01fe23a854b0052007c03f8eeb086a03d40148031003a35340ea931b08b608dc09341fd83fa0bec1948383123e2b444c542fb92722634508866915a107f60ad835d0e7a1b8404a845314160da44c6407f86ba00a425984750052316c00f858904fe03d400e80250e7a158c03f807d03fa08043db888b05f626349038a1085f70d741948ad113160dac1bb89a31ce626ea0fec35d07561084876407f8b9e01fa093c59b1a2901fe07a8031003a07541ae827f0052098404b812700522fa46a380f5006200740ea847518b6007c0128bd70b4e353c03f828303c202a417f937880ff007c2c4827f01ea00a401290471a4209ac48e897112ee25cc28682fa803f03d4018801d03b609fc07a844f082e104c00f82db01e6009c03f85390b0615fc3ae8c4481e703d449c82a7141501fe00f827f00fe03d416d801d004a502c03e83390052105407983ff239a0f4c1eb9025137a0b9449981fd14150b96153829b123903ce1d182e481af232415388de80ff007404b80f5004a007ca05807d0a66) (ReplayFast.packedGroup 6 0x66c75389548457064c00f875f13fe1d54227861109321102103c3c5082e104c3f986c30fd243849a8871f276a25ca0c9c0d7003e1d5439e84170826064c4fd8a0d012a0f142c4822b131219a490388811106222c87087cf211e08b410382cd060e267c2c386c30a61081e00f89890eaa1a6c06b844f082e105432f867f13d63fe44a88207133e2374308849907b908b606b801f0eaa28341e2873d00521af4365871f133e17d43f9849905b508ae00f8755012a162406b8a0d078a1a6c193873d0052105c20a841305961a0c32f86bd0de208ac440888b21c2423c38f83ef0bea3ff414b422b8d4e199c82a89cc8327064c115822d0b4e16bc1ee80d70052091c12bc2db038a049a123c01f0eaa035c34d8683082e1054165865f0d9604ec193873d266a007c34d8683082e1054165865f0de2035c193873d28561a9c33390550b4e2722116c19301ae0c9c00f87550e7a280c15483c507de1fb485186a70cce041c4e5422b8326035c193801f0eaa1cf404a8a0305520f1411389870d064cd439e841728561a9c4f386670ace272c3808840844f0c9c99a92068327035c00f8755082e16242cb859d012a24ac497867f0ace17a4a0582a903961c0c4a78215130e0dcc77540d7803e1d7c01489b71376035c2c485910b3a30da06bc0290e7a007c4db87551386089c3af89bb0326105c20a822d0cbe1b2c4c980d7113e428c378822b0d4a175c5dd422d8052007c3aa89c30ebe26ec4db873d0d0219fc34189ab136225fc7af888111122124870884501ae264c11689b30dd6258c46e9005128908b639e8029003e1d7c4dd89b70d0625fc33f89b11ebe220c3e783210b2e1a044d58661045a0b6c4918eb105b245e403691f7116508b600f87550b5e02520c9c2cb059a25fc4c983210cd2035c44f90a316561a9c2c48591186d035e36183cb082e104c0c9871f01ae258a113c029003e1d544e189b7089e1a6c95389b30bee33e41138d091a0200a400f8487045721044d542278052007c3aa89c3136e1a6c4d985f70d3a26b422792a70ebe26ec28289ab096a340210ec16304e1081e18d835f05a907660ec898883c307a40f0420186ea0fb20ecc98f03a3105c20981930e3e257c2fa85f71ffa261a0cdc98b06e6255209dc3c5077e26a2093c29f0552254206bc5f50bee3ff44d940af848e2b5203ac6650b1a1a9a014c075024e0f541e8802523e60c1418780af003a035c04b8029003e105c20a83a1074a1be409d4127815e007c03a81270336101a09dcbd1005e11340ab801d11b224040818995128e087409d809112ca35ec85f829d124901d60578075003d070e189828083370e941d08337169103ce181830f07fd02be00f8763051601ac40d801d01ae025c014801f082e105401780af02aa274c46c869907ae496c22980f302060744297819a82ab007c083c415118d02be38d828b00d6206c0df801d01ae025c014801f089a105c20a802f020e1d1405783a1071e0e940ab81550df2070c54e908711b2040424741c3882a070a0aac7450e36007404b844f0d361a5c953906711c634642fb8091183d02be00f80af02aa1c520e1cbd10c2902be014801f0a0a02ba0aac28b00d6206c014801f089e105c01581550a0a1d5c8914155851601ac40d801d01ae025c014801f089a00bc0aa89cf11b2421c37a80fd02ae066a0aac841003d041e014801f01eb105433940d7803e007420a802f074e041c145812700d6206c284859501ea095c06b918d258e2f4408041278ec6007a083c01f074e01d206bc3a7089e113420b802b061e0f441ea9123197102be11589ce8053120c00f844d003a00bc3b18029074e14242ca80f504ae062c89681548053120c00f801d005e00a485880f301fa0c3400d4029803a035c01481f9090600940178103020e049c03e801d005e040c46f88bd015e01bc6924127803e1d8c19c8ebc820f007400f802903f200c41d281d481af007c11580d681eb007c3b183a70a12165412b818e81af03d42c48029054e007c3b1806b1036120c2268417003a105401780d7024e262c18e810703fa22fc19c92c703862a8460883a70d32402c0ac81d883fb01bc16c92490401070e014801f0ec603d42c480d7024e262c50a81c312e607e4018801d067234ac0ea41d991c6040c0e8c6f9091d070e33a831d054e078c1e685fb03fe1ebc3d887c50f9e09bc16a82d901420d7445f92a31221041e20b841306160ef41e988e107aa0f5c4b985871222078c08380a1045a07fa093c0d700520a9c00f876300d6206c0fc8417003a0094209868319c603cc186830b07a647cc47083d5003625cc2c3891100fa22fc08380a100de348a079c7630591035e00f8029054e1d8c035881b01ea16240df832b0e8a070c093868319c6035c49a80f307a60b22093c763131e0f5c92d900b094a143c09341c3803e00a415380f50b1207e42208763037e1d14333806b1036338c06b9137126a070c44180f312ba1f3c1e982af05b2406446140d78976035a0e1cce30e8a105c20a92d110fe07941b3906713521a6c365865e824f23e495c898081eb007c01481f9054e1d8c035881b0ae204b40df80f5024d04b620b84150a720bdc34d80950cfe41fa093c01f0ec601ac2b8881b037e11046718a1505f2025483385f71f4a21946f4801f0ec601ac01280bf23e6)) (q (ReplayFast.packedGroup 6 0x4fc2197c46523590cae39787250a6d0ca636287550e250c8e04680c500650b2e243847081d706e4026808b071a4f4c0ed827f01d203ac1654321861641c4806431d849a506a17cc24d05f10c6e24991e6860b285c89e819d06a90bee0638bd920624d6a17cd0c903020b8c9fa42f78e1a060412d82e307720eec1e8835a85df121c2a7841885d713349d842c38b8e0b0a172c0910a890b6e26c81e285b31cc430842d78ad6048a16ac0991f390b3623f820a85974ee491742c98ad224a2161c4df03c506163738f0e82bb059c0ae405d804601740c281d48567170c8c242b1818a47fc0fe42a184ce48520e5c24d1031048e02a81ca803b0074091429d803a29ea14dc01d138d0a5e00e91608527007454c428f803a0eda146c01d0bc5069e00e81a6834300740d0427f803a1f1a137c01d205109b600e91ba84af00748f04253803a4492123c01d0c11039e00e80e6845b0074979422b803a2642113c01d0d8d081e00e84d48403007493d41fd803a475a0fac01d2349079e00e901e83c7007422b40ed803a03b20e3c01d038d00ce00e803283c3059413841dd8b7e361a0ecc4a31b29074612d92de839709ac2e08f62839303d48a941c58db629d49f08270837f02b403083e30355003e9448418801b1334007800d229d066e36a8358832f003c99c4193844250ba0b0c19f058250f4942415d8b8213341a287ab0d51055634d93f88277048473f412da3c6349a094c23d15a9049e01b803b1b1904360c8819f22ca09c2083d21904e103d6094801a81af3e4c4328dd281ab1a148884095a48e1c3491d4091803a07bc0fa803280ff00741f083b680eb007489092410e6d01ae01e87d9012500c620784c7228100be8758270805707a4307402980523f847ce861f1fcd00a60148f9b0c2e3e7a014c61b0c4a3f8a012c3012205007e7d08e650166378a00ec029012226dc00f803100fe024450380950b1201d403581bf005200740158025005e104c3a38a0d19c60c1c40d854505b6049c0e48196812b162420b84130c9219fc129812c812301fc018858900ea01ac0df8029003e105c20986291842206c671812d0cfe42240cb407f8062162403a8160806301fc03a8029003e00c44bf809105ae421c4d588b3120e0b6c0fe8922812300a403f803112fe0b0c0488075037e007c2278c2113761b14805868f0642055447f89ab146626b4086881d096a143c89b90b70e6e22041de83e10cba40343eb89630b5e078c4914031812a024403f807500d606fc00f87510552206c06a900b19c619dc4c5891105860c6c1e18a3313c21a5408680d701ea27fc083897307c207a4018801d03ba0ab40128a8e820f079c2fc909e81eb105c209852481af024403a801f00fe035403582a91036110467140d5855201d40df87490052007c610898f05ae421c4e988c3120e035a04ac09100fe01d403581bf0052007c227801d004a104c33f80951036338c61082d7210e1694662860d00fa03543a4898f13a6230c06bc1fd1275035600e802f0202270c4bf89ab116626cc49180d50bee01bc694409580520b6c15482a103922512048c029136e007c03a81bf0122281c3a38a0d201624341e186c500fe262418d8155139a28cc4ef815d021a207489b850f111623f439b908f133e0f841af829707d1024603f898900ea00a400f82d7210e273445e890705b607f4499407f80ea06fc014801f05961a0c671807f136e28343a3940f140d01fe00f86830596338c03a81bf0052503c6104075803e1d7c03f80750276041c06b8095064e1cf404883c501ea0fba09dc5691f1a072c0cb40f58fd243843f690a301ae0f1404a832700fe007c39e86a70c66199c38f85f701e9041e03a80d70052095a048c0d7012a0c9c00f87550e7a28341548091266a025403f801f0eaa28342c880d7064e1cf43538667020e274a048c01f00ea1a0c16580d70eaa105c00e841507860f0409d891912f61b2c1ca839b11ba197c04b88eb12ba02441bc8c0680eb025403f80d7003e1d5439e8075141a263c2c882a9240e222c84787f31352089c1e18919073608044754075803e01d401482db0516113c3aa807f0ad218340f0829680eb035c1e2819b0326035c1e28095064e01fc00f875f0e7a105c20a81c5133e0b3436583ef0fda428c03a920713d616247c6867f0cbe502c10a8c5e838b025433480d7064e01fc39e85f71121064e06b8095064e01fc00f87550e7a26242c8819303b218cc9ec419b81ae0f1404a873d0d86066c4c4819303a1066e1af87f30fda1f441c94193864e4cea04ac07f01ae007c3aa875f0e7a281c50a82a90bee0f1404a898b0326268c361933f0fe5064e06b801f0ebe02543aa8a1500fe281c2fb82a90ad21cf420b8415059a1b2c0cd839911ba25cc0c9865f0cfe065c14689ee8337262c18d83c50e7a066c1f587ed0fd21f44870871f0c660b5204ac01f0eaa1d7c50a807f140e17dc06b82a90e7a105c20a82cb0d0602544d186cb072a197c0c9c30f06a902561e286c30e3e228c84783ef064624dc0e2895506c20fb203fc0d7003e1d543af873d0326281c50a89ff055202542c4807f003e1d7c0c989ff0d36105c20a820713160b2c341865e840f007c3af819313fe1a6c06b8a0705521d5450a873d082e1054169820713460b3437986ef0cbe19fc4f7822b11ba) (q (ReplayFast.packedGroup 6 0x201c41c880910ce15ac237861d0e3a02845b54029803e033c82e8d5f1b1e365c6c880550ad614bc8418d951012201c251876f104e209441c85351b3a1a8c30e871d115a2dac2d0875300de02f43c5879d0211007e16a801f0132363c6af8d8d1b2e09a402a861f0ad6420c0918f63100610f43fb8d692312369200fc2d5003e113c11a80291fa639547ea8e9f016a16f402085411aa900a614585f50052125423f8f3c892b0a2c2fa80291bfe398472f80411982116c2a78494846b3edc7e085b51cc208d471745b5851617d4014847f84d215ac2ff860e889f35846ed8ddd08fe373200fc2d5089e007c2da8f270b6a385c7948e81016a16f40208d370a83150486245b58b6a3d347448e1f1e66116c05a8269231234fc3fa91b7241a111c98f815b04e208dc77193df1e1116d630f856b0b6a37d430a8e208b6b09a498785ff10161e2451a81910b6a14bc9ea401f9b1e0a2c3088de71ac635cc6ea845b23121fd440092910a5e007a308c61f0ad618446ad8d650c2b0104660845b0a9e4dda308c56b0c3e0154134930f1ec617fc401843d1aea50146eb444f9e220b5478c8f1b08fe385216ac44f0c2218542e78d930c620b5230ac6150c6618c477746339b1e185604c86148c634a6421b46159abe365c6c88d690a5e4c3c2458d95100e14d441289611b39184622780991b19113e308844f0c2a18c44328f908c63113c79e8611089e185431888651f3918c6660862b846e419230acd611bb635c46ee8dd31b9a4c54315444f8c22185422788651ddd113e22788651ded113e4328e7b1df238442278ef08c5701049f6930e8c2b363c30886151bce358c6b98dd508b601548c487f5100222d42978de28c2b18446cc8d5f1b2235a4227c45b089e4622308cf1b1c2a3c4478c85ff04d63b62307c1231ef1183663e8c0c8c1302cc77b460384d6361a24cceeb09323bf22fed21d02ad17ee81e92108bf313840b945f789121e621cdc487097d05ce0b9839a856b0854023807d0262093410a810f05fe0bf41fb82b4863b060418e45f1861a4cca2f1c0b31de1175e0598ef28bab056c8ff883c8ba702d46af423989c2078a006c239001916de993838a87bb131c1ee45b582f2136c46592088b5f048483a45a5816634722b8c2390b8215c21bbcd1304e20ddc697459b89b605d415845199a7614646994595832a3bd22b8c087099e4a1a070c48b0242038203fc69900fd158e7bc83451da1082610489a481f303e424b45559482293c1af8a4a8a8b0e941d444dd8b8213721f4c3e90e821d145b9435782424e9c25183568a730c449af4531833e0b0494780ad07b20e4a292c005265914660b382708a2b3bc40908e7a8a1b4c9c0328c7d01160a0417f81f3085e242c14744dd84d62e0a26ac16b1a49134615b828e8143028430143b98da60ee2205c40b1e690e4e1aa86d30725061636f8184820b2b9493e80cb003204141a88d6e89673bfc0cbc241032d0ee636a81e2869f0b8c12d8bd902e60e6c54b93e917120d3c38483b887370b8c1cd44aba43e1de499744a981824a448fd887a894b011c9ae807c89331b843718f9c892b15ac9bb4479a35e11e407e447f84d217fa23ed04b232e416482192be88f7128c2684475a43e21442ef4473881a121c22544718082431222bc54f0b6500362e08267001a44aa229c2a31735113e8b8930e889b202c3c48a34885b05d42164445890e3072220ccd911690bae41482ea86d30c541b4442da03a47fc9b081ae884311945fb42c98592145a20bc459090e45cc948431f863e20b48c14415a42e368a209c47b08fa055a205c1211d15100603291db27924ebc03443ffa3e250621fecb07161e0d7c58c43ef83c60fae94a842e87d32dbc39f8b6c846708fc11943e3a84e1ccc36781e287bf095417643dd810e188423585c104ce4ecc5c143d796322e8459a43d596da1d1c5a843d188a2136426b92f70bd50e4e1c9906d011a078a16cc27d05b10f3604581df00c2071a1dbd399076d0bbe22f82ee8797187c9b342fba18e0bea0cbc45f032d00be047802e85db0bb41e64235847a08d21dec08507950e9682183bc864b11741d242eb88be0baa06ac69d01a90426192810881bf0c1c06f41a384a6068a1e6c1810be108d630d82348797103425443c580722ef21e1c4611561037e18880de82a31a7c0a841a1811a06821e0c461283d003e22c800e877f19143298712877b21d482c81d685bb3c5c0ca8e14854b4564789429989ba305a14ac04707fe43b416e401980324c1a015cb47066e00aa148c295159e2a341488ab6852b0a9414c829515090a9654182a515590ede8e5907920d908461088abf15860d9456043ab87c601d21d2c03f18850e8e1a28b8c873b2cdc588836b161100ae1e3802b04490dee026936b03b600b40db80fb269e470a015d00900550d9e1ce8b4d06f62e2c1b38b8e873f2ed43f58b9d0ce21d2c5d2439d87ca2e1c5a6439b818a01348298102872b1d8c3ae8e51255d0e4e36a835487231bec5c4438fa39641e41aa438b95b202a21c4c04506450e161328379868a0de21c0c16307010e0e263837c870308fc7ed437d891a010423843798472059c22293df0fc10dde01f8a8a86eb1334238437389b609ba1b4c04508e50d8e9ce9171274d0d6612f9330868f09bc26c82b30aba15945a9433588ca) (ReplayFast.packedGroup 6 0x26406e40f581ea01b402e85f5013a02d40e4812f1cf6145424580b1003e13a424b82831daa09ac51e41c981ea103402e846f0106027477c85bd08b60724047801f273a1fd43b584cd020d072602e80b11b1103d602e865c81bb02c402e843c814b0a2c3b4821504a203d415c82bf01ba17c41f98683056902865c492c880d316242a58cb70cf1017605280b100ba029404e85d300ba029404e80bf177d0176052808f013a0284026828b1d6611bc04185f50b1215bc128805d081a00fc22e81c908662f9469785c104d60a2469d848708361fd43b59421099a34f4138808d018a4a4c0348ec700ce14cc15b83a51a8a244c30e86a323da312c5b642b785720afc1e984d085132f941768d330b360dda0e4c5f5013a02842b782510b120a2c759843701eb013410a81c880bb0a2c7598c691a6a085415c82bf0be20f4c02e8289094a03d494e40a1814a02c4052809d014202fc2fe40a1814a180c1458eb308de02842198d3517ca3494697845d0b8246243fe87f510ce0adc24b8d3b17a60ef4a108c4b04e234f404684a705864bdc8fc42b78a6a14bc6a284dd1a790286301809d04a20a2c75985f5014234dc6368047042a0ae415f82b70be20f4c34740a18142180c052809d04a217d498788030fee1a4469a90ef1a751a462c4828b1d66011c10a8cbb0cf20ae415f863d056e17c41e98c690d1f04c48a940a1814a02847888e811db611748c485350a5e1ff47968f2510ce1372050c603014a4c3c40187f7014234d4692845d231102862c480a504a217d40238215197619e429a852f261e200c3fb863d1e2e028478f4603814a02c4052809d0ade046c2fecbbf1a6915be052809d02363c6c69a861708663c4416b8ed881fb138c27292f724890296432868f00a2027400f84e901fa3634243939d0ff620943ff877708de180c3fa878515c2365c2b680a50322094422c840d0106361c2e094210ed6365426284cd0a6609c46ce83a518aa477430e86a307260f645be456d824e01b40978d69092e048452b80710b3a130a07ec8651b321a3c04e801f08be16f40418d8d081a4e743fe87f5122e240c6ca80fd1b1e10c46c68d970a9e26bc23ec5331b3903f604e801f08be11bc0418d8d081a16f4347939d0fea1dac26682711206365426484cb098a1ffc3bb87fb104a2004243812717ea11f408f81211ad247b407e8d8a88fb1a3c23784290ada15bc5fe8bf900a20a2c038853309863674350879b10bd03f6062804d09d2047c55a815b08fa17f407e41c9857e0ae41e982b705120c4c0e4929c81bb0f4c15b80dc8d1f193c04e8865003e11640418d130866363c02a8d870b8200c46ca84351b2e0b5c299861d1b3919e62a586792116075a344cf651e1d17562ea89b90d6d1a1e3fa92e88d0b4e74a1087f48d07017c14440dd842a0944023916f01b91a0622d92910dca200c74887f727ad11ce22c846f010616f437384728bef117c93f86e7234500e601d80388843103c21045d588be17da23ec5d518dd0da6023847c8467058c119430986120da233ec45922950f2e2288bac861b119c1e540df85fe037a033c30d00cd19ee27192dc8cf3152c593403188ca00c233ac45f273519ce206880e81d71934075405d802a0172338c49716f519be113870e8cdb02fc2d04669816a3be2333c4311b1d199677a8661882e3bba32ec0b51dd9192605f8f148c6f34ec05a8ef28c6b02c408d8d348c671334576879709e118c622c86e489f7128c40388252619137630e84dc89eb13ec21d84f48c2b10cc77745b5816216d2308c0b31dd9174e05f8d34885b186438e842c8b6b02cc69845a1816234d224ac0bf1e311136226930e88ff206c6044367873e0d9c787442d91760f8c53742f989b610b200fc01f05f211fc70d88651de602d421a8d3a88ff364c17cc01f08620be424a85a11c2e386470a84351a3a41746fa852f1c3a4e9c40187f705aa11fa227c44f1e21168621a852f0ba6168482e80990c1e00a62da80b51dde3be40148ef48c1f34dc6928d3d021235022e9cd39016a3bc22dac0b51cf516867768541816a34d224ac86505f1113e73f84a91e2d0be66af8d8d1b2210d42188d131b1e049c17c8d9915c210f605a8d8885f3357c17c85d31b110be622d85bd081a020c10b852f1b2a4a442108803099e1fdc138920505aa120c6b482f9248d0c762978d9485ab116c408410988b61b9201cc121091603040af80db0f2621ea014d2910072122c9f6401f803e00a470d8d9310ca3bcc05a84331a7500a600f802920ba357c08482d51b22365c2fa85350a5e09446ce895b1b2a0e9430e9142821341746c8810905ab0b546c44109a0ba36346cb8d990a9e116c30b85350866367468986a3206e1ff448b876f27f6168c37081f9063a362a014c01f005210f4219844f016a387c70a803b021211fe04c8e20889f349469f8d350082042404c8d40887b357c16ac0b50866344a11ac7c10db502f605a8d128053007c01480bd003e364c014c02910ca39ec7768ef700820424091c0991df10426315940c805335a46cb8d910a6a3674351861d1b1a122c219812f1a26048452b896914d5007e00f80290212386c79e8f230c3e15ac0918ede821341746af8d8f1b2e09a402a908310161e2451a8191142e14bc0ca8d94805300a46c980bd90ca3bca050c0552106)))) (q (q (ReplayFast.packedGroup 6 0x72c8e082bf05720da41f98273056e4bb48648309037215d418b42b78b52173c24b82bb056e0d4408d83271ad10d4666f8d8c864f173c08d91890a9e361c6ce87fd0b7e1b7c31192e2857745642448e7e856f2d6c57f859d16b90ace24a8d9681a7363c08d8f10807b3c5408d8d92805300340148f1d0a5e00f482e800d00523d2474680d31ea6026401e40d3801a00a401e845b0dca3cac219805d9a8600e605a88651df500a6297803d01a600a482e8039056e3c6201cc03d0052170c0b9827106b20acc06982b7007100a6159802900ba1972014c03d20ba0acc069805d057610c401442bb816a3bda01ccf451d1200e478442b381a600f404482bb0b860abc5f08be51a7e078c65e82b3231e15cc1e542bb81a617f401e905d057600f49068435236e10cc1388f451d12056c2548f26857734fc218860e81a700f482e805d01a600f415d85c302e60d64138865d016a3bd473d80391dd50aee02e80d30cba00f4069805d24c209c405a80831dea3b5473d8ef908da133c2df848b0a9e116c33940d38b1200f402e82bb086e00f48db817f02b6483413882af00ba0aec22780d3064e3a1c7708b5f1e8d0c9e1938f2909523a2a193c45b157a39e43728eda81a73be422d80d285770c9c15d91b4864f10cc6988d351a822af4697405d90ca00f6006803d1b36017416ec0b11a850a2621a8f4e80bb003401e8d9b00ba03fe0598efa80bb003401e8d9b1e3a0274052811a807b14bc02e803d013a03fc2c485a1017e16d2084c09d0cd903fe01e8437007a017408480ff0b6a02c41458eb312a6170c953809d035234f40ca92bb04a2152462588f1224509ae05a8ef48213073407fc5b5013a18d202ec52f01fe0174138803d051103fe297803d1a2610f401e8d1300ba09c407f8d95032a042404e81a91b2e170c29a8af11b3a1a8c4878af925920a6c26c925d15f609ac3a78af281ff017401e80ff0a5e09c4144cd131b2a065421881099b2a133c5a08d8e81ff0174297853501fd017601e8d131b1a02740b985c31b32017422d8d691022122c09087fb104a14d42978d9d0212130c21886a31b2d05ce04684db03c500f621a8173007a0b742978289086602cc1388ef51dde065481342898b8610cc29a92bb0512462a16ec52f007a09c46ca8195099e10cc8b58d8e82e710d429782dd02e6184416e8173007a02cc22e840d04e23be477b8ef50a9e11b4267863d0fea487c76a42dd82e636646c68d971b122af46c34173807a09c404e8535086614bc07f811b1e2e0b748138f1081ff02740d48d991b1a365c6ce8d95032a05ca01ec09d011a136c0f185c300ba10d401e40d39cf63bd43728eee80bb03fc2cd403d8a5e136c04681e30b76170c01e805d01663be47768ef50d02185202ecd991ad236346cb8d891d7211c201ec4db011a078c2e1809d0a6a10cc2978109023639fc76c8f1b1e323c7c7888f17007a090c351846900aa4a44251805d1006201c3bd8825265a034c25e41099b3235a46c78d8d02123652176c2ed0315009e53e873d0b9e0a2c3168873211e0a2c2e188c503c61cf495d825103361d8c3af8a7314ee29e453f832706c2009a18dc5c30a4614a40f190cf24610bb62e19021075e17aa16bc5c30512096c92e42bb8b86022428081e2856f170c04481e30a6a0f2c14d85c30b4e17aa157c5c30112078c28091b684ef0aec15f827709a50a26728832124b509ae2ab82af246106be26d808d03c60c6c04a40d98b86036429b40ffa18e14bc07f41738d4605ca07fc08d09b605d40628a17227a47fc0fe81af06a24d1418a849101fe48ec29a8b8482e7153c3118af920862bda083c5331df9037637386df0d1101762138807104a1302006c09d001a007c0598107013a003400f80dd00ba34c473d8eed08ba05ca134c2431da9041e006809d003e02cc04e805d01ba003400f81071de63b5413584331dde09a477b844d032214bc50b859484d3017404e800d003e037421a81078b4a34c2006c107013200341448433056e09a47728e8b1e523c6c22c91890ffa219c21a830d1e9909a6006810705120adc134931b08660b5c2ff82ed086a3c641788f0885db10d474442d78c363a0476d85d51e010ade144843300ba3be476a8eef04d617fc21a8ef6851317d402e809d0506003427480dd1a62350469282690c3612243384107801a041c14480b31ad2361c6c684590866363c8c487fd10ce10d41868d968513041c02e800d1cf636242308eed02e710cc77791890fea200421a930f1ded041e06e805d020d048e21a8d96820f0dbc698400d82e602640b9812304d211bc08391b7088e056c0b8817d046e09c42668289081a1164243800d1e163b5c2de921f056b4dfc8a7400d899a00342fb8ee485133b642598f1a820f05cc06e8d411a5e041c237819726ca34ca0b9c1230166361c06e8d13086a365c30f843305ae363a091c05d02e6048c0b980dd00ba34c48db817104e213340be8eeb02b611cc776417380ba11bc0418d8908c23b542e0817304e21334776840d090e1dac343417380ba3b546c480dd1a62317c62d84e902e60d3c7768eeb090e05bc0e4c23f064905ce02e8ed504d617d404e82831b12037469884e91df2090c7768487007e07240b984e11dea10cc33041c989d209847758b390dce415458d8b3c81eb05fc8db40dd81ea) (ReplayFast.packedGroup 6 0x3c0c23481971db9048e0018123042e026479a412384ee000c10b82b5081e11a4789810920ba000c04e9219266e116c00181231e623cbc76e84c704990c2614c902085bb078478a4265881a11648a6424d8b7e08f41329155229e1e1c44e4109849a042405882dc81fb094407e42dd8612042208ac8651de1042616e810900060454136852f1e5e0abe2798270822b04540018d39000610cc790422982663bc208ac109000604541148f311e5e131c0b5837c8453000c69c80031b223cc479791b7098e056c1be4115881a170c0018173055e11743ec82711e62030408a91b30f4608a476e42af800634e400182af1b21042608480b102120c2605a82b384ee048a084c1090566093216ec0031d050ace159825703350ad60018f208567000c13b8e830006010421a8f331e6a3bc4144cb3b1db909de001826b90ca364212bc09d023509360018f12842f000c6c8419b8166048e0018ef08213000c69c406b88c601aa083c6550cb2173436040ff8dce00a2069ce51064201d205ec4870649017647e934b246100f68cb8a9e80734e640cd81e2805313340b39394801b1a8c5a5806f0b45001636f84f08007003400180051a8600a401c8d9a8053003400182dd000b00140068003005202646cd4029801a000c07f8003000a027405240058006003478e800d000600146cd805d001a000c1448029001a000c7a98f1d001a000c4328efb157a3b9a014c00d0006366c78e8005801a000c04e811b01fd000e00180990079000e00180bd1dda001405a85fc800b000c05e8eed0a82000c78d80bd1dda189476c81290b7e00a478a845f007a020c8db843302b63c44207846900aa00c478b85331e3e49948ab847510ae1334817827109ea05c415d4003807a034c00180890b86078c26288650212048a001c03d01a6041c05e80031a5e02d476a4003817a00f40698107000619a46a04003842e121c05e803d01a6041c1268003016a4c5c98d815b156a3baa001c5bf1a6204a412b9183240a3494002800326ca06849098d3304e21efc3d392f884af1ff448b91570a663512126c5bf08b2121c206824d273a1fd4553826a849b16fc22c840d1a6234f4132812908da131c55382b4842f02f401e80d30247041c0148636820f00a421a91b708663cf4771815b1e4e01548d08f450a663d440839299213209b477b8f09070a09c2083c4351e7a3d442438447046e46dc0ad8f4d24c621942df84f51dee20bc48b915681a700f4044802901a6041c2e181e3098a219431b81098b8609748da8bb124ba056c2a586d9001d041e069810702122af405a8d40821302d46974107807a034c432810908b210346988ef91daa4e742a785bf0ffa1fd455389171dea09dc083411f9a8a048474740d3807a026401e8433088e08dc8db815b017a0424069811f1dca3b6c177854f00aa46843fe8ee1122e14cc8ad8ee8823f00a421991b702b6111c2c48abd1e524c6c02a91a11e163d1c2998f5506d21c5499186a307ce1b8c5d140d3821211640148433088e08dc8db815b1df23b5477782ef0a9e16fc02a91a10ffa3bd448b931b0a6612642f040bd90ca00f605e8d8d007a184205ec03d0052034c08f80bd007e175c24383c304e209b40598ef70862199205ecd891b2e10d405e411f81a600f408f85b5007e048c24380b308663bbc20b8ef504da06561e18270824700a42eb411f807a362405e85890052364c01e8d89090e034c2e184331b1e047c6ca853315e236743518629175628149f482572725047e02a80291b262fec2e192a7098e4684318916b02b635a40c88195203a0d3c46884e5071d034e01e80d30b6a10f468940d3807a034c08f84350c11047e01f840d0212121c97480b31df23b542a782430b7e13b42348614821300a47798edf157a3cfa069c03d1b0e36646c48abd024501460518d92807b0a2c759809d01a600f402882c50b864aec128918b254e1b640d9810904e1003e243800e8213133408481650b424e5408f41b3811a03f414e411f807e121c36483c3020a34f2084cd8d1a26121c09386c9183a3654266810584da09c2028c0d3005202741e48d92807b034c014800d013a16a401e858900a210c40848bf917fa36346c38d8f1a26041420685bf08d2049c9ce836d1b161ff43fa82410f82200490f93ab0852132c264855103650416069803d0b1225d410b8431049a0274014805105163acc0e582b904c619b45ff8d8d1b1e344c6ce8487024e4e741b186df0fea1fec6ca8c1d0f0a40bc2668a3509ea09c40c8815b020901463248d92807b173c0698029013a00f41598051013a0acc01485cf007a16a408f85cf061101460698051023f16846c6405181a600a42d485cf013a121c08d82ef0a9e2ffc6c38d130ffa1fec3ff85bf00a2049c48b88250eee15b408f8d9d04ef1b7c31185d8823f0b8c126828b1d66072c1fd81f904ee01c4061811f23da4a94138815b06e9034e014809d01a610d41458eb3056e0b12193c11b1e350ade10a8433008e170c95d82512316394433f82bf0aba0cac834853d06520e8481581d481a710d404e80290866173c01e85a90106034c02a82b3056e0c9c184c11b18820c22193c5cf1db23bfc2df86e700623c5c29983690e2a3c7c351862317850c262e7811b05de153c6c3836d26e21ff215bc2b30b9e08541458eb3049a)) (q (ReplayFast.packedGroup 6 0x13040458265058632c426a8be517c2037c69c8d35090e0c941e1823704e2436431c82c1062e0d548868221043d09961328d4088231cd40d2841089df34d469c8461081a121c97487f50f4a34ba132c4fb04c9096669e846b20c605fc9b281711a7634cc616825884cb34f42788d3108d6118c2de80810a4a34d4206826527461e0c3fa836109de4ba2292c4f11a6204cc263846b08c60204927840d1a6913ee27d81330982135405ecd39017a34d226ac15b03c2283c26a44fb9a6213c60518d3489a332b413844cb95d22e7c9918b6e8967494c16b9020887702dc21e4143868a16d206dc0c10082036c3c8879520221fec0a1843b083511d6036812e822b119408a43958b860e52236d327014e0e2c102814503da00ca223c3e100e90f3e2e1826f01560f2c14d83ce887f495c39d841187c202b21eec527085d0ad61ee806f056a29ba1eecb3516621cfc59943cfa54217aa1cdc5b7208d08e6032823881cb081403081ab01c90e16211843684734f2421740898112022c2ca410988621342050c3850a82219410a810902e209dc206801f08be02249b2846f089e028493f8087047221449d18428870b09dc084801f10ca48e410a82f108dd0426084886504290ac613b9229089d042698d810908dd093612682d48213007c084927f10a221543fc82b1087e149427d939d0ae90ac61c28381273a136200fc08f003d096613880850ce90426223823700da16f415880b508be04241cd827704b20f3c87891510ffa185c48b85e10dce10d423a43cf88be14f425986e7026e4ea420c425984b2111a084c06d056202d48db815b086605f40b88865079e0424243846f04e2085426685f68213095c239852508d2103c08443cf88da132c24885750ada1034084c46702110e6e13b854f065b10d41bb42b1811e0ac202cc17d236d015e41682ee8013116420683dc800f128c2328487098e11643fa87fb10022054412902f116a109419a8517097a0e6c27880070012015c02c83cf0d7e198c196894b08221f6c29d863e8ba7092412184528b9b06dc10245b58b7e1adc266885a8007000c5f345a580062b222d0c00326b1167600187e6826f000c09b45958006357a2bac0031c1115ce0018e0c8173000c05c4571800639022b7c0031c4115b60018e3a8aaf000c7014551800638022a0c0031be914f60018df88a4b000c70344fb8006346a276c0031c1513ae0018e3e89bb000c71444d9800638aa268c0031bf5132e0018e528993000c72a40bb800602ea260c0031a3912ee0018e24896f000c70c44b3800637f2254c0031cdd129e0018e22892b000c73144918006391a23ac0031c9111ce0018e4488df000c709446d80063932234c0031c71114e0018e26889f000c707444d8006395a21ec0031c7910a60018e1c884f000c7184417800639921f9c0031ccd0f4e0018e68877b000c72c43af8006385a1d0c0031cb50e3e0018e36870b000c68f4381800638b21bec0031cd90dde0018e1e86eb000c719436f800639721b6c00318510da60018c2486cb000c6134361807e1174099809286b311ac2b8435186a228c45b284bb16b10d461a88a2f09722d721a8c4b7096a28da1a7c36506d628fa194c3d9015903ee010801501f50c86055827924b24c247e680ad21e6150c15e91e30442160a186c7a90f4e1f043bf852520ed0ad6536873f14d50ace4ee83e3176d0ac6274801e84ef000c70a42578006392a10ac0031c2102d605a8ef3000634ec0878e1a8427043c05241c381be44c40cc8537042632a208ac4a3183222d205acd3b016a10cc79140b58162016c8f990fb0bea045463b80b4822b0a2c0e140b5816217d437e80b10bea02d408a805b008e01f208ac28b00b647cc87d8a1302262acc0d581151a960a0208ac05b23e643ec1c481ed192102d621a8f3d18f631dc0588cb10bea43ec21a8423279e016c8f9861f0ad64d74252805b23e60a2c59685332032114a058c0031c35027611d883f0619009e4438d9e8007000c013809d003e09da041c66f044e315a02ac4df0d9a078a001c2150006045400180551e6610d44fe40558006020c12b80b508d2015413b8f130162420a12bc0031e6a026410a40b58006095c05a8f21086634e212bc2150006045210bc40d081e3c4206cc0d920c240da10ac027042d066e31091ee816716f412b40118dce090435b80b310a200442fd40d98a9e4fea058c4eb1005028622882b0811b0234050402781b202c40018d390336000c13b8f21086a3ccc7898055004e027408d908310061fdc1288047042a01a431e4277804e000c79b42578c322e0a126d07315d906a6267842083431184040840d26564e72091c12109f64e9a084c085099a19d2059c5bf243e4932013c0b3004e03662198003016234e2059c2b30166000c4fe40b38866009e08480270246000c79a8c710a5e02cc0588ef11a7210d415b40278212023c2fa8003013a048c79a8f13034206a499b824d114e02cc778853701b2062c013424d84e2117401f85c3000602cc7788bcb1e060e0476e41a18b86000c6398c71011a078c05980fd1de1048e2e781090006178c00182571e25042608480030246068410b886520ba4d942998ef11e5e09c47818f39070a3b720d0c24d02460424001826d0342375a126c1230212000c10b905d03424d947908f2f04e2) (q (ReplayFast.packedGroup 6 0x209425384b7090e14cc25d861d0019019e026825109d208d403680990b2a16242a580690bda36cc10485f31d8e14cc2d283af094e12dc48384bb00ce121c1e1861d0d4604d41388bab23da214a11ac09904672f6c2ca420784760dd20d2d0e7016905fe01d917482d32c4c585835f1639054e15182a71725050627e880d07dd04f674781691b39047e036811f1e71034602588650193022c200409585360f42005c45d007e0e841b7837d019218f497491890a96120c2ab81d3071e3c3c11f80950ae6058c068809300164d243bc40c987420dbc1be87f5100246c429783d2818f0c4403082048183069464d406b8d82408a02ec0c100d634f402e8d43018e1c746a285351a7613bc04c8d12818f34e402e8d4300d634f423584c1018e34fc2188d370946032428e85170322131426384cf015a02a469d8271004205640a983d902f60e4a064cd3900d634f406080c71a7e10c469b84a31a6a13041ff805d1a8620d441b87f7100a22d4000867d1a7614d46a282b30c42153469840c79a7201746a1806b1a7a11ac260808b0b12031c69b806524d2224c69a82630322034c41d883710ce208c0648569085e127c2af8d070b76180430e85911a8a12f429a934681a7146c28e84c5093e0fac68340c9898249a4131805d1a8601ac69e846b0c0a170469740c788d6128c2b591b11012201c43388390a2e14742248191246e1812060cd3900d634f46a080c71a26030469b84a300ba350c26083ff04ca34ec69a80a30a6a34c46a2861b0e3a0aca060c05d1a8610c469f8d3501821c8a063cd410982031c934843104c634fc69a88651a62410469740c79a6e34d40648d4108b634e40358d3d0946103c02e8d4308d60964692848b008246248ba87fd1a5e002c3e082a08183028c1248d3080d701746a1806b1a260b04060406b80d64c5a060c52f1a7501ae0ad84c10a6209c402e8d431a5e01ac0c8931b1a660d14063817f1a4a030409e87a90f8229d4064c8651a61031e1388d33068a056c02e8d431a76451c43287a9046a34c2035cd2f098214c413880a91126005469b903f046e14bc69d931b00ba350c699815d08b234d202ec4c100d6032429880c900d648646928bdf17c634f406985351a7634e402e8d3f086234d469b800723050176064806b2432349402e8d411a5e031c698823d0b7e11c469a40d38192130403585372636260a064c05d1a8234bc0638d31047a13046898463019234fc0698d3b1a6a00fc103809309aa0502103cd3501a634ec68980c91a7e01746a08d2f018e34c411e85bf0f02245c8ab8d450a66050629d8d3c81a7344c69a803f0982032469f8d390a5e34f403581730b9201746a084631a5e031c698823d17ca10c469b8465094614d41ff8d450c4e2d8c13082fb1a4a462424587fd22ea1f04005804f27c5032602e8d411a5e031c698823d0b7e34d401f90c4818f01ac697805d1a8216fc04384c104f2411c98480ad009e34dc0cf8d3d018e34ec22f80311a71031e2608279208e0054035805d1a8248242788d1280d734d41388d2f00d634cc1a2805d1a8209042df84c108b6031c6898865262e34c40ad87e31a8a14d469d855305d5031e02e8d4108b609c469783450482130410e803f15160c3404982630f021f0405ed311046501ae02e8d411a5e4c6c6898463048601ac69d80c91a6a00fc049877d0ff234e4243920480d74c6c68980bd018e34bc02e8d412636344c121846304e216fc5f28be10a6a35140698d3f12ea34d42978d3d014634c431391050a9610c469b936f0ef21fd424d806b25d244bc1e58d2509060ba42d5868a81a714bc13885351a8a0504697805d1a824c6c689824308c616fc69e936f1a6e081c3c0891701a5081e26080651a5e01746a0931b1a26090c997806b02b63494449838b05c60b1a0a0cd2f00ba350498d8d13048616fc42880d3a7fe34d2063c4c12636344c06981410e0a351438586d901162f945f082071a4a031c87c829a840f34bc02e8d410486118c2df84c100d61f643c08979122e188c31385e11a7e34c42a5820c82834c6c05e8d1281a734ec36c8271019202f4697805d1a82090c266845f01261dfc81784f9271a34d205ec03f1a69017669784c10faa170c1378d3100ba064405e82710132344c09980d31a66096c998925d1a6a121469d40d38132344c13884c5068a08740a087a70efe0d8469a40bd8b8602f202ec5c300ba02f606985ed046e13041b98d3b0132096c6898d3302de02f2069c4c104de138c2728be517c24bda02ec4c10faa34c45f0805d01320d1c6898d3b1a6a032427d405d840e017426085c30116097444980d284bb130413785a707950176103827109821f5469885c31a5e022c5f28be10bd6089c14c8d4500ba09748c9870d1a7e34cc2028629068a0f9c5c6425d8982022c2e185eb044e081c14c85ed046e1b64138826f1a76139c73b825f04ba344a14cc5c30bd6081c69e84c1230a1c0c69d8519112602a469a8d391a6e013c8d0425d996a34d2103c5330a7a130404582c30b860b641ad820704e21f54698826f1a5e2f945f08d4504ba096c14c8d1305da34cc2028cbf068a0f9c562453d898209bc5f28be1061114ee5ef8be3086234e469b8525800e43ba160c2c11a69027604e800b1ec50b061608d310982135427dc3610efa1fe48778d388583) (ReplayFast.packedGroup 6 0x15bc05f8595096e0ddc00d843500ba09dc9b2921908de03fc13840bf817e0c9c13b80a3017f15bc2e98215016e01742198059896e09dc24380b700ba13a400d81d3209a0c9423785f903c1010602c801a803f0ca400dc2070082150405f82770036017400f812f096e125c0ea81370b29006e02081090a8214cc25d81ef04ee123422c8377017e12dc24b918909e61fec138902f09ea06b4219809904da0ebc2ca81e7094e15ac00d85c50c3a160c5d4420f86ee15bc1588214835b15bc36f84ba821310d405f8497021204bc02e8541026f01042998099017e12dc25d856f0912048422f86df14ae18cc52d862704e21c5445282148213010400f805d0a8216545ed81d5096d010625b8277040e08b40208551086a01741b18108808308b4107859504ee081c25b80bf026e01040d6823305dd08ee21a805c846707bc02e812306b506b62c4809907e610d402e824d09da06b40b692391e0d06b69ce87fb205e209404c83f30242116407084f5156a130c36f81ac845b083c2ca84b704ee081c04c8541008208b411d823305de105c59d842684770bbc1f94233896e09dc103820f0b2a08b404c886509d610f402b8570845b056c98b420f84ee081c25b820f00ba15049ce87fb205e11640b5928b0851083e2a08277040e12dc05f8435041e08b45e9823b084d08b60b5803f05dd083e0b5803f0ed2083c177843c841f046c15b8212840f02fc05841ef82b605ac8db8594817f083c0f7820704ee14bc04c8595017e14d411984b6841f081c04c859504ee07bc2e1895302e611bc2a087d9096e122c0e4844e840f09dc0f781eb90ca07aa0f7c27703de08520fbc435061907be0f7856f03de07dc2978541096e113c2df842908b611c41bb843500ba20443fa8801274e0d6a0fbc21503ee1654057931f08dd07de10a8249040d07be0f7805d03e702641ba859483df10d403383770a8214bc21480990b2a117425b848b23121fec412853512c212ea0f5c11b0b29075624585af04e209b408d837483a70da41b683af04ee10a429284b681ef29842c88a6481130e7c4da8074803710d4044837701ee085401f801b0ade017e59d844e8037006c02f830b060e0c4c18881d326ba0a0c0fb41d386160bfc29a8af10b86311425d84070a5e08b492d89b481ef006c04480a3064e02fc29a852f046609cc8424089868e10cc1b4836d075e02c429290ef08521ffc3c18089042a0d840f085f90b3902260588433075e43bc3fd882506d20db42928429090e0d1c022805f041e48d4299807d215a12ea00dc277068e0224022805f03de0e2400d843503d607cc2b4807d08660ddc1d7827103aa02c429780f7085208542518465084a200c3bd87f706c218f49eb81630a9615bc0e9846e83ab09c424383c281ef0c2c189811b057a0f7c29a92c6811301140f5805f0112165404891b701c601f200dc433086a07ac0f7805f068e011403e80f101ce03dc22a82b900364c0c2bf922527d1006e21a834703d6017c022807d01e207bc07380f70572022418581f3060e006c15b81d504b6167414a829104290ae60f5830b062643941bd401b8af607ac0f981ef092614d417f92550616141400d8407136a12ea00dc2b9057a3db400d434780be0c2c18383130622352c25242c5816a125200dc3110036076c023804d23e9002e04c8595001612a2119c589094e0b1421440a180d202642ca806d0007007c253805d016e08cc00183470862028429a8429042a12dc162c4bb0e3a0b121a3c05d016e085481c800c8007000c05842c584a20e944ad943684ab08fc2d9423380ba02dc0d0c1a1042902862188376803f000c253801f0141068608d82768143165429783c880070d1c00180a10b2a06840518214834301740508232800701740508595094e000c263846b04aa02dc0d085c108a506862b681a108d10956162836f04aa129c001846b098e01740508595006e0df426c838103424944222437d894e000c23584c700ba02842ca85c1096e068413b436f8142165400184a700ba0dbc01b837d080610345ed805c86fb131c2e0846b08e60684248436f800602842ca805d006e136426e816f05de0e02001c2c5000602842ca836f00b90dd605b821486df16245ed80b7017e08521adc431075d003605f8276800702842ca84a700ba000c00683770eda200c3fb84b721de09da006c44d001a0ef2001c0a10b2a0174211800308760174006837680070a2c21180a10b2a0174001800d08510b161a3857101420b121a3c0a1061a1652050c099094e02842b74329a0ba1652186c0b700b908068f98201208d015e02b89e885df131c16542ed8b0a4f3c031904685d70f6c0a781aa8003001c000867c85c7190c62b42d98a66037c13c80ad128214a42ac4001800200c2163c00705dd02ce38e846b0116019444992690862064413180d310c602ca160c3b906b50ace2e381e2813b187c2e082670ad60272150c2272059078e04581e285330e4c0ce8328817b00fc22e809315161e043bc82630f82404405e4265892e287212ec3450fc5082606f820884b310dc104c08b00ca224c2938523085e3b1c683406980ba019e21983ae801b02642ca80b7042a13a411a800d092e01b409782510b1214cc2a084b722b20e9425d81210d462962006c2350132165401b846100ce10743fe87fb0ede))))) (q (q (q (ReplayFast.packedGroup 6 0x139415940198016000c0d681990142068457087d501be043c02e828b01fa0f8c29b84e902e6219426d859b0b763b1c0978eb3038607bc12884d3074a0afc21b910d279610bc00c81d7093e07f45f6854b02b607240698d9d040e366a069c003021e04bc02e81f301a6081c78f811f1d1e117441042078c3a0ad20e4ce891e323ccc24581c883e73c7478682551dcd07be0018ae103ab043c1c241c383aa327a07ec003035a2b843ea810f086e443463e81c303c6157c217865101f9070e001810f15c210dc63e910d0a6a02843ea80df1d8e10bc96a81c2827713d441587f910464e7409d84be83d7162c2cb8a688387000c0d680a104a2070a0f3c4871e65072678c8d971e12072477141d58b4a320464c8b811911074e602919b0e060fec08584d2835b000c57081a3912603ba0d0c00304ea0674056419585163aca0c3cf351e26028c13540d38006002c2c480a1021e3cbc29a8f311e423ce42358065112649a438e861d0322098c5c188671076034a0c0c46309550586297810c82b33c740518f5282333c440518f28821b043408c8f2f02c23c4a086c00302b214c4086416180063a0c88382ae82b302540c341379de202dc6c8411b85522c7a08cc069262e01a404a810da6360622083c107149e0a8c514410785520a9c510406980d24c54001810d0a6632c404a8187091e01a424b8107025e04c48018341067a043c5098acd15ae2a1c29482a315b61d1c77e410d800614cc04a8187091e01a407f805d021e284c2948527092e4c5456984b915ae10d4483905126a62a945cb8efc821336240fd8d96820f125c98a8a1c81ff04846b440bf8a62000a034c095000601a413880bf00ba043c50981911e2a39fc7768461099a04cc44640bf80d204ec0348f1501fe21dc047818700da04bc1324069800601a402e929f10ee284c087915904e202fc3d08e7b02660c9205fc50f016a00347a04069811e01b405f834d1d0a02840348270817f02dc22e803f22b2106c3fd87950fea404405f8e7b0142065205fc003021a2bb44498271017e03d605080f4812b028404a80f4820b456478a80ff85760a9207ac1610005025604a80be804f36b40138b0c817f000c05f827d09c2067c07f811902b203d497d83550caa32c425740f5800602fc0cf84e101ea03fc08c8159182a023c297929f13820b440c78397086e32c431c91e9002a008c10d40ff8016000c05f84e1033e03fa07ac003001602fc270819f01ea03fe123852c81eb000c297929f00ba13840cf849f0232305407a8c5502ee35a46c98d911b1a11649dd40f5800602fc0cf84e102b209f41c940bf98f2000a05ecac701633ae4099826881430284001910d0149028605080a58c72000a050c00309c2067c4e082d1004201840ac80c11fea319414c4095a702000a045c70d03a101a624585ae80bf08a46c840598016041a006c00d0a5e007e770801f00b23bd40348f47007e2cec02f40698006002c6408c7f04de170c04a405f83ee3d1202cc0030faa028c7a34041800608fc05e401f8006007c08782791fe24c2429a80ad00c210dc4a081f1280d007e00f8d951dea3b8429a8f4b1e8e116c2df931b262e3c1c0ad90930fc5007e04c8d94801b3cec138800d1b2614cc76f8f4310ca3bcc00780991e7d003e2df845b26364c5c782815b04b90036001800d1e7e003c02e810f1de602ac1248edf0b7e007c7428471086a3cf200fc003142631ec0d1400f9e7e023c03680a30699003600187d51de60c3400187d50636284a005c08b0007000c21a80030b12007c04c8595001a017a001c041003e02642ca800304260104005801f01321654001806d058a003c211821502660162020c4b7001e09dc0058423003e02642ca80690696121c020810503a501a6007842304ee007c21b800b0516206c15b401b853617aa005c52f003e02642ca8277007e11740078423003610dc00582f9014a02c4034846f01421de4049823f089d02c600f801b0302093a052c01f04b608dc297800f084609dc21b801b00160be400f80990b2a00fc22e806901261de4050c801003e02642ca827708ba003c25b8377085209c48d884cf26de129c2dd806680d3007c04c8595043a11ba005c2770a6a14bc007801f0132165400d848325d21fec412800b046e0c94034859b097624c425b8961085101a612d801e8017007c2828507003609dc29a800f084610dc034852f24ba17bc4ad800b0b8e0e7c75a80a52172101450b82f680d3003c21184370a6a422c00d904b2415019e23284a310022054164832e801f003c1ad83768083007c04c83c30b29003e13b80670082003c25b805f0a6a0ebc00f858915e20a2c40d89530b864a9c0b984bb0d46152495d83b70b422684891405f81620172007c05f094e003c12b843300ba08d400f400f814212dc034801f013216542e192a706ca02c48c592bb04a2152c36c81b304e20784266800e816307cc00f40a1803e02642ca84c908660f2202fc5f50083028400fc01b00820ca40d0801f00be0cb200fc041061a007a020c0410161017e02080b104ee02fc07a8595023615bc10a80f50b2a00fc02f40f581ea006a05fc277003601740f58215016e0ca202bc43300b9010607f804100ba162405f859510ca083a020c56f017e16548db815b008203fc25b827700ae03742a792da81ff) (ReplayFast.packedGroup 6 0x1f04808813e80d3219400180d50faa01a46cc40d590ca01a46cc800301b2037c08780d50cce096206ac0fb17fe002c001828b08fe0364135852f01aa030429982c30e6a00641608cb101be0c5c7fa821f025a0efc38990a11a5a1aba096c18b107a05440968d9c82a3062c41e9197067608446c5412d82a223b42be8ae681f7075400140d98006037c00c810f01b210dc00dc01b000503662188d8f000609ac06c85350032043c02e8d951b3609c42678c1b1b39036613580d90862363c6ca8003021e0174073cd9306c6363206cc003021e10dc00180df0032006e032889324d2006c217811d0715006e00583f11d8e006c0d240b3810a06a2034c00310ca0364145847f0166030465881dd0b9e0064299826b00d2039c07d812d1bc2377c30c91c1031620f438a8dbb0dc22ba2096c8651b1a000c43281dd016614cc13585a90032043c02e8487273a1fec8178271099a00146ce40fb80060a2c23f80df0032043c02e83171642304c3068c0b178a307a06ac00300d20a2c23f80c11962037c05680d501f62ffc8f140fb8006411c06f8019060608840c982bd03164f2c07d40e78006030465880df003209e40aa8ff11fde035409693cb07ee062c07d40d990ca365c001820f016632c40eb8c7d00ca2194145847f227e07742d4820d0416043c02e864f01b2084c07386e1238236ea109d1c10309083e29980b283af02cc29988651b2e000c0eb80b3041a082c087805d17ea083a0ebc0030166083410581dd10ca00640878d811ba2373c0eb8dcc841f000c059820d041607744328019021e35fc6e08dc503ae372a106c00326120b62105c8651b3502ce05988651b290686001801903410776432831d0167000c005886501be0064087850f03ba019498488930716065408e8ff3086215a41f88ec70b02191435c820b0a6a341c26280b31bd237646e4849d1be102ce001843124d2098c00c810f08d602cc6f58d851b96185c042840d08b64ef2105c0030032143c0ee889300ca0e2c08e93091fe6069493441dd90ca363c4328d8d0006081c267808510ca043c02e845b1b2207742104207803209c20dfc003003206fc82341f38006037c00c82791fe202b4030884283af133404286df08be017460180d91b7d074e0378a45149a0d7c52841cb8016000c11385030e220b8c0f141a5800634b42a193fd03c5068682382bd015a01840f8419982ce09040a14195860247420c3c0030b7a019438e861922890566005873b0d9a0b6a08cc893000503f600582a1073d03ae934800281cf3f140518de0803300640c340d58006043c4278913057902860cc8f48806b118479f4031806a00c4513859914c100d65338a290b1e298a018c58b0b26289200cc0030142065401880650862006496a8651085d006600180310032047c05080d5032a10c4934889318fa019429a81a101be0fd418b80e7085e34b494a86450ca610fc01a833f22fe0ab43b381e301fa1c5a01ac00b0006035429a8195006249a400c811f01420194073842f1a5a194c3228431252a037c1f88c7d03420fd444982bf03c605340a482eb006a21940e5801d01d631bc38b82111dfd00d6432800300620194934819501ce10bc06f81a107e234b40758003001600c4032889324d2006408f80a101aa065421880e7085e4a5406f8c7d07ea34b43298535057e078c0a68b15041600d41758149098a08dc32281cb003a31bc38b82cb04223ec479e81a51e15039e001811f18fa006405084ad0856191c32c80e7011900c60ca80d50a6a028400c886502b2014401881191b1d01460f98f468063000c087805d00a64e9c40187f700a23c6c6c68f150b5216f4040803080a3000c087805d273a014479f41c99b2636546c781231ad1065600180d5023e068406f810f261209e40aa819507ea3fbc21b40d581aa07240018279015a25042d3820c83934f6c00141a38dc61b7c78541999ea63cac7738f41026b117c0438c0081cf000c0328fff085d03560c380030016066408f8019021e04bc489813506720af415f80d502e6285c89e80a70a8e2374073923a81ab000c087819910ca028406a801903463d2c02e81d3086207220d1c0a10a6e000c087811f109e02840d0812f122604d489e82bd057e0d0446e8088833303540d080a10e72047c00c81990442068c0c38865086212c40f781d703e736540518f1683af000c0f7810f00ba075c0ac41ef8006043c02e8f4702b23ca438e84a3164a01bc52f415982b2366a0ebc71d085a18640378b348347068c0c3c019030d068e05080d51e9606640d185368393072478f8003021e017405183631bc1074e7f48fd106c610c47ec41a3803221942188f55034607267dc80a31ba1068e001810f00ba4e9c40187f71e3e000c087805d01460b546bb80c505be05d49524199800600640d08195023e037c18b819919f6343c051886518450666001811f01be006405081a10e72065418b869d191a31cc2d28c811932186423d411f800601840cc80a881ab000c0d180030332047c00181730142006406f810f1ffe03520e1cb271ea106b60d6861d0c463d4a0d6cf4f0c323d3208fc0a10a6d03560018173086e3b1c63a40198006068406f810f0faa2b8405081ad0332034c00c81d30a6e05cc5f5925f218e171476380d5086e443421740fd82920bac1d840d38006)) (q (ReplayFast.packedGroup 6 0x43a058c08f00da0a1c087808f042200ec9ce83630ffe084c3c1824101624cb2120c15b048200ba186c30d063a0c9c067810d04290c9e18e83218a5e084a18ec1c904220c44028431b8a6a0a02188c48b06ad0c3627480cf021a084c108918303920894116800700a10c2e175812108f50c1e35d80888467018c0d641cf88a232f414a85ea82a309bc10240e9826e08ca072c0c7035a081413b82af06260bfc0a880e90519009e29f81ce8033006401340bd803202f202fc01900bd000e00c80e50005002e00c8003001611b2182c0190736000a11cc0190472000a160c00b05810a6614c80028603104400142f98016111a17bc0190995081600c82050005078e0f1800285eb0064894406b801601aa0a0c00b02810a8600582a081a3034400142c380160b0a176c00300160f3a02ac00b00a9020e005808285d70ffc00142e580320c6a01cc00b00710b76306800285b7006424c42d980324b9216ac0190a1a000a168c0190a290b2600583e2858b00649e480028193000c00c80c8857f0f34001402b803200aa15ec38b00050ae68c98002856f0dcc00142b5860a000a03fc00b00fd00be00c802e804b006401242b380320f1a158c019186103ce00c80f281630064058401d80160072157c01921fd0ab600c851e853b002c14e42a580160b9214dc0191ad50a5e7568002852b002c14d429380161b02148c00b052d0a3e0058292851b002c147428b80160a32118c0190461069e00581a6850f00641a6427f801609fa137c26f00050a0e00c8eea8503006477e427b84f6000a13ec0191f1109e600c82f48227044c0014277a3e6000a13accb1000509ce9ee800284db4bec001426b871a000a134c00b27a509968f4800284c331f4001425980324de212bc01923b6000a12ad1310005094e129800284a3443400142478016091a127c00b2591093600c93228487154c001422b801608aa113c00b044d09065078002847f002c8c741f5801607d2055c0ab000508d688e80028467006447a419d833a000a116c01918b108a600c8c5e844b006462e422180323b0a031c063000501860308002843f006477c421d80323e5210dc0191ded085600c8f988427006477a421180323bb2107c01919a5083600c8cd084170064666420980323bca076c00b01d9081e00c8e7a8403006477d41f380323e5a0f7c019050107ae00c8ec0814f029c00141e9803210120eec019080d071e00581c683b7006413041d980323b520ebc0191f21075600c8f8e8393006477741bf8032089202dc05b000500ce0058032815b02b400140a98152000a0d6d0470005067e0cf8002834b00646da406580ca000a01ac4630069042600c8108834302dc0e4419385da000a0c3d1911e79050e00180190285048e73e8f0302463c120c0c34115290556001800b04010546001801903b647242e64143934a442410240c780060064063413f9e523c8c78081431db504de001806303d2411a048c00b000602448be82e4825b006417f830b080d048600580030756111c05640fb81f6043e00c813681ef0c5418781aa806300640188515021e28aa018c0f7006228945148287145503de20580f702422c9c3128e7d27de422c1fe410f803214540188a2506e228a207fcd911d0605ac79740fb816e03fa07bc1211d1103be0778a6714d6163453140ef83d603da06fc0ff1b21030600c80c081ab02dc6ce40c195563672051c0191b1101d60ec8d8e80d3006477681331b19014600c8ef0806f3d7400cc03715c2000c00c80ef000600dc3ea810f0862082200cc00301be00dc3ea801915c2006c001803715c203ba01bc06900ea028c02885351e2a000c00c806900a214d416e8075021e017401b8271099a030420780fb015a09e406a8f1c81f7000c634828b1d66014400c80fb1e3a04b4190819481f7000c087805d00ea006403480510a6a0b7413884cd0182103c01b80d588ce060476c40c1800600641388f1101f649a444985bd1db2098c0c880d480a301a403a801900a2030416e8f151e3e000c034810f00ba00dc09f932f1db104fe3bf902f00d2006426840c1814601a2028c07500d2028c00c8271000601d40288191015a09e42978f171e3a030478940519e2601d409f852f00d2023c028413f8182000c267810f00ba2d0407dc0031e224c2478e40c18006133c03484630102043c02e85bd03523c440c38f1e80eb3c6c10380fb00ea14d479f4075818204fc7aa80030182019403a91f30516206c06f8893179e10bc2b4926904c610c4096806908ba10347a98ee5035a17044f6413f800601d4145881b00ca31f49118f468183000c06f807501f60a2c40d813f1962030418b852f1a0904fe001828b103601d40968f3501f6043c02e813f1a1633f46868d05099e306c29a8d0e827f000c06f828b103601d40a88275062e018405481911e8e000c79a810f027e01720a8c003015a043c0c8805d1e6a3d1c09fc4cf16823ca2096c00301be09e498480ad02aa478c0f981bf27ce068203ac0fb1e7e002c001812d0e7a0bf4180810f1e6a01a404780190a5e06541c580752832224c0568021002a443413c822103de04bc1a083390112142428290aa825b04b429a8f54825b3cfc07dc003003201a40f0810f00ba00dc1388f3501b3133416540d58006043c02e8069006e090c99787810ef2) (q (ReplayFast.packedGroup 6 0x17203bc07700b9010e021805c808b011402e4047808e017202dc05b00b903e607c813a829b08f4915414187660d9a000c459000104be2f481b281231a6c04840db82be036a08ac1670b690236130808c8023117c008403d8b6200f2080c0bf0a6d001622f800481f313a415d4037818a00da027c04f059102f634b8180803302f400c4039853200e207ac2530461009e2f2802681e302640c640ef975e006a074d2290035035e05b801a80fb016c03e40c980ca4ac2061c26119f902ee00d80ba8173067c13840b183f6006a04fc065085d020619b81dc80e310c4075811900ca149c1f5809e80c305ac103402b81460a0c0b78208803700ac012843100ca09dc075811900e2018429781410162006c069925f01020d5411c84131c09006e21881190a72006a058c02b004a10c403085c3039a02c2030c02501720184044853680c3009408c80610a4e08e205cc53300c200ac012843104c23acc2a4826f0b8602c41c880b880c30094032827701d60324157804d00c102e6012802b086209847598549017101c601580250862019413b80eb023209840368eb301d201c429a85330ebe01849c7804d04d20b5405cc26f0b86492c0588565171101c635d8af105fe095a030c02b004a10c404c807080570094218806101560094032827701d604640368eb3011200ac2288607085e2f3c08e890b08ee12b46db80b9009a0b7c85581010dd2244c9c591d9181e0bd205cc06d025e009408c8065085e047404484ad0c8e11dc16880b90a6a1acc077821a817309e452b8a5514a6162c10d402b80c2009407580650232093c2af842f0c164ac4036808904c23acc05884db023e09ec046814f09c605340a485370d5a0b8498b80b9109e00ac952807081733acc3b386f30506076c1bf40b1804a093c044806504ee04640ca80b10a6a0a5414081dd060d02c626280b9042200ec05880508173009408c8065057a045c03682b327164c5c038804d08f102c6108815b05960822044c089013f0464291824e811303ac08c80650c0e0f72040c5350a120a040f4808880e301b4108849705a204bc13c8287021e4e743fd882509861a7c9c3821a80c3009408c82390abe093c7e38e04806f008406182bc804b03d40b180b1243200dc01285330412131c2668220804b058c05893652432012481f80f5004a00dc26281e327320a0c036828103d214dca1a8275009e01848cb9279120e05a4371820880c30e7c140404f80aa0c0201bc02502c602c4024903f046e418c0ad93650506486407a8211007608241088459059607540f5803702ba07ca012c1630162418c0ad80f5042200ec012826f098a084410482cb00a100960b180b1009240fc90c806d03520094038802100c2013c427829705360402027c06d0162058c90c8049207e2ca40d4802500e2008417580f50a6e02ac9b28eb3050a013c04092c3046a040422882e92329020603080211d660afc18b826b2216089c6d04071815209dc038404f804a03d40b18b29016206a429b8049207e418c0ad9365050648640408211007601b4395804f015201c69c5938f003a0402027c71b04223acc010804f00c20afc0d5826b015a152c12384c5013e0b2c0fa8070813f075c06b8115042901c622c8578804b03d40b180b1035214dc90c90552266009405c82470e5606b40568061035500960b181a9042203d482a80b1243244cc0f185bb036a120c024903f046e418c0ad9365050600ec1f28025052e35e415e826b0a96107c3fe87fb0fca40bc0388387275613d42b1407182c62ca41088483007602c4024903f26ca0a5c6bc80f5036a48640d48025057a09ac2a5841f0ffe1ddc82a913303c6418c0f880ad0c0e02ac75983170632013c54e80f901e214dc39e8589007217d414181d3042200ec03882010c5e21b485187b3013e07fc0f28a688403292c1b58a4083a7058c0588049207e4d9414b8d7901ea2ca410881b5243206a401282bd04d6152c0558eb3062e0c6454e90552266078c2dd906301f2142c29b873d05d6162401c85f5046e0a0c01d806f073a198c9568b23220a12e410e40b98162058c8318b2901ea03e49b290550a1603c40d485370e7a162490c80390bea0a0c040910b0ece452417385b102d2074c03783fd0c5e21cc3c780b883eb1b9c10e41d38aaa0d3c5238a49143e19ac2e8939682d3074c0b441a982c602c45949365243200e4141804901ea3acc13a853305020b6c38a81e903b20e7c0d482e71522465c0b4806f14da29c43a48a5083b314842948247015906a61cf86970b6216ac01e91970c264b4c1a0826482c7020405140f5810202c482e80a281630c341034081861a081c04081c88083058c02040818162023c07a821f035208040fa81d90102043a0ecc5bf03b107d611481730b36172417d41a981ea087c05885bd0a6a0a040288619010209cc18583208103084422e808104e206a419040f58452014c058806d1d6614d40d7828104e203d4100852f0426133c38e811500a103d675982b9086d02c6108808f00da07241438225045a02c410f80f50482084c292810e81eb07d4138831d098a131c13780f504250c76108808f00760b2c08741f584221174040803b081a133418e87f50ff61ffc8178783012608dc193820108ce1dac2dd8051090e07d2193c5c316850c76108808f273a) (ReplayFast.packedGroup 6 0x2b40d68097018e08ec00d80db003202e41389219029206740f185bb0062048c783403180623c5476c8f171e3a021c23284c70ce900c60188ee11cf20c7c76f4031810e00f40188f4905e23a1a018c465006100f601d845b02b631dc7a08e8518f6077c30d91050a96472416980e11e5d00c6263831f0cea3a32014c023003a10c410b8011015a025c0ad823b0036036c00c8edb1e223c8c795845b0c364c6c09f8f01017249fca018f248047025c0ad801d0476006c21880db0a6a48240c1827100463b6c2ee8f2d1e223c0422d825c804700440569209003a14bc04b818304e214d409081e90476072c0c881ad004600f41cf8f4b27123ce2008c03100c607bc1f082d90046098c04b801d01b6004429a81830a5e072c01e8431012e060c90485350476006c10b8271073e3d2c7878ee91e3e3d5c22d835880234c6c00e823b0062018c0f783e105b2029c0118263012e056c00d843101b6006401482eb00b2186c0508f031e5e3b747988439098e0042050c5bd011211ac0508f151dbe3c8c22d80870946108457a8513176d028626381811dfe004476c40899e763c1c55a8f1680b3028479b405588be13da014d31b017e14cc38a803d073e3c3c1388f431e723c7c88980288063053c131809702b640fc063801d01b600640548277040a08ac0c88d7d00160964157831303da143c05f805902aa03340be905d01ca4fac2ad82a109be015436b85330b764b04138839f1e863ce40b18f1e803b0074018805b008602a481f920902d900c600e8b2924c24c5c03280eb023209dc29781ab023a046c94a809e803b036c98d803901ba034400e80891651007683293170096094459480a9035a00c40b88037057a00cc00e811d0222027c969860720aa44cc1274031965209440d680a900364c5c0ad90652636012c0c48475023e05240a281e30066071c94a85cb0382027c24f84ad0c8e1c5c07a862501622ccc018939081eb3ccc7848f3d0dce03e2068c0dd01ea034459440f581ba012c07a9317021a094459480a901ca0b140b440dda62e012c02d807d015209dc06e800b040a0abc0bc810c81bb4194025805b0152057413b8057262e4c6c06d80dd0a6606ac90c81450066071c15281c100ba4bfc1a08b271e123c647448f3d063e3d1206ed0650096016c054815d00fa03d498d931703d21c54080818902d6099435d8699073e03720b3c45f030a415c2ef40db9dca4c6c0b38aeb0096419406d805b015205b613b815d1d45036e98d816715d641742058f0b1e363a2c13891171e6a122c06d41678332059c98d8f0b1e7e3c6c7a3803b03364864745816d05de3cd20cdcf1b1e7e059c98d8f0b003209c412187f5273a3cd20ccc167263602fc299818d9e163cfc78d82711e6a3d540d18028830300ec16541699652027c295941103c5059e98d8f0b00b601f402180a904ee025c81f822b02ba059c05f810d02d605a410282af02f307b4076805c82d3098c299816904c905ae095813b827601720b4c20f1a0a343c1bc8c5082cf016c0548043207e057404b816702e20af20b3c043207e4c6c04b823b00fa098c02d80a9003206240a4814503c6071c01985bb252a01740d881c1045e4bfc1a087bd164e1fe47f08fc923063a9200cc62b0031030e3468bd50a4a030a0b0c05b025605520afcf491e6e3cac6cd8f411926325c292411b8a02093a06ec097032240fc11b815b00b601f411d82631e7204a40ae82bd0a1e0b9429781610a4605f40f186890b76046c0af816701ba058c96d854f1da5059e1408fe520823dea0b1c08508b61034344848701ba133422584431dd1057e13e8f711d9e06647e2415d82220a440dd805c825305e4080411b857a0b947aa40ff9f7a3f748208f748013002402d827700fa0abc1028d4b02a5002639e801b016e058416480ff07ca0f9c15482a3053e046c0948d871b3636546c68d8b1b2e00240748d931b32096c386854482531cf416480c704a214dc0d68277057a053c157817909b62c141eb411b8036058407f82a907ce1cf416480c7086212c4087815d02364c6c783411b8252046c746415da6363c0208dc12902363c72094c47b26363c0a087c01b016e35a40878d9481ff006c05b80c70e7a0b2407f862102be35a46c38d951b1a099c2e08b83001221844348d93100a1f2c0ae8d8b021e04246cb82ab0eda04a46c7806504720af423b925e821f006c05b8d8d0862363c188810e82bb1cf41ae81e902b9057e98b815b01fe1cf4164931b013207a40af8ed71cf23b847728ed90e3a0e0c3708ba703963b7a0afc73d263607a404c80ff0592006c2e0815d1e0e3d1c78b8e8702b6116c17887e31e7605e4849415d8336006a07fc01b016e031c6cd8f491d1a3c7407f815b07063d040bc82bd00ca3cac08dc3111e6d03fe00d80b7262e366a07dc11f01560c5a030c10d01fe018407d8223047610c40d040fb80c2041407f810d092e03ea030c0a300c2082207dc589023611d405b810901f6288a08dc05705d6046c0a9c04700b9046e1a0833902a6046c204412786722a941088279064a028a06cc0950a5e036403e82630a6636746c38d931b16028c1bc827081b314bc41e8d911b2609c46c6812701b1053e17f82fd03dd01f602d81ac80db01b40df405d80fa0172095c12b00b904ee10c805c80f701ec02e407980f2)))) (q (q (ReplayFast.packedGroup 6 0x9dc11d852f21a605cc2e4929500ee14d417c8341066600a451c8ab30b5a000c00780330072052c0a280cb073e03f437c8b2703b60dfc784403b8626044c02281610a5e00da01cc28106460a2c0198a390666052c0a280cb154a04f478786f9076900960f683231a95007e023813a801b011402e40038a6a007c2978f4b004a003400180991b221c34060805b047601f402b8277007237ac9e78dd105d637c415782ce804b007c04c82810076035411d802500f900ee014806515e1007e04c800d000a007a01cc2d72495007e39e80030e1a007a006c00d0e7a000c38680d7003f14bc02d823b00fa015c13b803905da04b40f7400d86362f0400685350052000c3868c9f1eae14bc15c924b00760b5a006c0990a6a035411d80571ea2027479640038006019c00f800d0a5e14d409081e91e96410c1cf400d8006492c00f8067010a14bc78b800d1b290216575852f00db0944182406780ce007e11d801b0052019400f806d010302dc002406da0ba0022033c01f0a6a07a4287800300730484128839f035a2bc4012c14f0d75007e29a802909d20a047878f1f193e3ce404c8067048a31ac74781af04e201047744005800a3632001c52f09fe09bc28487070e02078c14e85e7003e1a5c80d82ff05fa0e4c10180028043018c02d927322120cc4036401f803e40842f687070a1200e40638251057a08141898202803f14d401480650862007c29782eb004a1c1c28484ff0a0a0a5414e85e70b7204dc0a88021252e12841878002804b00a4032823b0a5e07a4164839f004a026406a406584de4aa415c401f8d36007c014843105723ff41198586803f1a6c32d85c5039e078a006c4e90a5e007c7a38081001a01947a440818a5e084c00f8f47026613a401f81730b7643140fb8186803f14bc0408f49056e007a040c52f1dc214bc109826701023c1c0458f4501ae027402b8f24810314bc109813319023cc422e803f005231ac5458e87035e09c2032c213026600fc047940d030e019411d400b835a02a40218097207e002c0ae826f02920af2033c6ed1b3900c6312861f08b2121c018805b0152015c0408bfd17f236646c78d9b05ca170c1378d9500ea131400380670832207c2cb84bc8103121c018805700b613a4014803f02660c940f080a502be01c42e1826f01a64a9c26284e3088a1b6497b924a80e33d1c6458c8f0a4a3ca2035c3410691019606b800480ab0a5c0ee4053852e0202026c0b51fc500f60618d0a8077035c02b4031816e00160028d950062363c029803b1b3601346cc8065007a364445a880310161eec3bb8d8f1b2a3644251801b0116361c6c586db14ea071413883431ad211d406f9429078a0a9c52e404d800a36540188d8f00aa00ec6cd80311b1e16f422d85cf000a365423280531b22128c059817f04e2120c2458d69009a48ec89e8175018a14d45c28102807700ec6c34065800a36540188d8f00ab039c6c8403b800a36540188d8f0076200c9d38d90807701546cc80e91b2e00c46c7845b000a3654232803b081a1fdc90b9205098e133c2418d9304e2043c5ec859a80ab00c46c78bff000a36540148d9101ce0ae45944031807600146c384311b2e03a46cc803104de13142e180651b2a00a408c80eb1b22157c064809f0c1601546c982ef088a1b64925925d0aca096c046883c80ab09bc2e18bff00520adc29a823f09ae0af46ce8af1055a03f2018cd870862365c0848065000a365400d8d9b0c3e36443428d9301d609dc1028535029e0abc0ac812d1b3a1aec1eb400581ae00140188071007b365c6cd8d8f01de361a018c0d7012a09c46c880d9007600f406b80051b3602541388d911b3200c45e28666800b035c04a82711b222ffc287803b001a4e7426684870ff640bc02a806b1b32001423e406b80520b0c2e1806b0db2111202ac0d71b22143c04a800d273a1fec81787fd0ede121c13884cd0076006c29981091b2e36743518629000a168c2228d990a961b64925404b861209ba01ec08b03a2364c36c84cd088900c62978d92805300a402d8047045500a606b8bfb00470264007401d8bce078a008c4650b7e485c8a7880326ad003e00e823b0862036c00785350a66004422d803b262e4c6c0ad80231dbe3cec7918f2f0b7e11942518053016645d413892190209008e008845b00463c8476e8f312722021c2df894b098e20a402a402380760bbc04440119e223b647898f15026a3c5a007c01d002208ec21880db003200c400d9317263641940ad824d025200e413880230c4e012c01e801b0c4e09c40ad81f90052003c82e847500de041a018c01d002208ec00d843101b6006498b931b20ca056c1268129007209c401186270062012e77f8ed905620e8a018c01b0c4e056c018803d9dba3b5c37083e7156a0bdc2848ede8063189c138815b00520034007850f0a1204841cf8907166a2c643a18b32805313340b3402384e23ba478f8f2d1e723c3c2df845b156a02cc006401180964c6c0148023003a10c410b8011015a064404b815b0476006c06d8031010a00f40508edf1dce133423386748143036c00e823b0036025c0ad8011015a06442188217004600a4018803d007200641a280591e82186c1338b7880b30d143738115201e065a01eced71e0a3c3422f84cd08ce0532018c0290046007421882170022) (q (ReplayFast.packedGroup 6 0x1a4c7708c530a4a3b6a024cf45190e320c2928f268087115c0f383248083000c5e98f351d16121c038826d0dba0c9201dc003016a3d02016c003002a003400d8d9d1b1a364c03e802b0476015c6cb8d91006200b46cc853305d601d414f825b16c500b613190411b0d00ae00a800d06ba0fb43f7878d0175006e0219318801f014429281c8801b000c00a800d04220a0400d820900b6003c299800b0426028c015803f05de0142007c0030506006c108821f001e028c015824b0476115c10d400d801a008c040400d80060f9400b803b009201040b7808f00b609dc054807d015e076c0168205055e07b4006818f05462a02006c05b008a003413f832301da0d4c1bf402d802e00ec024808f03b601040b7805b0152064413b8029015e013c0258f1b18d23b6402c802c8097000c1f280170076012404781db009e01040b7807d04c600a405783610f021f04025818b05e5012e0018015008a02ac02d8277023e0c8c02581b1062e323490882851985013e001801700760124020816f011e02bc02740418006005c01d8049011e016c13b8029015e02d463d8f151e82076c76f804104e203ec0258c6f009f063c179404b808a05aa024c0030092003c6c940498092003c6cc4049801e2fe45fe8d8d0476015c06c8d911b2e363c1638d948077005c01c803b00b6015c0548191013236346c880d91b1e11642438d951572480c19a403b802a000c02d8f431b2614cc00540398006016c099802118ee02d463d8f4104ee3c547978c6b1dbe3a14020802d808a09c40b580fa804304cc0b78021004f0054230805b00ae02a478f8f131e2206442998f17066a20d441b877b100a1102010c0150266016c5e983c1256e152c014823b015209dc79c8e8318e614cc0228037006605ac0db831702ba008200bc01500063c3c6318f0518c23bfc00480231b1614cc78380571e06149478040098046002200ac027002e005411b85f30031009e00b8015046e006492e8561004e09441024027802a00642b2873d0ac20bfc35a803b002e04b41cf4017802a08dc00c802700c60c4c0558137005a06dc00b8142805b005411b90650012011a00bc2270052005c97b82cd0539009e0248015003200b411b90650042009c2ae80f100724a9c2c0869705ba307c38c8d908073005400c82270e7a08dc0248021004e00a497b812f00720a4c0364021a04200841024049802a08dc8328009047500e60018029009614da016c015046e41940048015046e41940348015005a000c0998208805b00fc02d80a9002a08dc83286d90266017c24383c30d9202e4109401f80b602a4023802900ba007c09b820b04aa07aa00ec00319da33ac6058c3d0aee339a00ac003002a1cf4024801d00a600b404c8714805b000c033810d0e7a00e4016873d009e0e7a016c0670e7a00e41cf801b00ce1cf405f827500a601ac483810700de0264001873d031a00b43138b32805b000c39e818d03461b84782401d8092005401680670012016c05485290e7a013c02d80a900fa09d4014801d073e0b94022806502d6099200ec73d009e00741cf404f808a08ec027401d80b602a439e8523003a000c04181e280cb000c320864b0e1d00b6001873d0059015600181048093000c39e80490a6d014e12f800e8093000c086873d00a607a402a833926ca0024006401580061cf40248009002a0154029833900ba0114016c10d0a6d005600a80a9005a14a4033404f8d760d0419f805c805b000c39e8537000600b45ab80771552012400a80a9014a20f403c86d9009e019203cc73d0752465c1dd4077800600b45ab8049002a02a439e80670a1e043413a80a50316149c5b3807716ee1d3c5b8407786ba002402280cf002a09dc0d683ad168a01dc51d805d024a241c25c8b7480cb000c032820880ef01140149087025633740718b75051a2d8425a8c7280cb084405c8cb5014501260018015015200b439e903f0136010c024801b021a048403281e9055a05dc0f8406596ae013e1548b70805b01941f48003009e1cf402a8053005a0ce404d800900ce0174022810c80cf000c9f94015802a016c81f800880cb013c39e833b00a9013e39e804f00ca019c33b807916062d44151807680f3013c033867700ca1cf43a48afd054e01de359801b0475019e38d92b30e821d245aa4065809e1cf4483404fa56a0f5201dc12100730764027402d874e07a2004c0810035000e004801b0006003c0404009805a08ec29a8009003e1aea004c23b00fa098c001800900a23ccc76e8f3520823c4a004c02d003e01f429a852f05f2015c175802d00b609dc05480030032015400482bd0582054c08b805b00f2071c1488351037a14140a0400980b608ec02b802d0a5e14d403e82f9007209dc014800302e603ec94a82e30dee0abc593805d1ea20114004403984ee000c00c831506060c4c325864d19120af410293930b7600e46468c69186a11c41144039a3da0ad2016c23b00b609dc054807d0052000c089802d025600ec6428a95017a19043268c890ace01ec593402d822608ec02d8277015201f40148003001e28e409885ad1566053c19983410a6a14bc86982f902e64a542e48039005a0194284814702f6076c0a0406582e6136c00181fd02ae019464a839f20d6070a032c0270732144201cc07d022604c40a7805b0152) (ReplayFast.packedGroup 5 0x3ed42078f67244e119400380fe801702042d94005800a001e299804a800b008c0028095001200040d28dc31bca369c11d90411bc50016000809700d600146e3845f098e36440038dbf081e119419a84151069001e0048056800b00240358d9100ae363c04b8335106a20dc3fb88050bb619f2000c04900960024299800b0002084402e8d8d0036008477f40018012012c11d80570002001401d806904de0e5400480270072005a002c04b0012000400980570a660014112800f04250016004807d00b6012402580010476015c299813300422f4c0028e8318e63c0c0228037004e0fe4047875d034e30ac0634005812e012c02d8009000204cc0108057090e0c9497481e10fea20540038335000a3c02003c04b00b6002400a8005808e00b4006400180920024025823b00ae14cc175800b1b22365c6ca80a317f22ff40358d8f090e00c403a800708b2276c002841900021d8c31d404b8096008c037404b8096017c042806702662f4c028404b80b60024022805f010a05ac033804b02660134243802903c20c9204bc19100c10256131805a80fb012413b4061809202a202dc00900f90126004805a805300a40244035805200d2001c00300c102460018126811f00a4048408d805202f200ac0150d11022e001832a80ff00a403f402f800600ba044c0291529021e014828c80e7000c0394085802a0a02041c0030db9020600188a680f300a437940778006125a038c00318f501be00a8d9c800b00145cc406d80063cfa035c0031b2501a6001820880cf00540018f4280cb000c38b40638052197a02fc0151e3d01760018f1480b3000c7dd4053800a2d3a028c0151d1d013e0018ede809b005479c404b802a327a024c05b04ee03ec00640418006016c05481b517b214cc07b40358006098c6818035009a06c4055828e806b000c00c8f7724223f82016c25b24a500ae37f868a801b016c13b8205055e009402e4005801a00ac0118004805700ac05b800d805600341f2802d006a009e00a801b047604cc02d80a900fa015c013803b03262f4c020804500923d5c7a88f2d013a3ba2024c7030a66031c0a7810b006e0552020c0031d1a456424b8e8926423a02013c2e504b612ca00dc003047604cc00d8f1518d23c6476c8057004e3c440ad848103c2027402280c5023e3c740b0847904dd00d6001802b005a00d40208f1b002304cc03e8057042e3c4400180151e263c7c78a82630a663b6478b84c700210106001802d00b600ac01f823b00ae010479f8f3d16763b7a020c003007e00d40158133001a010402181e1014a01241448f32809300fc01582a3055201242a78b3b0b3e))) (q (ReplayFast.packedGroup 3 0xfc00b8249003e0bbc1064017800a0004003803d19fd00560048023000e0014000801304760074038865717a6010c61f401380fa004c005805b001200040258047018a05ac043807f0c82192c34b804100ca03cc3b34013823e002a008c1390017002411d8009000a004c108800b08c60042009c023000a016c004800100c200fc0058463001e004c03980930f021f040238043006a001c0ca4013800a00fc22b81e1005e2cec027400f80020062005c0010032000478d8001000a002c0418325090e01b2005c0011e663cd40008019000a003c2a7800a801f00240028097012a0004231821100b23b240b284cd00ae) (q (ReplayFast.packedGroup 2 0x34001800100aa014a000c009000e002c0118001009606e40098077000a015c175867b0382076c015807900c6022c3b3400380b6012403080090046002c0238005004a022403d800f002600cc0a280030121001600a8005002201c2002c001000a08441248cf4802300140088009000e004c32b80151472) (ReplayFast.packedGroup 1 0x48047000a000c000813a8007016c00580090051000602480610016016c004800f008e00140098077004a023404485ad0666)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36598 : (runProg 6 (evenMask 217) (s36598,get4 s36598 0) p36598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h80 h82 h85 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s36598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1012 u18 18),Z4704,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1654,(R Z6050 u85 85),Z1654,Z1654⟩,⟨Z2830,Z7048,Z2830,Z2830⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3858,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1196 u85 85),Z5073,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,(R (R Z6332 u16 16) u80 80),Z2112,Z2112⟩,⟨(R u121 Z2978 121),(R (R Z7193 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z509,Z4220,Z509,Z509⟩,⟨(R u91 Z1381 91),Z5322,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2359 112),(R Z6648 u108 108),(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨Z3198,(R (R Z7435 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z716,Z4440,Z716,Z716⟩,⟨Z1518,Z5593,Z1518,Z1518⟩,⟨Z2642,Z6923,Z2642,Z2642⟩,⟨Z3378,Z7640,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,Z4941,Z1033,Z1033⟩,⟨Z1737,Z6098,Z1737,Z1737⟩,⟨Z2868,(R (R Z7079 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u8 Z308 8),Z3884,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1217 8),Z5097,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2172,(R Z6405 u85 85),Z2172,Z2172⟩,⟨Z3064,(R Z7275 u108 108),Z3064,Z3064⟩⟩,⟨⟨Z580,Z4268,Z580,Z580⟩,⟨(R u27 Z1398 27),Z5392,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u112 Z2411 112),Z6736,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3234,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3234,Z3234⟩⟩,⟨⟨Z766,Z4502,Z766,Z766⟩,⟨Z1539,(R Z5749 u120 120),Z1539,Z1539⟩,⟨(R Z2672 u36 36),(R Z6960 u85 85),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3441,Z7678,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R Z4987 u120 120),Z1104,Z1104⟩,⟨(R u37 Z1880 37),Z6225,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2930 121),Z7115,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨(R (R Z2248 u36 36) u48 48),(R Z6444 u85 85),(R (R Z2248 u36 36) u48 48),(R (R Z2248 u36 36) u48 48)⟩,⟨(R u57 Z3112 57),(R Z7336 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z642,Z4322,Z642,Z642⟩,⟨(R u91 Z1430 91),Z5432,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2523 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3266,(R (R Z7477 u16 16) u80 80),Z3266,Z3266⟩⟩,⟨⟨(R u82 Z916 82),Z4550,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u27 Z1558 27),(R Z5865 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2716 37),(R Z6995 u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3524,(R Z7755 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u85 85),Z5042,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1914 37),(R (R Z6305 u16 16) u80 80),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2946,Z7160,Z2946,Z2946⟩⟩,⟨⟨Z485,Z4178,Z485,Z485⟩,⟨(R u82 Z1348 82),Z5182,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u101 Z2317 101),Z6528,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,(R (R (R Z7418 u16 16) u80 80) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z678,Z4376,Z678,Z678⟩,⟨Z1502,Z5480,Z1502,Z1502⟩,⟨(R u82 Z2580 82),Z6895,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3303,(R (R Z7578 u85 85) u98 98),Z3303,Z3303⟩⟩,⟨⟨Z936,Z4640,Z936,Z936⟩,⟨(R u91 Z1597 91),(R (R Z5970 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2778,Z7026,Z2778,Z2778⟩,⟨Z3598,Z7837,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1016 82),(R Z4714 u120 120),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1658 u80 80),(R Z6062 u98 98),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2847,(R Z7061 u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3862,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1200 u85 85),Z5082,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2130,(R (R Z6336 u16 16) u80 80),Z2130,Z2130⟩,⟨(R u121 Z2982 121),(R (R Z7198 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4236,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z5349,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 Z2371 112),Z6668,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3202,(R (R Z7440 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R Z720 u80 80),(R Z4456 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1527,Z5597,Z1527,Z1527⟩,⟨Z2647,(R (R Z6934 u16 16) u80 80),Z2647,Z2647⟩,⟨Z3390,(R Z7649 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z4948 u120 120),Z1046,Z1046⟩,⟨(R Z1788 u36 36),(R (R Z6111 u16 16) u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2877,(R Z7096 u85 85),Z2877,Z2877⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4052,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u8 Z1221 8),Z5101,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2214,(R Z6413 u85 85),Z2214,Z2214⟩,⟨Z3076,(R (R Z7295 u16 16) u80 80),Z3076,Z3076⟩⟩,⟨⟨Z593,Z4290,Z593,Z593⟩,⟨(R u27 Z1402 27),(R Z5404 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u112 Z2418 112),Z6762,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3245,(R (R Z7458 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R Z772 u80 80),Z4512,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1543,(R Z5807 u120 120),Z1543,Z1543⟩,⟨Z2677,(R Z6968 u85 85),Z2677,Z2677⟩,⟨Z3447,(R Z7691 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,Z4997,Z1111,Z1111⟩,⟨(R u37 Z1885 37),Z6248,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),Z7124,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5134 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2281 37),(R Z6456 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3137 121),(R (R Z7355 u98 98) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z648,Z4340,Z648,Z648⟩,⟨Z1469,(R Z5450 u120 120),Z1469,Z1469⟩,⟨Z2537,(R Z6816 u85 85),Z2537,Z2537⟩,⟨Z3273,(R (R Z7481 u16 16) u80 80),Z3273,Z3273⟩⟩,⟨⟨(R u82 Z922 82),Z4600,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u27 Z1565 27),Z5872,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2738 101),(R Z6999 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3539,(R Z7763 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,Z5048,Z1158,Z1158⟩,⟨(R u37 Z1971 37),(R (R (R Z6312 u16 16) u80 80) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2950 57),Z7166,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z491,Z4186,Z491,Z491⟩,⟨(R u82 Z1353 82),(R Z5188 u120 120),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2329,(R Z6546 u98 98),Z2329,Z2329⟩,⟨Z3180,(R (R (R Z7422 u16 16) u80 80) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z688,Z4398,Z688,Z688⟩,⟨Z1506,(R Z5499 u120 120),Z1506,Z1506⟩,⟨Z2594,(R (R Z6902 u16 16) u80 80),Z2594,Z2594⟩,⟨Z3317,(R (R Z7591 u85 85) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z967 91),(R Z4678 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1627 u16 16),Z5984,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2797,Z7032,Z2797,Z2797⟩,⟨Z3614,Z7841,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1022,Z4724,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6078,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7070 u16 16) u80 80),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z261 8),Z3873,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1206,Z5086,Z1206,Z1206⟩,⟨Z2150,(R (R Z6340 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7234,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4244,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z5360,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2395,Z6712,Z2395,Z2395⟩,⟨Z3206,(R (R (R Z7444 u16 16) u80 80) u98 98),Z3206,Z3206⟩⟩,⟨⟨Z724,Z4470,Z724,Z724⟩,⟨Z1531,(R Z5698 u120 120),Z1531,Z1531⟩,⟨Z2652,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2652,Z2652⟩,⟨Z3412,Z7654,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1066,Z4958,Z1066,Z1066⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6132 u98 98),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2885 u40 40),(R Z7102 u85 85),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u8 Z354 8),Z4076,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1232,Z5107,Z1232,Z1232⟩,⟨(R Z2221 u108 108),(R Z6425 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3096,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4298 u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1422 91),(R Z5412 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2464 112),(R (R Z6781 u16 16) u80 80),(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨Z3257,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z830,Z4532,Z830,Z830⟩,⟨Z1547,Z5816,Z1547,Z1547⟩,⟨(R u100 Z2687 100),Z6973,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3509,Z7721,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1134 82),Z5010,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1901 101),Z6284,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2938 121),(R Z7135 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z471,Z4142,Z471,Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5146,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2296 37),Z6476,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3144 121),Z7385,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z665,(R Z4356 u120 120),Z665,Z665⟩,⟨Z1483,(R Z5460 u120 120),Z1483,Z1483⟩,⟨Z2558,(R Z6829 u98 98),Z2558,Z2558⟩,⟨Z3282,(R (R Z7485 u16 16) u80 80),Z3282,Z3282⟩⟩,⟨⟨(R u82 Z927 82),Z4616,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u91 Z1580 91),(R Z5926 u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,Z7008,Z2764,Z2764⟩,⟨Z3566,(R Z7767 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3830,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1180,Z5056,Z1180,Z1180⟩,⟨(R u57 Z2067 57),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2954 57),(R (R Z7173 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z498,Z4194,Z498,Z498⟩,⟨(R u27 Z1364 27),Z5192,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2350 u48 48),(R Z6556 u98 98),(R Z2350 u48 48),(R Z2350 u48 48)⟩,⟨Z3187,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z702,(R Z4408 u120 120),Z702,Z702⟩,⟨Z1510,(R Z5505 u120 120),Z1510,Z1510⟩,⟨Z2616,Z6911,Z2616,Z2616⟩,⟨Z3339,(R (R Z7596 u85 85) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z979 91),Z4686,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1632 u16 16),Z6028,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2804 u102 102),Z7036,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1029 82),Z4732,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1733 u36 36),Z6088,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2861,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3879,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1210,Z5090,Z1210,Z1210⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6344 u16 16) u80 80),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7251 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4252,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,(R Z5369 u120 120),Z1394,Z1394⟩,⟨(R Z2404 u48 48),Z6730,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3210,(R (R (R Z7449 u16 16) u80 80) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z761,Z4490,Z761,Z761⟩,⟨Z1535,(R Z5728 u120 120),Z1535,Z1535⟩,⟨Z2660,(R (R Z6943 u16 16) u80 80),Z2660,Z2660⟩,⟨Z3432,Z7673,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1097,Z4964,Z1097,Z1097⟩,⟨(R u37 Z1873 37),Z6192,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u57 Z2918 57),(R Z7108 u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4104,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5112,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2233,(R Z6433 u85 85),Z2233,Z2233⟩,⟨(R Z3102 u108 108),(R (R Z7304 u16 16) u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨(R u91 Z1426 91),Z5422,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,(R (R (R Z7473 u16 16) u80 80) u108 108),Z3262,Z3262⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4542,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1551,(R Z5853 u120 120),Z1551,Z1551⟩,⟨(R Z2695 u120 120),(R Z6982 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3517,(R Z7740 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1138 82),Z5026,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1910 37),(R (R Z6301 u16 16) u80 80),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u121 Z2942 121),Z7141,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z480,Z4156,Z480,Z480⟩,⟨(R Z1331 u18 18),Z5163,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u101 Z2310 101),Z6497,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,(R (R (R (R Z7413 u16 16) u80 80) u85 85) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z670,Z4364,Z670,Z670⟩,⟨(R Z1498 u85 85),Z5473,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2568,Z6882,Z2568,Z2568⟩,⟨(R u112 Z3296 112),(R Z7567 u85 85),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u82 Z932 82),Z4632,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u91 Z1590 91),Z5950,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2774,(R Z7020 u108 108),Z2774,Z2774⟩,⟨Z3575,Z7795,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3839,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1184,Z5062,Z1184,Z1184⟩,⟨(R u121 Z2096 121),(R (R Z6327 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2974 121),(R (R (R Z7189 u16 16) u80 80) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z504,Z4204,Z504,Z504⟩,⟨(R u27 Z1377 27),(R Z5307 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2354,(R Z6564 u98 98),Z2354,Z2354⟩,⟨Z3194,(R (R Z7431 u16 16) u80 80),Z3194,Z3194⟩⟩,⟨⟨Z706,Z4418,Z706,Z706⟩,⟨Z1514,(R Z5528 u120 120),Z1514,Z1514⟩,⟨Z2632,(R (R Z6917 u16 16) u80 80),Z2632,Z2632⟩,⟨Z3372,(R Z7620 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z989,(R Z4694 u120 120),Z989,Z989⟩,⟨Z1645,(R (R Z6041 u16 16) u80 80),Z1645,Z1645⟩,⟨Z2813,Z7042,Z2813,Z2813⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1013 u18 18),Z4708,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1655 u80 80),(R Z6052 u85 85),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2831,Z7052,Z2831,Z2831⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3859,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1197 u85 85),Z5074,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,(R (R Z6333 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2979 121),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z510,Z4230,Z510,Z510⟩,⟨(R u91 Z1382 91),(R Z5323 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,Z6660,Z2365,Z2365⟩,⟨Z3199,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z717,Z4446,Z717,Z717⟩,⟨Z1519,(R Z5594 u120 120),Z1519,Z1519⟩,⟨Z2644,Z6926,Z2644,Z2644⟩,⟨Z3380,(R Z7643 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3727,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z4943,Z1034,Z1034⟩,⟨Z1765,Z6100,Z1765,Z1765⟩,⟨Z2870,(R (R Z7080 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z310 8),Z3886,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u8 Z1218 8),(R Z5098 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2175,(R Z6406 u85 85),Z2175,Z2175⟩,⟨Z3069,Z7280,Z3069,Z3069⟩⟩,⟨⟨(R Z586 u16 16),Z4272,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1399 27),(R Z5393 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u112 Z2412 112),Z6746,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3236,(R (R Z7455 u16 16) u80 80),Z3236,Z3236⟩⟩,⟨⟨Z768,Z4504,Z768,Z768⟩,⟨Z1540,Z5750,Z1540,Z1540⟩,⟨(R Z2673 u36 36),(R (R Z6961 u85 85) u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3443,Z7682,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z4988,Z1105,Z1105⟩,⟨(R u37 Z1881 37),(R (R Z6233 u16 16) u80 80),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2931 121),Z7116,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5125,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2249 u36 36) u48 48),(R Z6448 u85 85),(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨(R u57 Z3118 57),Z7338,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z643,Z4324,Z643,Z643⟩,⟨Z1447,Z5441,Z1447,Z1447⟩,⟨(R u121 Z2525 121),(R (R Z6791 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3268,(R (R Z7478 u16 16) u80 80),Z3268,Z3268⟩⟩,⟨⟨(R u82 Z918 82),Z4552,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u27 Z1559 27),(R Z5869 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2729 101),(R Z6996 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3525,(R Z7756 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3822,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5043 u120 120),Z1148,Z1148⟩,⟨(R u37 Z1915 37),(R (R Z6307 u16 16) u80 80),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 Z2947 57),Z7161,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,Z4180,Z486,Z486⟩,⟨(R u82 Z1350 82),(R Z5183 u120 120),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u101 Z2320 101),(R Z6536 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,(R (R (R Z7419 u16 16) u80 80) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z679,Z4380,Z679,Z679⟩,⟨Z1503,(R Z5484 u120 120),Z1503,Z1503⟩,⟨(R u82 Z2582 82),Z6897,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R u112 Z3306 112),(R Z7584 u85 85),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R u27 Z941 27),Z4644,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),(R (R Z5971 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2779,Z7027,Z2779,Z2779⟩,⟨Z3602,Z7838,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1018 82),(R Z4716 u120 120),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1659,(R Z6064 u98 98),Z1659,Z1659⟩,⟨Z2850,Z7063,Z2850,Z2850⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3864,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1201,Z5083,Z1201,Z1201⟩,⟨Z2132,(R (R Z6337 u16 16) u80 80),Z2132,Z2132⟩,⟨Z2998,(R (R Z7199 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨(R u27 Z522 27),(R Z4238 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z5350,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,Z6680,Z2374,Z2374⟩,⟨Z3203,(R (R Z7441 u16 16) u80 80),Z3203,Z3203⟩⟩,⟨⟨(R Z721 u80 80),Z4460,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1528,Z5606,Z1528,Z1528⟩,⟨Z2648,(R (R Z6935 u16 16) u80 80),Z2648,Z2648⟩,⟨Z3394,(R Z7650 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3745,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,Z4950,Z1047,Z1047⟩,⟨(R u100 Z1799 100),(R (R Z6112 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2881,(R (R Z7097 u85 85) u98 98),Z2881,Z2881⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4060,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1223,Z5103,Z1223,Z1223⟩,⟨(R Z2217 u108 108),(R Z6416 u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3089,(R (R Z7296 u16 16) u80 80),Z3089,Z3089⟩⟩,⟨⟨Z605,Z4292,Z605,Z605⟩,⟨(R u27 Z1403 27),Z5405,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2421,(R (R Z6764 u16 16) u80 80),Z2421,Z2421⟩,⟨Z3246,(R (R Z7459 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1544,(R Z5811 u120 120),Z1544,Z1544⟩,⟨(R u100 Z2681 100),(R Z6969 u85 85),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3449,(R Z7693 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3786,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1115,(R Z4998 u120 120),Z1115,Z1115⟩,⟨(R u37 Z1888 37),Z6249,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u121 Z2935 121),(R Z7128 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5136,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2284 37),Z6460,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3138 121),(R Z7356 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z656,Z4346,Z656,Z656⟩,⟨Z1470,Z5451,Z1470,Z1470⟩,⟨Z2541,(R Z6817 u85 85),Z2541,Z2541⟩,⟨Z3275,(R (R Z7482 u16 16) u80 80),Z3275,Z3275⟩⟩,⟨⟨(R u82 Z924 82),Z4604,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u27 Z1566 27),(R (R Z5894 u16 16) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2740 101),(R Z7000 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3551,(R Z7764 u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨Z1164,(R Z5051 u120 120),Z1164,Z1164⟩,⟨(R u37 Z1972 37),(R (R Z6313 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2951 57),Z7168,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z495,Z4188,Z495,Z495⟩,⟨Z1356,(R Z5189 u120 120),Z1356,Z1356⟩,⟨Z2335,(R Z6548 u98 98),Z2335,Z2335⟩,⟨Z3182,(R (R Z7423 u16 16) u80 80),Z3182,Z3182⟩⟩,⟨⟨Z689,Z4400,Z689,Z689⟩,⟨Z1507,Z5500,Z1507,Z1507⟩,⟨Z2600,Z6906,Z2600,Z2600⟩,⟨Z3319,(R (R Z7593 u85 85) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z971 91),(R Z4680 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,Z5985,Z1628,Z1628⟩,⟨(R (R Z2800 u102 102) u120 120),Z7033,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3615,Z7843,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1026 82),Z4726,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6080,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7071 u16 16) u80 80),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z272,Z3874,Z272,Z272⟩,⟨(R u8 Z1207 8),Z5087,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2162,(R (R Z6341 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7238 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4246,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),Z5361,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2398,(R (R Z6716 u16 16) u80 80),Z2398,Z2398⟩,⟨Z3207,(R (R (R (R Z7446 u16 16) u80 80) u98 98) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z737,Z4472,Z737,Z737⟩,⟨Z1532,(R Z5721 u120 120),Z1532,Z1532⟩,⟨Z2654,(R (R Z6940 u16 16) u80 80),Z2654,Z2654⟩,⟨Z3415,(R Z7667 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z4960,Z1067,Z1067⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6173 u16 16) u80 80),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u57 Z2915 57),(R Z7104 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u8 Z356 8),Z4080,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1238,Z5109,Z1238,Z1238⟩,⟨Z2222,(R Z6428 u85 85),Z2222,Z2222⟩,⟨(R Z3099 u108 108),(R (R Z7301 u16 16) u80 80),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4300 u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5413 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R (R Z6782 u16 16) u80 80),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3258,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z842 1),Z4536,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1548,(R Z5828 u120 120),Z1548,Z1548⟩,⟨Z2688,(R Z6975 u108 108),Z2688,Z2688⟩,⟨Z3510,Z7728,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,Z5023,Z1135,Z1135⟩,⟨(R u101 Z1902 101),(R (R (R Z6297 u16 16) u80 80) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2939 121),(R Z7138 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z472,Z4144,Z472,Z472⟩,⟨Z1307,Z5157,Z1307,Z1307⟩,⟨Z2299,Z6484,Z2299,Z2299⟩,⟨(R u121 Z3149 121),Z7394,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z666,Z4358,Z666,Z666⟩,⟨(R Z1494 u85 85),Z5461,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2562,Z6837,Z2562,Z2562⟩,⟨(R Z3289 u48 48),(R (R Z7486 u16 16) u80 80),(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩,⟨⟨(R u82 Z929 82),Z4620,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u91 Z1584 91),Z5938,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2766,(R Z7016 u108 108),Z2766,Z2766⟩,⟨Z3568,Z7783,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z175,Z3832,Z175,Z175⟩,⟨Z1181,Z5058,Z1181,Z1181⟩,⟨(R u57 Z2076 57),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2955 57),Z7177,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z499,Z4196,Z499,Z499⟩,⟨(R u27 Z1369 27),Z5265,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2351 u48 48),(R Z6558 u98 98),(R Z2351 u48 48),(R Z2351 u48 48)⟩,⟨Z3188,(R (R Z7428 u16 16) u80 80),Z3188,Z3188⟩⟩,⟨⟨Z703,Z4412,Z703,Z703⟩,⟨Z1511,Z5506,Z1511,Z1511⟩,⟨Z2621,Z6913,Z2621,Z2621⟩,⟨Z3341,(R Z7603 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z980 91),Z4688,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1634,Z6034,Z1634,Z1634⟩,⟨(R (R Z2805 u102 102) u120 120),Z7037,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1030 82),Z4906,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z1734 u36 36),Z6092,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2863,(R (R Z7076 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3880,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u8 Z1211 8),Z5091,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2168 u98 98),(R (R Z6345 u16 16) u80 80),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7253 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4256,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z5370,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2406 u48 48),Z6732,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3211,(R (R (R Z7450 u16 16) u80 80) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z763,Z4492,Z763,Z763⟩,⟨Z1536,(R Z5743 u120 120),Z1536,Z1536⟩,⟨Z2662,(R (R Z6944 u16 16) u80 80),Z2662,Z2662⟩,⟨Z3433,Z7674,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,Z4965,Z1098,Z1098⟩,⟨(R u37 Z1875 37),(R Z6194 u98 98),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u57 Z2925 57),(R Z7111 u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4106 u120 120),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5113,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2239,(R Z6436 u85 85),Z2239,Z2239⟩,⟨(R Z3103 u108 108),(R (R Z7305 u16 16) u80 80),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z621,Z4312,Z621,Z621⟩,⟨(R u91 Z1427 91),(R Z5427 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2499 57),(R (R Z6787 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3263,(R (R Z7474 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u82 Z910 82),Z4544,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1552,Z5854,Z1552,Z1552⟩,⟨Z2700,Z6986,Z2700,Z2700⟩,⟨Z3519,(R (R Z7748 u98 98) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1139 82),Z5027,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1911 37),(R (R Z6302 u16 16) u80 80),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u121 Z2943 121),Z7144,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z481,Z4160,Z481,Z481⟩,⟨(R u82 Z1344 82),Z5164,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2311 101),Z6509,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3160,(R (R (R Z7414 u16 16) u80 80) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨(R Z1499 u85 85),(R Z5477 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u82 Z2571 82),Z6884,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3297,(R (R Z7568 u85 85) u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u82 Z933 82),(R Z4633 u120 120),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u91 Z1591 91),Z5954,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2775,Z7023,Z2775,Z2775⟩,⟨Z3579,(R Z7820 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3840,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨(R u121 Z2102 121),(R (R Z6328 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),(R (R Z7190 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z506,Z4206,Z506,Z506⟩,⟨(R u91 Z1378 91),Z5310,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2355 u48 48),(R Z6568 u98 98),(R Z2355 u48 48),(R Z2355 u48 48)⟩,⟨Z3195,(R (R Z7432 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z707,Z4420,Z707,Z707⟩,⟨Z1515,(R Z5555 u120 120),Z1515,Z1515⟩,⟨Z2633,Z6920,Z2633,Z2633⟩,⟨Z3373,(R Z7622 u85 85),Z3373,Z3373⟩⟩,⟨⟨Z1008,(R Z4696 u120 120),Z1008,Z1008⟩,⟨Z1647,(R (R Z6042 u16 16) u80 80),Z1647,Z1647⟩,⟨Z2815,Z7044,Z2815,Z2815⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1014,(R Z4710 u120 120),Z1014,Z1014⟩,⟨(R Z1656 u80 80),Z6058,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2832,(R (R Z7053 u16 16) u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3860,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1198 u85 85),Z5077,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2119,(R (R Z6334 u16 16) u80 80),Z2119,Z2119⟩,⟨(R u121 Z2980 121),(R (R Z7196 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z511,Z4232,Z511,Z511⟩,⟨(R u91 Z1383 91),Z5325,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u112 Z2367 112),Z6664,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3200,(R (R Z7438 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨(R Z718 u80 80),Z4448,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1520,Z5595,Z1520,Z1520⟩,⟨Z2645,Z6931,Z2645,Z2645⟩,⟨Z3382,(R (R Z7645 u98 98) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1040,Z4946,Z1040,Z1040⟩,⟨(R Z1786 u36 36),(R (R Z6109 u16 16) u80 80),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2872,(R (R Z7081 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z326,Z3891,Z326,Z326⟩,⟨Z1219,Z5099,Z1219,Z1219⟩,⟨Z2193,(R (R Z6410 u85 85) u98 98),Z2193,Z2193⟩,⟨Z3073,Z7287,Z3073,Z3073⟩⟩,⟨⟨(R Z588 u16 16),Z4280,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1400 27),Z5396,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u112 Z2414 112),(R (R Z6749 u16 16) u80 80),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3239,(R (R Z7456 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨Z770,Z4506,Z770,Z770⟩,⟨Z1541,Z5751,Z1541,Z1541⟩,⟨Z2675,(R (R Z6964 u85 85) u108 108),Z2675,Z2675⟩,⟨Z3445,Z7683,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,Z4989,Z1109,Z1109⟩,⟨(R u37 Z1882 37),(R (R Z6234 u16 16) u80 80),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2932 121),(R Z7118 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4122,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5127,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,Z6449,Z2276,Z2276⟩,⟨(R u121 Z3132 121),(R Z7343 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z645,Z4328,Z645,Z645⟩,⟨Z1455,Z5442,Z1455,Z1455⟩,⟨(R u121 Z2529 121),(R (R Z6792 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3269,(R (R Z7479 u16 16) u80 80),Z3269,Z3269⟩⟩,⟨⟨(R u82 Z920 82),Z4592,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u27 Z1560 27),(R Z5870 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2732 101),(R Z6997 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3536,(R Z7758 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,Z5044,Z1151,Z1151⟩,⟨(R u37 Z1969 37),(R (R Z6308 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2948 57),Z7163,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z488,Z4182,Z488,Z488⟩,⟨(R u82 Z1351 82),Z5184,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2322 101),(R (R Z6542 u98 98) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3176,(R (R (R Z7420 u16 16) u80 80) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z680,Z4388,Z680,Z680⟩,⟨Z1504,Z5485,Z1504,Z1504⟩,⟨(R u82 Z2585 82),Z6898,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨(R u112 Z3309 112),(R Z7585 u85 85),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R u27 Z945 27),Z4648,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,(R (R Z5972 u16 16) u80 80),Z1606,Z1606⟩,⟨Z2784,Z7028,Z2784,Z2784⟩,⟨Z3603,Z7839,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1019 82),(R Z4720 u120 120),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6068,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7067,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3866,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1202,(R Z5084 u120 120),Z1202,Z1202⟩,⟨Z2135,(R (R Z6338 u16 16) u80 80),Z2135,Z2135⟩,⟨Z2999,(R (R Z7200 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u27 Z531 27),(R Z4240 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z5358,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u102 102),Z6704,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3204,(R (R Z7442 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨Z722,Z4464,Z722,Z722⟩,⟨Z1529,(R Z5659 u120 120),Z1529,Z1529⟩,⟨Z2649,(R (R (R Z6936 u16 16) u80 80) u98 98),Z2649,Z2649⟩,⟨Z3395,(R Z7651 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,Z4953,Z1063,Z1063⟩,⟨(R u100 Z1801 100),(R Z6117 u85 85),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2883 u40 40),(R (R Z7100 u85 85) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4064,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1228,Z5104,Z1228,Z1228⟩,⟨(R Z2219 u108 108),(R (R Z6421 u85 85) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3091,(R (R (R Z7297 u16 16) u80 80) u98 98),Z3091,Z3091⟩⟩,⟨⟨(R Z612 u80 80),Z4294,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1404 27),(R Z5408 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2434 u103 103),Z6774,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3247,(R (R Z7460 u16 16) u80 80),Z3247,Z3247⟩⟩,⟨⟨(R Z774 u80 80),Z4524,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1545,(R Z5812 u120 120),Z1545,Z1545⟩,⟨Z2682,Z6971,Z2682,Z2682⟩,⟨Z3463,(R Z7694 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3787,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1132 82),Z5000,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1898 101),(R Z6254 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2936 121),(R (R Z7130 u98 98) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5139,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6468 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),(R Z7358 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z657,Z4348,Z657,Z657⟩,⟨Z1473,Z5452,Z1473,Z1473⟩,⟨Z2547,(R Z6819 u98 98),Z2547,Z2547⟩,⟨Z3277,(R (R Z7483 u16 16) u80 80),Z3277,Z3277⟩⟩,⟨⟨(R u82 Z925 82),(R Z4608 u120 120),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u27 Z1571 27),(R Z5902 u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2748 u85 85),Z7003,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3563,(R Z7765 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨Z1170,(R Z5052 u120 120),Z1170,Z1170⟩,⟨(R u37 Z1973 37),(R (R Z6316 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2952 57),Z7169,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z496,Z4190,Z496,Z496⟩,⟨(R u27 Z1362 27),Z5190,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2339,(R Z6552 u98 98),Z2339,Z2339⟩,⟨Z3183,(R (R (R Z7424 u16 16) u80 80) u98 98),Z3183,Z3183⟩⟩,⟨⟨Z690,Z4404,Z690,Z690⟩,⟨Z1508,(R Z5503 u120 120),Z1508,Z1508⟩,⟨Z2606,(R Z6907 u98 98),Z2606,Z2606⟩,⟨Z3321,(R (R Z7594 u85 85) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z973 91),Z4682,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1630 u16 16),(R Z5990 u98 98),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7034,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3616,Z7849,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1027 82),Z4728,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6084,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2858 u103 103),(R (R (R Z7072 u16 16) u80 80) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z294 u72 72),Z3875,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1208,Z5088,Z1208,Z1208⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6342 u16 16) u80 80),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7242,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4248,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),Z5364,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3208,(R (R (R Z7447 u16 16) u80 80) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z739,Z4480,Z739,Z739⟩,⟨Z1533,Z5723,Z1533,Z1533⟩,⟨Z2656,(R (R Z6941 u16 16) u80 80),Z2656,Z2656⟩,⟨Z3417,(R Z7670 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨Z1068,(R Z4962 u120 120),Z1068,Z1068⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6176 u16 16) u80 80),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u57 Z2916 57),(R Z7105 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u8 Z359 8),Z4098,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1248 u72 72),Z5110,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2226,(R Z6429 u85 85),Z2226,Z2226⟩,⟨Z3100,(R (R Z7302 u16 16) u80 80),Z3100,Z3100⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4302,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1424 91),(R Z5414 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R (R (R Z6783 u16 16) u80 80) u98 98),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3259,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z849 1),(R Z4538 u120 120),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1549,Z5829,Z1549,Z1549⟩,⟨(R u100 Z2689 100),Z6977,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3512,(R (R Z7734 u98 98) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1136,Z5024,Z1136,Z1136⟩,⟨(R u101 Z1903 101),(R (R (R Z6298 u16 16) u80 80) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2940 121),Z7139,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,⟨(R Z1329 u18 18),Z5159,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 Z2304 101),Z6488,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),(R (R (R Z7411 u16 16) u80 80) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z668,Z4360,Z668,Z668⟩,⟨(R Z1495 u85 85),Z5462,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2563 u18 18),Z6850,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R u112 Z3293 112),(R (R Z7487 u16 16) u80 80),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u82 Z930 82),Z4626,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u91 Z1585 91),Z5942,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2768,(R Z7018 u108 108),Z2768,Z2768⟩,⟨Z3570,Z7784,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3833,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1182,Z5059,Z1182,Z1182⟩,⟨Z2086,(R (R Z6325 u16 16) u80 80),Z2086,Z2086⟩,⟨(R u57 Z2956 57),(R Z7178 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z500,Z4198,Z500,Z500⟩,⟨(R u27 Z1371 27),(R Z5288 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2352 u48 48),(R Z6560 u98 98),(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨Z3192,(R (R Z7429 u16 16) u80 80),Z3192,Z3192⟩⟩,⟨⟨Z704,Z4414,Z704,Z704⟩,⟨Z1512,Z5507,Z1512,Z1512⟩,⟨Z2626,Z6914,Z2626,Z2626⟩,⟨Z3352,(R (R Z7613 u85 85) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z982 91),Z4690,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1641,Z6038,Z1641,Z1641⟩,⟨Z2806,(R (R Z7038 u16 16) u80 80),Z2806,Z2806⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1031 82),Z4912,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z1735 u36 36),Z6094,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2864,(R (R Z7077 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R u8 Z1213 8),Z5093,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6346 u16 16) u80 80),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7254 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4260,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z5371,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2407 u48 48),(R (R Z6733 u16 16) u80 80),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3219,(R (R (R Z7451 u16 16) u80 80) u98 98),Z3219,Z3219⟩⟩,⟨⟨Z764,Z4496,Z764,Z764⟩,⟨Z1537,(R Z5747 u120 120),Z1537,Z1537⟩,⟨Z2665,(R (R Z6945 u16 16) u80 80),Z2665,Z2665⟩,⟨Z3434,Z7675,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1099,Z4970,Z1099,Z1099⟩,⟨(R u37 Z1876 37),(R Z6196 u98 98),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u57 Z2926 57),Z7113,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4108 u120 120),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5114,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2244 u36 36) u48 48),(R Z6440 u85 85),(R (R Z2244 u36 36) u48 48),(R (R Z2244 u36 36) u48 48)⟩,⟨Z3105,(R (R Z7306 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z639,Z4316,Z639,Z639⟩,⟨(R u91 Z1428 91),Z5429,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,(R (R Z7475 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R u82 Z911 82),Z4546,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1553,(R Z5857 u120 120),Z1553,Z1553⟩,⟨(R u37 Z2703 37),Z6988,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3521,(R (R Z7749 u98 98) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1140 82),(R Z5032 u120 120),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1912 37),(R (R Z6303 u16 16) u80 80),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u121 Z2944 121),(R Z7157 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z483,Z4166,Z483,Z483⟩,⟨Z1345,Z5180,Z1345,Z1345⟩,⟨(R u101 Z2313 101),Z6512,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3167,(R (R (R (R Z7416 u16 16) u80 80) u85 85) u108 108),Z3167,Z3167⟩⟩,⟨⟨Z676,Z4368,Z676,Z676⟩,⟨Z1500,Z5478,Z1500,Z1500⟩,⟨(R u82 Z2574 82),Z6885,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R u112 Z3300 112),(R (R Z7571 u85 85) u108 108),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R u82 Z934 82),(R Z4634 u120 120),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u91 Z1592 91),Z5962,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2776,Z7024,Z2776,Z2776⟩,⟨Z3589,(R Z7824 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3841,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1194,(R Z5069 u120 120),Z1194,Z1194⟩,⟨(R u121 Z2106 121),(R (R Z6329 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),(R (R Z7191 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z507,Z4210,Z507,Z507⟩,⟨(R u91 Z1379 91),Z5316,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2356 112),Z6592,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3196,(R (R Z7433 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z714,Z4424,Z714,Z714⟩,⟨Z1516,(R Z5581 u120 120),Z1516,Z1516⟩,⟨Z2639,Z6921,Z2639,Z2639⟩,⟨Z3375,(R Z7632 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R Z1010 u18 18),Z4698,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1650,(R (R Z6043 u16 16) u80 80),Z1650,Z1650⟩,⟨Z2824,(R Z7046 u108 108),Z2824,Z2824⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1015 u18 18),(R Z4712 u120 120),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1657 u80 80),Z6060,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2845,(R Z7058 u98 98),Z2845,Z2845⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3861,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1199,Z5079,Z1199,Z1199⟩,⟨Z2128,(R (R Z6335 u16 16) u80 80),Z2128,Z2128⟩,⟨(R u121 Z2981 121),(R (R Z7197 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z512,Z4234,Z512,Z512⟩,⟨(R u91 Z1384 91),(R Z5348 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2368 112),Z6665,(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3201,(R (R Z7439 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨(R Z719 u80 80),Z4452,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1524,Z5596,Z1524,Z1524⟩,⟨Z2646,(R (R (R Z6933 u16 16) u80 80) u85 85),Z2646,Z2646⟩,⟨Z3384,(R Z7648 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z4947,Z1044,Z1044⟩,⟨(R Z1787 u36 36),(R (R Z6110 u16 16) u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2874,(R Z7095 u85 85),Z2874,Z2874⟩⟩,⟨⟨Z343,Z3903,Z343,Z343⟩,⟨(R u8 Z1220 8),Z5100,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2207,(R (R Z6412 u85 85) u98 98),Z2207,Z2207⟩,⟨Z3074,(R (R (R Z7294 u16 16) u80 80) u85 85),Z3074,Z3074⟩⟩,⟨⟨(R Z590 u16 16),Z4284,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1401 27),Z5403,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u112 Z2415 112),Z6752,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3241,(R (R Z7457 u16 16) u80 80),Z3241,Z3241⟩⟩,⟨⟨(R Z771 u80 80),Z4508,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1542,Z5752,Z1542,Z1542⟩,⟨(R u100 Z2676 100),(R Z6966 u85 85),(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3446,Z7685,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3783,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1110,Z4996,Z1110,Z1110⟩,⟨(R u37 Z1883 37),(R (R Z6236 u16 16) u80 80),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2933 121),(R Z7121 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5132,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6454 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),Z7347,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z647,Z4336,Z647,Z647⟩,⟨Z1456,Z5443,Z1456,Z1456⟩,⟨(R u121 Z2532 121),(R Z6806 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3271,(R (R Z7480 u16 16) u80 80),Z3271,Z3271⟩⟩,⟨⟨(R u82 Z921 82),Z4598,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u27 Z1564 27),(R Z5871 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2734 101),(R Z6998 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3538,(R Z7760 u98 98),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1152,(R Z5047 u120 120),Z1152,Z1152⟩,⟨(R u37 Z1970 37),(R (R (R Z6310 u16 16) u80 80) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2949 57),Z7164,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z489,Z4184,Z489,Z489⟩,⟨Z1352,(R Z5187 u120 120),Z1352,Z1352⟩,⟨Z2325,(R (R Z6544 u98 98) u108 108),Z2325,Z2325⟩,⟨Z3178,(R (R (R Z7421 u16 16) u80 80) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z681,Z4392,Z681,Z681⟩,⟨Z1505,Z5487,Z1505,Z1505⟩,⟨(R Z2588 u98 98),Z6901,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3312 u120 120),(R (R (R Z7590 u85 85) u98 98) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u27 Z954 27),Z4676,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,(R Z5978 u85 85),Z1621,Z1621⟩,⟨Z2788,Z7031,Z2788,Z2788⟩,⟨Z3613,Z7840,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1021,Z4722,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6076 u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R (R Z7069 u16 16) u80 80) u85 85),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u8 Z1204 8),Z5085,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2138,(R (R Z6339 u16 16) u80 80),Z2138,Z2138⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7201 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4242,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),(R Z5359 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,Z6708,Z2382,Z2382⟩,⟨Z3205,(R (R Z7443 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R Z723 u80 80),Z4468,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1530,Z5661,Z1530,Z1530⟩,⟨Z2651,(R (R Z6937 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3399,(R Z7653 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,Z4957,Z1065,Z1065⟩,⟨(R Z1817 u103 103),(R Z6130 u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2884 u40 40),(R Z7101 u85 85),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z352 u103 103),Z4068,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1229,Z5106,Z1229,Z1229⟩,⟨(R Z2220 u108 108),(R (R Z6424 u85 85) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3093,(R (R Z7298 u16 16) u80 80),Z3093,Z3093⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4296,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1421 91),Z5409,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u112 (R u104 Z2463 104) 112),(R (R (R Z6780 u16 16) u80 80) u85 85),(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,⟨Z3251,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R Z775 u80 80),Z4530,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1546,(R Z5813 u120 120),Z1546,Z1546⟩,⟨(R u100 Z2683 100),(R Z6972 u98 98),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3508,(R Z7696 u98 98),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u82 Z1133 82),(R Z5008 u120 120),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1899 101),(R Z6256 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2937 121),(R Z7133 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5144 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z6472,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),(R Z7361 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z660,Z4352,Z660,Z660⟩,⟨Z1476,Z5455,Z1476,Z1476⟩,⟨Z2553,Z6827,Z2553,Z2553⟩,⟨Z3279,(R (R Z7484 u16 16) u80 80),Z3279,Z3279⟩⟩,⟨⟨(R u82 Z926 82),Z4612,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u27 Z1572 27),Z5910,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2753,Z7005,Z2753,Z2753⟩,⟨Z3564,(R Z7766 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3829,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1173,(R Z5053 u120 120),Z1173,Z1173⟩,⟨(R u37 Z1974 37),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2953 57),Z7172,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z497,Z4192,Z497,Z497⟩,⟨(R u27 Z1363 27),Z5191,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,(R Z6554 u98 98),Z2348,Z2348⟩,⟨Z3186,(R (R Z7425 u16 16) u80 80),Z3186,Z3186⟩⟩,⟨⟨Z691,(R Z4406 u120 120),Z691,Z691⟩,⟨Z1509,(R Z5504 u120 120),Z1509,Z1509⟩,⟨Z2613,Z6908,Z2613,Z2613⟩,⟨Z3326,(R (R Z7595 u85 85) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z977 91),Z4684,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1631 u16 16),Z6006,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7035,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1028 82),Z4730,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6086,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2860,(R (R Z7073 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3876,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u8 Z1209 8),Z5089,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6343 u16 16) u80 80),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7250 u98 98) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4250,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),Z5365,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2403 u48 48),Z6728,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3209,(R (R (R Z7448 u16 16) u80 80) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R Z749 u16 16),Z4484,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1534,Z5724,Z1534,Z1534⟩,⟨Z2658,(R (R Z6942 u16 16) u80 80),Z2658,Z2658⟩,⟨Z3420,(R Z7671 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z4963,Z1095,Z1095⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6181 u85 85),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u57 Z2917 57),(R Z7106 u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u8 Z365 8),Z4100,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1249 u120 120),(R Z5111 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2227,(R Z6432 u85 85),Z2227,Z2227⟩,⟨(R Z3101 u108 108),(R (R Z7303 u16 16) u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4304,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1425 91),Z5415,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u112 (R (R Z2484 u80 80) u108 108) 112),(R (R Z6784 u16 16) u80 80),(R u112 (R (R Z2484 u80 80) u108 108) 112),(R u112 (R (R Z2484 u80 80) u108 108) 112)⟩,⟨Z3260,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4540 u120 120),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1550,(R Z5834 u120 120),Z1550,Z1550⟩,⟨(R u100 Z2693 100),Z6979,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3515,(R Z7735 u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R Z5025 u120 120),Z1137,Z1137⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R Z6300 u16 16) u80 80) u85 85),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2941 121),Z7140,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z478,Z4148,Z478,Z478⟩,⟨Z1330,Z5162,Z1330,Z1330⟩,⟨(R u101 Z2307 101),(R Z6494 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,(R (R (R Z7412 u16 16) u80 80) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z669,Z4362,Z669,Z669⟩,⟨Z1496,Z5463,Z1496,Z1496⟩,⟨(R Z2565 u18 18),Z6873,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3294,(R (R Z7488 u16 16) u80 80),Z3294,Z3294⟩⟩,⟨⟨(R u82 Z931 82),Z4628,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u91 Z1586 91),Z5946,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,(R Z7019 u108 108),Z2771,Z2771⟩,⟨Z3572,Z7791,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3835,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1183,Z5061,Z1183,Z1183⟩,⟨(R u121 Z2093 121),(R (R Z6326 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),Z7182,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z501,Z4200,Z501,Z501⟩,⟨(R u27 Z1374 27),(R Z5299 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2353 u48 48),(R Z6562 u98 98),(R Z2353 u48 48),(R Z2353 u48 48)⟩,⟨Z3193,(R (R Z7430 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨Z705,Z4416,Z705,Z705⟩,⟨Z1513,Z5508,Z1513,Z1513⟩,⟨Z2627,Z6916,Z2627,Z2627⟩,⟨Z3359,(R Z7619 u85 85),Z3359,Z3359⟩⟩,⟨⟨Z985,Z4692,Z985,Z985⟩,⟨Z1643,Z6040,Z1643,Z1643⟩,⟨Z2811,Z7041,Z2811,Z2811⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z4940,Z1032,Z1032⟩,⟨(R Z1736 u36 36),Z6096,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2866,(R (R Z7078 u16 16) u80 80),Z2866,Z2866⟩⟩,⟨⟨(R u8 Z305 8),Z3883,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u8 Z1215 8),Z5096,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2170,(R (R Z6348 u16 16) u80 80),Z2170,Z2170⟩,⟨Z3052,Z7259,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4264,Z565,Z565⟩,⟨(R u27 Z1397 27),(R Z5386 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u112 Z2409 112),(R Z6735 u85 85),(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3233,(R (R (R Z7452 u16 16) u80 80) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z765,(R Z4500 u120 120),Z765,Z765⟩,⟨Z1538,(R Z5748 u120 120),Z1538,Z1538⟩,⟨(R Z2670 u36 36),(R Z6959 u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3436,Z7676,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z4980,Z1103,Z1103⟩,⟨(R u37 Z1879 37),Z6224,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),Z7114,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,⟨(R (R Z1253 u72 72) u120 120),Z5115,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R Z2245 u36 36) u48 48),(R Z6441 u85 85),(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨(R u57 Z3106 57),(R Z7326 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z640,Z4320,Z640,Z640⟩,⟨(R u91 Z1429 91),Z5431,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2519 121),(R (R Z6789 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3265,(R (R Z7476 u16 16) u80 80),Z3265,Z3265⟩⟩,⟨⟨(R u82 Z914 82),Z4548,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u27 Z1554 27),(R Z5863 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2710 37),(R Z6992 u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3522,(R (R Z7750 u98 98) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5035,Z1141,Z1141⟩,⟨(R u37 Z1913 37),(R (R Z6304 u16 16) u80 80),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 Z2945 121),Z7159,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z484,(R Z4176 u120 120),Z484,Z484⟩,⟨(R u82 Z1347 82),Z5181,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2316 101),Z6524,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,(R (R (R Z7417 u16 16) u80 80) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z677,Z4372,Z677,Z677⟩,⟨Z1501,Z5479,Z1501,Z1501⟩,⟨Z2578,(R (R Z6886 u16 16) u80 80),Z2578,Z2578⟩,⟨(R u112 Z3302 112),(R Z7575 u85 85),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u82 Z935 82),(R Z4636 u120 120),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u91 Z1596 91),(R (R Z5969 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2777,Z7025,Z2777,Z2777⟩,⟨Z3591,(R Z7827 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z194,Z194⟩,⟨(R Z1195 u85 85),Z5070,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z6330 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2977 121),(R (R (R Z7192 u16 16) u80 80) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z508,Z4212,Z508,Z508⟩,⟨(R u91 Z1380 91),Z5318,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u112 Z2358 112),(R Z6644 u108 108),(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3197,(R (R (R Z7434 u16 16) u80 80) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z715,Z4428,Z715,Z715⟩,⟨Z1517,Z5587,Z1517,Z1517⟩,⟨Z2641,(R Z6922 u98 98),Z2641,Z2641⟩,⟨Z3376,(R Z7633 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R Z1011 u18 18),Z4700,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1653 u80 80),(R (R Z6044 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2829,Z7047,Z2829,Z2829⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36598 ok36598)
