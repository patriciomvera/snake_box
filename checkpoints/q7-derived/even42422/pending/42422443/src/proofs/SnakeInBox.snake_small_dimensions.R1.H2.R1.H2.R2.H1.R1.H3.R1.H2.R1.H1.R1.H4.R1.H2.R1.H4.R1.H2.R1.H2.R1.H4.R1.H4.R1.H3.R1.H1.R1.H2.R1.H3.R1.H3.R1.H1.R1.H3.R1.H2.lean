import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 1153024867290513468) (lf 57349)) (node (lf 125905692565667) (lf 9372026936926361485336) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697948) (lf 1153057303420731400) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13282196226605658472488) (lf 891816089708183612) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 11544002701) (lf 92369177608216) (lf 11544002701) (lf 11544002701)) (node (lf 1053944579064422562) (lf 7896044225443127574568) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12027736550504451858438) (lf 135803646115888) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2056403) (lf 8191201126827155750932) (lf 2056403) (lf 2056403))) (node (node (lf 48929945329673) (lf 116561118134336) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607913) (lf 9150449846254446313516) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769429) (lf 5903651732698609958920) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445872513900345000124) (lf 8191093047033168429088) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 6641602569237720039448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622825) (lf 8855392028460266979400) (lf 16711622825) (lf 16711622825)) (node (lf 1585337444088922200) (lf 999873890375893000) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 9482770506746634698944) (lf 1071977668599988260) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 1153042464174506054) (lf 2483200005)) (node (lf 6912548903) (lf 9150359765465805717532) (lf 6912548903) (lf 6912548903)) (node (lf 17114325179) (lf 13959790711) (lf 17114325179) (lf 17114325179)) (node (lf 69826438291503) (lf 130855843496046) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 7822320299542938452008) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362699792520) (lf 1112511166368432188) (lf 114362699792520) (lf 114362699792520)) (node (lf 16712114389) (lf 9445732846229017837588) (lf 16712114389) (lf 16712114389))) (node (node (lf 828750302635278472) (lf 131955623329876) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661720085) (lf 9371954890327439704108) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846151899) (lf 7305631303900850290696) (lf 16846151899) (lf 16846151899)) (node (lf 140204578824415) (lf 936852087323983904) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14966579355) (lf 7822230218754297856024) (lf 14966579355) (lf 14966579355)) (node (lf 7010609527555859234970) (lf 8412679184486756958292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564843680) (lf 1153002877863591956) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178773) (lf 8191246174918057443370) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3178861) (lf 1153043558988234840) (lf 1122439)) (node (lf 3825541129) (lf 9371954881531346681884) (lf 3825541129) (lf 3825541129)) (node (lf 141300197744817) (lf 806232304564568090) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144046262788341934) (lf 693635712381304852) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524510375) (lf 9150548923247225389096) (lf 97318524510375) (lf 97318524510375)) (node (lf 1744981) (lf 135805658841176) (lf 1744981) (lf 1744981)) (node (lf 8121131097) (lf 936842191316533274) (lf 8121131097) (lf 8121131097))) (node (node (lf 120409073901723) (lf 136354877866086) (lf 120409073901723) (lf 120409073901723)) (node (lf 516119) (lf 7822284277342989189172) (lf 516119) (lf 516119)) (node (lf 1008927827197329564) (lf 936842190108573704) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70927023743041) (lf 1071944679627096096) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 106113677910169) (lf 7896107267041817853976) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 9372026971011221946454) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 87970326183968) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 936857585955946544) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10994520702001000833058) (lf 8855211866882985787432) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9445602264933327044768) (lf 1112485875990003748) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140753663541456) (lf 738671708655091732) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 2080579607) (lf 125355869110316) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688749) (lf 9298239969427482083368) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631447) (lf 999876092217769992) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114816731) (lf 990900780007997466) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386186389) (lf 9150287705672744402968) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361316282518) (lf 8855392024062220468288) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 990895281241817096) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358904033) (lf 7305757420083579682852) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11208532131) (lf 9150548914451132366872) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 9298276037806919712880) (lf 139100906021045) (lf 139100906021045)) (node (lf 7584145449) (lf 846770197829746730) (lf 7584145449) (lf 7584145449)) (node (lf 3457327) (lf 1153042462698111024) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286727) (lf 3277117) (lf 8781650081564498575420) (lf 286727)) (node (lf 125905692598437) (lf 9371657643955939688476) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 135800424595488) (lf 4362592315) (lf 4362592315)) (node (lf 16040943787) (lf 999902480765272124) (lf 16040943787) (lf 16040943787))) (node (node (lf 1294470) (lf 102264782405656) (lf 1294470) (lf 1294470)) (node (lf 3288703019) (lf 8855274917277769089064) (lf 3288703019) (lf 3288703019)) (node (lf 126458200129735) (lf 135804451422256) (lf 126458200129735) (lf 126458200129735)) (node (lf 1728691) (lf 990900779605344276) (lf 1728691) (lf 1728691))) (node (node (lf 84628054252196339615170568) (lf 136352327729216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1080969475564880040) (lf 8855337969871575646252) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 66526426865689) (lf 6936669400828223897608) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 765699903489130528) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615890572) (lf 7895981166252251250712) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064422427) (lf 9150548940839411433544) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025212065) (lf 1071977666720940040) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195139) (lf 792726998811541546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3277145) (lf 130855843250264) (lf 1122437)) (node (lf 15503532199) (lf 9297969746852769595420) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 16577691788) (lf 1581121) (lf 1581121)) (node (lf 132507192090855) (lf 130851279847512) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801155093) (lf 131951865233436) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915728511117) (lf 8855337967672552390696) (lf 103915728511117) (lf 103915728511117)) (node (lf 131956429430984) (lf 114362498310214) (lf 131956429430984) (lf 131956429430984)) (node (lf 16980549813) (lf 7305631313796454940698) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673615379) (lf 131955757547606) (lf 32437673615379) (lf 32437673615379)) (node (lf 103916265447589) (lf 8855473077860397006892) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 8191075019440519381000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 936857584882204704) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1318945) (lf 8855247886883911794712) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 9150593983432754987092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772459235) (lf 114359545200666) (lf 15772459235) (lf 15772459235)) (node (lf 3293461) (lf 1071971071932874794) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3162479) (lf 1153052361255551086) (lf 1237127)) (node (lf 101716705222821) (lf 9372080982320913285148) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728441) (lf 1153057304628690970) (lf 141300197728441) (lf 141300197728441)) (node (lf 8657969263) (lf 6493974571253223391252) (lf 8657969263) (lf 8657969263))) (node (node (lf 99516071190661) (lf 126455112319016) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 9150593959243499175976) (lf 11879702695) (lf 11879702695)) (node (lf 14832804051) (lf 1153052358504087662) (lf 14832804051) (lf 14832804051)) (node (lf 140754200477940) (lf 7305703371390492999706) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 981886983818403986) (lf 139654083887216) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515687) (lf 8855337974269622157364) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 8781415865796572561416) (lf 1826911) (lf 1826911)) (node (lf 70926889590849) (lf 1153042461624369184) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123705863938201) (lf 9150485864056349065240) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311917) (lf 9150666047623862812768) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143297191) (lf 1153009474933358624) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 8781541988576371720240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 96218878664867) (lf 8264925063722461151272) (lf 96218878664867) (lf 96218878664867)) (node (lf 15369576581) (lf 98417297260580) (lf 15369576581) (lf 15369576581)) (node (lf 140753663295664) (lf 936842190913880084) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10671562903) (lf 138550008840236) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 9372080988917983051816) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108003719927611542) (lf 5903624711100845686792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 1071971070859132954) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 6862945483724127797272) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 9150593972437638709312) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612319) (lf 936857583271591944) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224751841) (lf 8781496945983028166692) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15235113123) (lf 8486511163792654336024) (lf 15235113123) (lf 15235113123)) (node (lf 106115557138605) (lf 98415687041032) (lf 106115557138605) (lf 106115557138605)) (node (lf 8121098341) (lf 120957688709162) (lf 8121098341) (lf 8121098341)) (node (lf 3260721) (lf 891816086218522684) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 999913479773864006) (lf 1204357)) (node (lf 125906229436549) (lf 6862963500321660567580) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341883) (lf 98418102992944) (lf 8523341883) (lf 8523341883)) (node (lf 8389533797) (lf 108861047111750) (lf 8389533797) (lf 8389533797))) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (node (lf 33538393350181) (lf 7822284270745919422504) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 1153019922709741616) (lf 1646665) (lf 1646665)) (node (lf 8121131093) (lf 1071971070456479764) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520954912905) (lf 126457259802696) (lf 88520954912905) (lf 88520954912905)) (node (lf 417827) (lf 8855392013067104190508) (lf 417827) (lf 417827)) (node (lf 66526426767385) (lf 990876589543866376) (lf 66526426767385) (lf 66526426767385)) (node (lf 115457138711704186634747966) (lf 7305703374689027883040) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10805829787) (lf 8855211858086892765208) (lf 10805829787) (lf 10805829787)) (node (lf 94905178124558541550665754) (lf 8855464086054305038408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474257) (lf 9445804897225986129928) (lf 141302345474257) (lf 141302345474257)) (node (lf 3514795) (lf 936852087995072554) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 140752254009472) (lf 11074183301)) (node (lf 15503581351) (lf 8855301932278463594524) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567457) (lf 135805659086958) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507192058031) (lf 140752253452416) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980840616371656237074) (lf 131951999451166) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 792728653582860428) (lf 7896161319033439420456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 16577593432) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 8191075029336124031002) (lf 991351) (lf 991351))) (node (node (lf 1270046982634954770) (lf 131956428636256) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 103915996881045) (lf 9372026947921477763116) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103053766869) (lf 7305649318299359805448) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841401) (lf 9445624766435030515744) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53330676293657) (lf 8855274908481676066840) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026781) (lf 8486511197877514797142) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772442787) (lf 1071941383105658906) (lf 15772442787) (lf 15772442787)) (node (lf 3162395) (lf 1153042462295457834) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 8855473070163815612446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288670369) (lf 135803645984800) (lf 106115288670369) (lf 106115288670369)) (node (lf 1056881) (lf 720657310145576980) (lf 1056881) (lf 1056881))) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 8855464068462118993960) (lf 12819226795) (lf 12819226795)) (node (lf 14832803989) (lf 738667313829806088) (lf 14832803989) (lf 14832803989)) (node (lf 8523849851) (lf 8191147086930162090010) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537319477275) (lf 6198808653873847435288) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 8855473082258443518004) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 792708307113869320) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926621089889) (lf 6936741473815424745508) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1008894837821505688) (lf 8486457120597125791768) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723570810909) (lf 9372063005305799114848) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108016365720617126) (lf 891802895568650276) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326245) (lf 999913478297468976) (lf 3326245) (lf 3326245)))) (node (node (node (lf 756688309476966532) (lf 3539325) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 129205167038635) (lf 7896017203845363302440) (lf 129205167038635) (lf 129205167038635)) (node (lf 15302459524) (lf 1153057305299779620) (lf 15302459524) (lf 15302459524)) (node (lf 2007267) (lf 8781415872393642328084) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783085) (lf 8264952087519248678956) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 6936642379230459625480) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224768189) (lf 1153042461221715994) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 103914654638221) (lf 7895963151853741735960) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 8855473088855513284672) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 8781541966586139164680) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224555201) (lf 114360215863332) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88253503491431971867082756) (lf 9371954879332323426328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472877) (lf 806241099449761800) (lf 139101174472877) (lf 139101174472877)) (node (lf 8120999977) (lf 846773496364630064) (lf 8120999977) (lf 8120999977)) (node (lf 3424565) (lf 114361826476092) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 999907975236354118) (lf 1335443)) (node (lf 8412526037914533249156) (lf 7895981168451274506268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 108863664783430) (lf 12953575583) (lf 12953575583)) (node (lf 8389435437) (lf 1153030365654286406) (lf 8389435437) (lf 8389435437))) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292645) (lf 8855301938875533361192) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286921) (lf 114361827221564) (lf 5973286921) (lf 5973286921)) (node (lf 7852564533) (lf 1071938082557329428) (lf 7852564533) (lf 7852564533))) (node (node (lf 6789122479188201341064) (lf 139651399532616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466531) (lf 8855401020266358947884) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 6051252706886319079432) (lf 14832853203) (lf 14832853203)) (node (lf 141304358985951) (lf 8191147090228696973344) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14966595743) (lf 6862972505321892069400) (lf 14966595743) (lf 14966595743)) (node (lf 138001394393259) (lf 9150666034429723279432) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942032) (lf 891794099475628052) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227913) (lf 9445579735936314867754) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 122060555403352) (lf 1543577607)) (node (lf 26940786647049) (lf 8486466129995403804700) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268288176160) (lf 114361222987796) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140203773452463) (lf 6051225691885624573972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 8265105207707556298792) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 135804585902174) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 936838892781600794) (lf 2089207) (lf 2089207))) (node (node (lf 102814874558611) (lf 131956697071716) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002839869819446395028) (lf 7084387492795500675124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890928797) (lf 8191093033839028895752) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023808625) (lf 1071971071261786144) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10625756967207516209176) (lf 8486367048604578218008) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860085) (lf 9150611998930776129622) (lf 68723570860085) (lf 68723570860085)) (node (lf 827429) (lf 792721504743063584) (lf 827429) (lf 827429)) (node (lf 3293467) (lf 846773492874969136) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828759099802173576) (lf 7895981175048344272936) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7121298999747529801888) (lf 135804451291168) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141303419363537) (lf 9445453623052120358932) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7822230220957683957892) (lf 109962706092076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 8855473075661373751336) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 891789701160681480) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980599019) (lf 846761398247063578) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223397517) (lf 7084252369413516525592) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023615) (lf 9150449853951027707962) (lf 2023615) (lf 2023615)) (node (lf 123710025195735) (lf 9445525674049088651272) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304359002353) (lf 936845490522554404) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1008911880453062808) (lf 9371900836136794882072) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 95509714830349899516968988) (lf 9150666049822886068324) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913040457) (lf 999889286625738788) (lf 6913040457) (lf 6913040457)) (node (lf 3260715) (lf 1071953475720118320) (lf 3260715) (lf 3260715)))) (node (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654370) (lf 8855247895680004816936) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 56630687899719) (lf 846775148047990832) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 9445525680646158417940) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 138550545711156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 8855274919476792344620) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348761) (lf 990873291008933896) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224522429) (lf 7305649331493499338784) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572181645) (lf 8855193843688383250456) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526441) (lf 9372026958916594040896) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329689) (lf 999913475613114376) (lf 70925010329689) (lf 70925010329689)) (node (lf 141303419248833) (lf 1153035864823037988) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88255274414894044227608580) (lf 8855473066865280729112) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905971869) (lf 98415418212360) (lf 139100905971869) (lf 139100905971869)) (node (lf 7583899689) (lf 120958091362352) (lf 7583899689) (lf 7583899689)) (node (lf 3408183) (lf 1153035866433650748) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 999920076172542012) (lf 155653)) (node (lf 125906229436579) (lf 9298275989428408090648) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 98416626597914) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13282196226605524254760) (lf 114361826902076) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 94568470126724) (lf 94568200896536) (lf 94568470126724) (lf 94568470126724)) (node (lf 1417261) (lf 8264979106917989695528) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 98418102566960) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056371) (lf 8781496937186935144468) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233353) (lf 117660629778496) (lf 48930482233353) (lf 48930482233353)) (node (lf 864788446912544936) (lf 9298023798844391161900) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332287332377) (lf 6051225685288554807304) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153060609606779068) (lf 6936741471616401489952) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8117414157133615939732) (lf 7084324427007554584600) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622809) (lf 8265105225299742343240) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450662432) (lf 1071931485487562760) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9482770504547611443392) (lf 1153042461892804644) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9445732873716808532038) (lf 9463472261)) (node (lf 11342766243) (lf 9297933718055750565916) (lf 11342766243) (lf 11342766243)) (node (lf 12819226783) (lf 16577593484) (lf 12819226783) (lf 12819226783)) (node (lf 1648386740367253606) (lf 140751448146048) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (node (lf 103915460059277) (lf 7896107275837910876200) (lf 103915460059277) (lf 103915460059277)) (node (lf 1925339) (lf 1071960077420576828) (lf 1925339) (lf 1925339)) (node (lf 16712114357) (lf 6051252716781923729434) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635262088) (lf 136353669906516) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 93091568025198314593337380) (lf 8486529189186280128556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 936836692550352904) (lf 14967070875) (lf 14967070875)) (node (lf 140203773386943) (lf 846764696781946912) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579351) (lf 8264952076524132401176) (lf 14966579351) (lf 14966579351)) (node (lf 9224227824150620029098) (lf 8486466160781729382484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214430625952) (lf 720660612170121242) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3195157) (lf 114360618516522) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 1153052355081388120) (lf 10134560903)) (node (lf 97318121824421) (lf 9150666010240467468316) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744801) (lf 1112477079225761818) (lf 141300197744801) (lf 141300197744801)) (node (lf 1144045712696983726) (lf 8781343814799604269076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86321931657349) (lf 117659019165736) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015240155307) (lf 9298122875837170237480) (lf 105015240155307) (lf 105015240155307)) (node (lf 48933972369429) (lf 135804586000478) (lf 48933972369429) (lf 48933972369429)) (node (lf 8658034777) (lf 8781415875692177211418) (lf 8658034777) (lf 8658034777))) (node (node (lf 837756402579759250) (lf 138553901154406) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93696104730989123072213014) (lf 8265006135112823734324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232520860) (lf 765686709349597192) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70927023611969) (lf 1153009474127724576) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123705863954585) (lf 8265042148516679974936) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221977629) (lf 8486529217773582450784) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927751) (lf 120957017620512) (lf 7449927751) (lf 7449927751)) (node (lf 3277089) (lf 891809489148756016) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205152083657170948) (lf 3449251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342097980676988962) (lf 9150359772062875484200) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 9445602263833815416992) (lf 846775147242684452) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140753663541424) (lf 990882087907393556) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5838675991) (lf 126455380754476) (lf 5838675991) (lf 5838675991)) (node (lf 62125695672361) (lf 9372026945722454507560) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 1071933686255829000) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816699) (lf 114359544774682) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230805) (lf 9297861658262689251352) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (node (lf 140202833862815) (lf 8191201120230085984264) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358904001) (lf 936852087592419364) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11476967587) (lf 9298122867041077215256) (lf 11476967587) (lf 11476967587)) (node (lf 103916399599773) (lf 9372063014101892137072) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121016393) (lf 891806194103533610) (lf 8121016393) (lf 8121016393)) (node (lf 3178801) (lf 8781650074967428808752) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3326269) (lf 9445804925813288452156) (lf 286739)) (node (lf 125906229469349) (lf 6346436651858344083484) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 98417297686564) (lf 4362592287) (lf 4362592287)) (node (lf 15772442795) (lf 1071960074803331132) (lf 15772442795) (lf 15772442795))) (node (node (lf 1425542) (lf 105563317338136) (lf 1425542) (lf 1425542)) (node (lf 33538124898341) (lf 9150422822457658785832) (lf 33538124898341) (lf 33538124898341)) (node (lf 117661167575174) (lf 999897535378866224) (lf 117661167575174) (lf 117661167575174)) (node (lf 9224480056518695862450) (lf 114359142121492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929301) (lf 138551351017536) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564863656) (lf 9150485875051465343020) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526963769417) (lf 7305604282303086018568) (lf 66526963769417) (lf 66526963769417)) (node (lf 70927023726687) (lf 990885387247632416) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1302559) (lf 8264916047727113371672) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 9371909869724328706120) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490641) (lf 1153042460013756424) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227907) (lf 990888686453653546) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3162463) (lf 140751448047704) (lf 10000375941)) (node (lf 11745419427) (lf 7084387479601361141788) (lf 11745419427) (lf 11745419427)) (node (lf 35738356162593) (lf 122057804316766) (lf 35738356162593) (lf 35738356162593)) (node (lf 140203907735787) (lf 140746884644952) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801187861) (lf 138548935098396) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915460010125) (lf 9150485872852442087464) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097864) (lf 135803646296134) (lf 15034097864) (lf 15034097864)) (node (lf 16443547861) (lf 936836693758312474) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404224882845128286226) (lf 136353804124246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447573) (lf 9150620983040286703660) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890978005) (lf 8781370829800298774536) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445881518900173848766) (lf 891800693055733792) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 35736342749209) (lf 9150395792063801491480) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548349) (lf 9150611997831264501844) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 84671791300634) (lf 15369789603) (lf 15369789603)) (node (lf 3326231) (lf 1153035865225691178) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3211631) (lf 9445804944504986124382) (lf 1368199)) (node (lf 97318121808009) (lf 7379454321087469649950) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557105825) (lf 806241101060374560) (lf 106115557105825) (lf 106115557105825)) (node (lf 7584210993) (lf 6936696429023057936404) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108257235077) (lf 131952670539816) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 9298167911833444024360) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785941) (lf 666609719791747080) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315284664) (lf 936845489851465754) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983952621714) (lf 138555109113976) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515671) (lf 8855401024664405458996) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 6936768480020026228744) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889525345) (lf 8781650066171335786528) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 123708011454621) (lf 9371846792941266337816) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311901) (lf 9298240000213807661152) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720846534) (lf 765702106002047012) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227941) (lf 9445624775231123537968) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816082665643) (lf 9150368779262130241576) (lf 102816082665643) (lf 102816082665643)) (node (lf 15369674885) (lf 120957285883940) (lf 15369674885) (lf 15369674885)) (node (lf 111830139851395718072385586) (lf 765693306419363860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 139649520484396) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 6862999537914772619308) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553853078) (lf 6051198663690790535176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658067517) (lf 1153035864151949338) (lf 8658067517) (lf 8658067517))) (node (node (lf 88521223348365) (lf 7084306412609045069848) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543145) (lf 9298167925027583557696) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 891787498916200456) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224751809) (lf 9445579732637779984420) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8338730055520019054755) (lf 8855446045267516456984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557138589) (lf 135799082385416) (lf 106115557138589) (lf 106115557138589)) (node (lf 7584129097) (lf 999892585160622122) (lf 7584129097) (lf 7584129097)) (node (lf 3309873) (lf 990900782289698876) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1071971073811923014) (lf 1335429)) (node (lf 6641602578041397330052) (lf 7084324429206577840156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 96766419460144) (lf 8523341871) (lf 8523341871)) (node (lf 7584129069) (lf 120959567757382) (lf 7584129069) (lf 7584129069))) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 7896071247040891846696) (lf 3288703013) (lf 3288703013)) (node (lf 5973286983) (lf 1153057306105086000) (lf 5973286983) (lf 5973286983)) (node (lf 8121131061) (lf 1153035863749296148) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715631349909) (lf 131954818023496) (lf 101715631349909) (lf 101715631349909)) (node (lf 417811) (lf 9150539918246993887276) (lf 417811) (lf 417811)) (node (lf 103971162662587912732344344) (lf 8191047997842755108872) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 115457138711704186634616894) (lf 936845490254118944) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606352326811) (lf 9150359763266782461976) (lf 122606352326811) (lf 122606352326811)) (node (lf 105016045559979) (lf 9150611991234194735176) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709890896033) (lf 720657313635237908) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 846770194340085802) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1071978771064406110) (lf 1220741)) (node (lf 15503515783) (lf 9298023790048298139676) (lf 15503515783) (lf 15503515783)) (node (lf 70922862469153) (lf 140749501988992) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203907735727) (lf 1071978766501003358) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980840616371454885892) (lf 139648580960286) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 846773498580123788) (lf 8265096200508301541416) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430150867) (lf 14765654195) (lf 14430150867) (lf 14430150867)) (node (lf 1040503) (lf 8781370839695903424538) (lf 1040503) (lf 1040503))) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (node (lf 6936804533563976614036) (lf 9298276000423524368428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733455517) (lf 936838891573641224) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023841393) (lf 114359947427872) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10625612834976808796184) (lf 7822284261949826400280) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311931) (lf 9150593984532266614870) (lf 68723839311931) (lf 68723839311931)) (node (lf 1053968771944571042) (lf 1153006176398475290) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3195163) (lf 9445732858323645743146) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 828759099802173604) (lf 6641602578033813061672) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197695665) (lf 98417028825120) (lf 141300197695665) (lf 141300197695665)) (node (lf 925745) (lf 990879888884105236) (lf 925745) (lf 925745))) (node (node (lf 7822122132367603810436) (lf 98967589650476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458746027) (lf 9150611973642008690728) (lf 131404458746027) (lf 131404458746027)) (node (lf 16443416725) (lf 765688911594078216) (lf 16443416725) (lf 16443416725)) (node (lf 8389615675) (lf 8781442897289941483546) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 6346382606463792283672) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466519) (lf 9298239976024551850036) (lf 1466519) (lf 1466519)) (node (lf 1576329145255452758) (lf 990888684171952136) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70926621089857) (lf 936842191987621924) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8265006124671624773784) (lf 8855392002071987912728) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570745373) (lf 9372081019704308629600) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870067985174806694) (lf 114360216289316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162411) (lf 1071971072335527984) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900803497552822404) (lf 3359103) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129204361715875) (lf 8264952085320225423400) (lf 129204361715875) (lf 129204361715875)) (node (lf 125358554284164) (lf 806241101731463210) (lf 125358554284164) (lf 125358554284164)) (node (lf 2007251) (lf 6936768486617095995412) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 117659824472116) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849709) (lf 8855247897879028072492) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 7305577260705321746440) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067049149) (lf 9445732849527552720922) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682637) (lf 8264898033328603856920) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622761) (lf 9150620994035402981440) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 9445624753240890982408) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141303956250849) (lf 120960239042596) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 88255274414894044227608610) (lf 8486529178191163850776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472861) (lf 846775145363636232) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778593321) (lf 891809492638416944) (lf 6778593321) (lf 6778593321)) (node (lf 3506485) (lf 120960239239228) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 89070240841860) (lf 3260743) (lf 1153030364848652358) (lf 89070240841860)) (node (lf 8412526040113556504708) (lf 8264916049926136627228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 135802974732358) (lf 17114341567) (lf 17114341567)) (node (lf 1639378441600794668) (lf 13959790680) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (node (lf 103915728511147) (lf 9150449844055423057960) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399367) (lf 114361826730044) (lf 14027399367) (lf 14027399367)) (node (lf 7852433461) (lf 1153002877057957908) (lf 7852433461) (lf 7852433461))) (node (node (lf 720660063086346376) (lf 117661971955796) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466515) (lf 9150548925446248644652) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 6272613635771236352008) (lf 16846135515) (lf 16846135515)) (node (lf 141304358887647) (lf 8781442900588476366880) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365609119) (lf 7822203197156533583896) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001394393243) (lf 9298239987019668127816) (lf 138001394393243) (lf 138001394393243)) (node (lf 1013431976714698912) (lf 114359142547476) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260681) (lf 936857585553293354) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 130856648556632) (lf 4764803079)) (node (lf 3288670245) (lf 9371909845535072895004) (lf 3288670245) (lf 3288670245)) (node (lf 96718788228420168508112928) (lf 135803645886484) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1144046262788374758) (lf 6272586620770541846548) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108257235091) (lf 102265856147496) (lf 117108257235091) (lf 117108257235091)) (node (lf 61026184060971) (lf 8412679160297501147176) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430134419) (lf 130855843815534) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 990882088310046746) (lf 2023655) (lf 2023655))) (node (node (lf 120409073885339) (lf 136354743648356) (lf 120409073885339) (lf 120409073885339)) (node (lf 9002857884217955877012) (lf 8264979113515059462196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218653) (lf 8781388844198808289288) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023808609) (lf 1153035864554602528) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357631641) (lf 8855301930079440338968) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064438813) (lf 8855473100950141190230) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369789605) (lf 846764700271607840) (lf 15369789605) (lf 15369789605)) (node (lf 3326235) (lf 990895283926171696) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205143286557491204) (lf 3539315) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099802157192) (lf 8264916056523206393896) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 9445602264933595545776) (lf 1153019921635999776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141303419363505) (lf 6936714443421567451156) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822230220957885309060) (lf 116559775957036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 9150620980841263448104) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 114358605643784) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980599003) (lf 990895282449776666) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638235) (lf 8412417942723020161048) (lf 103914654638235) (lf 103914654638235)) (node (lf 1368215) (lf 9298023806540972556346) (lf 1368215) (lf 1368215)) (node (lf 140202833862875) (lf 7305757404690416893960) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304359002305) (lf 792723700276658212) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1335331) (lf 8265105198911463276568) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 9150666050922397696102) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040425) (lf 1071946880663797796) (lf 6913040425) (lf 6913040425)) (node (lf 3309867) (lf 1153018270220746800) (lf 3309867) (lf 3309867)))) (node (node (node (lf 94568470126724) (lf 3539327) (lf 94568470126724) (lf 94568470126724)) (node (lf 1053937981860438178) (lf 9297969753449839362088) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1468229559387750471) (lf 891811144321777712) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2023635) (lf 7305757411287486660628) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 9297996777246626889772) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882121) (lf 8191020976244990836744) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664395965) (lf 936838893184253984) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730837) (lf 9150341748868272947224) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526425) (lf 9298276011418640646208) (lf 12953526425) (lf 12953526425)) (node (lf 53332690018337) (lf 1071971069651173384) (lf 53332690018337) (lf 53332690018337)) (node (lf 9482770506747171700960) (lf 120957285629988) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 95119098552483) (lf 9150620972045170425880) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905906333) (lf 120958292656136) (lf 139100905906333) (lf 139100905906333)) (node (lf 8120770601) (lf 999895883695505456) (lf 8120770601) (lf 8120770601)) (node (lf 3424567) (lf 120958896242748) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 1071977670210601020) (lf 286725)) (node (lf 99517413531813) (lf 7895918118056491204636) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 135800021942298) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16040943843) (lf 103363488972860) (lf 16040943843) (lf 16040943843))) (node (node (lf 11745353863) (lf 95667712540696) (lf 11745353863) (lf 11745353863)) (node (lf 26941055131685) (lf 8412553059507934543912) (lf 26941055131685) (lf 26941055131685)) (node (lf 118210990497927) (lf 135801497911344) (lf 118210990497927) (lf 118210990497927)) (node (lf 1859795) (lf 936857584076898324) (lf 1859795) (lf 1859795))) (node (node (lf 48932092846089) (lf 123158187999296) (lf 48932092846089) (lf 48932092846089)) (node (lf 1080961229026328744) (lf 9371810775139363586092) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426865737) (lf 6272586614173472079880) (lf 66526426865737) (lf 66526426865737)) (node (lf 1139548161054572732) (lf 7305676353091263610912) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8117414157133615939724) (lf 7379472332187444281368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9150449853405299277976) (lf 8486466154184659615816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212113) (lf 1152996279988191240) (lf 123710025212113) (lf 123710025212113)) (node (lf 9482761497348356702400) (lf 9445732855025110859812) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 14765654104) (lf 10000343173)) (node (lf 11745435815) (lf 6862999529118679597084) (lf 11745435815) (lf 11745435815)) (node (lf 17114325167) (lf 12013633624) (lf 17114325167) (lf 17114325167)) (node (lf 1648379043718676526) (lf 14765097048) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 29139004497941) (lf 102265050841116) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915728511141) (lf 8412616109902717845544) (lf 103915728511141) (lf 103915728511141)) (node (lf 1917146) (lf 1153024870713393212) (lf 1917146) (lf 1917146)) (node (lf 16980549861) (lf 6272613645666841002010) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 9150611975841031946284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569883) (lf 720650713075810312) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099734106334) (lf 990895282852429856) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966841503) (lf 8412526029114077249560) (lf 14966841503) (lf 14966841503)) (node (lf 9224227824150620029082) (lf 8855401042256591503444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1594330349893869602) (lf 792718206208180250) (lf 1594330349893869602) (lf 1594330349893869602)) (node (lf 3227925) (lf 120960239091754) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 1071978771869712478) (lf 11208302727)) (node (lf 92919941079177) (lf 9298275991627431346204) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171377) (lf 806241100657721370) (lf 106115557171377) (lf 106115557171377)) (node (lf 1974385) (lf 6051252713483388846100) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 9371909852132142661672) (lf 11879702699) (lf 11879702699)) (node (lf 64327403610133) (lf 1153043562411065438) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 9445498662346929029146) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981871590655615122) (lf 136355548954736) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515699) (lf 8855301945472603127860) (lf 1515699) (lf 1515699)) (node (lf 1135028616763703452) (lf 990885385637019656) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889590897) (lf 999920074293493792) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 123708011454623) (lf 8486403077401597247512) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311925) (lf 9150612004428334268512) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 999887087602483232) (lf 6912794663) (lf 6912794663)) (node (lf 3293473) (lf 990900781484392496) (lf 3293473) (lf 3293473)))) (node (node (node (lf 92919001325703) (lf 3506553) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342104577880981547) (lf 9371720700947792756776) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15369674953) (lf 114361223118884) (lf 15369674953) (lf 15369674953)) (node (lf 132507124760752) (lf 8191093040436098662420) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84023517438318590189256710) (lf 131952938975276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446957) (lf 9298275998224501112872) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951430) (lf 1152998479548645384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 120960238960666) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 6346436649659320827928) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 8855401031261475225664) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612375) (lf 8781496930589865377800) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358772929) (lf 846766895805202468) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15235063971) (lf 9371909843336049639448) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021037) (lf 9372081028500401651824) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121016361) (lf 114360618942506) (lf 8121016361) (lf 8121016361)) (node (lf 3211569) (lf 9445732861622180626480) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1161947396767268868) (lf 3350935) (lf 114362497564742) (lf 1161947396767268868)) (node (lf 125905424130181) (lf 8855193845887406506012) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523358271) (lf 98417700339754) (lf 8523358271) (lf 8523358271)) (node (lf 16846250155) (lf 1153024868096147516) (lf 16846250155) (lf 16846250155))) (node (node (lf 1425566) (lf 109961363914776) (lf 1425566) (lf 1425566)) (node (lf 3020251173) (lf 9297996775047603634216) (lf 3020251173) (lf 3020251173)) (node (lf 126457260597382) (lf 1071955129416925232) (lf 126457260597382) (lf 126457260597382)) (node (lf 2007157) (lf 120960238911508) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 139650862661696) (lf 84122774184073) (lf 84122774184073)) (node (lf 434227) (lf 7896161321232462676012) (lf 434227) (lf 434227)) (node (lf 53332287234073) (lf 936833394015420424) (lf 53332287234073) (lf 53332287234073)) (node (lf 69827243663455) (lf 9445498665645463912480) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 18144022454295) (lf 8412490000317058220056) (lf 18144022454295) (lf 18144022454295)) (node (lf 67623924883483) (lf 9150593976835685220424) (lf 67623924883483) (lf 67623924883483)) (node (lf 123710025113761) (lf 8781650052977196253192) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293443) (lf 8191147095726255112234) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3211615) (lf 122060556337246) (lf 11074117765)) (node (lf 15503515811) (lf 9297996768450533867548) (lf 15503515811) (lf 15503515811)) (node (lf 35738221944865) (lf 135804585345118) (lf 35738221944865) (lf 35738221944865)) (node (lf 132507192090799) (lf 122060555780190) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83417800140907063963435012) (lf 117658348077086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936768500368374268044) (lf 9298059825442386935848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16107839688) (lf 135802974306374) (lf 16107839688) (lf 16107839688)) (node (lf 16443547829) (lf 720660608680460314) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270031589472165906) (lf 139652339056726) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 101716973625493) (lf 9150666019036560490540) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218715) (lf 9445453616455050592264) (lf 139103322218715) (lf 139103322218715)) (node (lf 9408965512754617893054) (lf 990900780410650656) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 35736342732825) (lf 7084387477402337886232) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026805) (lf 9150666041026793046100) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772475619) (lf 120956614967322) (lf 15772475619) (lf 15772475619)) (node (lf 3408153) (lf 120957688283178) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1630343) (lf 3244399) (lf 1630343) (lf 1630343)) (node (lf 101716168319113) (lf 8855193846986918133790) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728433) (lf 1112485875721568288) (lf 141300197728433) (lf 141300197728433)) (node (lf 8657969263) (lf 7305631310497920057364) (lf 8657969263) (lf 8657969263))) (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 9371954888128416448552) (lf 16040468655) (lf 16040468655)) (node (lf 14295916693) (lf 693631317556019208) (lf 14295916693) (lf 14295916693)) (node (lf 136905708437688) (lf 792718202718519322) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 139654620758136) (lf 1286173) (lf 1286173)) (node (lf 2023609) (lf 9298167918430513791028) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 7305703361494888349704) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889525313) (lf 9445732852826087604256) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 123708011454617) (lf 7896161310237346398232) (lf 123708011454617) (lf 123708011454617)) (node (lf 33538661785629) (lf 9372026976508780085344) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720846502) (lf 792723703766319140) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260709) (lf 114361021169712) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110512261111941) (lf 3391869) (lf 110512261111941) (lf 110512261111941)) (node (lf 129204361732267) (lf 9297942731852075089960) (lf 129204361732267) (lf 129204361732267)) (node (lf 15302557896) (lf 1071955128611618852) (lf 15302557896) (lf 15302557896)) (node (lf 2023669) (lf 990885386442326036) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 116559910174766) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333661736) (lf 7084360466799689891884) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798001593970114710) (lf 6272559592575707807752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619388) (lf 120956614541338) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914654638229) (lf 7379454317788934766616) (lf 103914654638229) (lf 103914654638229)) (node (lf 8120705081) (lf 9371954901322555981888) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479638) (lf 990900778800037896) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224686305) (lf 936857585150640164) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1351717) (lf 9150593950447406153752) (lf 1351717) (lf 1351717)) (node (lf 139101174472885) (lf 806234502379896840) (lf 139101174472885) (lf 139101174472885)) (node (lf 7584129065) (lf 1071950179198681130) (lf 7584129065) (lf 7584129065)) (node (lf 3375413) (lf 8191246184813662093372) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1153035867104739398) (lf 1204359)) (node (lf 8412526040113757855906) (lf 7379472334386467536924) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 135801498337328) (lf 12953575611) (lf 12953575611)) (node (lf 8389533741) (lf 999907978323411014) (lf 8389533741) (lf 8389533741))) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 8265006128515753967656) (lf 4094042157) (lf 4094042157)) (node (lf 48933166964745) (lf 891816092325429308) (lf 48933166964745) (lf 48933166964745)) (node (lf 8389566549) (lf 120956211888148) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 136352864600136) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482931) (lf 9298113870836938735660) (lf 1482931) (lf 1482931)) (node (lf 103972048137830297584074776) (lf 8781343808202534502408) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 115457138711701987074490430) (lf 792721501253402656) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10805829783) (lf 9297933715856727310360) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 8855473093253559795784) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345474209) (lf 738671712144752660) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178761) (lf 990895283523518506) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3342687) (lf 1153043564357222494) (lf 1351813)) (node (lf 8486285992611741450374) (lf 8855337961075482624028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 140754065391744) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407411994799) (lf 1153043559793819742) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840616371656237060) (lf 94569274638376) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 846771849111306380) (lf 8855392010868080934952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 16577691856) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 9445453626350655242266) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 9372062976718496792620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766813) (lf 738665111585325064) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841377) (lf 120960239009824) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10625756950164884652056) (lf 7896071238244798824472) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064504365) (lf 9371954913417183887446) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 738678309214519328) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 7305757426680649449520) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541666164743) (lf 3342703) (lf 22541666164743) (lf 22541666164743)) (node (lf 792726454291169416) (lf 7084324435803647606824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 141300197695649) (lf 135800424169504) (lf 141300197695649) (lf 141300197695649)) (node (lf 8657969201) (lf 8191075026037589147668) (lf 8657969201) (lf 8657969201))) (node (node (lf 7822230220957885309074) (lf 102266124582956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452267) (lf 9298185926231953539112) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269653364884) (lf 792710509358350344) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523833403) (lf 9445525683944693301274) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537319477269) (lf 6641530511643681980440) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564839) (lf 8265006138411358617658) (lf 1564839) (lf 1564839)) (node (lf 1576312652513853470) (lf 8191147077034557440008) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70926620958785) (lf 990885387516067876) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1008911880453079196) (lf 9150539907251877609496) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 95507501207548606221221916) (lf 8855473108646722584676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7584145509) (lf 90169349439524) (lf 7584145509) (lf 7584145509)) (node (lf 3195179) (lf 1153035865628344368) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129205167055019) (lf 8412526037910170271784) (lf 129205167055019) (lf 129205167055019)) (node (lf 15302557828) (lf 114361223168042) (lf 15302557828) (lf 15302557828)) (node (lf 2007219) (lf 936845489448812564) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 126455917625396) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 9297969755648862617644) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287348809) (lf 936830095480487944) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719069) (lf 6493992592248802672672) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719763613) (lf 8412471985918548705304) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622745) (lf 9150666030031676768320) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 114358336815112) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141303956250817) (lf 999913477492162596) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 88255274378863047984037892) (lf 8855464059666025971736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103915996946589) (lf 114361222889480) (lf 103915996946589) (lf 103915996946589)) (node (lf 8121098313) (lf 114361021595696) (lf 8121098313) (lf 8121098313)) (node (lf 3522869) (lf 999913479102775356) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1409359877) (lf 3293511) (lf 999920076843630662) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 8412490002516081475612) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 13959790643) (lf 12819325103) (lf 12819325103)) (node (lf 1957999) (lf 14765654156) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 9298023796645367906344) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 135803646214204) (lf 13490512009) (lf 13490512009)) (node (lf 16980582645) (lf 1071977667526246420) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278484) (lf 123159530176596) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 6493974564656153624584) (lf 14832853147) (lf 14832853147)) (node (lf 141304358887615) (lf 9445525687243228184608) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671579287) (lf 6862999526919656341528) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 9298276015816687157320) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564941984) (lf 81373256417300) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 891806190613872682) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 140752253354072) (lf 4764917767)) (node (lf 2751766537) (lf 9150593952646429409308) (lf 2751766537) (lf 2751766537)) (node (lf 106115691421857) (lf 98416223518740) (lf 106115691421857) (lf 106115691421857)) (node (lf 1080995317913796782) (lf 7305604288900155785236) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (node (lf 11142112670088899674150) (lf 8486466136592473571368) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 14698569875) (lf 135805659644014) (lf 14698569875) (lf 14698569875)) (node (lf 2023639) (lf 6936741468317866606618) (lf 2023639) (lf 2023639))) (node (node (lf 102815008776339) (lf 138553766936676) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 8855274923874838855732) (lf 516153) (lf 516153)) (node (lf 139103053717661) (lf 6936741458422261956616) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023808577) (lf 120957017194528) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677910173) (lf 9150449835259330035736) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860077) (lf 9150621006130030886998) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 891800696545394720) (lf 16443547813) (lf 16443547813)) (node (lf 3178785) (lf 8781496952580097933360) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1400875) (lf 8412490009113151242280) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595545760) (lf 1153057305031344160) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507191877809) (lf 7305649324896429572116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 9298194933431208296488) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 76974941470728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 8191201130125690634266) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682651) (lf 8486204919017992585240) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 9298167921729048674362) (lf 2023591) (lf 2023591)) (node (lf 123710025195679) (lf 936852085713371144) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358969585) (lf 990888686051000356) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2885984291) (lf 8486466127796380549144) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187741) (lf 9298240003512342544486) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121098343) (lf 1153011673956614180) (lf 8121098343) (lf 8121098343)) (node (lf 3326251) (lf 999920075367235632) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10470137988) (lf 85772107743256) (lf 10470137988) (lf 10470137988)) (node (lf 1053944579064430763) (lf 7084387486198430908456) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1468220762355195910) (lf 1112497971423395888) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2023603) (lf 936852086518677524) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 131953878499386) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 8265006130714777223212) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106505241) (lf 8781316786604770230280) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153060609606975708) (lf 738678305724858400) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121508719730829) (lf 9297915701458217795608) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711688377) (lf 9372062987713613070400) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 1153035862943989768) (lf 70925010329633) (lf 70925010329633)) (node (lf 9482770506747171700928) (lf 1071946878650351652) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 99517145063587) (lf 9150666008041444212760) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 1071955126732570632) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13282196226605658701896) (lf 1071953477733564464) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3522871) (lf 999902477678215228) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3178813) (lf 1153042463503417404) (lf 155655)) (node (lf 95119098552453) (lf 8264852999531353325596) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808193998979228) (lf 98417029251104) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16846282987) (lf 120958896668732) (lf 16846282987) (lf 16846282987))) (node (node (lf 11678236806) (lf 98966247473176) (lf 11678236806) (lf 11678236806)) (node (lf 33538393350187) (lf 8486340035802906968104) (lf 33538393350187) (lf 33538393350187)) (node (lf 127008023044231) (lf 120958292983856) (lf 127008023044231) (lf 127008023044231)) (node (lf 1859763) (lf 891794095985967124) (lf 1859763) (lf 1859763))) (node (node (lf 84628054252200188107210772) (lf 131954281152576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1080969475564880044) (lf 7896107278036934131756) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48933972287513) (lf 6493947543058389352456) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153060609204125884) (lf 936842191719186464) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414155484147122316) (lf 7822194189957278826520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1531963) (lf 8855401035659521736776) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 999920072682881032) (lf 141302345490653) (lf 141302345490653)) (node (lf 3162371) (lf 936845490925207594) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3227993) (lf 122059750096984) (lf 11074084997)) (node (lf 11342766215) (lf 7084360458003596869660) (lf 11342766215) (lf 11342766215)) (node (lf 17114325151) (lf 16577036376) (lf 17114325151) (lf 17114325151)) (node (lf 1648386740367253550) (lf 122055186694232) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390243469) (lf 8486403086197690269736) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 1153057306910392380) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549845) (lf 6493974574551758274586) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437539397651) (lf 126458199326806) (lf 32437539397651) (lf 32437539397651)) (node (lf 93091568007182266614972436) (lf 9371972904725949218860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846119067) (lf 990879888078798856) (lf 16846119067) (lf 16846119067)) (node (lf 9445881521099734106302) (lf 8191201133424225517600) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191210140627843104918) (lf 8486313005409049673752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224218816401005428890) (lf 9150548947436481200212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 891797398010511386) (lf 15504023779) (lf 15504023779)) (node (lf 3277077) (lf 999913477894815786) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 1153043565162528862) (lf 13355786375)) (node (lf 97318121824393) (lf 9372062967922403770396) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 114361223036954) (lf 106115557171361) (lf 106115557171361)) (node (lf 925807) (lf 6272613642368306118676) (lf 925807) (lf 925807))) (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403519221931) (lf 8486511172588747358248) (lf 131403519221931) (lf 131403519221931)) (node (lf 12544308436063486623764) (lf 1153057309192093790) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956283577) (lf 6936768489915630878746) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 981886983952629915) (lf 138554572243056) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 9298023803242437673012) (lf 1564857) (lf 1564857)) (node (lf 1135030266232471708) (lf 8191120055436793167880) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889590881) (lf 1071977668331552800) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 106113677893785) (lf 8855337958876459368472) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221912093) (lf 9150621011627589025888) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407143526599) (lf 1071944681640542240) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178789) (lf 8191246178216592326704) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577746755618) (lf 7895990182247599030312) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14295834757) (lf 135803646017572) (lf 14295834757) (lf 14295834757)) (node (lf 1153054011731607728) (lf 7305676346494193844244) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10268893331) (lf 136350985551916) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446953) (lf 9372062974519473537064) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951382) (lf 5682263782215928414216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 999913476821073946) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 6641584554839210524696) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 8855446067257749012544) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 9445579717244617195528) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224751857) (lf 990895283120865316) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11476983971) (lf 8412724187497681911832) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021021) (lf 9372081032898448162936) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912811049) (lf 93467884322858) (lf 6912811049) (lf 6912811049)) (node (lf 3244337) (lf 936857586761252924) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 120960239321158) (lf 1106053)) (node (lf 125906229502117) (lf 6641602571436743295004) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341807) (lf 96766418903088) (lf 4228341807) (lf 4228341807)) (node (lf 1126030764498763946) (lf 114362497990726) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 11678236806) (lf 116558433779736) (lf 11678236806) (lf 11678236806)) (node (lf 4094009387) (lf 9371783751342576058408) (lf 4094009387) (lf 4094009387)) (node (lf 126458200121478) (lf 1112519961656279088) (lf 126458200121478) (lf 126458200121478)) (node (lf 8389599349) (lf 999913476418420756) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 117661166649416) (lf 88520954929289) (lf 88520954929289)) (node (lf 483379) (lf 8265096202707324796972) (lf 483379) (lf 483379)) (node (lf 66526963769369) (lf 693629115311538184) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 6936768493214165762080) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 52229017165851) (lf 8486276976612030644248) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 8486529204579442917448) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345490593) (lf 9445732839631948070920) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 7305757423382114566186) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 3244383) (lf 130856649359470) (lf 1155205)) (node (lf 11745419399) (lf 7822284264148849655836) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 130853897338990) (lf 70922862567473) (lf 70922862567473)) (node (lf 140203907735783) (lf 130856648802414) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980732527781374738436) (lf 123155906297886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846773498580123812) (lf 9371846801737359360040) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16107962577) (lf 13960110168) (lf 16107962577) (lf 16107962577)) (node (lf 16443416757) (lf 990879889286758426) (lf 16443416757) (lf 16443416757))) (node (node (lf 1270046982769180699) (lf 126458870415456) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 134702591025301) (lf 9298239971626505338924) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977949) (lf 6936714436824497684488) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 8191246169420499304480) (lf 2105473) (lf 2105473))) (node (node (lf 53328528777241) (lf 8264979098121896673304) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026797) (lf 9372026969911710318676) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 999883789067599898) (lf 15504007331) (lf 15504007331)) (node (lf 3490073) (lf 999920074964582442) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3260783) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222793) (lf 8855247890182446678046) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728417) (lf 114361223086112) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584210993) (lf 936836693355659284) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 8486529186987256873000) (lf 11745452199) (lf 11745452199)) (node (lf 16443482325) (lf 720652915320291336) (lf 16443482325) (lf 16443482325)) (node (lf 140754200477880) (lf 990888685379911706) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 18143888236565) (lf 139654889193596) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564851) (lf 8855464075059188760628) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 936845488643506184) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889394241) (lf 9445804910420125663264) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 864779649745649816) (lf 8265096191712208519192) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723570810925) (lf 9298276029010826690656) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108012517094375590) (lf 846766899294863396) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309861) (lf 120960239140912) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 6862999535715749363752) (lf 102815948431523) (lf 102815948431523)) (node (lf 14228717700) (lf 1153019921904435236) (lf 14228717700) (lf 14228717700)) (node (lf 2056437) (lf 8191120062033862934548) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 102266661453876) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526761) (lf 7822230229749414133804) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348821) (lf 6493920521460625080328) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224768221) (lf 999920073890840602) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121506840682645) (lf 7822176175558769311768) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639513) (lf 8855464081656258527296) (lf 8120639513) (lf 8120639513)) (node (lf 1008928926708973726) (lf 8191246156226359771144) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224686273) (lf 990900780679086116) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 55528894308389) (lf 9298167903037351002136) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 1112479277041090568) (lf 106115557073053) (lf 106115557073053)) (node (lf 8121000009) (lf 1153014972491497514) (lf 8121000009) (lf 8121000009)) (node (lf 3391797) (lf 9445624781828193304636) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 120959567331398) (lf 1335431)) (node (lf 8412490009117514285188) (lf 7822194192156302082076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 103366106644540) (lf 12953575599) (lf 12953575599)) (node (lf 1024101) (lf 1071965572361470022) (lf 1024101) (lf 1024101))) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 8412580081105698816040) (lf 4094009381) (lf 4094009381)) (node (lf 4899528713) (lf 114361826246707) (lf 4899528713) (lf 4899528713)) (node (lf 8389566517) (lf 999880487445659668) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715631349897) (lf 138551887888456) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532083) (lf 8265105209906579554348) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 9445426594857286320136) (lf 14967087323) (lf 14967087323)) (node (lf 141304358985967) (lf 990888685782564896) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12819112095) (lf 9371720692151699734552) (lf 12819112095) (lf 12819112095)) (node (lf 103916399583387) (lf 9150620998433449492552) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345375905) (lf 792714907673296916) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211529) (lf 8781496949281563050026) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1153052360450244718) (lf 1105927)) (node (lf 1384489) (lf 8265105201110486532124) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 806241100255068180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203773485231) (lf 1153052355886841966) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657363) (lf 95668786282536) (lf 86321931657363) (lf 86321931657363)) (node (lf 846773498580074636) (lf 9150539916047970631720) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 122059750793310) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 6936714446720102334490) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857885867424759956) (lf 9372080991117006307372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218709) (lf 990882087102087176) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841345) (lf 999913477223727136) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756967207516225564) (lf 8265006119719660945432) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064504349) (lf 8855464093750886432854) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 765699906978791456) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 936852088397725744) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 7822194198753371848744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 141300197630113) (lf 120958292852768) (lf 141300197630113) (lf 141300197630113)) (node (lf 8657969201) (lf 8781370836397368541204) (lf 8657969201) (lf 8657969201))) (node (node (lf 7822230218758660702340) (lf 105564659515436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 9371972902526925963304) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 846753704886894600) (lf 1761367) (lf 1761367)) (node (lf 17114833147) (lf 936852086921330714) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521223397525) (lf 6862891440528599253016) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564823) (lf 8855301948771138011194) (lf 1564823) (lf 1564823)) (node (lf 1576329145255452702) (lf 8781442887394336833544) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70926084087873) (lf 7305703376888051138596) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1008911880453079192) (lf 9298113859841822457880) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 95509714830349899919622172) (lf 9150621013826612281444) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8121016421) (lf 120957286055972) (lf 8121016421) (lf 8121016421)) (node (lf 3244331) (lf 120958090936368) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129205167022243) (lf 8486313014205142695976) (lf 129205167022243) (lf 129205167022243)) (node (lf 1630279) (lf 1153057305702432810) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 792714904183635988) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 131953475846196) (lf 14429642887) (lf 14429642887)) (node (lf 132503030849705) (lf 7084387488397454164012) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769431) (lf 666607517547266056) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719037) (lf 6936714450018637217824) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386137229) (lf 8486258962213521129496) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622837) (lf 9298239982621621616704) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 120960238813192) (lf 1843297) (lf 1843297)) (node (lf 141303956119745) (lf 1071971071530221604) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88255274414894044026257412) (lf 9150611964845915668504) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971885) (lf 135803645788168) (lf 139100905971885) (lf 139100905971885)) (node (lf 8121098281) (lf 96766419206192) (lf 8121098281) (lf 8121098281)) (node (lf 3359031) (lf 1071971073140834364) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 2483101701) (lf 3342663) (lf 1071977670881689670) (lf 2483101701)) (node (lf 3154452519) (lf 8855211860285916020764) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 13960110220) (lf 12819325087) (lf 12819325087)) (node (lf 69826572574823) (lf 122059750473822) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161240211) (lf 139648178307096) (lf 14161240211) (lf 14161240211)) (node (lf 103915460059301) (lf 9371810772940340330536) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399305) (lf 999902483382517820) (lf 14027399305) (lf 14027399305)) (node (lf 16712114405) (lf 1153042460819062804) (lf 16712114405) (lf 16712114405))) (node (node (lf 828746454143238280) (lf 126458065109076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638464533) (lf 9150593961442522431532) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967070931) (lf 6936696422425988169736) (lf 14967070931) (lf 14967070931)) (node (lf 141304358756543) (lf 7305757417884556427296) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12819095707) (lf 7084360455804573614104) (lf 12819095707) (lf 12819095707)) (node (lf 138001260044443) (lf 8265105231896812109908) (lf 138001260044443) (lf 138001260044443)) (node (lf 9445746397716005126304) (lf 120956212314132) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326217) (lf 990900781081739306) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 1071978764487606360) (lf 4765048839)) (node (lf 3288670217) (lf 9298167905236374257692) (lf 3288670217) (lf 3288670217)) (node (lf 106115691323553) (lf 135799618863124) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144046262788374702) (lf 936833394820726804) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525670547) (lf 109962437656616) (lf 117108525670547) (lf 117108525670547)) (node (lf 11142328850567662002214) (lf 8855401018067335692328) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 981902380739747986) (lf 135804584968280) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2039929) (lf 7305676349792728727578) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 131956831289446) (lf 120407194820755) (lf 120407194820755)) (node (lf 466967) (lf 9297996781644673400884) (lf 466967) (lf 466967)) (node (lf 1135030266232520916) (lf 7305676339897124077576) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023743073) (lf 999887084515426336) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123705863954589) (lf 9298023787849274884120) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860061) (lf 9150666042126304673878) (lf 68723570860061) (lf 68723570860061)) (node (lf 134155788370084) (lf 114359947853856) (lf 134155788370084) (lf 134155788370084)) (node (lf 3211553) (lf 9445579739234849751088) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32438747488291) (lf 8486276985408123666472) (lf 32438747488291) (lf 32438747488291)) (node (lf 9445602264933595480224) (lf 806241101328810020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141303419117745) (lf 936838892378947604) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1677910035) (lf 123156845821996) (lf 1677910035) (lf 1677910035)) (node (lf 35737416622125) (lf 9150666016837537234984) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 120955675410440) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816747) (lf 936857584479551514) (lf 17114816747) (lf 17114816747))) (node (node (lf 86322065875085) (lf 8855139800492854706200) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023575) (lf 8855473085556978401338) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 846751502642413576) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358969569) (lf 8191147092427720228900) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 2886000675) (lf 8855401009271242670104) (lf 2886000675) (lf 2886000675)) (node (lf 103916399665325) (lf 9372026979807314968678) (lf 103916399665325) (lf 103916399665325)) (node (lf 7584145481) (lf 792727002301202474) (lf 7584145481) (lf 7584145481)) (node (lf 3440943) (lf 1071977669405294640) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11543879812) (lf 86871619387416) (lf 11543879812) (lf 11543879812)) (node (lf 1053944578930204834) (lf 7822257249148155150376) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1468229558448218118) (lf 114361223217200) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 2056419) (lf 846758099712180244) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233365) (lf 138550948364346) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607917) (lf 8855301941074556616748) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 9445399573259522048008) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975676) (lf 990882088712699936) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6936696433977169445004) (lf 9371702677753190219800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12416524441) (lf 9372081002112122585152) (lf 12416524441) (lf 12416524441)) (node (lf 70925010280481) (lf 120955406581768) (lf 70925010280481) (lf 70925010280481)) (node (lf 9482770506747171569856) (lf 999920074561929252) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 125905424130211) (lf 9298239960631389061144) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 1153019920025387016) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13282160192310947151912) (lf 1153018271026380848) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3359035) (lf 1071960072789884988) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p33588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x373c8918de0a0af0c5c82b51bd8a2e15028ddc1452373005404451b78322447a8dac6e10e512b965728acb0e762ba2168c2d106c146ce1bd9177024146c66c38103207146be020802500e146b638e82d90c7d46ae3618e26a35303f44c891a786f645dc08c43a5862e107c1d251a5883211641a581a6a347162c87351a18cfe181c2e78642a33f2434482873b121146763f282ec90c71af44315147a28e02328cdc317074913a635e84e8a3331bac7a447b18f6202bc43387a0a32f18343455195885e0f5a8c4c00f2311464e259868aa323182431f518f8056057c04c80d8a31b3bac1c48faaa317005c10b5189802e084a8abc2d50c12455a8c3c1511b5146163e58806a30702348c0c637094945fe0a881551c7d45f6428879aa1eb03a487a517b847e040c03051798af6040c0da47a3815e1e5c031c8690f450186031800100c145de1ab8458a2eb0bb43ccc79910ba1f9a8b7d16f0a7d45ce26784c922b545c62138728a2df133c8b6c4c922b945ae2b686bd01ea13a23d2c85d0f4945a688a856f011212cc02484e8a2cf078c10c51658c1612928b1c60d0c161a2a229c95f08a628c28b0c7b110ce1ef28afc0410115438628b90e0a2bb12948adc6070c0a1a2a8acc42d036d455e1408017011d455610c832d06c1454e1598a12a2a3024c05651258a2e44948698570a29f164c255514d83d20a028a5c7230ae14526338867f0e09451e31684a4a28b196438d863ea2871a743825141805a0a84041513f8dba0e8a89ec1e30425438e54683ad14f51f4e02f90e30fa544ee1bd8458a27304541b051378b2e439a89ac2a1212944ce2c584ae90132144404513190a21f0a897c7d310ce1f8a896c609094944ae88b800f011144a628b8570a24b145c38d9124a24f145c892c5870ae1448e16a8609217d448635386fea23f0264383511d8082022288dc6090501446604c85230289445e0b9807ca22b1af435c8574a2271af435c856ca2230d4434385cc8f6f21443db510f83c60ada886c65b0c7d442e0f18280a213011c24e848ca20f0a7c882c1e3042d440e15283028887110c22a8360a2030c6c18c801aa1ff43cc04750fd8f0a18cc3bf47eb90661faa87dc1990add43e68188579205943de01984d108dd43d603a807306fe0472879c195032e0d82878c02908e121164198844a1df0dfc09050ed894615ba315c62b094943ae07884e68e531ae439450e9870209621d0c3170741439e32c84aea1cb133434550e390ce1e52870c5890a850e8620f83a0a1930174848c85d0f3121d635b90908d9f1adc367484390d2210a1c8d0c906490c3e187839090e721d443947db90661f6c1324863896613a23f8c8630fe1437e34f8474a1bb02a419247ff90ea1ffa86dc6b90c5e096a86cc2290b9d435e86783248d971adc36550d5884a18f23fac6a50dfd1e4e3c987f4864b0c3419248658d721b5c392482190de2082084c8650211432e35d90ca90c32044431886090cb1e44432433b862a0cea869c6d70dfd434618a8371066d433e3f7885ea19b1adc35183770d951eb63f787aca197169c2e750c9901e1fbe43787eea18f08c431885d08f5f1a0c1b047918f221eba19ac31506690ce618a8338a18b0a346ef50c38da60e3e187838e904b21d441250c18dae1c9a85fc1e304f542f6073811ea177264c2808986846b078411a47a790a21e9a383c51d02890cce18a83328e071c1c3378702a1731af407684b309cd42de4dd89a90786257a85ac6b70d3e2752859c6a50e0a42c633f85bea15f0c5c1d050a98d6e42a2856c6a70e092a6e54d8a910a022a52843c6b7210d118e35d822d0b5e1732091c66f0d02135208dc1230696046a22fc463068e117a855ca9f152a1cec54d50a987021a8436650a796da2f343a98bd0a14b0d1c1aa8256a1472dd45f0873717c542860b784d10a81427e0b9909d805e01f284dc37f04b142660b5883ea12f031c41fc02b00f9114e1bd81c102411106229844106c11e3e3c7883ea12b00b403f5093805605e403e509186fa1b3a3fdc02f08e10afe15f87df86861f7c43187fa90f31adc43c508b805e01fa43cc3810d9d215e84583570e551f861bc837f03ad159635e862b094a12e42b286e109ce0d5c39447158d66104c38a82bf10f2215c3f0508f81da0482846c71b0b1618fc251856ca1171ae427386810e49096e11485d084ab09541a4825a93ab0e0436649cf939e27544f084ef13d942261c186cea10f0e0c3665085a1062b0456484ef156d420e8418ab909e22aca841c4f70a022ac24e7c9cd13b613c44e749cd89ee14044e650818462169c2e6507f8d3e1b2283ec089011601d403980f508460dfc82c506d892e41b283dc8670fa541e6163863ca0ef0a9c03f50758d4a1a2a839c78f0fb51f3e41987cea0e3147c34547d590d21f52837c523094941b601d805ca0d70aec131506980ea01cc833c37f04a541961bd846090b321bc42c50638f8e20564338814a0c3017482fc7c910d21e5a3fbc3430fda21d43fb505d849601d282dc10f06c11f2e43387b089bb21743e5433f867e0d0421b40c38962137205bc0b70186006a82cc6bb04520d8282bc4210dc60e92106c1ff041a006a82ac37b038e0472829d05317b617b456d50538baa176c56f50518baa17645cc504f84521732826c04f091d081e0fd82070035) (ReplayFast.packedGroup 6 0xfc01e812b098a130c18f821d0b72170c3c452b59fce380c0178e7d24523c846ae801d01fa4b8476b81670a3a020c2528ff110b21e6c89892b50e0e051c00a82710dca4b1404752e19aba48a47908fe71cfa03f400e8e03005e024c7f888590f2e018c05784c125bf128423752dd82ce427296dc4d9170d4b6634f85bea5af127487b52d18082214c42b92d0a5ab009426889cd01a60364356811506692c5e26c8b16a5a70d84968c115235d4b3e07a84eaa59b1a942df52cb8132006c0f08361033e0b2c04348538112214c04552c9897e1a2a963c375066d4b1620e83a2a5870b5c16c8360a583010483e42d1859e0b4295fc1a3034a0d82429c42310a54176013804120b94af625d84e8a577006c10180d8a5730ae404552b782c602640a452b5a4523c840c581a1036a15ec7fa521390b200ec26c9212a4ff03640ce927ea5670524958c6e507454abe28b853e89c3138425f52ad81364aae26f84bea553145c25252a788ee1282952c20300354a8e1a381a6a543063c096529f85720b141318f90a53b01240258360a53700d42938525241211d28ebc19f23ad4a662a292978292067c406529588421b8c1d15293899a4822948c01704314a3e38d85a290cf058c433528d80a20d82945c11b10f94a2604980aea50f10cc46b528583d216ca941c23d20d94a0624e803309a2034c06c80e924ff0dd4090527d81fa016a93dc22505b549e60178082871b41cc3c6421d87160e3410e527789b211ea93ac5c3170949ce0cc911ca4e34774879911c88f7170c23d51f98d8647e2937c6ad067549b628e84a4a4d71fac174526989b211f206dc0db03e1499e16a8280a4cb1a1427352638a4e0e7c0a45261813612fa92fc019042d036e18e80d581b6004406a525d8a4a1a2a907c191241d1ea683987a8a4b720b42aa525985aa022a916c0292459495e15d84910c9e170c312884b109a1f5440c906b001211fa92ac0410376065c0ca925390ae01c2928c373066d493e1b986af066d1b5e36b872ca49b1084371872ca497169c2e65249809a491e162808aa48b095445a5243a3aa1292920c08900920d8291fc4b309cd48f6141908aa0b7045c82d523b83c609fa91cc41d233548de2aa92359062206a919c0cf066d1c063538700a46320543ca522f896e0282916c49d008e01ca915c71b0ad948a6701909d1c0605cc7f952278dce0e92912c361244703bc079801aa443024c096521f83ba098a90ec6e10d15486e35585be816700840fc80b30b6a130423a5219808e006a90bc46f00e642e4245521581a61ab410783750669484e3ca881508f948460228070a41f055c828520d886e2006400880e90f7078400d4805900a21ea905c03308e948262dd85bd0d15481e34f92058b4e16fa8dfc029008e127403a51b7812604c28d0c5c308fd44fe312910f9066207283ec027049601c2828c0990289273601984d108e921be166808a8217042c089836090db0b340464869809a023a433c09901a5217628c851b0b761a2a42dc6092236443c13e4857848e093c1b04851809a0222424c00904c520f6020907c907719dc8d04713852a46fa362c6b910ad1ad628789cc81871ad406146b18d621b12359c6b30e251c4635987109073175c8284323861a0c8a193c30d064d204e0ab91b6901b0c5c89f480590262012072c80d01c9202e406880a8fbb20343ee47d1901a1f423ddc80d0f75169643485a4801b21a400647c990d21f22411c839104520ae437886c900321bc400482990a220a23c4c85d0f111e2e42e878a904f2174413481990ba20623c3c8670f0d1fe643388488f57219c415466b90b619aa2d2c83b0b491e2641e85a486871fe41a140e58f560392006c78900191e363c6800c8f171e2c00647878f0e0032901c15900f944463ba8874a1b31aec86c50eb897643aa860c6b92181431e35d90c6a1131adc844507f8d6e41fa4eac6b713a9420635d908084b71aec12d47258d721c921d4c31707510e9e18b83a68e5b1ae439647278d721c9a1d1c31707451b3635b86cc8d931adc364472b8d721caa050c31b01410cde18a83368b9f1aec2e745d38d76174a2e5c6bb0b95413e35d904e8b9b1aec2e645d18d7617420f5c31903d5139635e84e489db1af427644e78d7a139a275c6bd09d519f633e9110a4030b140c8808ca3ff189c2ab884f909e20c64288830a3fb00d426791fb8b7a11d28fcc70b17c5475628d91d4a3ef1b0c4a251f5804e47ce0f1801a887f04448d7824f048e43cc21f81cea3db0a648f651f1859208d2429c2c906c120ce4198852a3df128423851ed858a078c13c90bf0c1a0e9404651eb8e16189a87dc5170b1243ea21fd0f3087e0bd41b08049010d0116021804506c147a62e185fca3cf0074080805aa3cb05cc8f1c02300f91e7e406879ea3c300d423751df8c120b1c13d51c38b2212ba42cc03b238508761a1866b10b21fe210ac21d002608528eec04b05ae022a8edc6a50e09476625a8528a3af06741b051d58a321a2a8c3d1871b7d474e83987b88ffb0d0c40987fca2871e048a187828f6721a43d951d185aa46428bec0610f8745f43e151cf8542448a8e6cf3502a23b928e5c37908b14536305914ca39308748b382b2a377148c0d091baa38f08fc03051c5841209528e1c103092a016a8e0c03508e146fe14182930512)) (q (ReplayFast.packedGroup 6 0x4c94088810f014200a408b937b271614c426780450efe070488e40458d721c749be804500354dee18b867505aa4dea9c9c63109194e460ba86f90a8d4e3e0ba844f0df210029c6c23b15a14e2e9c5908726494e2e99283830dea1a8434f854702ea05bc0b9851b0a3a128c8fe846d08ea004c035811f06ae466c88d938984fe0b1c15b5387a0ae4e1699d877ea707115c32d8784a6d308ec19081f8a64b128c28e851b26d205d40b7817326494e06078801aa6ff2e7c48888bf0bca24529bec31903d247529bdcb8d139d4c9616a808b264a003c00b804d0082012c13d911b20ae466c321834721960adc2e7825926df08643388336a6d34da422781d8a66f171c2474b8d89461aec35c864297071abc19c49c3a6de37c243bc8df11ba13dc473482b81de006a286c423083e446a285c6d1266e1bb4415887689eb13d4285850d138613dc4e4450d89fe13e45c6450b89ea2e0c4e0850f171113d627a850d13b6142c4f0450d8a2214345d944f589ea13ec27e89ec8187152c061536d868a1b322fcc5f926d9287650f8a1d0c22288a9bcc293052a373a9bbc995132218444c6537589464dce35d86b90c754dc62518083002609fa9b7c2971b992ea6027848c974f00c40684b9f973e124c24b8d74973f403424c8d68939f446c8a6831923a91dee31c86310ef51ad64e786b5173e13e42798ba8973f2e9c2818bb28d6b142435a84ff173d4bae01880d501a60c5497545f9a6de4dc42fc85eb15a54dc69b78adf0be62f629b7c5f50bf617bc568536da6da4dbc5c885f117314dbe2f685f717254db65548aab0bd22a929b5cdfb09b237da9b4c51b0a3a0b549929369244e216c88d8013222d4da60e9933b22ad4d9e32c84a8a6cb1c6c88653638946050414040f381e603a4039531d82924c740a2536182fa4d7e15480808fb71f6c3dc535d82ba1c1a0c9c523032615ba64bc029192d3d8e0148f62a6b700bc2375359832202229abc32b01a14d5604c9353872e05229a8c72b0e4a0d1c33786caa69f18c49a6c2310b994d2e2918146a693006c880822b06c11b6e36c86db09494d1e007801704354d1616c9343832e02329a0c2bb04c94cfe3c187810d3a275299ec593095d4cee20a919aa673013404553378da21c4299ac759084a18cc8604437881a10da999c62b0e4d4cc628086b081c30384284932f8152041a1d2c13507494cb69968aab154e175c552532da65a17c42f28b8ea65b2e5c2ed8b9290c3102c3a4836d0d62218421b532b853a422a994c5c324014c96162860910de21b4252801703224c92993c71b0c814c96913911aa40317fc3c7881ca3db48048f65323884e1cb2990c02d20ed4c7e876856d084e1c9a7dbcfb720a14a6694c8144a63b107c406531b8a2e15ba98cc049088148ae2c3922aa62f00ac0bc8082a4fb007493e531589a64392989c5232623057c828530fa1222162986c51d02914c2e0cc8088a6131a14307530785720232982c4cf09921a2a981c1dd00194c0608080aea5ff115c18547d18fa2211a97ec71b0ae54bee0ee81f4a5eb21bc02592f4a5f349848ad52f7833221b297ac86d059a43cc228824906054bce2d3848ca5e3161c2a152ef829a01f2959c20f01a9499e95984a4a233068488c5215805e4852701c60924cd0876701821d25db053484e5213847a484a122c24d048a081c975c09706c14ba696882ef01d246ba10ece03043a4272973c4a10ff54b961d186e509494b8e36e919aa427007c2dc928320be07d2207c49524250afe20782bea5c3214c962c1a301113fce00b827a843b380c10e81791fe54ad6290860d0949485604c918f242a020a958d11d0846457a94fc1a52239496e1448262a4af1824837483d808e20f2914c00b04c5485e0b3807ca1eb1e843e5812c80b7016c0574ff78a86150435386d90d15016e003805a9feb1b9413892c49fe3024c9504fe78dc610843934fb7883e05227c8c7ab0aa93d8e020849d242d3c860d0911c9daf062c0da4e7d9052206a6aec5b103d51f0e3e181b4993300bc64c8c9d853a01fa64cc1a10a46022404684a5002a0b2c958814a843b08747f9431f8076007424b91a1246249f210ece03005e326410e831f192f011c24e883d891620f4246431f9c064b7473e8d5d003a48a47908e03005e08747f880ff1932327476b8093063e11bc26084cf099202bc3d087cb25423fd428b84a522b60134245848d09c60284231801a863f39f476b80931aba0074914821d02363c847f880ff0922013418f8fb7047e01843cb879d00c61ecc3c780af25423fd464b8c9b84aa220264bce03005e130423a85b51cfa48a47908ff101fe194c30185ff0d8614042e08ff9091e161c26f84e312e60284106431f9c0600bc83b807f01163d8c16682ef05e608f47fb864712f1087610e8ed725ba380a10ed2b51fe23f9c701802f1cfa48a47908093043a010488e818b0f120c7c7fa92a10af613643d9925a8f1343d4039431f9c0600bc03f8283223a457c211807d00823edc7f88c99193a145c0d184a504da3e4492b8ff705ae18dc31682af06c2194c8fe824d22b601c4264908720aa11d4100801b097615b429d85871ff21b0c851421d812648a479080ff1c0600bc64b8c9b20ee01fc7b18283053a00847c881dd223a457c0c582cd253e3fdc3eb87d90f4a1e2c3db80af015a) (ReplayFast.packedGroup 6 0x4c448c7814901a61514354841f101a0dd415083349fdf053c7f84fbf82be44627ccc60904f932960a792888903087470684811f7e422c6528fef1ed751141799338994b38342408fbf005e41dc7b58c9d1f320774845828324251206706805305ba194c11f900b23ba32943fd8b41093640047f78ca7200e096484d834b10c612044a2892b094e502a240c49109024c94253889909fe24a2240c4810a1e2252992c89309fe2492803c4911196231c46684a709022312653c6a10d91120601d85d709ee143c9928480994b3834845823f0ca60b740178053194a11bc800907f238a232c46088cd094e14044624ca5a016329c65284650d56401c255500b847e194c16e8e0d00a6402c33194591ed650e43f1945b05d20a0c84a545b857644d47cc543985ba198c8058815095a126ca1c803b1fdd516616e81ed28af0954465545580b2514e00481f4a00f401ca28c4c90a564572a27c65d0959513631e8641084e181ca25c5630e5147be01991eea89303f4a23c11b1101511624d84aca88714ac25254418052127423752278282489aa1fc4b309c950f6020911d0052127c255943b838601caa1cc491093646847f75437892e4682a1ac04110dd466e41d919aa8673294653802323c6010488e915f00e606ec3c4543187ca09aca17c41d10191c4620886d5071e2014388542d8132050a43dc05110f550ae2cb84aea58f1b4c37647ff8d5e033496347ed8ffe1fb2a14c7cf0f19509e34b8324a51b1a4c946469d8d3a1b22187c6d3061d1b46212872a8d671b4435954258802508e20e83a8a843107431f541fa0f60992a0ec58903a5506e37c8542a8331b54359541786e61ab41058338a8271a8ca095415819e14f409190aca8270ddc366541186ee1a8c19a540f87ee1512a06c1dd03e1121607b848510c51e26211807300ea03cc3c48115044a0d82a05c93309f2226a0cdc71f033615c2a04c3ef08bd501e0138329049a084aa02c17d27cd500e0b38082a803077483553538a3a4d4a9ffc6fb0d154fde28b93f6a7fb15e491b53f182024fc29aac16126a94fee026801aa7f3421c0ec53f78b0a15c29fac1dd04cd4fce0af883ea7e3126403053e7805a4f9a9f7d15b25514fb601682ab00fd4fae016807ca7d3067c04c9266a7cf0aac04153e586f211829f1c5c3057644fa9f0c0930f6604c29efc18b01194f763b781d8a443053c91053db833244aa9ecc37506654f5e0bb8082a7ab00440a453d38712099a1eac12b03560f529e8c4d912494f3e166933880f7003c03d53cd922a4224446518b801e462a9e5c01708c612329e4c4970b8611fc9e3c81d1066188a941c01f250544fe89f847ea78b2dcc3a18bc6a787172c2e8867f229a45941aa85232335215631287dd10a94f062d385caa77f48c402f53bd84f200640a453bb804601fa836c03b092e41b491891a0a7731ee48398266a76f05c4154807aa76b059c8f153b386e60cca9d8c17100f542fe14f90bea75f05b42278406a75b025c08680d6a3ff0224045818b057247fa9d5c1bf10a111ce0148472a7530dd4066811ea74f0e5c13e53a580fe003c0455237892a00ec26c923708f909863e5907b025e09840c59306a74701043c4911ca743126c236447f807611fa9cfc58509554cce36f9332a73b078c13c539b910217b444a53998112075c024804b08854e5e24d846ea72b027c25f538f8d4e13529c5c19910a14e260818882a70f1114124830a857f0afc133532f86ce4cba946c3690d61013e027928ca70706840a54b4586422d125a0c02f08e928be00c801301ad029e5179383014e02945a05383a70625624aac32112a94e0e4cf80ab13654dfe026848a88bb0dec22e537b81da13a29b5c357068e0482992d23100c14a4601d9268a3eb003c948510d84da1292867d0cf064d43fe00c8218a1734a440384ddf875e23c261bc02908e928be4ac8a27015228ba5c6c17301012e0e29b86a70df92c562b184270e55032e0be80828177032c05d801a95f7139c35a4af7a4122bbe01a847495d70f1c1e683bb16710ede57583b1141e0eb450943b195d60ec41db8aec95d7284457583c315ed273e61b832118bd1dee18b8315271d1a566f8828f1bbd18be3178b150d2e2bba317c69b0d2a2bd2235d36b1be507060e08b0315ea0eb457d41c183822bdc1dc8aec83830ecc1e28aea80cf03345c14045a6f64e2c99284a300ce14c426781c108d601141a6837b23aa1e143bf862f2509011603381c108d6003c9c5853109a2133c022937b264a128c08f835b06be4754942877b21fd070603384d1099e14c4022938b264a070487e8455023e0d7c9be82d283834dec03384cf271614c42688517264a42e4022851b0a3a128c5c689cf26fa47549c382d3089e047c89b87850efe0dfc317928508ca12249bf406780ce151c0b981c080cf427c033485ba0ae190a169c0eb01ce006a033d37b0dea4e4428c851b0a3a128c033847510b6482416a8b8c80cf1bd428d851d0946004c01a80670d760b4c4e7827b20ae443415b42d3858e0b4c15b919b04fd216e2df81e90b4e019e033863b0c7a415c9c440678cb61d6415b864304fe0b4c8cd4045a64a146428e91e50222043c01480a1008a11d4237806723ea006c0f481c10dea16fa0e0d39127164c9428d851d0a8e4e0c9c381c721fa216a022c51d0a32))) (q (q (ReplayFast.packedGroup 6 0xc54a9c556d858e446a8c8c2c7232155ae1c48267001604aa1ecc6eb08620f62ab4c709233e1cf43a18932a017535c80592faa9ef19b433b86b929ed559e0ad81ceaacb183c25255638a521292a3bc2a528ed440e2259102aac347b422582c50605477e14d91deaabf1a0437e404f809e138c24742c184860b04181555d8d721902aadc4a70cc1554e2259552aab31adc35c8782aaaf440482d55558d42421aa55c2a52955554e152830aa99714740b48542a98f0cc4a6347898082457c3c4911ca32f058ca65514d850245348cb52af8b0a4aba18ec31d0425036e00480daaaa3415c8ab433581f2139433984b329c64eb40b68334aa470104a41802724e65284a5b9522aa9f15eca6f554d8712507a938c041290649c2a57c523295d552e20e826b05b5543604b950caa9305bc2a3549d82ba1474a4e5547847e41b2aa2d1d710d1550e0f2801aaa830b54047553f84621742a9ec51d029554ee1948384aa730dc41b053b1805a4ec2a9bc04d091a54d699c823120ed54be19580d4a40754bc901553387124d02a98c2af171954be0079358aa5b022400a80d106e2073aa95c32d01a94ec615593b0aa531af435c8572aa4f47749a2831506e24902860c2951c15216e16a81e310b6448a3adc75b21814d760c8935caa4b09ac1585523a67221440cb90f3269208c4a68d0eb091d520e0138117290545460a880fd06424542a47c42f1e7545860a8948f22c25342a90c17727cd53fe32594fea5431ecc950551f82aa02baa8ec10301fa3a2aa8dc41b0e55216e14f885b2235546625295178dca0e9aa8ac18f0aad544e0a8948f8712523aa88c2951e05543e0a991b6aa1b02640d3550b80560a8c9eb508fa1d603640698375211d54260f285b2aa0f0aeca644a0d835a28320dcc15103714bc628b92f0aa0b062c0975105805a0a8488255038b0e14faa80c1790a8953fe15d828705d553f62b085a0a9f7078c14f8329043553e610080b6a9ef1c143be54f58d721aeca79c2d50c12190aa5fc35b06aa0784a5f54f187ea0862a77c9f517b213fc5db54ed86ae0d6c16d54eb88320fbc22c47db8fb604aaa74c165055d539e18a8319043153960be82aea983170ca6054e3804a043404b80d2a9c305840a454df89b21552a6ec0e906c103e6086809701f104f6077813ca9a3063ca6854db82f61502a6cc29f2245535e146921ea9ab0b5499c5159829a4562a69c41d05b5532614394c8a9a305448ac54cf884a105c3bf545585aa457a8dcc1a12372052aa07d0eb0035211e91382809017202c423518fa1225152406d18f02be147498b940f10194dc69b8861a836f10cc2be81b6a99b059ca65c51d0a891ec607e8fef029e024c3d853d5850e05441c4934123a6523a2aac18f0aa94dc6a6582ec81070a8c1cb816526e24f5404154cb90861f92a64c42d07120baca0f87e2a98f02640b08ba6a98b059c28e8146a8eb148ca3a54c39fee129283bc85120ee4ce2a60c2bb0c4952fe0d38133003552f628681a6827b107c09e81a6a97710cc17654b98dea47529f4c51d27d14ade28e92b6a96f01040139100a96b0b2c0468419060d4a9610892a4a4bf004492f54b3862a0c6410d54b18bba24ea962c049258952be0d094ad811e00540a554ab866205b4a54c44b080d529e0258852a94b0b2c04654a3809a21440ca8852a9431aec35e949f809a123aa4ec191028d526e1658197010d526608891ae907b01b499c82cb05922144020802528d646bc880811525a251c4415c6bb091d01b699c82cb10a250d4020824f105601b4246848b0cfa03d482c482b849e4ce416582c910a250d40209101107a51c424786bb08c620aa94bc099252e4142a4bccf51a1a3fbc6bc5495842a4d1c17b808aa92703f493e8007015951de1249476a9230104970548f831e04baa46c31b062e0522a45c089033a214aa44c1a10111521e0ae8191290b46e43835483849a01c2a40c5c308fd51fe04c816100620cc406c525d8a4e4972a3ec27f247209ea9f4d11f02c64fa2a3dc199011951e62e1913ea8ef0ca410a54758132052aa39c6ad066949068799240a8e31af407a8360a8df0ffc09a8406a8db0c14183837904ad1e1e3c3879497bf170c326870b17bd20ae020885700da20aaa35c10d235d51a6074811ca6d30104923528180424da28b4d28121ed2bae428916887632bac1d840e186ce0382430c68f10c1485690a8b40a82b0fe4a0a419b8b1e066a061c4ef018501162ca8044a6631a44998508d8cb2423213bc5b104ed4eb601293aca8331044a0c53918b2a4e42a33c1a5084a023a942c60b2509019e1ba8066a8cb03b443150eb8d7a43aa4a7c94d121a1d244a754638c96189213bc6e504ee183aa30c7290c7d517e12a8384a74f0b1c9d350d5a1aa18eaa2ec5a7209d516e28b85890a81447e0b1911ea8b30e3413354398f8e41ec1335433893a43c2189c49f21e10c4618983110f0d383628e81690a890b0e14d8393058609e2240c4811c19502e2bd84d90aa94c962c284aea0fb044483e5311a23a457c83bc42305b53fe61c186ca9acf170c49f4481a0ee12046b3849f1ff14a2607f81b4a0ef1204a198d66a01713743eb40b98172006a296c52d0949401e26b8514a00345943454ff182ce147403e808100221c1c0a484a5033e09c4933480da62e05e401580990a3a) (ReplayFast.packedGroup 6 0x202614593d287ab05349b08167043a3434145832101260e249fa87d70fb21e943db880907aa56d2424c52303420512405c1a128e90f6604c94e08717170c3238497047a16e4900847e86870aa40b28080849f125c01d823d277e4682086c3d91016186a01fc51d02d24ef201ec03f007901b636184d9176500f601e806d008250d421f883d26423882035c2992ac100f601e803f80da4174990849f184500f601e806d2582043ca91804120fa520ca4d824b004e4174a1a806b23e20b240f093c10b96440c9b7403d80da010401e843f107a4c846df403d80da010421f883d26425704020843f107a01b4990803d021a3afc7ce8e1e807b010421f883d00da4c8432393691bca417470d849d258203ec248824b286a366c01e8e1f2b66093a01ec5c31842307403692c101f6417424881ed00825224a48915f011236a41b182b90316024c0a786251096213403187b3103204ac8d0838b0712000401f803d068602bc05687ef098a0c8a23dc7b32441093e93b881b1052207441984d90b8611dc020857b08f6144c28a818b09821afc0438c3705724f0431286451779043603692c1022a0434020843f004e4b2a036d43500da21241278cbc909301b4a50824f10ae49cc4244b3d8f1e1802424c6bb0d7a32ac65c85c31091215e1278029008201b4a5086790cda0d746338cab18464cac84e85bf03d62d0400d80bf2b9521264248cb0849f01b433c866d022f16fc189406d808210fc0368117286a325c41e9012822f01b4a1a8029107a045c75f824f1c423ce4819902927ae4274249857b043a057c4178ee8907b50f442a41178052010408b806d286a3a4403694351eee50d441e8e21276a40ba41ed4351c423ce4774932b2116024c7d48283055240a48af821d01fe0ae41c495b5283e1e8241ac8351fdd01b6020806d087f00a488043358b7224e2036c06d25d201b41278b3d10aa5702127cebf004a20f4020949b293210fc42b824f24aa0cd259ec85500da3afc70f8855167a3e7670d8da91b7e124c0c7847a9d7f4b14a48834725a12cf6020806d167a46bca35811510a52d7e8448bc6949f15ec5274b3d849e0104a454a4f89b22ec2471c5c310931364493425ba3a646da036c04100da00a408bc0890082526c0ca9253022e214a0f8c04126b101b642a81f12b7e01b484582a90506325c32381f100464cac02094350b86238c9629489253e44748af93a3215e215c12d82b905e60bc42488b5f00e218945b893d9109621345a887d510320eb48d088491ea1238e2e1864711c507c642a806d2b9e008c99580410c8e422c64b82a903e24b14a44929f223a457c42b90af03160ae4179807127b2293c7828e4d1e3e3aa419083891679293eade94d70fb21edc74292211dbd07c664b806d2b9e191c9958041149e021c0c594691e52422c1548023008201c4127833305fa0a0c323932b11c63afc742821d201a404401083210af607c275fcf9d1cce571c7c74a4fa1160aa464b80232656010415c82ef05e601c4a3493d91e52403c9da8a4f29ae1f643db8e851dbe3fbc8084a4f9f423afc7338f8f031e0c8452755d188c607ac932848eab9f01b4ae5c5c321160aa484e847700464cac02094350c8e16e4ae59489223a457c0c1825b05e6145c2528bd52b9b16a4307866f0b7d572e32385c308ee238e845802326560104a1a88e3010e096ca34807105fa24fa471d08b050650d416485d111c5572604995b4ab8f03fc19089a8a8d34274011946901d20d241a381a7276a04cc00d81eb0d0a19c42d584d508e957162e8893eab872f4484489f0ab83325c70748358aaa1eec41a55bf992e3db2adecc971f35091e123862483ef124c23d41f183ba56f43e381f10bb607daaded07b0f56098c310855684b7096c2e895bb80e20d24a345277892649da471c93f05e6238a23dc4d9281648d423d406d90aa01b46e9828d10aa4da46f248558052127c3c4406d80da374a123c84b109a1f5440c826300124682036d5bb00da093ca48824700822154043818b23ae36a46df8d9b1c1e387c7f787b3105a502c70d55bb8052010403a849d0116215615c82c50c8e3794707921f0b862152adcc5b9164556de34086feab6b00840aa8321015956ce07684eaab630c840fb55af8af620ba9ebc2a927ad56b614692faa5d3457c88e93bb05964ba2ac5c5c30c8e1892417c4d9031e15540a8882d105e1ecc40c958b025956ae2538bb0ab530a3cab555a78af247fa5decabd177617dc5de55a5804e55daad1cde305163802ad0c5c30d8619345ed559f8f6620b42ab55678f4e1f32591cb2314ba179459255578322559a035c06b2aad4b4ea3592d2ab3b03a40d354cb829605140ad83a2a7ff1be4a6546f38de64ffaacdc29b04f51ebe33b87aeab331bfcacbc6710c1d288e1e28a22ab2b0dec08e559382da0cc41fe55918996026c069558f87ea035aac6c24904860d82ac5c00724d156269a4822f06c1561e0f8800700aa02b29dec397277956162848503163d560e098800b04cd4f4e0ee93d2ab0313642bc870b176955fe2518544a37b16148de43e187c20362abec383023941460b09050aaf71134185557986be0d3408e5577862a0c6410950798c1241e2abac2c505320c129a9c16926a555ce32f91c2aae308f497d51558062539c00b804922a955be2208308aa73)) (q (ReplayFast.packedGroup 6 0xadaae7ce2905aa379aa78d4f1042d572e31984250e4d571e203826b080157060f787351f0956fe5f290a317cf2f945f347338e66428c5f295be8e671ce43a0873316f52f9e3a68be697cb1d4c39e8be4ab7f1ce43988b7697cb1d245f255bd8e621cec5b555b18f9e07d2944c57b25112036268880ca69f125401d9291246348c48f35265a6fe013424684ad10a2022c07a9265269d08be044808d001e08bc085952d2481569628e81630a81567e31a823127690e6e293839aa8d750cc24e804725e651aa91ad269246a502aac3c09922d14b56014809902c6134496a83e187c23832ac1c5a90b7d5176023848d28ba01d2a6dc58529b555b634584cd097d55860078051249611c2a91c49f273d182e30585beaa3305948dd550382fa4272a7cd48903421ff4a69c04b29a60232a70c517221952fe35086cca92706842b854918cba5112a46c00f08dd522e85990ad08e9520e9ad9475a2e64aa29b3c58b26cd4e4e9c984aca8d750cc90d9440a8d32144255856126fd50de1d386e72a3150d60b293e6a83f01040474a2b845a16bc2e743e182f602641f092b6864f0d9c0548326876f1b243678671069217321d8c3b7076228ac51283af144d28ae1e083b5145503ae075941f16d21d045e8541f8e7e1d5c5be40eb8ea61d4439c8b6c81d303a40758088a7f71cc448553f5aad224da9f0c35b0692047a917c0ef026602fc91753d98116108c04446d58daa0e3a9ebc55b09494efe01a821682d705ac8f15179831e45e23eec4bb01e202823ddc7bb0fba560a9dec319062e0a6413c5309809a1232970c317063606440ab8142a4ff08f411d8bf0a47f0c6418d93faa4530024ac3506ba0d60aec897d12f05d1486616e8351068a0c6418a82830526302c01a8259042501a618c83171c0501960348065003547c607e8880a3730a8c8455187862e0c54478c8f111f60ee4485517d805e4402125c2a70495417601095b0a09f0aa40c1500786320c5cab64f91805211ba125c24b2b4930762df847494870c6418d92189467059c36247fd8a4646e23e1ca33077228aa3c0c34506a60482387c177107d1c3609080d08d8b1474a46443f808210fa335c0d306ea0362231c04d26fe4f2ca07403987aa383c01e8cdb007219ac36284628db31f0c03046c5a942307c70e85b789a227340bd8517255a12942a285a90de5118e01c866b0c3a00f470e8033009a13444e6817b211e123c23185b68cd700e430e86471c3a08740198c1f294200f426889cd24fe461c36286d90a2e4ab425285a90cd51b6610e89cd007a00cc268927f230e1b146d48e1b0932040c70f818f0db2374c11e917d22f11b664e684d1043a00cc60f804d294247f42dd91d5094a1c3c36c860d0e1a0a3c6f2470f8b7600cc904860f013647ca386c03d24fe0874026853f0a8a1c343bc8851297e492c24790eb00364a94100827703811c366d4821d0e1a379414c81e3016e2642386c25d0712545c4d894f915f11b1670d8e230cc241fc2bf86eb0d862f845e4853b14850e6e04c839b29c119ae28b85870a7e1bd482e45b7a496420400d83552a1a21a22d2c4e70ad71a0498444e38b821794803848e898703d427340399b3600f466d83d51c1e00e470e405ba45202ba01cc03d023600e442881a11b52053c01e861d01fa191c08d80390a2e12944288c1f009a528402d848f276a0d24970405b89be138c28b84a5007a386c24c811b009a52840d085610ad6028402d848d0b4a130c3308e230afe27aa261c4a5009a1be4226853f0efe1e0499c846728260bcc26145a5983e47c40bf860b1fed130e00d827707fd016e23184830b5a006c827803512da08f46e94039983e0134a5080fd0c3a00e40a68155029e08746d4851d094a016c24793b506b60d24429405b9c3e386c2bd86c510a21be407a923f0a8900e670f8e1b18423074026861d1f22123c2e0805b007245e202dc18b031e21a46d482c90a3a4ed425240398932191c00e80fd0f7e1f143e080631066424402d86250c46018493e94930d36130c10f870f0e1a090400480390ffa19ac2db85a49f23387c70d885109ae15ec0c58f9122f14ed62d685cc9f233e443de53698dca183a362ce1f0c3a388c2d086c50e1627c201fc2c5053600fa1ead36907aa424c9878f34a4ff026488f816324fe219a987c3d5007a4c3c9da90931aed4ed6987803d19b54c3e9b483d500564f5c9959321043a422c14193f321263dcc00f8ee51f4a4c3c812536f8b86404c326870b278d4da61ea8477007a495470e530f87124fd4974d30f0fad4b461bd8120a597124487b5255894243da929c02b27ad0f5601e925507aa33d41c58e5e87ab00f41ea8d7707aa4b2c92a801d01fa093c7b943d5a5964954929932b007a0f549299361043a4b2c92a932b003a03f484e8167049e05547a98eb920260e249f08816a5974954929932b007a393c6918efb1e0e00ec00e802f21160a0c154821d0f163aac90b8f348f1707743c543d59a6635041ea909ca58311041855255a642494e01e8dbf19b60c7c6cd51f1843a37946d4817f0712545c4ab51d38342023a83ec523034215ba82ec6db0d15404e01d94369f43145ca814f9d858a0a6c1cb82789d7f063cacf8fee821b055419082970dd6043242bc57b109b063c91b4553903620c42a9478b81260e243c587d727e9) (q (ReplayFast.packedGroup 6 0x34f40ee909d029a422c0178f951ac2445c0b395731a3e34242408d5f012615fc2fe9325254221522fec65d05e6359404585b90b86124c36180370bfa1e3c3c64f958c8a194424091c31ac13e0e38f84230ae11b5e42886d701110fce29d83f30e0507e600f805883e707e400281f29ed71b9ca3e4eef9dda3d7411f8d369ddb08ec11e8d529dc31ecc3ea956a905f197ca2243b79dc2185c1db86eb213200ac64e909327e601fc141807d029a3e54990803d1dda20bc32f865d1b163e0c1c59048905f12b425784910aee3dac7cf8eef1f5e20bc7d64f9f9efe20bc7bd4eef871212448cc81dd1b0e46c4133801f00763bba7b5c49122663ec46c58f83207a0e240ee801f0076040c1338eef8fae42449e64eed9dc2185c1db86eb213200ac64e909327e601fc141807d029a3e549908eed1dde511480e913320413bbe32f82f326724082776c2831ed63e7c8cc8f6e9dc3185c1db86eb213200ac64e909327e601fc141807d029a3e549908ef11d76197c899803d095a34442488eed02063bbca228ee09ddf3bb401e8d11003e3bbc948803b103e1e7c9e6c23d00bd4ee61c48feaa333544c3dc907327a53fae9dc812e9f2b4c848cc8f0b1dfe3abc32f913303ba0e247a282670fae1f6440c87b7025e062c01e88511a4e3cb49488f3c8c2f424c92990991e4a185c0159253076e01fc8498f95288a126caf8865f09022cfc36193cd1ac13e569f18ffb00fe0a0c64e8f951fd63f8401e8d609fc3124c7f052a1831e124ca6f9235105a001c95053e3a6423d9a30bc617076d48162698b40a16319bc85850398b5607aa7fecb4d075a2daa2b0c561259d3f96342867f0a513f8611e8ffc9fb7007cab84fd58cbe44ca501c57f0afa40e24f1c7770b3916c60f586850cfe16c4ab149d79406275c27889e29e3b17842ea8a9692871784569493d927a250c56885d715b1250e2f885e517a924f62fb85dd0bd22b3a1dbc3b72126494c01593210db6522a243d0eb0036121c36bc0f709d50ede1db894b1e3a1b5c4a38fd5119e17a42ee893d1286169c114849b0b9d3f5636b8947076e17dc4a546d7876e252c9f9802b193a494c36b943711fd16be11685af03d53c761db894b1e3a12b21dbd321076e233c85490b516810ede7ea893d0bda176c4a389430cbe19741db4fd58d3e481476e89430cbe17844a34fcb8cbe1b3a36bc02b00fe0bfc485865f00fa4fcc64e925321323c7425389350eaa120436b83ad036223e4062889c9e3b00ac03f82fd119e17ec48b4e79854649e2649c64f27c520f67f0883d1cf23f546498dff1fc92bd62c68199258a023425783cd15ea13a276ac63f0c7608c42e74dff8a2e273426894db255e358e35295ec992737fc41e8e791faa42646498fcb0a92126c6b1859d095535669b5959c992720f473c8dff21323c747ed84930af637fc41e8e7927e61c3c76a882f09013246af987fa907b20f46ff909f1fc120f66ff8fdb1e3a00bc7ea883d1ab23244a228fcb1fc2485c9928ed510ae3f92648cfd5005e580c2378475094e198c7f0908b213a3244649817d1d020abc8fe85bb23aa12948b786070fe9580e41e8d591e3a00bc6488c9309823f8490b84c9099e3b543d88fe527de198a41ecfd51926324441e56018126054c05755cb85b2023a57ac6810a3e572c2b843cd8ade15cc29095ca878f0f1c57a83d3079a2d1a57ac3c716060f4457643c7878e0f2c1e18af4abff0b5c8eb46d79e1a0e2475a443b8c72420221cc31506e60d8221bc4250dad0cf621d833d08710e461b28391086d2cfe3758ffa879f2cfc1da83cf079a28b259fd5ff144a0f4c59f55ff877a0eec514551f879e0ef459c50f981fa547a1cfc39f2299431687c9024a14743146e643af875e0f241e08b3e97cb1ccc8518be516f1373e6e7828d1bc157f61a4835b024145b68ea916c967b2cf440e4077805212740238076abf708fc11d8d2e8e671c2439955bd8e7a56f2987c1a9261d0b0614c82c0a9d706f4a7547b1803a1ec29c3c2a5270d528ea5094a2a42b057c90a5401850a50027dbc0991f6d0c9e34d83268dab104436a55f9887e20f2956c51f2559325e21f8c9681f3010c07c53a7801e485a95ec609274d03c607892bc9fef128c7fb55f78dbe1292afac78f0f3957ce99c93092bc212b2948c4952521093e00f824ea79b040c24c93cca4eb124c93a55f1854e51aaaf7c19110a157b636d86feabd747749a29240abd3162c42a55e7855e422aaf2c01f04720172949d29308dd4c6643791dd2631215642a821cabbf1a142df41f5852607d2835c64f20d552ee2e188c8a44f18ec86a91b4a01310cc24050038cae52ea42ac85520053ff600f803b02063fb602f905f2ae13c9e342867109a93b7683f8ca72415382624d914e90ab2154793909f1c113a0692c860905aa005c252808d244e446a6b1c4d1194300cc9cb48559c12424c42a4c9f893e12aa42ace091d0206a46508c9f10aa42746b1811b1dba12ac29c935a9dbb3ff400e80fd2bbe3b7424d8fed10b20c7c3cb900900c632942608b412bc61644240907f0d86226aaf1c4af112619642bf8480abc318c484055df9fe23822aeec0f502954e9e14d93a697032e044e98511175948ee14f923aa8774474020943aabb72394474861111c15766088816d039d575e27f89c6abab443cac555d382da) (ReplayFast.packedGroup 6 0xd441a28315292a095c33a865f0d96178c33e873b0bde17cc25389428bdf0d1433a86cb1645092e01a953d05fa52ca08bc5e3197601e42f185ef022e092c61745ef8bc601e432f83450cea1b2c33e86870bde556c52d85f3116e16fa52dc5e300f2197c2f7955b0d060d441a28317062a0c0417e825723c22e0c1ff81c1194517be2f18bfd00f20d141a885ef116e095a2f7c5e300f217bc11e8c6d116f4c8461745ef8bc601e432f8cc9068a19d4365834f0d061c9c2f782ff14b6299439d8a628bdf33241a786830e4e19d42e986ff0dfa4d8461745d3a1562b9439b87490e9e2f4203cc0790bc629bc33e8c79185e174c97d8c188ba70d441a285c3087e2fa412c823f119101e62f186870d060d441a78353087e01e416d860f01160234252800f00fa04dc2e9911721c5174e1a785e306a20b6c046808b001e01f409b86830d1214a40cc855d0ad2315c5fd834f0bc60d4416d808b001e01f4046834500fe53ac34390770ba631e41a98259047e22dc45e88c9118a234421681b10c422204651870f023101e68dc908b213a29bc1a291350d060d3c344835300f248fc64a808d04da12942f7845908b6480c2cb81730ec614a427485728bdf318c1a88c79087e0d1412885ef230e401c45e45ef98c60d4463c843f068a09445f995130bdd318e34186750a6a1c125f9c5e3087e328c6318bf2992b178c63c913506a201e491f843f068a0944a7586870cea16fca8988bd2a260c5c18a88c7117622e4ab183ad1946318e64a838b18c531e621f8bf10bc629bc6088c7918be3234343835122fa01342e9950098f33234343868306a20d3c89a802d27da0b6c3078c7320ee01f463c808d094a31ec0a6818b026e31147708817202554061c58c7b25f7126c98450e38a2e069a830d4b704b1401e631823917e529be2f186648bdf0c5c18a90e3062e0c541d983c514dd178e21f85e30bde401c32e8bf518ea4c848be80370d0e19d42df8c650ff6007c11e85b925f6124483045ef8bde10fc5fa85e3087e17bc63f8669068a0d4412c8317062a08fc45a88b911765404155821d075a0ee445e876f119d540634386750b7e55c463245ef887e178c32c834506a2096434386750bde54049f685bf18be49fcab8c5b9118d540641e86830cea0d3c1a28317062a116c37f8c790dd623e48c345ef868a19d4365835104b21a0c1a783150bde4fb422d86ff2a0208fc46688b9117a233c1e28749090117be343867506a2544c2df88cd118e420c2f785cf093622faab5c49b0ff554065ff950117e5045e33a8687022d558e2da85b917da54f601a94e68bc7178c60f865d1821178e2f18c1ea107233446485d7118d178e1a282dd00d20d4421f82590bc600d484145e3887e01a42f1834506a20b7412c8319062a0864841d513056222d22f1c68706a248fc2e7834505ba10fc12c86750cb21b2c91f843f17d21a241a9823f119a23242f188bf094e11942749083184954de0b8909caa2708fc11d8beca7c7129c4f648ff89364f8a47cc8f9075a23faa80c42f230d537e49989350e6224da51dca3b1289536e305827ca94f0d5412954298e622342a05c6210e214cb6afb856ca58f36b46cf814f1b85428e33d84d49b97428c1498dcaa0a71de43344fbb8832105ca0f486b8d7624f2347c8dd11d2235446f8fbb0d1e23ac435854b12593eee3a38735166937861498dd69b970a246e5468f91d22354473868f258d2e5620b934897270a346da4b918a3a14640504b8f86ba529a593ccd5047a3732523d349011524b64399418916729942f88b268bd71d1c39a8a468bbf17ac2ef48af851237822a7c8af0a9e22cc2a588ac8a9f15342a7892c949310640d34a418e76292251fca3d147e1cc45204ad38cbe12ba455c51d0a7d22960f082168bf717ec70343d39a1a0e246a043bd914622941de88aa87770f4c47f83bb11d10f4e1e983bf11a922be49b89250aa222ba567c299273928ee2f2893e946f17844a04839839a0482062c0c5023117ae41c85eb172e17a45ca4a09831254f40bf45fb9b3e054c6d645f58e622b322f9d32d0bb317d42ec85f30bde2b6a2fac5f50bc6179c56945f5959e17ec5eb45df9412177c5ea85f517ad177e2f185df17b128265c98b8f0bba2e422f5c5eb0bde2f6a4a1ca5b0be22c7a49ec93d20a62f644a18bd6940f012c0454a05940a281c51b85511481281e2a7854d147528165038a050a9628227dac04b01113c3e02582c9010d089e025808681934a94a3940b9819202e2111c2270445327e64f8f0f1be2427c7dd4b8588ee170c26c84930ba256cc5c2478dab621e32763c1dd28524bea64fcfb9193e37c2739c7cb0f7a4a2264fcfbb212642740178e7302ce3b1c10e8c9f10aa063c7f787b3105a502c7da948b89364e5c29c84aaa7c7352ca9b53d38c9a1b0c5f153cd8c660b6a9c9c4a30aea43b431b84250b161c9a99ac607094946c625584ad0b16198a8b4c51702f2273426885412a02161c6b14fbdaa1a45a26a5c04d27264ce264fc585193e352c30b8fb51be23ee40818053035216148498e730236578c18f8fbc95d7161428b8199264a51ec9fb8aeb266a4aba7cfc57b2541088e111801a9f2b16ac00d4d3d8dbe1c92648c32103e51f7e24d8d6a857b1f7c15e45fd843a17f46ad8617893632422fed3211a5e185c67880212656))))) (q (q (q (ReplayFast.packedGroup 6 0x862620c17d1cf1305e36d91208acf0d541a382588987159c261425f9ece08747f8825f171a305c7b0804d10a24f640d380f509364dfa5c6d117267a2e34619c00f05e6022a60bcff11d6e097c42a95730902427c84e8ef7029a30442be92a084bf424c72d8ff11d6e024cab98481007a17f400e932b1ea24e7c9ed85850a2e4c942488ef70c8a197407e8f6909363d8401d85c3202644fc40b84a5001a545c608811b04be15fc4d74c11843a304401e8d5e982330447b293211c0930461b68fe918220e2c7ff4c119c0a00bc990807f193a52447b282831f263fa40ee921286db126c1b64c0dab1a0c22605c02928b9301e1498c9e97ff03f473f4bfd82be45025c9cb931b6d2fee0918b40925f1abc91943998c1a0e6491d44cb8b8624ba06cc09b006205ec19884cb01b12fe628f84a497e74f6416d4bf1894e24ca554d25104352a6e25a84a4914f19648e14617a7b2069a2b2c5651b45172624992da80db15e40364565914e3a9c7558617093e340411f84910b923aa42b28eb30c9e404c2e18c93103a3a943c791350bfe16e47514565805e01f44538ea7188631043298565168222a475745659d5600bc03f88a71d4e185c24f8d01047e3ab42e48ea9238a15942578577153644cc758923709b2062c36b8abe95373ab475a907f0d862b7a2b2c8a71d5600bc03f8617093e4714232807d1d4e340411f8ead094e196475a940920fe1b0c54d9085159215943a18ae68c2f00bc755935b00fa12ac29c8eae8b93185c755448d96124714554405180a2172424642478b860aec1234bd7a25e50025dec4a50db614a25d0c2d302392cae226877c914f229c75548a98a7214cc29e916e914f368c4548ea91742229c40b8bbd1d59229e4538ea30b722cac3e4908b093e4cac1418d011fb63a925d0c03b17412ef6595849111523aa48d092691d663ac432e84af0b0a3aba5d5d08b209e4272595cb2b174300f46804b7f899e5142595c8a91d52229c751838b289e3aca454cda3076e126c255935b2116427415485390305229e9908da28fef069c21386410c7e16b62d685ce8f5b446cacd90568817550c34543058116012418294b52b190db6a349264861b228445482e7114d06ae186840b0fee131a070c36d0d2206ac07087ad21b91b2e1be86ca964b1b9c09d933a941b28344bc44238846489256bc42329b9131e34b83c5064512c625880a9098d29d63508ff8864f0c9c3d6932e94df04d41d046a38d460ddc19c40f781ee4e0252dc3e725c5273e143934092872e8427f8baa92830c5c18d8523270522de4a0892709fe225a459c6c30ca213645df4711853a092e1258c1f00f212bc2bb87110936306424f8be90076309424888b3185649a491b881d031620cc04682b9059a562c61748b38496307c03c84af0e22309424f8be90cea0d1436683530b1a162c60381211866040c361865113f91c461258c1f00f212b231cc70b1d7d092e33a8689005e092c1db932100fa18e433e853909a919f603c84ae8c731a1c33a8c1c8497092c84f8cb28497092c654802f2656422c1ea932100fa31d414182a9197631940a6821d10da07740c586392772311a31cca33196517be16293bc853b0a7463f45e38b8613645de429d98220a7462f8035247e31ec03c807d029a12bc2bb8c83190e28cc84f9325188a312c9508c8a853b10fc14e45d98e6656fc5bf429d83da1a1c33a85bf0b720a72180c5cf12790a7693f807906a207b41a2825115a22fc400f83010ca231fc41e829d18e60ac4ad6942b0f9e312c3ce917d0ff600dc248805f0206320a14ec35103da0d14128927f00f22b442ec8647191a194418b8a850cea0c6412e911b0e222b5c31c829c8bb30c5453a8317150a0c040f6834f068a0eac4e783ad056e426422c8a96860307b403c86870cea0d441a282530b7e16e421f927f14ba2b44146864718e601a4646429d8d9a24f203cc29d00f20a0c1a88345060217bc605906111650c0614e807905060a4c8458c10853b01e41418319062e17bc14e828d0602303214ec5e30cbe1a0c33a85d90dfa01e41418319062e0a74180c2c504f10a762ec85ef00f20a0c60588b30602178c14e807905060c5c18a83fd0a6a178c32e86830d0e55922ecc5ef00f20a0c18c8317062a19f445982f7060209e41ff85d9181922ce18c8315006a084a33ecc0b0bdf48f403c45e380f20a0c8458c1e8bb30a3c60b429d8d0619d432f86fe849700bc91f41178b12066489440798bde22cc08b80790bc61a1c34186750d124c841db829d213a16fc3078b41094a14cc26a411780f217bc1799339183201e42f782f31166022c01b83450cea197c36582fd05fe178c33e8117007a191434385c3049616fc2f985d9094e468440e88330c46170c45b85b907162f5c5ff86c317f122de6378c690d864f12125c1170b8601e4459865f007a191412585b518662fa48098497102e207442188330f1e186c311873123d122ce03c85ef05e64ce401e811717ea32a41c58c652642307a2f7d08b183e422c2f1867d022e01e401e86450d0e19d42f785b50b7e00d497d9577046e2fa460c90130b86125c90045ef868a19d403c865f0d96178c33e803d06a20c54a4a8257116617bcadc8c6e91672c9453185db165517be03c803d06a20d1418a949504ae0d3c34185e30cbe1c9c4598079007a) (ReplayFast.packedGroup 6 0x5ec2688c7901b1524e28b91930b0e1be435e916e92271284489483b8e4220ea42dc60910b543fe00890fea923086c77b8438897312e427254739e4e11d2a2ec86f10da005c0258191032e0b1aa28c51d2259513e01e8d7ea89700f46c1543b8082550298ec011263950b601e8d38a84f00f469b541baaa247427b2c3b31ec9501e26c8928a8031abc26a53cd832e507a9e2d5d717314ef62509228a773027c0a547238e4618fa9d9c517222651d2935d26b0f394e9ea9b95e6a5cf16d497353a38d5a2d02059c0b30f2d4e0e1a38332a60700849815381aa6e4cee74095e684c30e2413053358542078c7b584a4a667042c975d52b25d54c9e32d9326a65f441c3ff9166a63f03f46ce531187122222979c03d2776486405852e38c0a4b3296dd3a710dd4b4e804883d0862327a94fc023253e424c020915f05b649ec1a4822b174201c2959cfbb1cf14a86010878aa0bb097c64f4311807a4274a7493ba8017002c82e42bf86220afa94ec2cd241943965a0920521c906e621681b8a53303f474a528f803e103a940d4e306c20454a975009885a402293fc2d504f541c69b990710949499e152957aa4cb4a3c2ba525b82a61592928c71b0b3548ee26c8dc4845b08b42e7523382ce027c94c439987324822918c2bb000a496a7b5cf6b04fd1f6e1c487da848b010412292d28fb7024c3ed522ba776145c886915e8167018c3e480b284b73ad41c4825aa45347f4238846f0b7645b28efc86f002e477c740521985463a02909c5b50c35483635d955ca4031284a4151e1a57e37c2182c2a7059a0c128e6c51909924e528c9c5172455461e98b84d102f24acc4e6517d8512544215fc1dd051a0afca6b4bd7857608e41428bd6a2ef0264019801aa2e3055ca1643398d5e0dcc19c51558452432a8a8c52722b944fe3559192a26712449ad4bb597661cf45da40b58e6e1cf44a540b1a13a53948454003816a000c0584fb781323edc933512f86e6082ca39423389921502116c22d0466006a890d1b52bee1ca288dc9390be22512882c1a71be1438e871829b05460a7c59350f98ad21b848b850e3a1c60a6c1518c152bf1438e151829b1be9437624e937ea19f15a48da44898936122cab08488a1870a8c029829b053e42ee11f8b26a1572c848de50a1847e08f47af428185020f7c13d5065889e1e12603c297180d418638b877ca09f0d2c8bb5007a39a0872800c3791cf20824a534ff99d960e247c34fe987f61c0a7dcc34d06b2116259ac76f16693e466ed828b1bd93da60e6906486d31a4c1b44f67882a0e8a7b2c409241a0e3a7b0c6b70d721df27a8d3ed03053bde1a5835b04b110d627480f50ae10da61b490cf25190e3e369840907660e3a1b5c36b08120ecc21a4ee1803a43e2756c4a3263d013e1a9804e8f133ab43c44ebf9d5a4e8a75bc4252799030e39a80c2990700f46414eb5850e54ca499c1751265311e34d8c469d670d9c86e48af852a22ba758c6b710d53abe023848a99270b3c5034839892e324a2fec03d0bf91f7e24f87de86f70dec41c4eada87612aa1e4c3c92a3d2f9e3a08be6993348643884c11868632621f9c77107e52c966088fb88eb7127c7c845e787ba2c92261c4b90985106e20d875a89c7179c2714eab800248a23c5c28b0f15044e089952c9d53012c8aa404f8696013a5f3c64517cd00e60d480389cfb1adca7b4d9f803e4542411c29125011fce41187f29a0314fc0c34c7f84d642ba63dc3e325291b8e213944a88431084371905705460ea259ac2ff08bd2cc620b82da898f0d942634a2d8d5e0cea511c5030a122b22509c52126691fb61688df086df0a541478f868213430c3f68d0081c7038c1b784ff02121ac2289ce7d0a251f0e3e183ad078a28b2507ca0f1446284a590c517099e132464a4b1f8ce656da163c2c718fd21ce6e18e0702aa367a412c231219618ea39fc8250e7e2c8439c8b1e8e7f1cfc3a88b34904b2cb4598873b16391c06a0990a901ad1ace1fd870086830dfc63d40c38a9621cc41286b30682030a380c53d0e01203e0f1829f280d1e4685d85030a1e2c4a1e1cdb7051236e219fc5232925041e05283c3064a1fcc3f78791101e0cfc08344198832105c04644358e9a0b9c21a4ea78a7a42b2032c37f05a6019408f4ea5840a4eca751c1c7227539e61bc82fb08b1396e1b883e908b137c694e808e9b4721a42744d0186ce509a664d3330949328e37084a4993b1b84afb42318c7608c431f4c95a56a4002646ca2b0035322e1cc80d8990f00ec080805e925b24b441b4c83a2be08949884b0581520e42580cb01160931fe304911b2b36415c8cd4c7b844a2b5a42ec9cd214247f442e40d9939a03649044c798a361b6c2a24c758332074a639cbc917961d245b349338b2a506a482c93512661d244824c6f8e5a1dfa521d4410992133ca198047093a00a428d8c4b14864bcc3454c6da0fe329c23a4c69abaa49da631c5d1218e08cc0454c5fa3aa530a625c6bd0d7612225e9d23120252f4637c866296db2f445e9874916d9171e2e39508988f02ac19240c586ea031259bc347069606fc09a81a696670ffc0e08df096032ccc581873116012cce39e873716652c1659b8b050e922cd2069d58f01a50f8601984d107c1032e15180ca95530a840f18aa92209311623b85c327822f6a621c37106f2)) (q (ReplayFast.packedGroup 6 0x24a4ad984e5259e13ac87589d30ce61a140a280f70b7e05a40f188af235123962488dd3047646bc710912d056223928d7d32924ed46a6ad984eb069603dc3668201165a14244c8519f96222e94100940ea33b081c8d74a2787fa289a8ccc7bb103d25560aa8954a30f0a0c14a94e324f1036e07d80daa27f547467a80ff2a3a35d289ccf6d09b23dc288dc04100e543fe07a943aa1f3386c01490b721bb50fc23750b7970e277c2888bbe9f4f0a246f244bb803212ea7c8c2931ba53b9e24687fa8b8f456c2e345a78ff64d6c98485a724353aae1028e79216d1f4624e802921ba3e4498441f38fa207ca005c00b2b693a3e8168fd10ca63aac8198e1f005e540c42a8295222e3cdc773842d1eea08ec8ce85b91fa21f2441190931d1d3b9e7e88855052a194c7e888551e6e10b477382a127764c5c57f8d7923523a3a773cfd110aa3cdc7d382bb29924b7477350a78df247f401a844f12664e442ca851b0a3247543c2920903ca4166a0990a904313e469e584869d5740b47e88e1f2a063aac7e88f750476194c97994569d57215414a8653005e32e465b909f24523cdc248842d1c1635e411f82ed0fce424403080fb01fa461c7474e0ba23a4eec95892dd03f6069a69ec79d00c1328e38290ad23f52f3636d91db215a2d025bcd59f127928a63978bcb10ca28a439888751791253e9da848e90cb1cbc5e6951b10ca253a3c5c01f0f1528a63978a29129f4d444a749479f22382a47ecd3d19461c923c8c72b0da24f323c5c32105161e2c1c48153236e1ee475587b48ea30954a5388ca875f1e443a840eb81d60ebc47e87550e862f8a47ec3af01d62de439d8b7491ef23f44a383b911ed40061e4874daaba4b923a2c74d0e891c8e16c87229ffb5284aa24a25aa2e2892064c29501913dae32794c09d67146491942fb85f64002083c1ad020d091e1448246873f1a041cf44bb802212ea6efd24928b9321e35e913e98e7128c7b54b8f892a2e3a258c4f309612dee1a88b7a988b52dc9384c0b8a3e4aaa5f3c60924fd2cd61f88b3497cb1a6c75944e18a3e1382319c62b0cb218cc87c808c970b18745c24bcf8c3a31121b3d53f2785041e1b38106848f192c12341ab86ca06aa1cfc677073d04261dc8108955300b45544b8f803a321a258c69b09612df62328c0a96f70d6c5c74b6da73a536a5b5c28d23312bd69c58af489c302742704b69a0b219025a3c34d06ba09624a5d0ff01825002475d543259107ee020808927b2009c1a5835f01d2488c0fd921091d343fc5d344ed91ce23a439888ea897712ec2764917847e37ca485cb47122d241619483fe86ab0d54890882489db03dc27647538d862dea3a8c98b2b0a2c3a3a4d03116d240b23a2c2e5107908463a482110e9a1d4c4a5421192121d1448542038652080c10892248e9724143a4874b0ea125368cf956927ea1d544a64b698afa3cd2522c94512921cc44a34a29979a2f2c39b8b6687630ec464f4a27876208721dec78524a21df21ddc3bb07791d0648388fd0766251a39ec027049a0dd403847398e721cf43a9874112991cf64a2873d12911d264a389450e92241a46ad04f2b290ed61da88d48eaf1f7400d47518ea21d5c5bd4a25a52a5084857494f98e6253c5e7875316d5253e3a6874b0e8a2da23e1c7c3144a28a41d98a26816b253c05a93fb121129064679429119917d657285f5159128fe21391208bd728fc2f58a41148924ee1e4893a968f245439889189687067cae54b3b96da56f45e7873716d120ae35e882a927723e4240490d813249740a448f9aad2253a477d25d03090f064c88af3165a2c6434980e2876b0f041da8dde878323bc1e088fa91e323c47fe8b5c91e323c41e283b916a923c659d83b316851ce648389090e722432463c8c7223617dc2f6893a8e672dd42eb8b70879323c447c83b3078a23ba0a2d25d02890ebe07590a717921cf45b341c1875e07041e48b47076a2d6a2ecc7330bb22f945f3874516f928be51793ad22710ebe21483af038155865fd91d91681557637383a29d571f3c3d28eaaaa6754cc54a48d591a623541d688d6aaa343dc6cd5541a446185aa99cacb0e6e2b32a95c041007a4774a9586178c2e0222a97ce1b0d86388aa96c5af091d48b61a4845881f3568c6e840f3804a03cc07c4051893a48b48df805120cd2d663618b58aa5701049ec834b01d2094c908551f9f3e3b2aa89c49719b554461118252aa0310b4445470d86360c541a983450e1953de07f8880a9d706448b854e98af64092a72c397031141c65099070a9c705c410e54dd89b2386aa61d31508e9523e0509348a17742ec11d8cd08e431c8438b859c94773f942524245a8aa4eec8af92b10e1e0b5c12282ae946f28ec2fb8a36a5d757ec64f40bd843a4b4ca478f12817307940188ea92a86086405c80bd01824baa0fcd05f03f1231e46588c70bd22332a53d4a71a9e08ec69954b5803612f405054b38e36162c2b854a7847e08f47ac50d59e4e2d021aac35521964352a4acc7915ed51fea7d82d1217d0b0e94293148583026416e8711006a0a94198839b2a8616ec9a3406b8896078c161806b05820924920434183aa0d040ec519583aa07641a08306819b033410c40c98dd6465204bc09701910e6e1cd931528fd2fce5f9808aa5f313448ea92f909494ef601a93bc81b3) (q (ReplayFast.packedGroup 6 0x478c8f2872f0caa10bc5bb81c7039627fc5e58875204a143c5f0406f9bea24c432a80290e5e3e4403b849d078231b470d8dd32a5e1cfc3aa8b2d08ca01bc15b81750e5e31b423a874128b6139436189fd175a13cc5df473f8d8616e45ec43c18caa1cbc8128f730d861d5443c894480ef3e44498865500521cbc5a58c8b1c3a11bc03b8a752a5e2e6203bcb09056e05d451a802908de028c498872f0e7e271c37480a521c22e6c5a48e1f067201dc1e04c8ba8d6386c2498e0e973700a46364b7da16e13f482a4b4baaa2387239fc9c716121cfc5cd4755847647ec83f8ade8e7f0fec1fb91a91469106e59685770eaa1d1c39f8aff08362cba21ec447087a0d823abc48b27961d5a579c15b03a924c693987d09243226449484ff09e6251485489208b974f04a3985ca901b170c26c8bba8fa33a3c021893115e62df441e8f131916325c6a78fcd0af62034765818f0fa239d47f7814f0f961ef48bc47d19a9e3f3424c8f1302063204017871109a2273498b87d10b6a0a0c7ac94a700c21b643cb81510f9208747ed8b4a901b3f347898d4f0206203408d8e930df250147068f590b4e0954a5384650b7225d2749c80d1cea00bca01851d02ce32043888c9f02aa257c3238fd30dae44b41574c979a9e3f347e0934f24aa39d2645cfcd1e26325c84e92dd1f820534a8f4ba582aa4a225bec0431f9d2d2e0658f8695e7010c498909f1f9d2a2608188f6948705ec7de4939889e57640c89499008205b4a2a91dd0562094c045832b275e0ff437894229263010c6fa48f79e2a354407e8e7691cb00a44e692d509a2058c04c92ba91631654409815d03224d740e881d508aa42f20f9c1f30c351dee32982ec8ea3194c8fd46d7a4da181428e912d280a47f48ae916d1d651ab6a2084c9093a43c43558a4318964572348c04d20ee54d4a68887a8b9319b485145ab809a00bc90195372132422c99c8851055e09b40ca8269296a12920fac23b0b7207d2246d587223d10ee96786d685f71da44634281809a45da0a2c4b31d5d03762ca8175089e16ac9c8955503b1010e32981450502427c0218d77028a0a0406e8043230e403c11f849709423b9a06ec0dd028a0a0481893b1006a480c84c804d213a422c99c885127b24eac0de819505f6080400d90eb0142123c340843b22850cd653c8a89075a2a6217dcbfb2ac2450c8c0872c8503037402181451c3a0a0417d821d052a383c66d9513047e128424691c08503387406e8043028a0bec10e8295183e388c6118cdb1c36165442e8d9b05024ce217dcc1f1c46308c8534281857205ae11f926b27e1038e49c89450bae24fa06ec65300861d4206acf7306423a32021c6531ec600a40a28e8f0086478c0b591e502e2422c06a80dd201e501c81240dda87e13ac5a0820101ed035606a902501ba136480740dd843a3dcc746823b06422afc7528b4a81ab50fc27280458e822d02021ce8f028a01140218e1b280e383a021c029035250fc275804308ea13ac06e95b321d650fc26b81ed01ee4a9410081e31f4e467c579899111ca0c9a022c5c9028a3a3c7c880d505020cd407182b1056e1a4417d844f1c3a30dc2ca877b0b5624cc26795590d9a128c8ea804526fa0d242e885b28d2347ec7b642fba0560bec7bc45ab8b2a1be4832433580de30dc8548335201a3db42dc94ee866b501c19a8f7085f716e426c8bb6850350fc61b40d59f2217240a28e8f08ca1d0427280d500de0a0206ac74109ca3e4474780d50503387407182b7272240ac80a8f7909b208ec55f40e394c22c6411d913881ab3e4402990b501aa505c17d82b701c64e4470e40e3a056405474984d913be2e940548b4a81ab028c06a86ad06e644bc2df82530b5616a4112828105622c444c88b2d16321a4407140d585f6574c06a47418ce6577a2e4ce8f0052437470785c91c35089e0c88226878343e4a6e8e0e85f72c444c88af301520f020a2c653028a0bec3a08d231e6608fc24c8f351162132426784d10236393c0808979138e09542b38ef713aa1194a0284e713fa2aa410e89df09ee45f44f589910a723aaa458cd23047e3ccc84590931916046c727810112f11d060a282fb0e82424c08d913f11311f468fe8b410b7647540178179211e4984a4a47418fa23a3a17dc653192e0bea028d4412866422c8df805116f915367dd8ea285f705140178e8f05f650fc84e908b0fa224a429e853902fa485c498821d0a9a152c45889490842109c47b8e5b0e8147ee2dc938ca35302945a4505589f627f217dc02f16824274845892105061f44849817d043a0bec483842d1e523ccc26c88e512510bee17d904f20aa244e02080708fa3166c4898930828b051466d8653047e232c77b8dbf19b6386c8778103113105160a28e1d2882132424e90f10d56290c21f94a122ba1f42489d4e91e6901461048050828b05144894c8b84aa4714577491399b6383c3298497122505167478e1d028a50fc2688dbf1c1e386c6cd86530926136407f8b8713be1194aaa806f176e2efc2f88abe91cb13943398685235216fa0a2ce1d1d1e194c6df8c23087e00a423a81451b36239414a8f911f4e322c10e48e59c36383c26c8041005211d447291fd233e46a449448e59c36383c26c802908de11d42da88e50a32139449441459c3615ec70784d90ca6308c07f88351b52) (ReplayFast.packedGroup 6 0x57345a04be18cb2167253accf90b0a33ea414cf2714e917be409849b194217bc62584cd17c1145623e881b105214521f0c3e127d13b6e2168eda927f191c49f5265a4ba1292928d26f06761abc5a0524fa4124702919c35f069a0482913c899111a129c44951afabd212025c2cb852459461e0b8935ea2a318748c340438c8a195402140db803e036a318c0790c610fce1f783f2873b014c1ce4a33892646ba36bca330dad328e01a8ca2941f007498046ad887e1ab2117d2e1045d0f1e1e38a0e8b63427c2d84a8980a62a225bec49116f917be340915080d717bc035404385ba010a341c4a3244d0e7e341839e902719d4919448d902612325bdc34916f5492e2929394857f41ec15f48eba20223aa49dc77f1275080e18a8202a2db133c8b64a2f863228ba05cc6790171454633b9150a45300d4914494b896e252a0fdc35303f50b0e1618aeea11f145c84752458db61bf2919c66d0ce619bc2698af6967b329c83f8aee8dbb085c927821a890f0a94225816d2956564c24386dd0dfa19b433986a715ed121e2cb865f090d1e0e2e18b3c886f1e0c21b8784a45b170c2499275172e13fc4e252258932124c6b6521199c20e2c70a51fb813e1bca500c6490e1628024aac4c922c51aa60b3821d0d52255220bc41724591aa619d86a90d5e5332747c493048d2f4e24a8bd2975303fc74744898936470401a8489272e16ec25984e706b617345d4404f809e0d828fcd413216a44f28fbc7f523db17648f2c1c10901474e2c893fe979f1b0c5e74a0191fa28028dfc493093233624e1c01f138546a632691e8a33f4d6c29c909c9b2f365c66a5195a32a4a426cbcdf31b2e4d3c6fd5195903e1e7c5c751878af221963858864a21f443c7b54bd380762f4a8bec64d23f145c68398eb4a213197ca1550ff805e522c84e49c38d8608f42dc805f2bea180a407c06f1e2516bea508c1a890f115c97f9559232907d664f86eb107907ce14b81f28003002400087c903e9108e01381e3059e203c211400b81fe002a1e0c3c11be511ce9bc89c2828b01140c14047a21200a4023849d0916121c0a284e721fe16ba0a2c49d0e82051423951438342499483e4805900a506289cd22b253d44be0208089034a022c93d95bb05b51d5e937833b099e30da231c75708c50a1611d82848f770e240a987ba8467139c26182328f4700743d18060a1f300bc02687fb0eaf4c243ab908123a541de01682a103c641da878c3890f75438607e8e86a0ef41dc00d4a9b824613543078a9a87e30fc415950ddab3e1292142c1dd050a41aa86ad4ed0c2d42f635b90828c6300d48fe804d294218c4316848f094a43acaa191d4a17313440b79332a16f0b746e582b1047e095453050a7a58e060443e50a385ba372c158823f2489395e85181030202395a851ce9901fa3d02847d113164141de98b94030fb90e7616e823f28ad08be0c8917102ae0e7411741138112003c08940db8472579406d8060a0cb08946f8505b834221421cac39522e10b1e28682c6a0ab1bd464a500b999a054c6654fbd88be4b4c44545438a3a059c90b931d0a853eee0d380f526fd3e4616593429ec70134428861701ea54b49114f1598823a024ddc45f25a626ea348d08b054200bc9c586909dcf05d4a2d406b80d647b2757c9a913760eb44d8425f851a0a3c12f448d82c61232755c0fd0206398250fca1f17c11ea66cf87a910113a9619d84cf27453a4e00f801d1cc53a3e1908980992f134428e816307c2465c89692968a274a4426c8512981743acaee84e68dcb137c3728c0a9057151441591d499171344ad24bcd883a1d32022c02f00fa49648ee93ed179a006c050922f00893116845870f055d2f8657b920909a6171c98a4bcd83d640e486a4b9b8d4a482a5c8d5c728492a2654488f7020239225a5c56724f52d262ec883c965f064490794eb294a5572164c02f00fa2144026886f26564c8416443bd8d8e0ef2372c015091d0b2660881330592006a2a6c6e50a992c769a6959f14750b26026933910a20b240ce95d08cd702640199263262a19aa53ac1230c1d287e26692ac927300cc96f45b1a6720b24af7924910a24e2c026802f2642426484e85b100361f74917848f24962d02498c6db1d4e42cc5a041f3864207ca1cac3950215153637384a487e70104959854d00e101de58e8a1f15fe0fcc597406f80de199403b9537184637d40378669008251546228de51f4e022c49c8dd30572366c12dc23b0b720084805407780de01dc332411182a6096a03bc06f14ea19a403b8041005201e4045911d0c5a06542528b910036044453a91e518463112088d11d032a4774a2a93450b2a07ac81c8679186e416c22188a903b101de2ca811102de01dc4984a7580de199403786691c3a4474020808b23c62f3499d81bd037e311435b90fc946b48bc00d493189a25522411c5b910451e4619d941106660dc43378c6e8eab006c39fc68503d50f0614a8e00838f110c3bf40778eda4f72037c1c723ca3f3c03781c723ca24c439793b10e0600a403b8655043a1bac81286c317c1071e01489310e5e31b40e3865123ee3f320e3c9310caa00a4397806f18da49cc0e38c232a5e387c6228be30e1638820e3c6b9188a1e4203bd089219a21e483f90b880df24c403791e50e5e54dc38191e51f9e24c4a9b821d0dd6)))) (q (q (ReplayFast.packedGroup 6 0x11dc2a4857b09b24b3c5d88865894e2eea41fc23b14651f1630e85490afa2192211c61d084602cc02087c5004e187441f8c83093e01d241fc7c5226a37823e2c7c5107e3e941428f72907f010441f87c58c3a02cc02082dd22be0b3c3e2483f85ba18748af93d905b60d74afc47c58052127c83444238c9e35dc30e87c5288a12bc6b684230b86012cae247c599be35dc16e861d0cc61f1421184a70b161dcc024804b009a361c2758d7f0ba22e146b647c59aee0b7430e84ab093635fc6b68c631d1e170c6a291351dde095446444239aee337c21182dd01160ae441f87c50fd620cc1748eef2b1644d47dfc8ff1ad920fe66f8089031615dc7df8cf921321c3c41f8d2722b235827dfccdf011242740c58577029a06fc69381b501fe35fa6f0cc292bf1108e7df828327763784a5b915f223a30a414a82891c0e108c6f44fbf85060a4c66f90951a6d3ab675684a49f47192408641f38dd607ca648c297192122be01692168d2b22bc34a4f719cea4c8472f4f0f8c8e4f22756d32d1d5910d6340852117fa10d42b64bfd8a4257da5fcc6850c1e2fe25ebcccf202636f25b8c7171da92cbe4e98c9a8c7315f431c4aff8cca1f424ffc64923d50e7e337839e93a708fc11e8f5a8ff34c8c3bf45b180de35ea059c0b305ba00f48178d771c3a4cac7d285b1201e0f5401d920327463b947b990991d1a4a84a9b821c8b6338741648e1d0ff22eac2d88e1c8ff33b9499c82b926563e9401e8d7724a608741c4828f04ca1f5c26e9321253e3dca1cac1911e1e08bc597815708960e540e747e3a3324a42348cdbf007238822e5c03d007235ea1b3ce2107aa383a140cf3907aa3ca20afcf3720664c3c80840b38f5202cc8178fcf1e6a38740af80230502014484e908b201e172c1f98367043a46e47478fa486cf3f3c817864f0b8610b43328b70850338740af80231e6a3f3c817864b00a24274845870f27e6403c0a6866507e6087477285c31f3e3a3c216902d1f4a0d9c5b8415f9c3a3cd47e7902f1aee057c08d864b05021a447d28bd727da3dca348c02f205e3f3c3258e8d1aee040c151808324f21a4448781e30cca27fc8fc831f13fa403c36189d30fa11a468178fcf0c9619944c84281a05e3f3c3258d771d1a087414a82811f4a0aec0b542819e6a08747e78295205e192c6bb81030502199415089908503087492880d5110d057e7e78d771c3a40bc325815f2a1654847d28bd71ee5057e70e8d771f9e3cd465a902f19660874216869102be485493c84cd09a60a047d28fb7055e0aeca7f84a30a4e49740f287e324121fe42d985c128c50a067df902d02be026465a8cb317fa498c7b9868b251e07a4140900e8d233f3c10e82951e6a10b4817864b1aee040c77295071f4a1a447b98665054226448d98afe8d23040c11c82ed0d221f9a4e9c02f009a43e400d84650fba274c27889de93ff27d410d861907f227fa771d4a704aa25ca348d091238d16ae0808e4e816702cca9b8e1c816701bc3d480b3205e3f3c6bb8e1d21161a44150900f10723e92059c21d1dae01bc70e890f1f9e35dc7b98e8d01aa480c2d5802f213a08e4772900f029a2e3c04980b29daf426470e405b80c61f5402d4005847e3b5c002906a9daf0aec327823f05d241ac3f38009219124b611c801f21221374a2995e48f5340a406d803d1aea409476b8f3300724cac990936121263e8c7b8821d125a1ea276bd09f1c351fa62bb91311dad1ea677187a91d15036e8148fcd1c36409484f8f3301b6501410e87e9277644e496e82a1204e3b8c9ea8fa28fd33ccc7e69405043a10b414a90290c962d147d194ff2a0e1f943f48ee30faa44c497293411d1644fc1c381550366062ca624b458542199498b8fda81b7409470d95031f9a3dc41498e1b204a427c799802f2052192c10e842d01b64eec849909d1d161d5c1f986651689036e799821d085a3dc46ba823905da1f943f380630f92424406d8e8b023644fc6cf86a91dc5036e0bc90f709a2124406d4fdb823644fc4c84b3f967e40f20fcc28d0b7208f40fc8fda925b3dc479993e91d16046c89f86a88ef70a543bd4583925a160a593d0bb164d301e10e8c07052a3d620b9c17327d524568168fef1dc9243e7e782931ee514460aa925a89fb13f448784ff122913f628884fd12554ec6ad99260819b426c06653af994e41fc5a053a3a6423f3a9cec6450caa1f429cac6eb20614e3646288cd0a0213dc28788c111865194440537d8ce6557a9bcd1fd239a1a2a9afc06f1af13fb62dc823d051a3fb28b9d17324d948760b69356973b12d490e4b0b97e22e72583cb07130a13fc5854e599a5a040472c4b1f8c5645ac2b68b1f09664aba433c03309a2219a9a8cf2715354d0e16e86650ca622628a9c2dd115e454a99dc57f1b15471e24c91c6a66708ec45a531d852a335a5f0c4ab17c212b2980c4e52b665642012c025022a0e040384f679116240c279890087b70f6c7b352e5891a495296ac57b20594b26329816aa2d7161428b916b27ed4aee6158c2d24114ace60c8c1b2411096e144825a9d6714742528605225a45b4759915aa55740cc7bb8fa9043a2dac774451589b2145294fc5b9252f0a347ed529581fe040c665528998da15fc93fc6c313d9270e24c8651138549ee36d8ca2a4e3181c30294c29b2b007c00e8d949897) (ReplayFast.packedGroup 6 0x2dec9249247028a0232101c2971a8207741018d0d07a6099c3eb87a519b6424c129d13f2b9233d2101d2e503da0eac0d4913f023633d43548cda828b005c1634115852237d207bc65b059a21bc04693190092067c60640b7aa0a023a04bc5230342059425287fd1fea0232038d0ef10f9011e30487ac804b00f403780410052025c0128047213a2d04845911d27da0804104801b00e204cc05b818281d716f48ae40e79f4e37d2012c097004a026ea2a80b2808f025c70e4025805211bc04b80b3223a011c0208025168606840734025807a025c0378047223a02cc07590251b960ac424e843f005201048ee93d9013603dc012814506c204540d1c1a313122c6c2848b0c8347068c4c384ff1625068e27984f11325051601e834d1902319c1299332804b1adc012836081ef24240c08a19142e13cc27889532afa2882075c041007a427462283110289039e01e806f034e0c4470e409b81e21d542744047a58a03ac04b803d00de166c014809b0166011c07380e90d6a0d2c86f86cc81d7025c81240e786b603d407b84e528761cfa04dc0970166026c21f835f09c200a423a809d9426482204dc35f06b60d5c1a58097087e00a401e806f288211d486585bd0b361b3404d84a3253612e442d809d0e5e1f44075904f0ede1d8c32181a301ce0fbc10082ab2502488c1698909140a0d52073c03d00de413c1a5802908ea16f436680970b3610fc9dd80e703020fac9d640e786be0d6c1ab803d00de0104202928104064a944848a0501ce0d5635a902683471b9ca1140eba88200a423a843f0b7a025c01e806f0b360d2c366809b094602741ad90cb06be4a6c42d80eb21fa457a075c43f06be4a6c251802908ea0d5c02086db24f62ef41d484bd00364a9410093ad07fa4eec0c0409d807a19a41aa409b86be0d5c1a5803d00de0104252915b013a12fc07a808f0c5a46043e8872f08c203aa04bc43f005200f40378c372882026c1a5835706be025c3348c6d08c2068c8fe85bb23aa1514252915b09c21a922a2c34b007a01bc1ab84610cd209cc39585a111e509ce1af835b06ae0d2c8f084e1192a53b20d1c34b007a01bc1ab8461005231b4334835b21960d7c2da843f0a8a1bbc28b91e1094a53b413981a301ee240a377c03d01b619a4037872b0b4203ac80a883d206a3de441f90368a8b0d2c01e806f06ae11841ad843f005201042a2943b011e40e407b89030d4b1f442d0912101d515161af835b0696488c95f90390d0644b204bc0410a8a49642a2872f01360d7c0148c37087e00f40378041012e1be470694930fa254ac1af835b06ae0d2c8fe85bb23aa1294316860722b6023c04e947111d5025e04d834b186e0104352809727591a9604d83570a8a1d34397803d22be1a9431686370fa2068c89346a5807a026c1a5806f06ae11641af843f094a49b428d851915ee4bcc15b875702fe289a2a2c72f007a151432bc58715fd1516397809b06be0d6c1ab834b087e00f457f851723c2138429f905529d902f66df8e0f1c3e3e7c6d4409ba56200a461b803d0082195c04d872f0cd231b4044803d00de1cbc22f80bd01d6433c29f86a521a502f601e806f0e5e117c2d085631ac6176204dc657288200f403780bd223a026c27581a724961bbc02088e50a3a4b7401e806f0136087461b8aff0fa244b4829876d0e9a0acc2a281c102664a943ab46ef8082147496e8029186e10fc45585410dde1bd40998f9518461a2a04dc029288230dc21f803d0342145c2c38435094a14fc2a091130b521bd42df868b145e026c078817f232644e2517c04100364a940f08201145e4eec0bf4b618af64f4241fc64f107d02f688e803d107a00a4a20902b18da19a40378657017a117c3298b6116ea13c42808b650ac22d9a32bc03d00de447432b95031c462eb637c8e0d1f42069a32bd503005251043978c6d007a1cbc334806f2a5e36fc6fa8e1b0afe40b432b8bc916ea2eb42b08f69177e13cc4fe49099b7e36a40a78d9a9207145c252931b0aea161c31b8bfd0e4d23ce0758afe915b240448484f11205203e01e8ecb1fa2203c7cf8fc081c33d9c819891b125623cc44880e1115940ce819892309fe223a819c4f309e2226a816cdf50866388a739ce731fdd00060c784932a9e48d4000882ca053182495450118af645827edc3b30772267a644cee907aa3b7a5e1cf37007240ca5ccc015001e03425c3d32b19b52e0697b8c11175516b68ee82cd264e4f3c2d6936496fb010488e92c5008a02ca4e2cee5029e3a32283cb7d278a2e1a282cb810a0a2e6428489c68a0b141428389fc905f23f45e04423884616344178fcf191257e2417c03d0b1b108c6a9944f1aee16344178d6d16f618742e885c315a6362c3618865178e2cf483f8d370b722f0a432cd8b1aee4cec2bc8d2715ea361a2c6c82f1ada16346c384231aa6513c26c8d7708762dec30e85d10b86191c43292748b1b20bc6b684231aa635dc5bd861d0b1a162ca278d8b0c9248942e885c30d86271476e8b97094e2f6a4e2cd271aee33e408d80ff13f2129c4e24de190f221d4184484b96f64d648eb819d0b3a0924960482f8846354c9248d4526720ae46f08d87105e212c3ea94d7284e4c8466f4de19aee51a424d8d76905f108c6a98d7726720ae44ff882f1b15320e26c855324d12e2e2538b8a970b)) (q (ReplayFast.packedGroup 6 0x1cf60d087fd2a3241bc0468275179900866678021005e485c69347358a460684a5946efa89a18142e74021999e1cd43778d270162349c39a8d191a461bbc0158ce9004215940498d1b03ba0a349b0886f1a3e00dc1c4945880571c3c01583b7055e01fa39ac5650dde1cd4a1b8ccf1a4600d43778d1b1a3e0e249908d1d1a4e34944538d2d08be31b42178b588e6b4fb466746ef8c121bbc69492a91a4d1bbe2a486e7a25a143616a9259011a005c024850d26c6069a1d1c727034a0e8a365c9371232129c4a446ad802e462c70182b280df00f403746a9a6be00f46bc46a58cba0c2232bc23f1079174e2e98b3b0af208fc7ee424ba26e2cf401a849b15ea10ec9a2912123ba092ca7395eb0d7630d460d8c2d0af224f436184d9094e2eca125c25904960b3432e8b688c3f11940248017006a014c051861f2752047c1bf82188c3f028c2328035226e2bd49a291dd00a6187c253865d0cae12d422d81d903ae14cc09b81230a51116e00b8c4308b609648c583e923e9187e0518465002e44dc59e8035268a2bd4890849b23ba014c257933d1e4e048c2e485cf1daa19041668b830c3e1764621952704b2086230fd1370c3e20f232bc4650982005c2528035226e2bd424d84af00f219748a3818b0322195c352814d03b2310caf58c3518364ff461646a5812643d450746578c0a30146d2916d0c3f012401b8017002a44dc59e803515ea126c21d860523ba173c30384a3268a040400e80a309320b7411f805f0f2e1e5403188150c3e2bbc26085c90cae12bc03c914706c2064462181d9029a283c0498da7252236ba32bc4c1002e005489b934515ea448430386090946477402984a70c820214a658b830cae24f462182588caf073c0a68a0f0bb2024c6d9461f88ca12fc95d92912565118e24d804d006a118c8e045f5a51220f22e5c1732a61171e0ba85930cc62f4449992f1089e146c2a287f903a915160ba911103b24224aaa939087430e849348e5d047a33ca1d0c3a119f5138661a8c2d18364dbc5f544bd81fe0c8475789a50baa269a25cce491e36347477a8f11049e040447b4417a7e61352202c42522410fce7898d4f1fa2103c7e043eba1aa022a1e9d3230e5a0e8e212808c874308f473243558bea1b2ca99431197e601240d382db01190bae2118d88858f159c8e542ab92fe25dc30f897885172a7c39a8a9c84a70edc1a18baa80bb007c01d842d22ea0172002c2890009080e36d8c9d0efd045636d8b8281b71a9c92240bd8d3a329c957405b85165032013c027043a036c059950300b600a460f803d1bea036c05980bd004a0aac1298e0e81b702f402d8027043a06a406d81151b36374c01e8df5008249640458de50572096a08ac029087e009484e92f302ca17245be952a81b7009c10e93ed00b610fc05e80251b36386c61180db1c3e15ec70e86ad0992133c707915b09b249b441a8da881b7016c611843f004a51d470e40bd80b60094013821d0e1e134470e405b80b6336a04dc255294e19a44bc405b804e0874a818d7680a3105c5984027804e026c6998bf717ea35dc1d591fd00a2016c7598cda80b7009c1d58d7717ea2fdc04d8d3300a247f401a805b08ea16ec8ea84a501d602f46a78653277a013406d8d791aea44b46a090111a19036e30381a909be287c2479193227e046c31489ba817b009c04d8d332642336a02dd22923fa13248b684650b8e4ef2028c09b004e34cc02893210b9501460138d4f085a35ec04d8d33006a35dc8fe8bf717ea0a54325805108ea19942da85bb23aa016c3f288430c361ba4375853f0cae35f202dcd4f1af6192c14a94ff05d6350415c8d7b19264ce42e88d671ad101460138d4f1af6192c14a842d013634cc6bb81a90982134489f8cf502aa01445a28d4100b61f94a7f405b85761f54918805a80a3336c013c09b004a00f408a8203296e009c02880db23fa134412984c909a206a46cd8c231c36055470782ab28ea456c93680bc8557194c70d8c23035219947108e8f1bca2c8457f8e1f0e5e16843e2425380821ab4a19849d08c507eea508caa81b707ec028c027007a00940d4909325ba42748bf85390a7a4eec15080510556036c8978253101d0aae84e8539296e4ecc7054253807a06a433280db225e1f44021857f1451080e01e83ab0406374c15793ba8407374c01e909325ba51549158e5f1d723ddc7ba863915fd045604d8f73022a01040128e1d213a422c05f80c7233907ee01e8df4822b010408a92590165045604d8f731c3a009ca5b8041007a00941d581a923c6060c790908b07e602cc09185c90b36457c5a190ad074607ec961873d11e24b54812409b875607b408a8d77007a026c157908b1c3904560f683ab0352080c012803d022a424c96e909d004614f403f83f304a648ac1574253875607b40128a2d03520f240208253283e107463f4253874204f4137801a822b0094268803d03da0eac15b83ab03da0094516803d022a0eac0d48d9b1bea386c1908ba9085a2354576420399b6080c1d581ed04a60abc0d482971aea4c5c08d8cf51d4a2ea2129c2031a9e094c9ce864b205235ea129c1a90406336c0178d4f085a35d45fb8bf503da0eac8499217227e046c67a8ea51a1a0c84129899f13521e8422f87790eea1f2c4d189ab292e140459089a084072e1c1014145858a) (q (ReplayFast.packedGroup 6 0x15cc60382b7043a145c2c791292a520ed482b935d02ba027c82a83c68b03042c0cc83cd016615cc28b819b0b1e54a422a92c50fd915ce0858425079a02cc28b819b0adf0f340cc8fb505b651ea212c58f03320f3408580b322521c6428b8171271651ec16292c509d21a14ab2421383320f3408580b3225605c403281750df2113c9c8941d00ce519420384012a4a21a20c9d06506c105c608581990b1e0f3498d80b2821706642c7938b258a51ec0858f83084a084c2b9410b8b1e066496295291f6a110c0ea939901f651ec985803715d601941e692730216064c2b9858109561c24257864509220ae40b882b9164e0bac6ca805f0f3a20cc3138e2e82e305c42b7471f952e2b547b28a848adf0bac7498eef00be1e5c3ce87c91066189c7ef8f81200a208c74e43ad951a29ec1d68a9c83274c2c00792c527160194a3284e90e8211d2032c1990b1e54a40c9856f27163ed496286e52732110c0ea82130336442403242138a3e13a2032d30b002e003c00a947b258a06647da8aeb079a0b6cac4810b00ca44d41ba82132a960a7c3fe81868adf064c2b781990b1e54a401a8589225247f438c938b081712cc078886306a601242054589879a02ca2b7c1930332163c1e69273006a54a40598517225247f423a84a50e3216ec96f860f09be48fc64a41938332163ca94931b0ade148428f819315ee01e42578cb2832716040c9930a8b03163c0cc931b079a2b4c05941938332163c2b9871f032643b41e69529263615bc290851f0b0251ec024804b002e003c16d858904fe51f418b920928fd162614f80b3095e01e43b1939903aa031c0c345818096003c1e6932100fe51ec15082da879b49cc0cc930b001e0134024883725be218c3d385810f9a162484c92732616003c02692f7270220dc96f85c92bd63c9c024886328f606644c987e1079a43b483886ab0d5e47d22c0c7cd106e16024c9c7cd213a07240e5930b009a49cc00792f7270220dc96f85892132172403f95eb275e1284238820f04120e120e0c379087207023e6c7cd106f468c57a47cd8b1238723d3c58f25f91b9634484e88b1343ec2c4851726160124026819909d2218c3398ee7224a14fa314d0ad17361c122f3c2b107fd085ea4882168b034f6c659441580f218a4372915a87bb10541ee85e7225a1d32061c54b018620dc2c047299b4205546e443a780a6016c07e81031d35016e72c8f428007264c75089a11b1e410408080031e9a40d44d1883d074e3e141b69023049e412c43687290cba0b344cf4003934620f41d38f851342363c11e89931d42007407e89a5090205541908e3526563ecc02d87cd0f9e1e9c3ce95b50006001c260913300bd269671a81a9134620f481a8253a6c2094a4d1c3a71f0a26846c7823d13263a8416e8255134651247a649a39c6a427c82343a7a06a0e9c4d1899308c5268e8209023074e412c4d08d8f13262f4c75043a7a08e40d41d3865d1c6a264c75089a11b1e4104080817327da3d3408d8fbc874f40d499e8f4d1346181c30483a71de622bc71a43a79f66264c75089a11b1e40d499e8f4d01fa049471a93ed023612041d393109347264c750926d1de6053c4d187b5244246dc0c5838722ae3ecc1c48e3527da12024d1d26d1de6129428d851913263a844d08d8f01fa00746638cc50f4a32942608af6934340d466395f89327264c71a499f947e18fa4c9d093208d1ca65bd93450cba0b3430386050e52173c320493f89464d640c88015011a052c20e94ca85170a2c3a7874315d12466251939317fa15d2479c027035223cc026849b10a24f64a348fba91e7344447989191a2e343c2bf8027035216146ff8ce7023603fc05e927e91e724fc6888ccd1a26424c479493f804e342c48c8d171a1e15fc361893f0cba318c68a85c30aa6344c6888585017a2f1a49fcd0b004e343c48c8d170d8619445bd8d11264a344c21d84d913262efc1668de09233246449f8d07264233324c9cd0b1a2a17444a4c647101924fe013891905ba333489a8d0511fe342c68888a71a1e3a3c68a4933876e2eaa48ccd111a06009c0d495730b22341c12a823b199a43fc84984af1a1e229c6318d0b19ce046c68a89038b8603fc4bb48f391e6341c684842d004e343c67380ff0af606a408d909d030643fc21d8d0b09b2276c4da859108bd23ce84e817d1a2123c697688eb999a053c66548e599e63e7c67348d5831e39ca41fcd0910aa356c7cf8d5e901f35546838d4d2b5e327a404d00b19ad1fe609191d88aa71c2c2a947c5a3a2148c2b4941a8f5b16442e384ae8eeb170c49f476d8ffa3f9c19f4757834a52923aac1690e99154e26c855324ed1b2e2b38e788043349c6918ccf004205e68cf84aa8043348c0108d2b025634a42488179095e470c2bb8d2d11fa1c2c32486ca82f3333c0958d29004234ac69190ff1a42318c21d88e31a4904ae667909d025646e469380211a5604ac9958d1d1a46347c89a8d1902f233a412a832121fe494464985d11a42170c11d8a768257053439e8565004234ac68d875503161d5c68f83890eda05e4674809302561ee483989cf101234749908d188edb159468f8389029a00846958d23030604bc1db87b922e234723abc17d1a4d1d56691873d004202340448fb5001e01fc39f82db084a4fdc693473f85e60edc15493250305) (ReplayFast.packedGroup 6 0x33846728cd90e16170c9e391a080db164c0f7865d0a0a10946b88d911b1a512c63684eb00d9141e0168cda8a0b00b4ab98cda83df00b466d84252ae62dec2828d811b1e0db41da8d6f1b1a174432886c30b862f6c866887920fe2cf45a88ad917aa07bc69c450596f64cf4ab98425005a0db421d83b511fa1744282887910ea1a743678ca7167a31b418583090696003c16286171c1a0ad2282c5051ad635cc8be8d708a0b14146c188b31b2114165ef89491b090ed6257836d05ba1c445bd9573059a21bc906808d001e0ed225ec70b10a24ce40c582b90aae213c4ff4485858a02340d09247001e492432f80790eae01942c2908f1bfe45ac8de92af08ea05fc3398a5b05362db2212c0650256009c3ab84bd005a2fa428295730b0a145c954939f0eda3ab421282c5248e45940078485022e4abc52d8acf259a11d2212c4bd00ca04ac2128026875315341d4442586da1092282c2eb097b019409580270a0a4f3c25e450580ca04ac013865d264a16b46c544bd96f61974166808d0e5e12bc1e6c55d07991096175841daae64c942c2865d02150f3637784a4878f00b466e8cd9221e49da190d3830f2109ee36d907484a3141ca1f850480a31d340cf841d011900b612882eb04a235dc01680510cba354a028c2511aee08b48ee908b005e01f40168711095a12bca22849104f611941909321076e0aa4436886f24a22e0479385c900a235fc0c58a6f037e00dc024859d0b9e008408d844119f212f46989235285909ee13d8321805a09446a9427b84a235dca2291dd005e11d486584af045a422c03e802d26420edc15482cd10da49444988b8100a235fc320944d14de4b3c0df87650ebe008408d8cf901fe275c7ed942706422672128c02d0e2200bc84f8021004e43fc128957316f609ec32e82cd10da12bc90683b5a89a2dfc865847484f7427c010802704a24c84995802f00fa09ec257827d8a7214bc62584a484f7427c010802704fa0944ab993af005e01f40be909326423a9490b932b286e00b4028811b21fe422c32284a705fe042c21d827b08ea1ad42da8d351b0a043467b427b8a7a0f22128d09f0042009c13e84912126046c017807d02fa485c87f802d1aa23534677880f01fe161499285f5114e318c6ab85c3112d084e29686db2b3105ce28887da80a317f464f402d805a014484f8d7680a300b40289137042605cc9f5913527da05646bf94370e0634446c588651a8a35841c486eb085e2d740e58b5a842700b402882dd27010146016821300a244d469d909f0b19014601682dd274e00b40b982ea805b00b4028870f27e635fc01088f3004e0b741758d611d0210b4a1b8d450712094432c91a3095a361c24895af1f7d09466b0845f0e06362c3758b5a80a300b40108027023601446bf825127d644d40c1873d1b0e33e407f83b5087609ec6b643b585ba23fa128c02d042634da028c02d04264fb469b402d8042009c16e909302360144453825127d64254a048027114e094489a93ed27d6059ca1b900911e60f1c016909521260ed413e43c79a8636146af91fd0dd60e24af68b5a876b23cc01388a72012053424d83b501fe33b467888e519fe0e2453a857f16a90ed601388a7167a05344d689bd076a161429c853b107e11d44df820f1fb50ed601388a7095e26dc03c85010afe26cc60088a884a30b7412840518042009c84982dd005e427413e849b242e05340be88f3076a44d4a1b8051006e0fac04593d917e64b142c2843506ba0d245fc948e80a30084013849b02360b740288cfd1b0635c46b28d490ca603fc7cf8389085a36344d689b10b0a10d422f8763078d01462488021004e126c08d82dd079a33cc3ef8d5b1a7e03fc1c4842d057626b40288998879b193c01385c32342205c40e87b310663dac6768fef0c46351c3848585086a0f1e5fc916a876b0084017921711e642740be814d004e09f424d908b2126046c10982dd1a6a2fb469d8d3117de33ac0588d2f01fe170c7cf8c93085a34e42e885170b0a4c9459089b9166a14fa13dc4d91121084e13d821304fb427c8cf80210956009a13dc2dd03da09541099093213e00bc84580b10042032c6499219004e3a9424d85d1023609ec6798cfd047652ea13dc021004e126c16e81ed04aa09ec9758d651ab6240c6af427b85ba07b412a8321047622e2128cf15016108b616a92590c1248647f9421385ba3bb40f682551afe0bac10980211aee422c90c802b023653dc67c421383da0b749c082ea816f128c13d827d002e0e1c05b419b847a08fc77a4199847a08fc7ab41718e3619648a2908d0c821814078822c8217145c756843517f2042a08bc517222646f42598ff6821713a48b583570e4d0196085806515e9042e0858065079a49cc2c4851721f6129436f872706ae519c007804d10c64b7a085c3cd022e02ca032c58f021601e4257819b021601949548cb280cb0194085868906a6163c0cc90ed04da368a032c10b0e2201e4032858f02e212bc1498c648337042c38882dd069e15ba0b8c10b00ca49cc2c783cd068a0d4438882dd04a201e42578cbb17ea319411c864b14c1042e03281990b1e54a41e6810b02e202cc3d485172256066c21282130ae60adc6038581076a50441e38c75075e05bc51643c781da0dd43f643b58b0201940858199079a02cc89584250426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33742bc8a1b15ee0ac2098c0c9005a05ec665800100da33540188ce1004210cc0988ccd1fde063c3e587bd036d04c6010802d00da33546698289050a38340b48cdd02364a544a983f112b10326016817b199601b466a800119a60a240188ce10566335c1e38ce50dd610bc21280c9290e008422f857d02aa454c581853b15f903260168cd7199601b466a8ccd1012024c1c48131230a03221e3c425005a0f1c6668cd7000201b4159817b1996334c66a82890062338428382850b22521c45580210dea10b41f2857b19b90f96142806d161e2bf48d390d1131602a457843c7805a335c000806d056605ec6658cd519a60a24283812501260e240a981310f7241cc75a8ce30cb228945088187267a05fa0bdc2850a0e32840008285241605ec018802d19c2337466c84d900da3354669828905620954593874109ca29620bdc02d19be0004669817b19c60a14905803117d22fac8fe85bb08764be20bdc02d00da33540188ce10a0e0a1465083c6800300b40008cde825b0b5492c850d011a005c0249355297903fe35b869f0d9a0d148b140f597ce0f94701400181fe03d42838285006201b40168beb17d2338466a8ccd1996328401990f719b2337426c8653025a03640bd8cd1164e09549808001157e00842538544825b00b407a8ccb21ee12442838cdd050a328466c80ff199a00c46708be917d601b466b95af0042164c99e954910ba10ec74082550cc61d9c593908481ff03d42838285006200b428e916517d62fa4665920b1942026488f919704f64b3c25f40f581ea04b428e9165005a3264142806d005a2fac66a80ff263904b607a8507006201b40168ce119aa4c741498cd129b2122466e8ce3025a33643da881924ed03fe70691fb26a503d607a850706da028ca43811b005a33740188ce117d22fac936860d0a3a4594010828500da336421d924b26f203fc8b182b70df6383207ac507050a00c4036802d17d62fa4175912d0a32146c57b80f50916164c99e8e810876095466e8b270a8b1514842448b805a33340188ce10146008447588d519b903d689682d5272e013424d88690026122c8a780f5083e380a175c02d199a01b466a803119c2141c1428ce30c9604b43dc87b50f662114419882d05d64e849cb849b25f616d401a937f229e1704903861b09ae008431286230dd2155431c82b90e1215dc67288690efe03d452442eb903200b46718cd9006200b4670927719b904b60168ce3199a024c0188ce10146141c0368fef00424cf47048cdd19b2171c634880905724f7c09640ff89b203fc4c44285805a33740168cdb05d61624010914f050a126c66c4285806200b46708cdb05d6521c99e828519c62fa45f5856f00da11dc26c943f09a2133c26485c7078e318c2e1880919a628e48b1858f8a6612922c4c031005a33842bd81a9050a0bac66d8be900da13442648ccb252a046c2c48cd909364dfc26b84e7106a0d2c1ad8ccd1ffa147493694ed04ea302a2c4c2eb005a336c1428ce30062338423b84d9287e276c2c88ce511fa1c2c4f242eb850a0baa117d4eb26b2064411794d28adf01b40168cd488fb3f945b891d888c70a0c4828dca883f107c0a081a6850b00b466f802d006233845f48beb16fe45b4454917309a2181466e84a50a6204ac6728ca70af21b0c51e88f1101200849a295eb2242111c59d412b805a439c66d4031805a0194095802717d2337c2c28031276600c4032812b004e00b466f8585255e33742b78ce51bfe1a742bf86c302364a544f6403180ca04ac013802d19be2fa45f582850062118c95786db17f22bda231c02d19be1344016803119a60a14671806d19aa0194095802708c633747478cd884e719bcacb4031805a2fa466f8beb164200b495a828517d22fac0188af7005a337c032812b004e16140368663017a145c7568ce5050a3354671864b09be33745778bcf19b100c601680650256009c66f92af0dd246f495a828500da3354671864b2552145c5f48beb0df21bd498e916304e616241388cdd0b1a05fc01892ad24c233648df847d102e210c909920a8b1b06849dc4589805a01b466a80650256009c66f92af0df2335c216931d11ae00b40368cd500ca04ac0138cdf255e1be466b842d263a1ba48de814d0ede1dac03b8b11165a140466e4285805a01b466a8ce319be145c032812b004e33441498b2704aa16e41428cd322ca16242c692af0df24b3415b8a5c8b1b00b466f8be917d62c822c4c02d19be145c032812b004e01b466a8ce319a20a14669916504aa2c9c149864b255216145f48ce51d5a198c219811714c2502454c447d89ae13a4078847d17f200dc8f94581823615ce2c292af07f60eba2b7c0650256229c0134557a552161499281a10ffa0cfc7da808d04ea3ada282c49b28d112f632e83b4879b3f545bd865d059a12bc1e6808c8927491c00b82c5011a1294acd884680db01b4212c02d19bd07be00b8b9902c204d470182b480db01b428281ef057210940168ce119ca33746348579097a33620f7c06d059a00b4671406d8a0a07bc212806d0042009c32e808b2672003c02485571ae236446c6857d289613ac26c84930d8631b45d9955b1711155e0368021084a141499c802d19c2339466c857d0aa63372036c50503de1914212802d2672141c045914f001e00dc024849100da) (ReplayFast.packedGroup 6 0x1b74a364339807a2dec09c8191033a12bc2ce853900320054986854d24da12b4233807d08ca273429b836d194e0b2c395800126a6183c33c8361088a4e1c2ec813d874e0f1a00cc139032212bc2ce926d095a119c00c813d04ee006a00cc19d05962dec09c8191095e1674936924709be022c28e8539095a119c23289cd0a6e0db42e88ca70e56052400c8339069a01f45bd83ed019254e462182f109da0f3c6e743ed807a00042408729074e0fb219ccca7088a4e1c2008339127914162ea85e913f5108e2e18f2c85970b2c0cf808c883b141420e40bd80ca3a2c7288d9d031a16149549325273e548c00080bd1d32108c990932b05fa3984ae6823d2ae1108e00084910c8a3a2c73b823f000a39ac89a8c411cc239fc149805d06da3a1a05ece8b1b3a063499285850a2e30f461f80650cb218cc8b78e9b017a253459a908a87e3192c72b418d86da06320fcc1df27d506360c6901707b600040c68423207608b4032803b07e23cf474a8fad01fa07e2211c42307160fc60c6909d03563dea17ec4af05ee0bf49d2438d9c8638e41c58e3c810301f4619808083bf01940ef4221859a1a920d5c0650356077e39e8f50835701940c0813907e106361ed804482f7246c284892a812f129c04b8bf109de248a04bc4f109ee2472022c425008a023403280970112003c03f807d03060a8c9f6817b0442000442882b91d263a247368e6325d2535a0bdc22100ca025c2128001008a023415c8089001e01fc03e81830e7e06949f682a307de0fd41fd8037023600740bd85231d9e024c1c68f8a82f73aec4288f6f18d63d5424a887f113a221c445817b031a077c0d54523800208e464d422180ca025c2128001008a214404682b90112003c03f807d03061cfc0d293ed054600dc2b2822100ca3bfc7858093003a0e360ee838d29ad08867268e491c8e391424a8239003e1f4ca6b41a582060692022c001008a040c03281a58202394a022c425213a0694032811b0002109496280970a92060c9f68bab0a0a422c8dc83fb07ea0fbc02284af04aa148c5a0874109d21ad49d7869f240e1cbc8d1875d0d9a0d2416d82210a8a08fc4b9854f89de25c22a2c0011fbe3f141c58f5c844327644b789d1133608fc11086210e29148e25792c510c6148c2b4862b10521292291c5c900f215b428f84d50d420e143bf92bf23ba198a022c09700ca060c212908b07de0fec8dc850517564fb408d92c50b16158c2ae84a50a0e3c9c41491dd0b9e011490d80850ff6129c3204507a1164d6c5a084a7238a4ebc1738b4889bf2dec3d7860f0cf21a1c42942e79132222c1738880897f0ea41ff448b847e2202212c065097e122c22e8424897f0f6c08d448b80ca025c8534489847e36e222ec1030202364a04bc139009e1cf404b442580020f6e24f83da87e3013c04b43ed807a4a2a1edc0291d7d045e29184a5034241f42ba89190b163f9ca56409780ca1ff48dd94e529f1013e027809720b60f6c16c82d5022e3c8439a81390a46068403284a50c5a2464078884902960fb41ee874d20a20f8c08d83f111062274445874511310fc616b800087b7025c16c82d5009e3c8400087350272148c0d08065094a4604316891901e221240a583ed07ba1d34828816507c60f0c08d92c509d219cc36485d9074e220a1ded2c509d10dbe081931e85af040c94c41178a4625040d0858527ee4aa4a28907d2296460430294af0eaa045a027c523009e44b43fe91bb02d2014204bc1a10119013e1f88f2100ca148c8a181a1009e023c43480490942218c9ad404f8a4604e41f884a524ae3c84acf8097009e0a0c93c816506de087204bc49126122e7a027c2b907e23c8400081a1262604e4032804f1e663c4c9648e4e809f04e41f88f2103424c4c89f804f0ca63f3a027c0650a460fc48c0833f0b461294316959f05ae0b6479081a12626046c5099257228644544a08991138e025c250934b09be013c8ae943107b60ef21f8c139034201940468df51b7e386c15c82d51f4e009c329823f093249ac8bd43ed87ce50ba09cc03d291201341f684a102725224024804d00ca0fb429180b32286218ca4643ed8342023416282cd29120124291801502960134252854d27262fe427443c79c3237741278e3682731ff48dd8139078d0f9672780391d210f1e42481690342148c0a5808d058a0142175c68117f10a1699c818b05721f6a117c45d01ad06de971852c823b164c08d875b2af22dfc1a98345023905ee049801d00761e1c8f34175a64a161428b90e7163d04c6926854e8227044c4fa812b93e617744fb4113928614242798bb8819344842ec40ab8a9a4532053c23f238e1e643bd406da7b2291a016c22f25c206440ab81132bd5008670681690de6473404f92cf0e0d0006000850700da00b466a8cd3051205ec66580c90042339466f859123a604ac175403183222bca010c02d19be0324016817b199601b466a800119a60a241428131029a00c401088eb0866383466e811b252a029c4c1898707da02ac4c040a787e20fdc0534031850a141c098814d18f200b40188ce10b26150466e85190af200b466e85070b2601b466a800119a60a240188ce117d22fac1428e0915ee336421d82b1162d04c628380c9005a01b466a800119a60a240188ce117d22fac14281310b2605d463c85410a32)) (q (ReplayFast.packedGroup 6 0x12bc2cb808b05720c7c08d811324ce113418583ab248e2dec2e895730e5e1294ae6882908ea00440a483df03fa25444af85ed12b50c7e0008103077d07f601e811b00020b740fe831f077f040472b8e5518d2393218fc31f067b27e44bc85db13e90c7e18f833d10221fc41dd89a7188e27421ddc5d50bc225d218fcf1d137107f6081939b1131044e00c844d0686491c045808906da2dec2e8865f095e165c09c843b2ae600fc165803d21de0bbc0fe83fd083e129426f8277270e45dca3780010de21da437b860f0d0a16a426a81a31726040c0898613113107f69238089007e0b2c5bd803d06e6137c12b84a5006a07f409f801a84271f0c1e583d1077e2ce200cc13900320b340468191016b197425e8212803300f400080190c8a02d418f81912bde023415c83bb2086406c1e3c49728f10eeeaf79203027200f400083959c4e38449b78e28863f02d418f8019027200fc16e8395009a214499c924905f20bcc1f084e7091e4d34acf8671094a491409b841f08060eec5924395863e02d481e8b7b0ba204e418f859d016a0e5479f903f2032280c2654395863e02d480b803d000202d418f936f207504f66568cbf26de330205ac31f00320b2c09c872b072a0db409e866d0cee1bf405a8cc3087600f40008487078d02d60c8808d05f21adc05a413d827a00fc5bd801900f20b2c1b08139072a0c7c395932b058a491c046800f002e06447ce93630b3a1c0c63683ed0a1204d413c82ff1676280c2bc8f448a1301e48b2866a87db21cc0c485ea827b00fc5bd801900f20b2c1b0813906da10ec1ca831f0e5600f400083ed0af2121c1e3935908a2003c28484a7027a555c38180b520fe11c209ec2cb007a000409c872b00320c7c1ca836d08760fb424383c703224d6400a857908a2142409e8527094e0234179800f06ea07240a1955d29522e0c2374509832200c40eb870321122cea1e3cf47078e3cb2243c579007a00040d481030b3a126436183a72b861c2c80f43ed96f60db42e88395063e04e401e800107da16747a281030afe407482286c30b86112e5af89e887db04e418f92031c590e561b6839487c3528403c86730d021a143079264872b04e4001831f00322dec01e80010ba210ec82483950352040c2bd859d07c20edc1a193212656046c381848100a227bc4d7908b24a20bfc7ed4395872a38649018f30872b000c7a48191011a0ae4634431f803204e401f8b7b25ba49b49da831f072a11141f68e36888b013492485a5091d0fb609c800325ba521c21d83e19c32372426c85c324ea129c5274395863e00645bd926d276a4b7416581390e5600f41ca43c78e16125426c8b8b2b010e561b694870002126436183c707c238cc70b8395074d0f86361800109320db4a4383390e16154c6de8103079e129c645811b13e10f3e87b811b13950ce670a92110b860ce46ec43c78d8600042bb85790afe322c7a58f2f023639541c585c302023c0459e89fa874f00ec28a439581f6219c72b4339967a2e5c2538bc6863f04e400c836d290e4b749368b7b276a38ac01e80011c52056c79f9019092e170c18f89111d2e129c645415b86da4dbc708403f80920674044401985ba1c4400c8089002a003c257803f02b61c1c29c847482b700fc00c808d058a02242578017001e00545bd88510ba20b2c09c872b0b3a11d4653813d0946149c2d98b830672050ca75815b0396072454d85c90d5e49041c282ef23d90ce600c8089095e00fc00782cb02722dec42885d10b3a11d400a808d058a04f42938b83194e012401e813b2aba112caab93a9080e0bbc49e413d82961534a65403f8032022400a808d058a00fc83f84af059604e439584ad094a49b429384650b3a480c09e814329d6056c0e58703019230d494d926f056a47da09ec139003202242578015011a0b1401f926d0b3a480c428803d094a41fc16580012aba112caab80fb067219c42dd924502790ce600c8089002a0234162803f094a0b2caae8139095e49b42ce8339072a121c33685be867304e400c8089095e005404682c5007e49b42ce84a505965574225955701f6480c292907f0092214401e8001023e0d349c3827b027b03241e3403f894616a49b4814a803304e4165819d0322006409e833924da12bc01f81350a762bbc1e78163074d0f3e1628ace874f00f408d85a920fe2dec9da872b0002183c33b958d07da0e9c19dc33b13fa25e42f289f886770cec4bb85dd12f50cee2f085f713f500fe9368c792afe2bbc2d487f5007e183a19cc191067104f60c88139027a0cec0c8813916f600f4042946d095e167493692b704e20f8219dd24707c2084a09ec0190322067416581390e562dec01e811b027a0ce493692dd276a0cec00783cf08ea31b4ae685a90c164b3433685d906c20de41f6ca3714810cee9369247067609cc36443cf807a00041d3804d078d0cee96e926d0596022c92384df05de0bc415a838507ee383219cc139042504f601e81910032067409c8b7b28da021409e82138b3a12ba09ec03d16f651b416282cb02721cac93692dd095e4ed426f82730d92084c0b4844518f2183c34284e7091e1ce401e813d0001084e93682730d9257340288213067647b41bc893c8033064409c8b7b007a12b4257846508ce167429c89cd24da006400a8017010a4c3419c805104e2) (ReplayFast.packedGroup 6 0xedc99082d71d263fb47bd407180160064ab9836d202d004600c865f2856002cab98f3c8017006432f9573027200f400082dd0e2212bc2cb8011059a477c90680f7001601c40058011007e006432f84ad095e165c166813305ba1c4490680f716f6110418382cb044210e40708237011a062c437803723be15dc2489573027200f4000810302862e3c3ca881524d23dfc00c865f095a1244008886f006e00f400081392ae612bc2bb91df059a02340c582dd0e22483407b803f16f6110411082370b2e04cc18382cb08720384005810302862e3c3ca881524d200747f68fae8287050c91b8e648287007c02f8795102a49a47f68e6e8017004401f80190cbe12b42578597059a04cc16e8711241a03dc5bd8441060e0b2c110843901c221bc01b91df09220db401e80010286040c0058e5d04ee399a005c03d00020064ab9836d0cbe12b424884af0b2e00448ef886f006e0b3416e8711241a03dc01f813316f6110418382cb044210e40708143020608dc00e805f0f2e1f2403182831ede00f40008103061e4a7c2dc834300163e3a0a1cef91e0a393400f81011fd90386166808d10de0edc0f740719e163d1477f929f20c64a42008c0192ae60db4008801700e2053484e8143001e038401e8e130002375c1c58e2e81c300fc5bd82dd0e220b2c1b080192ae6197c2578597029a42740708139270e49ecac68873029255d47db41498a4a149c1e9929b241241643be414396f6006432f8071029a42741b685d1027210ec61885af129230b2070cc29088101c600c865f095e165c1b682dd0e2200fc5bd803d000201c4081810102920384604844081c3006432f84af0b2e01c401e8001020655cc62c836d0032197c2578597007a000408181010292004416e8711007e0b2c5bd8361028603820a4c03d00020edc9908148828703ec00c865f095e165c1b6803d00024e1c0a181499cae39141c58e4c8287003c00a816126ad03860088015002e00f4000810301c2006432f84af0b2e0db416e8711027200fc165805101f20ae40428143063e052c18585250a4e0ad49048ea881f30c24183958d0569038600c865f095e165c16e87112ae604e401f82cb16f64cac16284931f3a0e7c25183d3181211041b08309060e0e04138877d029218a40c440718022005c1b68b7b0ba2006432f84af0b2e00fc01e80f904ae43bc03882c504f20234183813508521dc422989530c2a258a038cb7b007e006432f82dd0e2212bc1b685d101f2095c00882cb03d61134183808500e21adc1c0819280e304e400880150032197c07c81eb089a0c1c042829b095e165c01e803f16f60db42e8825721de0384038429b87a64934370814a81c3058400c844d0756004400a836d0cbe04e421d957316560fe41f3814b0a4a4e3c07040718032197c07c84af0b2e00f401f8b7b06da1744038825683d7006432f84af0b2e00f401f8b7b05ba1c441b685d101f2422c12b90ef002201440a1808d060e10a422087770cee19e430784a5026e114c4ae85dd12c1050e00c865f095e165c01e803f21de003c00a95730272021417a814b0286149c0c483d30c5207aa12bc03d06161ddc1bd833a81f3004400b801506da2dec2e880190cbe12bc2cb9573027200fc16580f926560b14249829b073e04cc251827107a605240c4862904ae0c243bb833a84af003c00a8e7903d71c043be40f9802200dc1b68b7b0ba2006432f84af0b2e15dc2568491027210ec16e87112ae600fc165803d01f2023409981eb0612095c1b0958d07020dac1a1909d126204dc3be84a50dbe0f4a1b5c00106d60cf40fe8dd886d70c3c000433d89b20e9c4ef85dd13b90c3e6e88de304ef007c7f64257807a0d3473e82a504ad07ae2e8844d0eee39e419d4133807a0dec877830881f3004400a836d16f6174400c865f095e165c09c82dd0e2200fc165803d010a0bbc17880f9024a052c29285270266046c09080c7076e05841a68af7056904ce44088990bc2225a092c3e300a103e60a1924d28621df47b083610706257c4ae85e112a100461b68b7b0ba2006432f84af0b2e0b7438895730272049401e80010116491c15c801100a203e4990927b02660bc473e81eb05de046c18f88730312255c4af896312a22564204836b0766200418741eb806a02648bb88132a86081c100920b121a031c08981031b8504ce99080890032197c25782dd0e2255cc09c8c29109503e6008808b0572491c1b68b7b0ba2006432f84af0b2e0b743889573027200fc01e8133056a03e48bb81eb0cf219c433f914908820f4c18589d50ef903e608d831f01f104ce044909d005e04dc099801b1aba129207cc2b510e606244a9895d128e170c07c401181160ae4044818b248e0db45bd85d10032197c25785970aee12b42488139087655cc01f82cb007a00041a18011029a058409b811b063e129413984df10524e1cae68113046e0bbc4ea81a30db22e4a0fed2111c65044e19e83bb12ee17b44f940118032022c15c836d16f6174432f84af0b2e04e401e811300221da40fe811b063e0cea0fec0190cbe044c00884af0ed2499c923836d16f617448bb90391279004600c844d0112197c257859705ba1c4409c803f05962dec7b0836106c607f4252801107b209dc8bb41fd807e149c20f83d308020ddc3be4011807a04e41b680190cbe))) (q (q (ReplayFast.packedGroup 6 0x445c9db821d265600f4000909900ef3e947b9878b1d19011e995800b008e01dc9908131008e4cac00580e10502422c154821d25560f540a341339eee0f547b640e1808e038416e8711001600f4166886d026621ba0a3cf291f363b7c5b58f6c8263011c07082dd0e22002c01e813102be0b34436886f060a04ce8ee807b00920d8452490a5061104c6995800b00ef4c840178f62808f002c023821d26c2494c5d54047a642011c995800b00ee04c477d8f531eee3ae414783d502a23db4428933903160ae43ed8e5f21263dca098d32b026204cc09cc13905020a5c01e800103ba0e2413387d70f4a367c0a383d51d22424c81741479d0a424c807413980163222098c2972656002c01e800126720ae40988ee902723ea2098c13108524ce4005932b0eae0eac857803d0002191c2dc823d21160bbc0598ad1066a424c9374143a6720ae414b803d000204e6aa687c7253d04c63239339052e002c9958757075642bc5bd92c501c20b743888139231a11044834077808e002c9958757075642bc5bd80e105ba1c4496283610e5e1bac0988f071f523b047a9815108620f5432482971f364ce403b8b7714621c0c29d8b670afe1ea203bc2f106fa106c03b413995f20bc45ab413180160a3c0988efb1eee3ae421883d50c920e247b68af916ae0bc499c4131851e002c01e800103ba04c477483d51dbe4ce415c8263026b1f5c26e929e82630774147838904ce1f5c26e803d253e0002094c3d7100e1f2c83d82672b52077475c40dd9e7646347d58f791dd605440ee8fea808f2dec07082dd0e220b341828047043a16b4995800b007a0004a36828301ba46347d58f7903ba50e494f40dd96f6038416e87110eae4b141b082cd060a011c437800f002a16b49e7886d001600f406e92011755037641d91690c5247bc86587410c7a51348ad869f065e134c117874a808f00f4154946c8073011c01c80dd06ce308c16e8711007a049e9de8e1c808f011c6f2803901ba0d9c70d803d0002383c0058da905ba1c446e9828d03ba007c6df810300764a3c42c8e1f0f2e1e6c3ea800d2262099c1c48129024e08740da857f1c3a524c711404780720374023836681bb00e4707803d0002002c61180dd1bca05140358e210716374a06ec039007a387406e80f7a4aa366a06ec0391c1e386c01e800100ca387c948881f0f3e205c0058da90076024c5c79303046e374caa9821d051e1eea023c2cd001641e48c88a2b008d01ee1a592a28073002c6d48c2305ba1c449e78851267249245bd8e210d22062c87982b91bca01942288e1f0166386c01c807b1c4610dc1c1838101ba076497f821d029a05bc14187db1b3501ee026870b0c92569a01cc0651c3e01342bb85951c461c2c32491fe80431b3c4fe400b826a01ec16e800b0e2200f407b814300424b9401c813118464ef201cc07b001636fc03d800b1b3601ec005803d0002007407e8e0f1ba6379401d84971fd900869e780f7091a01ec010800b007a0004330803907ca194409c87a90b42046c5e18579020227aa0a1c0f70a3a01ec005912d0d2104c603d800b06cd03de07b807b801601ec10e80212406422c15392dd27e6304492887030b3e1d249ca80d5169901ee098814310de0594154807a8287002c098803d0002050c707849700764af46f281351b7e051c6e9801f1fda387407e8c971b35051e00581470272387a0a3c00b18460b046cd81351b7e050c707803d000200742078e1a82874f3c098c143059204c20a1c13500160d0c1b341358042002c01e800100ca480c0c895ef1c3e388c707886d26de3882098c00b026206443484131826205a4a424131801602ca04fc27b0bb100e6010800b1e7600e481b40218042027c07b40f9a27e16aa04fc2dd00161c4401080b30cb60b34906814902ba04e42cd803d10de4f3c43691dd26320c1c0a5819f02860aa499f838109421c5c3c291db2292173c2ef4021a5ba002c0ae869102ba002c96d8dbf001600f4972913f0a3a12943028607225a057408d82dd0e22196c166920d22e6052496d80f90aee04e40008e1b1c3e366c6f28021009a21a45a1818b175a126410e8155174a0a3c36c87c1047a209c6e984e324522bdc577803526f2120c04f801b0402263a010c51d225a379470f8e1b094a18148b984eb277a383c0108dd309b20ad4146898881f3064c28e815d0272002c098816302d203e401f803d02361ea409a8b7b094a4ed42224135807a0004140815f020615ec44940f985ba1c44166865b10de477401f920d011a005c220819f026a380c07c41318326057409c82dd00161c4401e8131033a051c166865b10de4f3c8ee843b241a052c8eb90ef0702128427a8e1a828f1474098819d0272051c5bd804d0466253c252414780161ea40ae8139007a0004140815f020615ec44992e5023504c628e815d0272002c4288707028e005425d886f0262057a0aec00b0322115c43680b302ba16540ea4193a6564d842a1414b809655ba0a4c34b06ae06746f84143a3ae37c2099cfa907aa3e6a07bc00b1c3903860fd83d5253a32f200cc2ff003101c6044808d001e0bcc03f401996f60be4a9c9189011500465bd865d279e0b34046944d0b9e19fc302946080170064ab9800b00224cac712401180160064ab9803d000201c401d849700223eb4712803d0002) (ReplayFast.packedGroup 6 0x22c0468037037a06fc0dd82fd070a490463b8c71008e312201cd109230e2e3438183b71f22004416e871100ca2dec01e80010072022c0468049037a06fc0dd82fd070a490433d85c915f604f201cc2f305e20322010c4e1186100469a2865d00ca12bc89b801080330034010801928890086010800d16f6006403580770ba21dd40384021804200e47094077a79e0f32038c021007238ba035c02100d600e47164021807201ac0068019264a371401e80011c4e040cab98003185a30ac5bd800b235602d47198647004207f470a85d11bb2170c59e8bda8043214499c807b15ae0082035c019001a511400680190a9201dc038803900160204ab9806b01ee062c06f808d0572038207bc039001a00642a48077001601c40409573007a000408580f680d7371c714857b00d5042e712803b092a48d46e140f7801a00642a4807700e200e470c95731c250386005803d000203746d340df831e370a06ec647078d01de5bd800b059a21bc04680490fed01c63978549003200e4006800b007a000425788fd087615dc03586490e16056c41784d91b7a369c9e986391dba3662035c00b007a00046d88dc71c2e2134714401981ba003432e807700e2006432f806b11fa00e4005803d0002037c6d88dc71c2e215c71440df80021c2c9b7815b1b7a46fc2bc86c30206570c25383ce81bb01dc038800d0cba197c01c800b010336cc71b8dc91c32063c0fb8e2a80ef0db4006407180d6003432f807900722dec005803d000230b46e2800300e20134428933927b201ec56b8fcb2356389ca3881030afe4f8c9bf4071807201ac006865d1c66197c0018dc50c8a002c01e800118c607f470a8dd90b860f1c15c8b3d011a35648d58e27020627ea035c00d0eae006428b85850cbe33249cf865d0072126c242810a803300341b6800d00d61d5c962865d0cbe01e4322803916f6002c01e800100e2370c7178e1318520e2c24b8361078e375c15c958d00322cf47128303084a1b0c2bf8299054a1c0c19683a91c0e06141098b0a80e3003432f8e3080d7003432e865f007238b40358e131c6200e401e800126de38ba035c65d00f22dec005804d10a24ce49ec861700f651c458e904c8073003401c932100d601c4040865d0cbe4cac1db800b05ba422c15482ff20ba50dc0c1807707920ccc51692af00f501de36d85350dfe09cc252406ba6420b74035825320b901ae84e83ab095e0edc0058077030500e6006806b007101de2978539094a4cac99083b5189500e6257932b264200e4ab99325016a09f484e406b801a002c499806b0cba4cac1db803d000201dc738838b21fe399a03bc03d000208f42dc936100d6197c322932b00ee3c340f98f0280ef002c1db932b0cbe1974035936100ee00f400080ad09023e5c31c841d10a902b611e85b91b3e559c64840778aca38ec7628ec31d7a16e47d1406b8cba00f4000801f26420edc005828d007201ac2b2929f0f8e41ec90f82b901164ce401b838d01fa3fb4248817880d700e49b08081029a19741db803d00020db484582f3011600dc023c28d03ba007c2dc823d253e3b1c3e3809304c23a0c1c58e7a8073002c499400d801600e40068047265601dc0358f73015a494c10e9007052e038407b93390272196c436939503160374772838901be3cd2070d32b1f4901ae995800b05ba4d84849821d00d63bec7a98eb91ee245fc12f80e102660a1442840e180163ae49958f530712196c4368f7903161bac06fc431025101ae9b0821d21261914005803d01be159471f80f726723b7c1ea806b25ce043206fd32b01be03847d483d51f364ce407bc2f3211503869b0821d028604e206fd361043a0a5c849932b0c8a002c01e865b10da21bc9e7818b001e4bbc06e86eb25ce186c42087cb20f6037cad48f0681bf1bac14b8431021a39a41c48128815b002c5d54077801a011c84f932b001600f40008ee52a6e427c84c8077043901ae0058ee90cb63baa023c0471c4200346e9803d00020e2c707933924920ae46f2813529ad011e01e8001001a374c00f8c2318420b74388861d0b7208f49e78e0f0076125c02395eb1bbe0d8c6f281dd051a4a7c7f6878d0f8e037c40a82bf0b8a11fa023cdbf007a00049e78e0f001a374c2dc800b028a37941468fe11c350036990800d008e4f3c7074047a642003401e8c2305ba1c4423b8126801b003410e800b264236a4611803d00021a440358de51c3a011c70780f700ca387c1c4828f02a61f8c70d4047a642003410e800b1b52308c348806b1bca38741c4828f05ba1c44026933916f6526c15c82650fb21edc85c950f1b35003601c932118460b7438882a5001a4bd40238e0f2672528ca3b95e12612119433093910165011e01c93211c42308c0068645007a0004023910305720f1a023c2dd0e220bdc124824321e60232006d32118460b743888047001a03646cd400d80724c843488047001a21440c5865b1c4636fc0058da9007a00040a780fd24421f2c3de81b50afe386a023d3211c39003601e80012642383c24b803b1b7e0a940058da918460b74388803501b2366c484801d01fa024c023927d0f2e018c00680ad03b60c72023c03d00024c846df80fd003a1a4424b803b059a002c6d4823700be02343cb818b08f500e601c93210072011c005802f222e3b9401c8047005e)) (q (ReplayFast.packedGroup 6 0x3de07b89f913fa175c4fa40f78a0a04aa079c11b000203cc07ac45d06de3702079c95b12be18444b140e18016022409f8141040e100c4398695143900b6040802d094e11c4236800f0066022c31684a50a56048c2ce935923b100b60058081062600b457793a1241611d421d800f04aa47749ec92592242038408e82b11b9603cc33886050d9214b40d184ed1c5503ce76a85cf2afe1a7449e40e180164f640449259087616749ac81c503860ea41588dcb114638942fd81a30d460ff206fc605147502fe33f86071da900b6040802d0cfe181c25286830dc208c41b685ce805b0204189802d0b3a002c295912d194e037c5bf8315062e0d141a7846122420d4412c953d017d037e0058b4710d5033600580f2805b002c016811501020c4c2c984ad268a4774a228f270b92119c65391211daa474449f80cd01e6002c9a2912123a20ea48ee95eb0696037c1598329087a100206fc00b042e005c04481c5019238c2066c00b0562037a016c00b01020c4c4e68033099a134c2ce86c9268a477489091d1005a14a41d484a50176456c18d83150632034406681cd017d02ee00580b5968e3ac2016c00b005a4dd490740818016013c05a80bb0b16161450980650626329c04087fb031a00bc845822d213a425c8ee92c5170600ac25384cd2812033c05e860501c203ce1a2825929cd0386005920521ca2d1c07940bd801642742c2818d0e1e50dc032858b211650242a493d70bb20f248d74081801602d42c5804f0176329c2c28a130626020401984cd09a611c425391dd017a031c0678b8301c22d1c12c834506f2456c9eb85d91c61038600580650b0a013c0c2858b01c20c5c1a2834f00d2539c23085e681c34b148ee80e101e70e14435915b0e460d82070c00b00ca161402781850b1610641f78461042a0d348ad93d723a2037e6e584ed1c6102f6032870d017a129c2c58ca7118d02fe0058b83056210048f640bd80164b148ee8567168e426c21c915b173212942ae80888103161404040bb80161614032831300022bbc5a0920b03024b1c21280ba816b002c02780650626000405a8aef1682482c12a811b017a0604963842501bd02f6005804f00ca4aa48de92af0c1205fc37c869d07f60fe46e583af017a274c4b28a530152295a05ad1a3016a19f49d940b5801602d4233804f00ca329c04084d3017e01f484584af0e1e08b492280cf281218cca1b893a817f02fc05a849b08ce02040328e311b86389418980010afe040c0058ca706261b0c5648bc513da2c9c2ed95fd019a28ac22540bf80160c4c05a849b08ce020426984cd194e284c12a8b4701c202fc111924504b20d141bc92710d16542407990db11f238c2079c74b1c610386005806506263bdc8778b470ace095405a849b14261c34938868b2a1208a421c8b99095e431c0454081831a020206fc00b000202ee12a89d3114102d63fd847108da12a40198079276602062128e2480ef002c0cd4073931626344cb8981132a26242a595c080af282c50a805712a501c6005843f005201043c483130eb60d341ae807320d207fc05d8ba080d748ec6de4047801637dc01ec00b007a3f5c01e8f3d007a3fec0058001047e44d484a803d1f5a10b4035804708be1c0c45e8567040a4002035d03b06da20e480b4047885a000411f86590ca6002c46586cb120d00f60059095226a0004849811b007a3c247c48f931cd608fc023403d801644d445794372126046c01e8ecd11ee4c4464f403d801644d4457943721264fac0a69095000208fc01e8c5518a61594791838906da3cac24b82471e82229c4548f4308be2d04217820914f900f60058001047e046c01e8e411db2011e8f880fd085a159c73c888a807b002c000823f023600f473f91f101fa024c8e28b412382130424887a2807b002c1c4842d11761b2c47d4021804200f400040218876008201ec00b007a4fac6fb8de71c22309c7138c25047e125c32980471c52404c2e18e251e1e4dbc1e3881d0e1238ac15c878f0b2217fc30085b50d7e2bbc00884a5221642fc28d85312709011ea6c8e80804301041ed849f287a008201ed09d0073002c6f38e11184e3754afc800104aa00e41c58e288073002c7088c272bf2000400f8039092e37dc11d8c25225a4d1489b95eb24b2477474082d50c1246d47158447002e18fc32180f50b72432c1458aa5094e54ca01cc00b184e57e40008df72a8e1b9c714402181e6185a00cd37f26124ce442884c321b900462678954801b00d496f400b8032003401e806500222dec1b685d1001644247c8872b00720b7438880212482114402385931c5a003400c9109007200f4032801116f60db42e8800b1f221cac16e87110042490422880470b2638bc0068019221200e401e806500222dec1b685d100163e4439582dd0e2200849208451008e164c000936f1c25011e1b68001072a12ac24884af06da000436180471c2a38cc0fe83390b863c3c6ec8743167a2dca023c43b0af224dc3858e1709b22d8c5da87370d3a24d201cc00d0032002c0088b7b06da1744032843b1c6e386471a88e31c55002e1b68f9105ba1c445bd83b726422e348c39109005e427484593af24a200e400582f305de0bc425781c9070a490433686790b923072005c14d2212461c9959321076e3e4400882dd0e222dec005803d0002) (q (ReplayFast.packedGroup 6 0x1014046410d801623e41aa80fb88324f9205dc43b017607b407d80e1001603cc44d88931102227435d8ef70ace10e43a38369110d03ee44d85f1112902ee07080c680e7002c040802d06da10ec87380370626000408d80f5017621e4a098ca7167a1b3c34e8475068e003c89092590562372c039896481770c4c000802d006e0db407a811b0172020421d91dd01763c9c2e780f3913622542eb8896818f002c59780008177002c0008aef0d6a2cba05cc00b010200b41b6843b21ce00dc18989cd023602e405d8aef0a82151c286869d0562372c06340bb86260004016803706da273407a80bb010210ec87384c1194e046c00080f301c236ac6ce87b11c4d03ce6e0806b1b921b0c4f040e19136224c27b8890818f220c43b88df114606bc6e040bb801602e401684af00f2439c01b851d0a82451c3158ca722e6067c1a68461129a30d205cc00b139a00b487384af006e02e4a28851d24da05a4028862b0c5a117c15986950116003c00b847518da1b7429e8a2d1602479205cc00b139a0204016836d0876439c257803702fe0eac05c8aef08ea003c92c93d90112022c1588dcb22420ea403d862d0d9e129429a868e817301e429980ba806f00b4040802f095e2d0484e8079006e02e42999217017722a48a3835f06b2069a05cc00b213a00b4873908b006e50245a080812ad650fc2578ca70c663fa402fc8f9000640f47a48b61204100de005909d168213043fd802d21ce12bc6538633092208b4040831300024e9c0ac909f2a6e426493d8bfb23b212948a3862d037a022c47c80370902195c74f801d207a040402f879700c65804778402d801602041898001005a1fecab58b41045a42748ee84a70a7202e49d381592a6e072c84c9345226e072459e927b01be44842ec85cf01ee3a7c080903c8173002c016909d168214e43fd84a723ba08b4ab5908b005e0204189859d01720abc066927b0176033c9f980df018e005c8fa90590ace2d1c73c877d0e424392063c00b27e62d04044861700f60d7c82794bf20c2439205dc00b0626020401687fb211655ac5a0822d213a477405c8539055e49ec01e84a70002046c79381830b9e049402b82370226002c11f8a8880af002c18987fb023642745a085390b3a129c248956b211615dc00080570ace42a473c877d0e1202ec08181011c9a395401d8c8281770c4c3fd84a7023603da02bc0571102040c080893d0ca6392c4f19413066902e60058539094e000438793ed07de046c79382550b9e015c17381a50ea23aac79e40578016042a016c08100ae03ec016812d1d0100b6005808100ae273407d859d006611c48ee84a7093600b418980b90ee2278c05d81610892037c12c83008177002c07940b98016020402b89cd01f61674019847123ba482c24d84a7005a033c189810d01761adc85487690ebe52fc9388347094a3b5423e813b0172372c15880e1166502ee1898057006611c425391dd021a482c26989cd005a020406386db0e0a058406f80bb2629031e005831300ae00cc23884a723ba043404089cd01f61674016920b019e031c7b0877d0e421c7498a927101be12940b0803f026e0acc1b08089268e517a086c711019a038207dc00b00ae00cc23884a7005a482c06784d3139a02040b6815703964d1489b81bf28361d348908edd248a0acc8f64057801600b404083130002015c0e59345226e06fc8908089011a003c16a847108ea129c65381150bb220f407080e39c5644dc30f8da081c3428c0004057801600b418980570a7214bc29d8aef08da44b415884a701f502968708f2a80af002c040859d0cb20c4c08d800100ae09548e08aef093642a479390d90016038a02bc02d0312060405280810b3a1964189805728261da407083e3042a03ee0058dcb02364ddc00580011512194c85b40e1801606244f194130b3a1da4189811b00020ffc1588035238253c424d8a2b02262a2405ac23f0ca6232a052c397225a04dc8ab4057805a0604040859d0cb2015c79380a508e2126c8ee8300814b119c2fc4057805a11d4007808b011204dc5bc84a4805b002c189802d0b2e19642c8805715de4e849058475001e09548ee9259011602241588dcb01f6228c35d86350b9e4b1c43984a50d0e57fc224814105f6100a02bc00b005a19642cb831301c2015c019870d016a49c202bc00b005a165c189811b01c2182430286590102000402b849b23ba173c05290a901c703dc544865301c502962c885970236196400080a5127a002c4f1830d02172a2408940a580161cbc43983ab127a044c4f194130ebe2a24329823f14f22a645688a0d15c61a64052839081f724f43b4810a80af002c2cb83130236164400091c10562372c12a805710e617e44f186a30ed2101a070c4a5005a19642c8859701020c4c25694450a1a11f401f852701c2026407d41078016095484d8439174d03ee00591ad23ba4dcc233870d06c203ec08395552136231a085c00b1b960ac4aed410780160344195862905661a549bb40fb801603ec068832b0c5203ce15986952bb50386005847d007e50fc28691dd096a4dcc397800102363c9c9c784d51daa173c33a868d0d5e1a843b2863d25860e1412a80e1268e021415983ab01e603dc544865302162dbc5a78bb717b213fc083410b8e6606b44a285d714a22eec5ee84ff10c1) (ReplayFast.packedGroup 6 0x4d628184f9156104ce0058255026225d430c897c8263002c777412780160954000924128e24afc07a80c7024e279c4f485db12e5049e09381298a9e25ba093c00b00ee15ec8504107801611ca055c38315ad01f600584af0cc61d9c888800100fa04cc0c881d918e6340203ec00b095e198c3b394130c5e1d7488882550e5e00041d583ff04ea1294261807d03521eb405588db11be002c28189d314a629545828a648157002c12a8eef12c901f600080f51312262c4c384ef018d01b600584ab0626017c12a802d095e198c24d8c63000201b4007802f0066119c9ec808917e6372c15893e100fa44443b380ab282604b2055c74d015501f600583af13a62c8c53185d714bd01b6005802d0626017c12a84af0cc611d403682af21161a5403e83470e9a049c055c00b0d2a0abc000941322221d9c8518b3280fb52fc093406d801600b423a831300be0954036808901162fcc1158349003652fc917807d015501b6005802d00be12bc33183130002012c083834708920b6c046812900da04c46e582b1025a1abc03393510b8e04ce07a88828263002c84e80b1274e05940c683108253002c025802d0626017c083834705b60234257866308921c3c19582b102521d9c096d46f097d04a600582b11b96095409341078016041c12a84af0cc601e4a5f836100e601b438780ab9b960ac40934073883204b2036c00b17a21a9c9a8405f801600b4257866300f200d4577805f00e6441c08380ab297e0384198812900da012c8c5836107d20fdc096d4cf0efe109c0464129929612dc8e980a081c3002c10c91f503c22fca055c00b06920ca48fa8bf280e7002c02f8aef006a00b425584af0cc6126c6318079062600040399135265e459c0f1928528261abc055832d06e20304252860d00221c143bf83d300ca04a2060c4b523aa1352055c6af066e0304055801b00920b42039c00b00be2bbc01a84ab005a12bc24d8c6300f201cc08380e100fa0acc452918b17e5038607093d9125e47d2083c00b06b601245f940e186c2012c7da8235245e4d22039c00b00be2bbc01a802d095612bc331849b18c601e4322831300020d2c1a4834710c62fcc16d801723ea462c754808d20b201cc357837505060acc0c5909d282a1dfc38480bb0dbe20a41e985570b9604c401e40bb894a54245ce405f80162bbc01a802d095612bc331849b06263bdc2b390a910c6020484d843904b20de402f80bb268e0a0c083808d025a0acc101800b213a062c577802d095612bc331864509360c4c0008ea70efe1c241e9806520fa00f409889cd0266040c07041339e5a4f247a341318016038454481031cae15949e48e4d1e3e3c1415d8172825b002c08380bb002e0c4c01684ab09362bbc040825906f2426c85484af18c601e40009135250a02ac09681d9025104b600584af00f22bbc05d8017020e12ac016849b18c64a14055808d062600d4040825900be0de485485670cc604ac885860d00223a9c0d58c6e825715341d240ab899a134c0559314820f002c18984ab1dee159c040843901764d1c00a802d093600d4577825900be12bc631807905b60214135826d226a4a143f084a5020e282429984d311dd041e00583130956020412c87e1005a12bc24d8c63213642a42b38ef70002041c094c0f501e503ee85584248177002c18984ab010209641bc8ef70ace10e45778035005a12bc24d8c6300f202240458bf303c64a1410d801b04da12dc91784a5068204fc30b80a1086a4c52040c04b044a022a02fc00b27da3bdc43190a90ace12bc331864500020d241bc837306fe53ec5f98015268e017c04082eb01762f441fd8107271d02ee3bf87090176038e0058dfd1e1e37ca05dc0bb1c524f2470840bb81c2040c6e38dbd1d1e36da040c00b0622474ca638f2702462a6c39686a70efd017e00580650f5a076490e83fb006f048c637402d80160c4c0008081005a00dc02f84ab268a44dc25791dd06da448403c80bb04aa21e477b8b47213610e412c803515de1f841bc819103b248bc45480df21b2216c1d480fb243a048c8ec84a50c5a022c9a386b311f2038a07dc00b06f2305c15988f90382120205dc00b005a017c2578079268a00dc05d803515de03ecaf581291d021d348e487ff05661ab4196837124be4d64aa181d922da061a07dc0bb06be0d3407d4129817600d4883805f226e00b459e8aef095e01e49a280812bd60ca4223821923ea00c4a9d81e50112022c1d481bb22da18b4200937d1779049e47088b50be2239a07dc02d00be12bc03c95eb095600dc189824b184d02ee005803701f602ec6e58125802e496207dc08100be00b41b69137006e0c4c005843b268a4484000812501f6274c46288cd11a2230c39d854b0005049600593450002504c653908910ea1a7423a81d7001e064492c83a921460ac459940fb80164e3443b823f056e438c15840cd86a2033205dc00b05062f9c9df8dca8173002c48b4073806a310a02fc037005a020418990e706da10ec05c80732416134c76e9245023a02ec07492d100bd02ee005811d2416134c9228edd0146477400080bb01f608dc08688f929be117c20c846106e2280c09683c300ee13b4a0488e8821b002c32b40fb88760434715800b11f203ec520410d8016040c6e488f9021a106423083790a1e13e4560411d947e))))) (q (q (q (ReplayFast.packedGroup 6 0xe6005801300da162c2cb805f00720c4c12a802d06da00dc49e94130eee1da4039920b297e0d2c1a4834700f61c3c9f9908b193e069c046954b079101ee005801300da165c2c5805f06260954016836d006e24f4a09803900e600cc9059555297e0d1c03e83630692044c26984cd0ed21ddc35b85910e5e0a74000807b0112023400b82db04ba4a148b19315094a153492e827f030a430c05281031dea16e438f40a5801637da03dc00b166e01ec0b082b7020e2cca03ecb9901a2543404440738016000408d810a80db002c02f803906260954016836d006e004c000893d275e504c65390891dba21d4364869d08ea044c337800f151202240459359037e2e4491c82b70761017e005831304aa00b41b680370026129c236805f194e17ca02fc00b094e095401b87730be500e6005831304aa00b41b68037002600e4253846d0be61dcc653403980160c4c12a80b5000100dea9f8a070ba1004e005802d0626000425584af0936318c0098b47006e00e411f90bc8073002c63e8c8f0716318201bc00b15de12ac1898013168e1adc1af86bd005a12bc24d8c63000200dc63e8c85191e170c06e82b9011647d49d488b6806f002c255831300262d1c35b802d095e126c6318001047e420a010c7832025004e0058313005a12ac24d84af18c6017c010908b006e095400980391bb652ec6e840398b720a4c52e401380260c4c02f8021211600dc03280388027002c18984ab0936017c00980310042422c01b825500ce16e42358aba80cf002c6e6403780162c9a010c00b002612bc036805f00f20c4c01082b7213a00dc098805d8022163a01bc00b0956126c257807900da00b463192850026008402f82b7213a00dc018825d06260954331872f000201740d48159213e42643fc893102460c8425283d304e209b4045808d0096065c0dd81bd248201cc1b1871f01e601f403384f9075a29c41e28a9280fb16e47bd405d801612ac24d84af00f201b40168c63250a004c010805f056e4274141803104ba0c4c12a86630e5e1914248800100fa19bc2a686db0c1a1294060851b0dc2028c84b80cf00e601747968103202d017602e8103014a3d1a02ec00b014a3d047ec8fff00ba3df2052c0dd0b863c3c2098a8714ee042456e407d801612ac24d84af00f201b40168c63250a004c010805f056e427401b803104ba0c4c12a86630e5e000498a83d31d4e046c1909305030601f425281370276023403982b91cae0c7c06e80a480fb002c08d825d04aa0004138826d00e6395c055807d1e4a040c5ff407d8016000472b825500fa0b5c2118a8681572ba456e862114d901f600580011cae09541dc82d7084629da039c07312fa25a41dc8966806f019421a8b210e7a4c540c140218956126c009803100da0c4c00090c3004100c643192c5287d0086005806d05460eac00984ab005a12bc24d8c63250a0974189805f04aa198c3978079006200dc01c807d0cde1b6c30684a501821b8429380a3004201ccaaa80e925a21dfa010c00b0626095401684af0cc61cbc46284af09560c4c00080210206041427c850f15862a045608f6522222a4a010c49b0042233c45d88d107ea104408488b880fb000498a83d301ea046c039c97f12e625c44b4854b100a1b5201cc00b002612ac01684af0936318c03692850626017c12a8079000210d498a80f5288d00de03682a30956004c233802d095e126c631928500be01e41898001072e15341c9826b07c609bc98a808d244603d408d81a701f6031a018c00b002601b401684af0cc601943d6844f006200dc138854d23b2129201bc00b005a12ac2578663089e1eb403281a900da0a8c1d5801304ba0c4c02f82550e5e126c000803703b20fd41fd816d02460f4c3bf94bf06c61c7c07980730072019e033810109f229c45498699072101ce4b4896b1eca25f2033cac509f225fa01bc00b005a12ac2578663089e00c43d68065002601b4189805f04aa126c631955500ce01f41fd816d00e600da03ec2a307560974397802d0042100436d875923b2129413680c300fa29a456380ab159901f603e84f7158a2af4a058a6681872b6c5738a6b01571884717407d950213dc5454013801601b412e84ab0626017c12a802d095e198c03c849b00022d049058475001e4f64044808b059e004c15b826b04da129426190c300fa019492081910f5a02ac1c181bb210a0082055c00b06c611540d483ab04aa1cbc0ec83f507f60e143ae80ab01e6233c0938f65150229fc0618a8e824f2a4c54880c3153d03ce5418acb1eca2a52055c00b04aa000402a8101027a04fa03ec00b04aa000407a811b018e015609489728027482c5a084ab062600b4257849b18c60004009805500ca03d408d80f280ab002c0098475001e022490584ab005a12bc24d8c6300da4a14189805f04aa198c03c8001087601544e9908280ab002c12a86b5210a046c0dd8eef0a8e52e42a04013801601b423a800f01160b3c044818b27b2004c9058b41095600b4257849b18c64a1412e831300be0954331872f00f21244000941322221d743b380ab00fa041c1d595c707fe05341c38275024e51bc2a684a50d8e1a2c26191d50a3e06040d48133027204041c6812f0f6a206409e813f00aa0e8209fca73159a2acc54a869b072104f60058255026204d209cc49b0071) (ReplayFast.packedGroup 6 0xc42de8465092201c400093ed007e424c2ce927b00aa1c24796803b19063d1202ac641104a0b64251926100a900fe00580130062422c1078071238a4fb484e800f09364774865843b094e16f42328469023600fc05f8641104a0b6403b91c30a7631b4a0480c900b6141a03bc59d1946060c925805580aa3d843be936d22b501560058fb908b20d148ad403fa3ba1ae408e87650ebe229c38e8385030600fc62b83608063002c009800f08ca126c038800100ee095405d908b213a1d0485880c100aa00dc25380cf006208b4058802b055e167408d816507de0fd41fd852901be3d842df86750d3e1df41c2871d23024414024808a8063002c067800f00261194038800100ee095424d80bb0e82030402a8037094e42c41e98031002642c43a080d1005500c60058255000201dc08d84b90062194c55f84f312f10346005908b0546004c84992150c52167429484a501fe09b43be91a50119033e005800f00261194038800100ee095424d80bb0e82030402a8037094e42c484e908b0b0a162c02293af281200ac387822d0e060e8c061c5d91e91015600580bb001e126c03880011e563bf41c58f41045a02c479e4037a10a1a7c8438055026a00dc55940c1877a10ea05dc00b001e126c03880011b7a36e46da825500ee194c1c58dc7017612bc85b91d1225a18249eb850c817701c4000849b1b7a0e2c6e3803b1b82004c23284a70cb2372483f86c31386288c55b400f801601c40008013095a02ec007802f006a00cc0458db51b7200e412a8d93057257849848dbd092e2a9c2e18dc724b2096c6db40bb801612b403c8071002611bc05d804d00960124865886301862d1c12a8209213643a48458dbd0182371c9168dc0818702ec02680130096432c25584ad019e030c8cf8c59095612b405d804d0026012c86580cf08de1aac061919f00f2034425280e122b613340fc8be081c3002c25680bb009a004c02590cb019e12ac23786ab018644d49f6919f0b76012443180710cc6183c3b9868109aa00f484b8f2d245a3d1a068c4ad01760134009804b2196033c255846f0d56030c84e93ed233e16ec024886300f201c425a925d249e060c2908f2d212e2f842ce803d1e8e1dcc91640cf802611bc35584ab2b0612942958dc3019b002c25580130d56560c252852b096a427490d90b1019a02340678529031a46c416a802a819f004c3559583094a12d420b40cd8aba033205dc01308de1aac25580890176560c252855d0a56370c84e921b019b04dc7f240bb895a11bc05d80130116578404480cd0187302406140cda11642741008a3481874c2403c8071000236f401c8497154e170c6e380c1a452370a05dc00b01124f6400986ab00f201c45a3808104aa08241058ef704b208342dd908b06f212dc917868b04f6101c2a681c11b7501c6020943d093e00a40388074812f025c492891b0a0224aa05ac00b00ca0db421d8013015602d445f8081216a426c27e888c816b002c032836d0876004c232807b010242d484d825906f21ad481988ad094e0b9449440ab80ca0db421d801300da1194039807b9186230427784f309e2231444088cd0b2e4222039c00b0102471485a909b034501b600588bf238a236202fc00b002612ac232907f06da05d428b8dff0a8244b408d83c30ae5017636191a880af170c40e8bb117461e3c28091e88073002c244403789e62ae2018c00b12de2ad41f88a88805b4a448098e328043133c264805d18bd004e0058013005a0c4c000836d006e00e401a91c115de129c036893d0ace020412c8379213603dc0188021151201942c98597024620f45c180c88043002c0188313002600e48e084a7005a0db401b803515de01b449e808104b20de42b3802100e6165c41e811501910086005801300724704253802d06da00dc01a8aef00da24f411b80310626020484d80f704b2124400080650b1620f4010804727da00d4577806d00f5008600581030d863c6c788864d004100c6005801300724704253802d06da00dc01a8aef00da0c4c49e80812136096402b805f0b1600c203ecdc71b9256846de4031927a2bbc018807b116e24842ea94b080f724f41bc8aef022a0844715405f8016015c189801300724704253802d06da00dc01a8aef00da24f477b800100be43bc07b80f500e7002c189801300724704253802d06da00dc01a8aef00da24f477b90ef010209641bc8b470ace03344e684d30b3a01cc3be86db05860c44a638ca280e71cb436f80ba80db504c854916701c1017e005805700722bbc00991c1094e0c4c01a80cd005a0db401b80010b26165c02f8b3d11fa24f477b8567168e020484d843904b203dc03694fb022a1764715848102023684161854d079101b60058ef7168e159c21c909b16962fcc0468015032206fc5d3806c80af00e4577831327da44d402b803d00ca01ca02bc00b00722bbc009909d0a724fb493d913521160c4c000823f2382129c248802d06da00dc02b80650b16077c59e9409212e24f407b8b4b0206023458a85d91e623d3c1238f0c80af00e45778013213a14e49f6927b226a00b41b6803700e601ec0c1805100ad01ee005803915de44d4039909d006a00b418993f3019e0fac070804b0ace0c42039c013213a14e40169099240601b641487f90949017e0058597038a10640448fb508b5)) (q (ReplayFast.packedGroup 6 0x2c1f940e78016039a0cdc00b15fd064e00591b08323002c4e9418980163b8a0c3c00b180d061600585b08307002c48741818016365a0bdc00b078105e600581f482e7002c598416d801654420b4c00b1511058e00593a682c3002c3e8415f80163fe20aec00b294d056e005824482b3002c96940b1801602c20abc00b1ded05560058eb682a7002c83341518016396a0a7c00b1d45052e0058c9e8293002c89d4147801620f20a2c00b29d9050e00591c48283002ca04413f8016426a09ec00b182504ee0058c0e8273002c768413780163b2209ac00b1fb904ce0058668825f002c7e9412d80163f32094c00b1f9d049e0058fd68247002c60a411d8016320208bc00b1bf104560058fe28227002c73a410d80163f62085c00b0cc904260058666820f002c7e8410580163c4a07fc00b05b503ee0058ed281ef002c6d240f580163b2a079c00b08b103c6005845e81c3002c15940db80160ab206bc00b055d034600582b6819f002c15840c980163e22061c00b1f1902f60058f868177002c7e240b980163f2205ac00b1f8502ae0058fc6812f002c7e040818016096203ec00b04a901ee0058f5a80e7002c7af406b80163d6202fc00b1bf5015e0058dfc808b002c6f94031801637d2007c01f0fca1f9c3e4918e8007003c001908b050601c40188491008a02ac0058045001e0db4001909d029a422c141909f240654dc03280710002015c64f8fdd1f8a3bbc7679291226a207c8788f8a80af01c411f8000808b000c007836d213e405c00985b500e2000400780310922011489b80032856191484f8057007240ea02dc00b1f8600e47ec40578016016a022c00b001e00c4032836d0876004c03880032116471484e909f240654dc00093af023a1c0c02284af0cc64d1474090af167e015c02dc23f1fad015e5618acb151a2ba4572854b0b0501160058703094e072c2ec883d0ca62cfc11f8ae08063002c0078003213e480c84c909d00ca12ac256935b0b2e06fc3fc91470cc5000e0078031229e3894005800f00ca00c42558597023a01146a5801323ba432ca79843b268a41fc8a78071000246fc02b8003164e04342de92451215015e00582550416471484d82590b7a2c1c1bc92450d2a04b42319557011a1534a11400380ca2aac5578aa309e213fc550896d01b6070c5568a4b0e62154400140458016003c01884ab0b2e198c2564031801601c40008031008a08fc6fb40458016004c038800100622c9c2de800f00ca011483f811d021a194402b8593094e49145224057808a003c009907f0936019421d8465012e12ba022c00f0b2e12bc322800b0936004c00791372782165c0388001006202e4032843b08ca12442da804508d637f402b802c808b01c4000823f006100e699490128063126c0188e110016003c03880311bee0194713849b0876004c232804522aa020412a91c5213609641bc803f0072240448f88db05be170c14495cf11d900fe0058df7110600fc44b40458016003c0388001006237dc32980651c4e126c21d88cb1186129c462854b1e1e23447149137023900e60058df722aa095410591c503da00e426d832711a623d401fc2950512170c7028de729b238a201cc00b1bee249c46e85c3051238a48918de68063002c0078065093610ec0098465092201c403d80b5010243a484d846b02f62242007c0710002004c2da800f0922126c022803f095e191403580391b7a00c46e3932917ad00c60188045007e12bc038806b0cb2017c6e14031801e126c038800100d636f401c8045007e12bc3228013006211942da843b1b8a00dc519820903fe01cc6e38be700b501ae0058045007e12bc00980310b7a003c232849b00e20004845909d27da44d48e2806b087600dc03e809d0d6a1b341a4834706223fc411f800b1e2d027600580712bfa046c9b593f3062101f6005801300e2471401b80010c66196459e94090d6a046c8498fe90ba6195a035c00b002601c484591c5006244d49f6909d008a00fc25780790b7616f400784650936000421a806b0a3e0bac315865902ea2cf43fa940911f23d22035c00b01821a2c01b823f1899011601880711b8200f69f6803c807f003c2538013006216f42328469093601c401f85850b164b140229245167a01ac35e80f10ab2157c2b084e90dca1294046959f013a0bac89a807c813b4b14961832d01ae4b44061406b801600fc00784a7002600c42de8465093601c4000806b23ba013c865885b00b601cc04e8db90072194c05d409d8016003c24d801300d647748658031007e013c42d8a130b162cf42de8585248a01c402284a708ca422c84e820f281202f42519261013a17643719182813b317462d809c80d7002c0078031007e162c59e80130b7a161492284a70b76126c03880012782045c03e908b213a44d41079409017a3cb430786df0bb220f478688391e9d00fe00784a7002600c424d843b007e4f040359135006201c4000800f0936004c21d93c10b7a119402d80730016032432986471e35032600580bb047e3c64788880d1e3502ee55a8abf09e613c44bc908715bd01ae0058db91b7a37146e386531019016e005828321160f0a01fc00b001e126c21d84a7002600c42328071000200fc6dc803900d6194c55f820903fe01cc5f383c2807f003c24d801323ba432c21d84a70aee) (q (ReplayFast.packedGroup 6 0x14023818d0e1e004c01e819308ca4b1484e908b06da000c0d49135256a1d0485984e900da129c2c593af028e0e8c0a085d880db004c038908b02860014036405b8322016a036c131006e049a023c013007a064c232836d0b0a4aa495784350b524b3489a860e807b0db401e909d008e05f40ba4047800a00f48d18147275e000c0d4908b213a05041168071031a1c3c015804702b249ec01fc1790ea500f60098005000606a40388001014a040c01e8469234600fc2c28dff0236068a01fc005022d00f6001807100020014052810300261c44091836d008a00ec24b8a1303524d9c0a3907f0d86270c4e48067023600d4949402d801e0bb2002c03d00e20004002823f00fa000c03688c1007e0db40168001035238447008103085a220445e936b029100b600180710002001403e823f00da230401f802d06da1cbc01e81a90122040c8e388810f2a03a4090881525a20e0c94888bd271a10b48d740919baa38141c582911c5222d474080da80db00f40388001000a08fc03e801308ca22fc1b691bf092e384201fc0710002001411f807d0006130401f88b5075600f40d4836d00da024423788bf006646fc08d836f018d02460388001000a08fc03e8003007e22d40d484a7073a0b9445e809101d24b42048c0710002001411f807d000600fc45a803d012101b6000823f00fa231403680919102040c1498dd480db06a4074811b25a2048405188bd06c60e0c1ba8433119a22e434990d7266100fe1d580710002001411f807d000606a4009803f2bfa03a41b6811b25a2048486580a3006622f41b1838306ea23242378433119a22e42ee8693064a0e743f784a710be4e34358403f800601c4000800500fa08fc4408103050600f400985b51baa0dbc1b6801f0066034c7088015012200ec836808b1d8e573a01ec0710002001411f807d000606a4009908b213a0db43a0800b08ca030446088c3007a0eac38783f5023622e44408be50fe612c201ec071000a01f4000823f0006004c3a0836d0016030446184651182422c0d4802d007e22f4216803d2126164408d88c50362220201fc02d0e5e06a420c814901e60544440837d1172040c25888cd1042217c946403d80e2001403e8001047e004c00584650e820db40608653073a129c01b8ffa805b06a40ac80f11179002e01780cd08dd001600980050042194c0388001047e000c2da836d1c22125c01c8e2923ba432c00594d91bce0a240368465005a232c2538659118a41fc71588cd08661d1c9b8402d8b6a00043298497047e00e471491dd03da06a41058157028643bc85a808111a6236c01f88e706f202a49438368801706a470287131d0210b407088d7001622d2010c003035201c401e4005800601c40008103238e1e5440a823f002616ec2de81a9000a00840a795fd027e046c3c0802d09364c242f785cc805b1e04919925d094a046c1cd8099006a0004062956d0a9a181c95b880b005a384a062c4a526d6046c9bd95b301da163488c80c50e9a09c489e414f80e2000424c80030206004c0a790b506da223444d915508ca225c44785dd0a02489a0a7c0710002000c081848a8043000c0388001020606a4009908b27e6050ca234005800601c40008103238e1e6c898879d0fd608fc00985bd03520014010908b213a44d40a7836d0506050c0a69003110245e408d908721264e347d8858b1f5d0086002800300e2000408191c70f2a20543ce878f093208fc00985b5004237a432985ff0b824bec42d8e13290238ba010c00300e2000408191c70f2a20543ce878f0f2e210c24c823f002616d432985ff0c06170436192fb035e0084948817110b637bc8d18dea82e301c400084990006040c8e38795102a00ec8d080130b6a08fc3ce878f0ca6180c3618797108600b46f68e37186230bc59092af0dd21be4860861a8043004c2dd85bd0b6a16bc70c8de3183200848ea853f0dd21be40bd861a800b000c03880010206471c3ce87eb0f2e210c24c823f002616ec2de85b502e2053c6d68c03180a194c144800523aa186c8018db10dd236cc2c8916e829f000c0388001020608fc0d48013211642749f681431102046c9b5814f21263b6c45e4171800601c40008103238e1e6c898879d0fd608fc00985bd034e05c4845909d27da0db41418143029a400c4409179210e46bc9c64171800601c40008103238e1e5440a879d0f1e1fac24c823f002600d42da81ab0ca60a2400285ff05d2400c71785c1057238c497d81711c264a4471641ab834e097400180710002040c8e38795102a1e5c3d98499047e004c01a81a9035a0a240d581b9272e06d20dcc6db000601c40008103238e1e743f5823f002616ec0d4900303724aa48de860f234641fc6ff8581090106e642a86f91c6906d69488fef0b5e380460c80d91b3106be03880010b2216144d192911c3106b60d3800300e2000408191c70f2a1eac3ce878f0fd61e5c4218499047e06a400985b50ca60a24002861b05da17fc301900308561704360850b25f606ac95781ad0aee1644a8a89a2835b14fc2a3851b0a32053495d8f9f256506ae23284d1023626140a1896c834f000c03880010206471c3cd91310f3a1fac11f842d050e06e417685770c8a12ba005c00b058d06660058198834b002ca7c41a3801617d204dc00b0135067e00585d2833b) (ReplayFast.packedGroup 6 0x1052006c025001901ee48a804680a30144a1b4077a38e004a03ac1f1116101ce00280d480e300cc9f8406f800a2712036c005121101ae14a801280cf0014a8e405f808201d202ec0650d51016e16a8f9880af013499b4055800a39a2023c0051d1901160028d9a80870014727403f800a3a2a01ec0051cbd00ee0028c388073001461d4033847e004a018c00500a603e2015c6c70efd007e2ad85632305004e00181290006004c082909f0061004e0018129000600c40018013020e0014089802701fa014c0d4811d0e2200ac26084cf09921ec408d80f50a3a457400f812e805700ac0018013000a044c013801d00a606a40ce812c80572d040018013020e0014089802701fa014c0d4800b025a046c2bd801f025e00ac035815d00fa026c0c4896f12f21cbc3bc8761036e13144b5897f299a25f420680f5015a142a015c003000a044c01380fd0026041c02981a90236007c097800b023a1c448fe94050b7608748ea84a50c121b5ca1b815f136218b499c401f8c3a066c085872f1401004e00180050226009c07e80530352046c009812f0216191c44c4013800600c4009871100060474a3a92a90c12009c02993390055004e3888003023a51d49548609004e014c31a80130b0e007c018800310a200ae00680b0803f000c013805303520214a7e848f001a02c40184013a55218dc3888003023a51d430480130a2e009c02981a9000a45bc89485410ada02143ee812d0236007c073817f07f64e2200fc02f211602c45a082010035004e02792a9034206943fe82750119002e322865102c1001600580051c39002e00580050061002e009802700a6495400280130352009c02693d910a2002c0fd801f043a10b401c8e1a803f00cc91f85b71485004e00f8013047e4b5c000401f801600ac7944013800a002c0fd80131b7e019403784d1003e061c03e939102663b740b086512a5e2b7a009c013000a002c0fd8dbf1ba6007e268816f18f200cc91f89cd009a47f406c885d0b7616543fa882a80274b5c00080332596004c2da89cc802707b4029923f125a1f9c03e8005116a002c0fd80d10b6e4ce415c804305d10016849800b000a000400981772132542c9f3815d003e041404b80bd00d6169c2dc9297025a1244010c7cf020634f200fc005002605dc9f3950b213200040058f35201e3e947b985a70b724a5c81284910f9e1e748bd4005801607ec21f8004802704a410e90991e6a10b401d80008017004c00581288027002c059803d0042004c00f821d085a009c005803ba04a00e608180a6803f11dc0108013004e014c5cf803923de16d4005803b2a42057401f8f73003e579482f95ac807f002c7d2403d845a00e670e800b8042004c0058026806f0a0c89180e6805743dc03784a080433b5c268806f08ee24e2009cdbf18a2313c009800121260012009cf35001743dc02992a6800b056c0594003807a0db40028003035201c4000800b006e08b40098021016a032403d802b0076007c0b48fec80270db4009803d001600dc8ee90cb045a01c48458143213a00e400181a90002040c02280b10056035c08d816507f6037c01f92d9067501160018013007a002c01b822d0072422c84e800503524fb4107814b008e49ec01f84af008a16743b28c7b0791011e00180710002040c0058037007a427484580050352424c453811b275e051c0a081590d8626f2022c003035200e401e84af0b3a004c005803717c211949f6927b0b7616f41b691dd219610ec84e8ed5017e190402a82d900ed00fe01e80030352002c01b803917c2004c038908b028642740028001094e196431993af028e05040cf400b807a0db40388491001612ac010919f244900de01c803d06da10ec0028003035201c4000803f008e040c02280ab017215ec3238037226a0274913403780e20004001800506da00e401f803d0876011c02280b90c8e02ac09b818f0206004c9e0908b028606a4858800b03320f4c2328037094e29346ac82aa808f01c4000800506da00f400985b500420434323805a808b01c4000803d213a05348458283007200140018103008a04e408a81352026093c0be881f00e6052c89a90f10185011600180710002040c009836d278200f484e814d2116050c002857b074e13642898f9f0d7e130407d85e326b6170cad5403f807200f41b6843b005e001400181a900e2000490b93f3023605a4022803f01750116002803d005e485c093403f80e20004009836d278200e40028003026a15ec26c89c1067a136425389da807b00e41b68005000601c40008013008a017c24b80a5020615ec28984c1007a4f0402b85c3049e019c01a846f0c8e03745c29306807b0014052803900be0db4022800300e2000401d849724d2206c418954f01ee207c3cf857b0206144c26083a702461c44009928300c2060403385f72536489c9d880ea807301c4000800506da00fc022803d00ae404c40e878f103e125c01d813d024604ec3888003002616d4052810300ba093c0a380670b1610d407192090c8e0374384841305d6147c01c821f0ae20cfc12e856d0482062c07b84d7057a0254072403f807a0db40028711000606a4038801321164274962819308ca011c0c6870f00da0bac06b84e9004249ec01f858b086a2bdc35b92330d6900fe0d493af028e05040ac803e80db)))) (q (q (ReplayFast.packedGroup 6 0x4cd43068011001a014c04b853909e900460178007019645040b382a1266a078c0269077018a21a40958278801300240328001000600d4002802900321ea4011801d2202008400d84c9002202e40a284e7015203143d4800b0002014c08594bf04a1006e0108009006a00748808001000600643d480230052019400684750b764204085819b293e1cbc87586d120fe006c43d81e302e615ac04f4021801200d400e91010002000c00c87a9004647f401084750b76490a010c58f2886132400e8001000600643d48023005200140048035004202e40a280a924da02849a48b95032e074a010c4c9006a4404001800503c6006c010926d014203bc0e8402183c60b4c16880a106ea0dfca4e826b22790076000800300321ea40118029001200d4032804d0092021400680210992007400882d1094a146c2958533241207443f0932e803b000c004804d001a00a4042804b00920064002800102e602e405481d70a72073a00cc003001201940008037009a00740108018806f002401a80030002440401b801d0033008c00c4037801200d4880909f000600dc01491fd00ca0004a508631001600e48759543003645b423a820d040200cc5304039a942527c02b8635248500a699c909f00060024032801d008a000c0008e1f269e383a011c065007e00e200cc00300320002010c03b196e4d3c654401d800600043d48caf1962006602992288013427c0568003213e0114001909f0002004c6e9806504720084026829300164ae40484001805201048808023003a000c00c8475099e0004099810b0b2a49648ee8089011605540ca862d094a14cc2988c23038e00249fc40018002008c04e801908ea133c26480650006002c0028041220200740b0872f18da013ca438089011610140ca80a1191a18ec611915a809f1cbc02e806500821ea40c2809522fa2c5436880868033000404e802300ca000c005800508ca0034858874109ca013c085819b00321cbc636404f8e82008c020925923ba521c0449039032a028400d40198e5e017403287a9030a1c943858be3178213c45d7400180460194001800b000a0104880801d08de11c400c805f00021324a3290b522aa026c0288055009e01ac10e80130006039c1498c230732374a02ac37f0412054c0b680cf059e089c050404f96122c640278b2c80a3008c04d8003000a0104099810b00ea4774050820d02a5013e59484fb08f24032011c023000e000c05d40238006008c05d40438116538430b40238046485c03f8041016a022413682692552550201fc1fb269e32e2012c88506f208940404021808a387c8ca8e0e803b008c88b40098832115492040078006001c004816301623cd2004c02f000e000c00980090166427ca0280431e0e3ce410e8111242e1592004c0070006030400480651e6a01947998c4f18a200bc009800523fa51d4954948327de11d4006809d0ca6029c01880330049002600380030182007484f91fd280a314462780431e0e3ccc79b8eb3043a48a42b2851109220e24878950f103e1ee43da90732122099c00492691e5201c404e401d8006001c79a80032a6e087493d80210e5e007403c81608043002c86293950b3204cc5e5401d80064faca9b8cb52bd60d2c93d91dd0e5e110c0b0801d037607241c190fd01190076af5834b240654dc10e93eb008e01448ee908b005e0014051801d04120e042388b4100a61fe49d5862b038d00767d28ee5204a00cc1c4810112d1001e001802700260304063800700aa194c0198063043a030c013807d004e00cc00e8054800f03040018021000e009c03e8013047e00760d48005014e47c2003c003004e030405280990042031c01f80330016009c0098063043a5014a1a8007092201840278796800f01bc013801d26b61304027879700b2001c05787a10f9601ea031c01d085a0bb43f287e700c6424403080590922001c9ad84c11dc1013e3d9807a807f06a40138005006600fc1af834d06ba02ac04091f0807f00140d480270026194c019803f14261c6c027802f00ee1a1428f84a5014e024c012935b2906321c037937f0ada15d42bb818b0db2126424b900c804b19cc0298465004a264405f89788127147c017802708e22d04248947509660184037856d0aea1fa43cd4077800a06a401380130ca600cc01f8a1315ee4824260947508e201bc24887a301263b9201fc353068a0d4403c80ab010225e2010c0c7004200fc01380130ca600cc03b879d0fd60bb4216821d280a011a010c027002600f411c803f253e126401040998006009c03380030352009c00280a70131031e0338026814b000c0528013018e10cc81840c78352422c84e8141004e06a400280a700ce222a052c1a9211642740a08027000a05f410e80a700ce0292062d59f293d0296a8080128147028c05240c1a47a0302061d4051f49030600180e6817f082403e40bd8342013c0328005043a00c405381a5011a1ff4135806b110502ee0138dbe81730d241a380fe816b010404540ad8006386a029c053094102ae02981188153014c08f40a780a6046a040c053010101f6029807c8003446c000405f80be0002052c9130001028e1268000813b1274000409b821e0002014c0290001008e0118000808301040004099a686004a04bc6bd081502562a49150812305ac0094025a942) (ReplayFast.packedGroup 4 0x1a006c0171c05002607e80628003000c00680010012006c00280a70022004c00a8019110208e46e940198002002400d8005014e004403e80159106030400980012246042c44c82e305ca0b84440802511150046000800d0012006c00280a70026004400a81ed003203841d583fb07de0f8c1fa889d1116222444386970da6131c3c988710dda1cbc32a87370e9e226444f88930212007c2d040198012004c0008005014e006c0068011002a0a7c740817f0f5202f4005810b1131005600080d1019e0eac1fd83ef07c60fd412e889d11162224443869706ca0e3c40187f1064608e403e888080230004006800900360014053887d00da147400880d1019e4d4c00a910d011500460048001001a006c00280a705060044440887d00da46ec3628013006a082423a91c1092201843ce87eb1b7e308c8019173033500460198000801b42740068009005e0064008400d801200bc00380cb001a061c000801b000a029c009807d047e259200dc06700623cca00cc04d02ce001c0218851267209a4911401180224aa400680070012000400280a7002601f411f805300164d6c299912d0f52042c0188978802300240038005001a000405380130c121ea4018807d09150036004802f000e032c0008005014e47f48a091cf05422aa40b387a923f2)) (q (ReplayFast.packedGroup 3 0x53d400b81e703d20f741f3851f011e4afc345818b0aba15a40d987bf0f6602dc0158eea801b000400a802701fa011a005c0010016001c70e400b800a00040cd800b239e3872005c0011c3a001400080111ee616e4009823b0306002c0cd8047001a3cd401380fd00590046001801b002610b410e80110002000c70e401b8006005600d8005000201940cd8e1d001b480c00391dd001a0054a6a934505aa108400c919a8037000c0008f3480330a8c0034005800600040028e1c802b04945f34005a11600040028e1c801b003492c40058e5e001c15082a31d02194408480010e060874002807324a24e545a94011a372) (q (ReplayFast.packedGroup 1 0x5401391cf225a1f14322823f00120bb401e85b9001d001600080b3000200440028015000e020c037800b003249e495a800d00d20b545f3805b225a) (ReplayFast.packedGroup 0 0x6000470e8001016600440098005043a0a540058007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33588 : (runProg 6 (evenMask 217) (s33588,get4 s33588 0) p33588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h54 h71 h72 h98 h103 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u54 (R u38 (R u37 Z1908 37) 38) 54)
  have u46 := (R u54 (R u38 (R u37 Z1913 37) 38) 54)
  have u6 := (R u54 (R u38 (R u37 Z1915 37) 38) 54)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s33588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7717 u108 108),(R u1 Z3 1)⟩,⟨Z916,Z5053,Z916,Z916⟩,⟨Z1549,Z6028,Z1549,Z1549⟩,⟨(R u52 Z2672 52),(R Z6983 u6 6),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4735 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1094 u69 69),Z5355,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z1789 u33 33),(R Z6464 u40 40),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u121 Z2940 121),Z7243,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z580,(R (R Z4850 u8 8) u72 72),Z580,Z580⟩,⟨Z1245,Z5461,Z1245,Z1245⟩,⟨Z2235,Z6764,Z2235,Z2235⟩,⟨Z3207,Z7406,Z3207,Z3207⟩⟩,⟨⟨Z719,Z4953,Z719,Z719⟩,⟨(R u91 Z1429 91),Z5757,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2456 u40 40) u46 46),(R Z6864 u108 108),(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,⟨Z3314,(R Z7555 u46 46),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z7786 u46 46),(R u1 Z43 1)⟩,⟨(R u27 Z945 27),Z5099,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1592 91),(R (R Z6071 u6 6) u40 40),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2824,(R (R Z7014 u6 6) u40 40),Z2824,Z2824⟩⟩,⟨⟨Z455,(R (R Z4752 u8 8) u72 72),Z455,Z455⟩,⟨Z1127,Z5373,Z1127,Z1127⟩,⟨(R (R Z1869 u108 108) u116 116),Z6516,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2975 121),Z7286,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4872 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1324,Z5493,Z1324,Z1324⟩,⟨(R u101 Z2316 101),Z6784,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3251,(R Z7436 u40 40),Z3251,Z3251⟩⟩,⟨⟨(R u71 Z765 71),Z4982,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1494,Z5790,Z1494,Z1494⟩,⟨(R Z2486 u108 108),(R Z6916 u6 6),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3412,Z7600,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3810,(R Z7826 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z1009 52),Z5177,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1641,Z6234,Z1641,Z1641⟩,⟨(R Z2857 u103 103),(R Z7181 u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z495,(R (R Z4790 u8 8) u72 72),Z495,Z495⟩,⟨Z1175,Z5394,Z1175,Z1175⟩,⟨Z2117,(R Z6648 u108 108),Z2117,Z2117⟩,⟨(R u52 Z3066 52),(R Z7324 u40 40),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z660,(R (R Z4895 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1372 27),Z5599,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2377 u102 102),(R Z6810 u40 40),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3273,(R Z7472 u108 108),Z3273,Z3273⟩⟩,⟨⟨Z809,Z5013,Z809,Z809⟩,⟨Z1511,Z5834,Z1511,Z1511⟩,⟨Z2594,(R (R Z6939 u6 6) u108 108),Z2594,Z2594⟩,⟨Z3471,(R Z7652 u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3860,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1063 u5 5),Z5323,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1657,Z6356,Z1657,Z1657⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7208 u108 108),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4807 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1205,Z5413,Z1205,Z1205⟩,⟨Z2209,(R Z6726 u6 6),Z2209,Z2209⟩,⟨(R u121 Z3143 121),(R Z7364 u46 46),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z703,Z4918,Z703,Z703⟩,⟨(R u91 Z1393 91),Z5721,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,(R Z6833 u46 46),Z2415,Z2415⟩,⟨Z3298,Z7513,Z3298,Z3298⟩⟩,⟨⟨(R u65 Z859 65),Z5033,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1533,Z5869,Z1533,Z1533⟩,⟨(R u52 Z2654 52),(R Z6960 u6 6),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3540,(R Z7677 u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3602,Z7725,(R u1 Z10 1)⟩,⟨Z922,Z5072,Z922,Z922⟩,⟨(R u27 Z1554 27),(R Z6044 u6 6),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2742 101),(R Z6987 u6 6),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R Z4739 u8 8) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u54 Z1099 54),Z5359,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6472 u46 46),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2944 121),(R Z7259 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z589,(R (R Z4856 u8 8) u72 72),Z589,Z589⟩,⟨(R Z1252 u72 72),Z5469,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2239,Z6768,Z2239,Z2239⟩,⟨Z3211,(R Z7416 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z723,Z4958,Z723,Z723⟩,⟨Z1455,Z5765,Z1455,Z1455⟩,⟨Z2465,(R Z6872 u46 46),Z2465,Z2465⟩,⟨Z3319,(R Z7571 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3729,(R (R Z7801 u40 40) u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z971 91),Z5125,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,(R (R Z6080 u6 6) u46 46),Z1606,Z1606⟩,⟨Z2833,(R (R Z7020 u6 6) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z475,(R (R Z4764 u8 8) u72 72),Z475,Z475⟩,⟨Z1135,Z5378,Z1135,Z1135⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z6570 u40 40),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2979 121),Z7298,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z630,(R (R Z4879 u8 8) u72 72),Z630,Z630⟩,⟨Z1344,Z5499,Z1344,Z1344⟩,⟨Z2325,Z6788,Z2325,Z2325⟩,⟨Z3260,(R Z7453 u40 40),Z3260,Z3260⟩⟩,⟨⟨Z777,Z4987,Z777,Z777⟩,⟨Z1499,Z5799,Z1499,Z1499⟩,⟨(R u121 Z2519 121),(R (R Z6924 u6 6) u40 40),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3418,(R Z7610 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R Z7842 u46 46),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1026,Z5192,Z1026,Z1026⟩,⟨Z1645,Z6292,Z1645,Z1645⟩,⟨(R u54 Z2861 54),Z7190,(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨Z499,(R (R Z4794 u8 8) u72 72),Z499,Z499⟩,⟨(R u71 Z1180 71),Z5400,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u98 Z2148 98),Z6710,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7334,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4900 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1380 91),Z5613,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z6816,Z2382,Z2382⟩,⟨Z3277,(R Z7478 u46 46),Z3277,Z3277⟩⟩,⟨⟨Z816,Z5018,Z816,Z816⟩,⟨Z1515,Z5847,Z1515,Z1515⟩,⟨Z2639,(R Z6945 u6 6),Z2639,Z2639⟩,⟨Z3489,Z7658,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z1069,Z5333,Z1069,Z1069⟩,⟨(R u98 Z1754 98),(R Z6374 u108 108),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2911 u116 116) u118 118),(R Z7219 u40 40),(R (R Z2911 u116 116) u118 118),(R (R Z2911 u116 116) u118 118)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4811 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z5417,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2220 u108 108),Z6749,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3158,(R Z7375 u40 40),Z3158,Z3158⟩⟩,⟨⟨Z707,Z4940,Z707,Z707⟩,⟨(R u27 Z1398 27),Z5735,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2424,(R Z6848 u40 40),Z2424,Z2424⟩,⟨Z3302,Z7520,Z3302,Z3302⟩⟩,⟨⟨(R u65 Z875 65),Z5037,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1537,(R Z5954 u6 6),Z1537,Z1537⟩,⟨(R u52 Z2658 52),(R (R Z6965 u6 6) u46 46),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3548,(R Z7698 u108 108),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7771 u40 40),(R u65 Z21 65)⟩,⟨Z929,Z5090,Z929,Z929⟩,⟨(R u27 Z1566 27),(R Z6054 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u54 Z2764 54),(R (R Z7002 u6 6) u108 108),(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨Z406,(R (R Z4743 u8 8) u72 72),Z406,Z406⟩,⟨Z1106,Z5364,Z1106,Z1106⟩,⟨Z1818,Z6490,Z1818,Z1818⟩,⟨(R u57 Z2949 57),(R Z7270 u40 40),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z602,(R (R Z4863 u8 8) u72 72),Z602,Z602⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5477,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2243,(R Z6773 u46 46),Z2243,Z2243⟩,⟨Z3233,Z7425,Z3233,Z3233⟩⟩,⟨⟨(R u71 Z752 71),Z4962,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1470,Z5775,Z1470,Z1470⟩,⟨Z2475,Z6883,Z2475,Z2475⟩,⟨Z3337,(R Z7580 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R (R Z7807 u40 40) u46 46),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z5144,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1622,(R Z6096 u6 6),Z1622,Z1622⟩,⟨Z2839,(R (R Z7026 u6 6) u46 46),Z2839,Z2839⟩⟩,⟨⟨Z482,(R (R Z4780 u8 8) u72 72),Z482,Z482⟩,⟨(R Z1144 u118 118),Z5382,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u57 Z2067 57),(R (R Z6604 u40 40) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7302,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4885 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1350,Z5505,Z1350,Z1350⟩,⟨Z2361,Z6797,Z2361,Z2361⟩,⟨Z3265,Z7460,Z3265,Z3265⟩⟩,⟨⟨Z796,Z4998,Z796,Z796⟩,⟨Z1503,Z5818,Z1503,Z1503⟩,⟨(R u121 Z2532 121),(R Z6930 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3441,(R Z7622 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,Z5303,Z1036,Z1036⟩,⟨Z1649,(R Z6320 u40 40),Z1649,Z1649⟩,⟨(R u54 (R u52 Z2870 52) 54),(R Z7195 u108 108),(R u54 (R u52 Z2870 52) 54),(R u54 (R u52 Z2870 52) 54)⟩⟩,⟨⟨Z506,(R (R Z4798 u8 8) u72 72),Z506,Z506⟩,⟨(R u71 Z1188 71),Z5404,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R u98 Z2161 98),(R Z6717 u6 6),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z3106 57),Z7338,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z674,Z4905,Z674,Z674⟩,⟨(R u91 Z1384 91),Z5643,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z6822 u108 108),Z2401,Z2401⟩,⟨Z3281,Z7490,Z3281,Z3281⟩⟩,⟨⟨(R Z825 u72 72),Z5024,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1519,Z5851,Z1519,Z1519⟩,⟨(R Z2645 u116 116),(R Z6950 u6 6),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3496,(R Z7662 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3879,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1077,Z5344,Z1077,Z1077⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6400,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u121 Z2932 121),Z7225,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4827 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1229,Z5436,Z1229,Z1229⟩,⟨Z2226,Z6753,Z2226,Z2226⟩,⟨Z3188,(R Z7387 u46 46),Z3188,Z3188⟩⟩,⟨⟨Z711,Z4944,Z711,Z711⟩,⟨(R u91 Z1421 91),Z5743,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u103 103),Z6854,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3306,(R (R Z7539 u40 40) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z904,Z5041,Z904,Z904⟩,⟨Z1541,Z5982,Z1541,Z1541⟩,⟨(R u52 Z2662 52),(R Z6971 u6 6),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3566,(R (R Z7705 u40 40) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R Z7777 u108 108),(R u65 Z31 65)⟩,⟨Z933,Z5094,Z933,Z933⟩,⟨(R u91 Z1585 91),(R Z6066 u6 6),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u54 Z2771 54),(R Z7008 u6 6),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4747 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1122,Z5369,Z1122,Z1122⟩,⟨(R u52 Z1838 52),(R Z6502 u40 40),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2955 57),(R Z7276 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z612,(R (R Z4867 u8 8) u72 72),Z612,Z612⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5484,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6779,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3240,Z7429,Z3240,Z3240⟩⟩,⟨⟨(R u71 Z759 71),Z4967,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1482,Z5783,Z1482,Z1482⟩,⟨(R Z2482 u108 108),(R Z6908 u6 6),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3353,Z7587,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R (R Z7818 u46 46) u108 108),(R u1 Z90 1)⟩,⟨Z1001,Z5167,Z1001,Z1001⟩,⟨Z1630,(R Z6202 u40 40),Z1630,Z1630⟩,⟨Z2850,Z7174,Z2850,Z2850⟩⟩,⟨⟨Z488,(R (R Z4786 u8 8) u72 72),Z488,Z488⟩,⟨Z1148,Z5390,Z1148,Z1148⟩,⟨(R u121 Z2102 121),(R Z6612 u40 40),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7312 u40 40),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z650,(R (R Z4890 u8 8) u72 72),Z650,Z650⟩,⟨Z1357,Z5587,Z1357,Z1357⟩,⟨Z2368,Z6801,Z2368,Z2368⟩,⟨Z3269,(R Z7466 u40 40),Z3269,Z3269⟩⟩,⟨⟨(R Z803 u8 8),Z5007,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1507,Z5825,Z1507,Z1507⟩,⟨(R u54 (R u52 Z2554 52) 54),(R Z6934 u6 6),(R u54 (R u52 Z2554 52) 54),(R u54 (R u52 Z2554 52) 54)⟩,⟨Z3447,(R Z7636 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1040 u116 116),Z5319,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1653,(R Z6328 u46 46),Z1653,Z1653⟩,⟨Z2893,Z7201,Z2893,Z2893⟩⟩,⟨⟨Z510,(R (R Z4803 u8 8) u72 72),Z510,Z510⟩,⟨(R u71 Z1194 71),Z5408,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2175,(R Z6722 u6 6),Z2175,Z2175⟩,⟨(R u121 Z3136 121),(R Z7346 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z699,Z4910,Z699,Z699⟩,⟨(R u91 Z1389 91),Z5660,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2409,Z6828,Z2409,Z2409⟩,⟨Z3292,(R Z7504 u40 40),Z3292,Z3292⟩⟩,⟨⟨(R Z829 u72 72),Z5028,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1526,Z5857,Z1526,Z1526⟩,⟨(R u52 Z2650 52),(R Z6954 u6 6),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3522,(R Z7671 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z290,Z3884,Z290,Z290⟩,⟨(R Z1089 u69 69),Z5348,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z1773,Z6450,Z1773,Z1773⟩,⟨(R u121 Z2936 121),Z7237,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z560,(R (R Z4836 u8 8) u72 72),Z560,Z560⟩,⟨Z1236,Z5450,Z1236,Z1236⟩,⟨Z2230,(R Z6758 u46 46),Z2230,Z2230⟩,⟨Z3200,Z7402,Z3200,Z3200⟩⟩,⟨⟨Z715,Z4948,Z715,Z715⟩,⟨(R u91 Z1425 91),Z5749,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2441,(R Z6858 u40 40),Z2441,Z2441⟩,⟨Z3310,(R Z7545 u40 40),Z3310,Z3310⟩⟩,⟨⟨Z909,Z5047,Z909,Z909⟩,⟨Z1545,(R Z6002 u108 108),Z1545,Z1545⟩,⟨(R u52 Z2666 52),(R (R Z6976 u6 6) u46 46),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3574,(R Z7711 u40 40),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7718 u46 46),(R u1 Z5 1)⟩,⟨Z918,Z5054,Z918,Z918⟩,⟨Z1550,(R Z6038 u6 6),Z1550,Z1550⟩,⟨(R u52 Z2673 52),(R (R Z6984 u6 6) u40 40),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4736 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1095,Z5356,Z1095,Z1095⟩,⟨Z1799,(R Z6466 u108 108),Z1799,Z1799⟩,⟨(R u121 Z2941 121),Z7246,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z583,(R (R Z4851 u8 8) u72 72),Z583,Z583⟩,⟨(R Z1248 u72 72),Z5462,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2236,Z6765,Z2236,Z2236⟩,⟨(R Z3208 u118 118),Z7412,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z720,Z4955,Z720,Z720⟩,⟨(R u91 Z1430 91),Z5761,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2460 u40 40),(R Z6867 u108 108),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3315,(R Z7556 u46 46),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7790,(R u65 Z62 65)⟩,⟨(R u91 Z964 91),Z5100,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1596 91),(R (R Z6072 u6 6) u40 40),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z7015 u6 6) u40 40),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z459,(R (R Z4753 u8 8) u72 72),Z459,Z459⟩,⟨Z1129,Z5374,Z1129,Z1129⟩,⟨(R u101 Z1901 101),Z6526,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2976 121),Z7293,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4873 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1329,Z5494,Z1329,Z1329⟩,⟨(R u101 Z2317 101),(R Z6785 u40 40),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3257,(R Z7437 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z768 71),Z4984,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1495,Z5791,Z1495,Z1495⟩,⟨(R Z2487 u108 108),(R Z6917 u6 6),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3413,(R (R Z7605 u40 40) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R Z7832 u108 108),(R u65 Z116 65)⟩,⟨Z1016,Z5187,Z1016,Z1016⟩,⟨Z1642,Z6236,Z1642,Z1642⟩,⟨(R Z2858 u103 103),Z7186,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z496,(R (R Z4791 u8 8) u72 72),Z496,Z496⟩,⟨Z1176,Z5395,Z1176,Z1176⟩,⟨Z2121,(R Z6656 u46 46),Z2121,Z2121⟩,⟨(R u52 Z3069 52),Z7330,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4896 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1377 27),Z5601,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2379 u102 102),(R Z6811 u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3274,(R Z7473 u108 108),Z3274,Z3274⟩⟩,⟨⟨Z810,Z5014,Z810,Z810⟩,⟨Z1512,Z5838,Z1512,Z1512⟩,⟨(R u52 Z2600 52),(R (R Z6940 u6 6) u46 46),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3472,(R Z7653 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3861,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5324,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1658,Z6358,Z1658,Z1658⟩,⟨(R (R Z2907 u116 116) u118 118),(R Z7209 u46 46),(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4808 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1214,Z5414,Z1214,Z1214⟩,⟨Z2214,(R Z6729 u6 6),Z2214,Z2214⟩,⟨(R u121 Z3144 121),(R (R Z7370 u40 40) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z704,Z4919,Z704,Z704⟩,⟨Z1394,Z5725,Z1394,Z1394⟩,⟨Z2418,Z6834,Z2418,Z2418⟩,⟨Z3299,(R Z7514 u40 40),Z3299,Z3299⟩⟩,⟨⟨(R u65 Z862 65),Z5034,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1534,Z5870,Z1534,Z1534⟩,⟨(R u52 Z2655 52),(R Z6962 u6 6),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3545,Z7680,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3604,Z7732,(R u1 Z15 1)⟩,⟨Z924,Z5073,Z924,Z924⟩,⟨(R u27 Z1559 27),(R Z6046 u6 6),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2745 101),(R Z6990 u6 6),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4740 u8 8) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1100,Z5360,Z1100,Z1100⟩,⟨(R (R Z1813 u97 97) u103 103),Z6474,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2945 121),(R (R Z7265 u40 40) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z592,(R (R Z4857 u8 8) u72 72),Z592,Z592⟩,⟨(R Z1253 u72 72),Z5470,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2240,Z6770,Z2240,Z2240⟩,⟨Z3219,(R Z7417 u46 46),Z3219,Z3219⟩⟩,⟨⟨Z724,Z4959,Z724,Z724⟩,⟨Z1461,Z5767,Z1461,Z1461⟩,⟨Z2469,(R Z6873 u46 46),Z2469,Z2469⟩,⟨Z3321,(R Z7572 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3750,(R (R Z7802 u40 40) u108 108),(R u65 Z66 65)⟩,⟨(R u91 Z973 91),Z5127,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1614,(R Z6082 u6 6),Z1614,Z1614⟩,⟨Z2834,(R (R Z7021 u6 6) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z478,(R (R Z4766 u8 8) u72 72),Z478,Z478⟩,⟨Z1138,Z5379,Z1138,Z1138⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6572 u40 40),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2980 121),(R Z7299 u40 40),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4880 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1345,Z5500,Z1345,Z1345⟩,⟨Z2356,Z6791,Z2356,Z2356⟩,⟨Z3262,(R Z7454 u108 108),Z3262,Z3262⟩⟩,⟨⟨Z783,Z4988,Z783,Z783⟩,⟨Z1500,Z5804,Z1500,Z1500⟩,⟨(R u121 Z2523 121),(R (R Z6925 u6 6) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3430,(R Z7611 u40 40),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,Z7848,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,Z5198,Z1027,Z1027⟩,⟨Z1646,Z6302,Z1646,Z1646⟩,⟨(R u54 Z2863 54),Z7191,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z500,(R (R Z4795 u8 8) u72 72),Z500,Z500⟩,⟨(R u71 Z1182 71),Z5401,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2150,(R Z6714 u6 6),Z2150,Z2150⟩,⟨(R Z3100 u116 116),(R Z7335 u40 40),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4901 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1381 91),Z5628,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z6818,Z2388,Z2388⟩,⟨Z3278,Z7481,Z3278,Z3278⟩⟩,⟨⟨Z819,Z5020,Z819,Z819⟩,⟨Z1516,Z5848,Z1516,Z1516⟩,⟨(R Z2641 u116 116),(R Z6946 u6 6),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3491,Z7659,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z182,Z3873,Z182,Z182⟩,⟨Z1070,Z5337,Z1070,Z1070⟩,⟨(R u98 Z1758 98),(R Z6379 u46 46),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u57 Z2929 57),(R Z7220 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4812 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),Z5431,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2221 u108 108),Z6750,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u54 Z3173 54),(R Z7376 u40 40),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z708,Z4941,Z708,Z708⟩,⟨(R u27 Z1399 27),Z5736,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,(R Z6849 u108 108),Z2427,Z2427⟩,⟨Z3303,Z7521,Z3303,Z3303⟩⟩,⟨⟨Z878,Z5038,Z878,Z878⟩,⟨Z1538,(R Z5956 u6 6),Z1538,Z1538⟩,⟨(R u52 Z2659 52),(R Z6966 u6 6),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3550,(R Z7699 u46 46),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7774 u40 40),(R u65 Z22 65)⟩,⟨Z930,Z5091,Z930,Z930⟩,⟨(R u27 Z1571 27),(R Z6055 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u54 Z2766 54),(R (R Z7003 u6 6) u46 46),(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4744 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u54 Z1108 54),Z5365,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u52 Z1826 52),Z6492,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z2950 57),(R Z7271 u40 40),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z603,(R (R Z4864 u8 8) u72 72),Z603,Z603⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5478,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2245,Z6774,Z2245,Z2245⟩,⟨Z3234,(R Z7426 u40 40),Z3234,Z3234⟩⟩,⟨⟨Z754,Z4963,Z754,Z754⟩,⟨Z1475,Z5776,Z1475,Z1475⟩,⟨Z2476,(R Z6902 u6 6),Z2476,Z2476⟩,⟨Z3339,(R Z7581 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3756,(R Z7810 u40 40),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z982 91),Z5146,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1626,(R Z6098 u6 6),Z1626,Z1626⟩,⟨Z2841,(R Z7029 u6 6),Z2841,Z2841⟩⟩,⟨⟨Z484,(R (R Z4783 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1145 u118 118),Z5383,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u121 Z2093 121),(R (R Z6606 u40 40) u46 46),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7305,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z645,(R (R Z4886 u8 8) u72 72),Z645,Z645⟩,⟨Z1354,Z5506,Z1354,Z1354⟩,⟨Z2362,(R Z6798 u40 40),Z2362,Z2362⟩,⟨Z3266,(R (R Z7461 u40 40) u108 108),Z3266,Z3266⟩⟩,⟨⟨(R Z798 u8 8),Z5003,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1504,Z5820,Z1504,Z1504⟩,⟨(R Z2537 u97 97),(R Z6931 u6 6),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3443,Z7626,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R Z1037 u116 116),Z5314,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1650,(R Z6322 u108 108),Z1650,Z1650⟩,⟨(R u54 (R u52 Z2872 52) 54),(R Z7196 u46 46),(R u54 (R u52 Z2872 52) 54),(R u54 (R u52 Z2872 52) 54)⟩⟩,⟨⟨Z507,(R (R Z4800 u8 8) u72 72),Z507,Z507⟩,⟨Z1189,Z5405,Z1189,Z1189⟩,⟨(R u98 Z2163 98),(R Z6718 u6 6),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z3112 57),Z7341,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z677,Z4906,Z677,Z677⟩,⟨(R u91 Z1385 91),Z5648,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6823 u46 46),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3282,(R Z7493 u40 40),Z3282,Z3282⟩⟩,⟨⟨Z826,Z5025,Z826,Z826⟩,⟨Z1520,Z5852,Z1520,Z1520⟩,⟨Z2646,(R (R Z6951 u6 6) u40 40),Z2646,Z2646⟩,⟨Z3517,(R Z7665 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3880,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1081,Z5345,Z1081,Z1081⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6402,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u121 Z2933 121),Z7227,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4830 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1231,Z5439,Z1231,Z1231⟩,⟨Z2227,Z6755,Z2227,Z2227⟩,⟨Z3194,Z7391,Z3194,Z3194⟩⟩,⟨⟨Z712,Z4945,Z712,Z712⟩,⟨(R u91 Z1422 91),Z5744,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u103 103),Z6855,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3307,(R (R Z7540 u40 40) u46 46),Z3307,Z3307⟩⟩,⟨⟨Z905,Z5042,Z905,Z905⟩,⟨Z1542,Z5986,Z1542,Z1542⟩,⟨(R u52 Z2663 52),(R Z6973 u6 6),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3569,(R (R Z7706 u40 40) u46 46),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3647,(R Z7781 u108 108),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z934,Z5095,Z934,Z934⟩,⟨(R u91 Z1586 91),(R Z6068 u6 6),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u54 (R Z2775 u53 53) 54),(R (R (R Z7009 u6 6) u40 40) u108 108),(R u54 (R Z2775 u53 53) 54),(R u54 (R Z2775 u53 53) 54)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4748 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1123,Z5370,Z1123,Z1123⟩,⟨(R u98 Z1845 98),(R Z6503 u40 40),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2956 57),(R Z7277 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4868 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5485,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6780,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3245,Z7432,Z3245,Z3245⟩⟩,⟨⟨Z760,Z4970,Z760,Z760⟩,⟨Z1483,Z5784,Z1483,Z1483⟩,⟨(R Z2483 u108 108),(R (R Z6909 u6 6) u40 40),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3355,(R Z7597 u40 40),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R (R Z7821 u46 46) u108 108),(R u1 Z92 1)⟩,⟨(R u52 Z1002 52),Z5171,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1632,(R Z6204 u40 40),Z1632,Z1632⟩,⟨(R Z2853 u103 103),Z7175,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z489,(R (R Z4787 u8 8) u72 72),Z489,Z489⟩,⟨Z1152,Z5391,Z1152,Z1152⟩,⟨(R u121 Z2106 121),(R Z6622 u40 40),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7314 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z654,(R (R Z4891 u8 8) u72 72),Z654,Z654⟩,⟨Z1358,Z5591,Z1358,Z1358⟩,⟨Z2371,Z6804,Z2371,Z2371⟩,⟨Z3270,(R Z7467 u40 40),Z3270,Z3270⟩⟩,⟨⟨Z804,Z5008,Z804,Z804⟩,⟨Z1508,Z5828,Z1508,Z1508⟩,⟨(R u98 Z2577 98),(R Z6935 u6 6),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3449,(R Z7637 u46 46),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3841,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1041 u116 116),Z5320,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1654,Z6346,Z1654,Z1654⟩,⟨Z2894,Z7204,Z2894,Z2894⟩⟩,⟨⟨Z511,(R (R Z4804 u8 8) u72 72),Z511,Z511⟩,⟨Z1196,Z5409,Z1196,Z1196⟩,⟨Z2188,(R (R Z6723 u6 6) u40 40),Z2188,Z2188⟩,⟨(R u121 Z3137 121),(R Z7347 u46 46),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z700,Z4915,Z700,Z700⟩,⟨(R u91 Z1390 91),Z5661,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z6830,Z2411,Z2411⟩,⟨Z3294,(R Z7505 u108 108),Z3294,Z3294⟩⟩,⟨⟨Z830,Z5029,Z830,Z830⟩,⟨Z1528,Z5863,Z1528,Z1528⟩,⟨(R u52 Z2651 52),(R Z6957 u6 6),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3524,(R Z7672 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3886,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1091 u69 69),Z5350,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6458,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u121 Z2937 121),Z7239,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z565,(R (R Z4838 u8 8) u72 72),Z565,Z565⟩,⟨Z1238,Z5452,Z1238,Z1238⟩,⟨Z2231,Z6759,Z2231,Z2231⟩,⟨Z3203,(R Z7403 u40 40),Z3203,Z3203⟩⟩,⟨⟨Z716,Z4949,Z716,Z716⟩,⟨(R u91 Z1426 91),Z5750,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2442,(R Z6861 u40 40),Z2442,Z2442⟩,⟨Z3311,(R (R Z7546 u46 46) u108 108),Z3311,Z3311⟩⟩,⟨⟨Z910,Z5048,Z910,Z910⟩,⟨Z1546,(R Z6006 u46 46),Z1546,Z1546⟩,⟨(R u52 Z2667 52),(R Z6977 u6 6),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3575,(R (R Z7712 u46 46) u108 108),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R Z7721 u46 46),(R u1 Z6 1)⟩,⟨Z920,Z5065,Z920,Z920⟩,⟨Z1551,(R Z6040 u6 6),Z1551,Z1551⟩,⟨(R u101 Z2738 101),(R (R Z6985 u6 6) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u71 Z343 71),(R (R Z4737 u8 8) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1096,Z5357,Z1096,Z1096⟩,⟨Z1800,(R Z6468 u108 108),Z1800,Z1800⟩,⟨(R u121 Z2942 121),(R Z7257 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z585,(R (R Z4852 u8 8) u72 72),Z585,Z585⟩,⟨(R Z1250 u72 72),Z5463,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2237,Z6766,Z2237,Z2237⟩,⟨(R Z3209 u118 118),Z7414,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z721,Z4956,Z721,Z721⟩,⟨Z1446,Z5763,Z1446,Z1446⟩,⟨Z2463,(R Z6868 u108 108),Z2463,Z2463⟩,⟨Z3316,Z7560,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R (R (R Z7797 u40 40) u46 46) u108 108),(R u65 Z63 65)⟩,⟨(R u91 Z967 91),Z5115,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1597 91),(R (R Z6074 u6 6) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R (R Z7016 u6 6) u46 46) u108 108),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z471,(R (R Z4756 u8 8) u72 72),Z471,Z471⟩,⟨Z1132,Z5376,Z1132,Z1132⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6530,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2977 121),Z7294,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,(R (R Z4876 u8 8) u72 72),Z618,Z618⟩,⟨Z1330,Z5496,Z1330,Z1330⟩,⟨(R u101 Z2320 101),(R Z6786 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3258,(R Z7438 u46 46),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z770 71),Z4985,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1496,Z5792,Z1496,Z1496⟩,⟨(R (R Z2511 u33 33) u53 53),(R Z6920 u6 6),(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,⟨Z3415,(R (R Z7606 u40 40) u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R Z7835 u46 46),(R u65 Z117 65)⟩,⟨Z1018,Z5190,Z1018,Z1018⟩,⟨Z1643,Z6246,Z1643,Z1643⟩,⟨Z2859,Z7188,Z2859,Z2859⟩⟩,⟨⟨Z497,(R (R Z4792 u8 8) u72 72),Z497,Z497⟩,⟨(R u71 Z1177 71),Z5396,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z2133,Z6686,Z2133,Z2133⟩,⟨Z3075,Z7331,Z3075,Z3075⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4898 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1378 91),Z5604,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2380 u102 102),(R Z6812 u46 46),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3275,(R Z7474 u46 46),Z3275,Z3275⟩⟩,⟨⟨Z813,Z5016,Z813,Z813⟩,⟨Z1513,Z5840,Z1513,Z1513⟩,⟨(R u52 Z2604 52),(R Z6941 u6 6),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3473,(R Z7654 u46 46),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z175,Z3863,Z175,Z175⟩,⟨(R (R Z1066 u5 5) u53 53),Z5326,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u98 Z1752 98),(R Z6370 u40 40),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2908 u116 116) u118 118),Z7210,(R (R Z2908 u116 116) u118 118),(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨Z534,(R (R Z4809 u8 8) u72 72),Z534,Z534⟩,⟨Z1216,Z5415,Z1216,Z1216⟩,⟨(R Z2217 u108 108),(R Z6730 u6 6),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z3149 121),(R (R Z7371 u40 40) u46 46),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z705,Z4937,Z705,Z705⟩,⟨(R u27 Z1395 27),Z5728,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2420,Z6837,Z2420,Z2420⟩,⟨Z3300,(R Z7515 u108 108),Z3300,Z3300⟩⟩,⟨⟨(R u65 Z866 65),Z5035,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1535,Z5871,Z1535,Z1535⟩,⟨(R u52 Z2656 52),(R (R Z6963 u6 6) u40 40),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3546,Z7681,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3613,(R (R Z7769 u40 40) u108 108),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z925,Z5084,Z925,Z925⟩,⟨(R u27 Z1560 27),(R Z6050 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2746 101),(R Z6991 u6 6),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R Z4741 u8 8) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u54 Z1102 54),Z5361,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6486,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2946,(R (R Z7266 u40 40) u46 46),Z2946,Z2946⟩⟩,⟨⟨Z593,(R (R Z4858 u8 8) u72 72),Z593,Z593⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5473,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2241,(R Z6771 u40 40),Z2241,Z2241⟩,⟨Z3225,Z7422,Z3225,Z3225⟩⟩,⟨⟨Z725,Z4960,Z725,Z725⟩,⟨Z1467,Z5771,Z1467,Z1467⟩,⟨Z2470,Z6876,Z2470,Z2470⟩,⟨Z3325,Z7573,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R (R Z7803 u40 40) u46 46),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z5136,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1620,(R Z6084 u6 6),Z1620,Z1620⟩,⟨Z2836,(R (R Z7022 u6 6) u46 46),Z2836,Z2836⟩⟩,⟨⟨Z480,(R (R Z4776 u8 8) u72 72),Z480,Z480⟩,⟨Z1142,Z5380,Z1142,Z1142⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z6576 u108 108),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2981 121),(R Z7300 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4882 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1347,Z5503,Z1347,Z1347⟩,⟨Z2358,Z6792,Z2358,Z2358⟩,⟨Z3263,(R Z7455 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z789,Z4991,Z789,Z789⟩,⟨Z1501,Z5811,Z1501,Z1501⟩,⟨(R u121 Z2525 121),(R (R Z6926 u6 6) u46 46),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3433,(R (R Z7612 u46 46) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1029,Z5204,Z1029,Z1029⟩,⟨Z1647,Z6304,Z1647,Z1647⟩,⟨(R u52 Z2864 52),Z7193,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z501,(R (R Z4796 u8 8) u72 72),Z501,Z501⟩,⟨(R u71 Z1184 71),Z5402,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u98 Z2152 98),(R Z6715 u6 6),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7336 u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z671,(R (R Z4902 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1382 91),Z5636,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z6820,Z2389,Z2389⟩,⟨Z3279,Z7482,Z3279,Z3279⟩⟩,⟨⟨Z822,Z5021,Z822,Z822⟩,⟨Z1517,Z5849,Z1517,Z1517⟩,⟨(R Z2642 u116 116),(R Z6947 u6 6),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3493,(R (R Z7660 u40 40) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z183,Z3874,Z183,Z183⟩,⟨Z1072,Z5338,Z1072,Z1072⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6394,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u121 Z2930 121),(R Z7221 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4817 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1227 u8 8),Z5432,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2222,Z6751,Z2222,Z2222⟩,⟨(R Z3181 u46 46),(R (R Z7377 u46 46) u108 108),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z709,Z4942,Z709,Z709⟩,⟨(R u27 Z1401 27),Z5737,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2429 u103 103),(R Z6850 u46 46),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3304,(R Z7531 u40 40),Z3304,Z3304⟩⟩,⟨⟨Z883,Z5039,Z883,Z883⟩,⟨Z1539,Z5974,Z1539,Z1539⟩,⟨(R u52 Z2660 52),(R Z6969 u6 6),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3563,Z7700,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7775 u40 40),(R u65 Z25 65)⟩,⟨Z931,Z5092,Z931,Z931⟩,⟨(R u91 Z1580 91),(R Z6056 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u54 Z2768 54),(R Z7004 u6 6),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4745 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u54 Z1110 54),Z5366,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1827,Z6498,Z1827,Z1827⟩,⟨(R u57 Z2952 57),(R (R Z7272 u46 46) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z605,(R (R Z4865 u8 8) u72 72),Z605,Z605⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5479,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2248,Z6777,Z2248,Z2248⟩,⟨Z3236,(R Z7427 u108 108),Z3236,Z3236⟩⟩,⟨⟨(R u71 Z755 71),Z4964,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1476,Z5779,Z1476,Z1476⟩,⟨Z2477,(R Z6903 u6 6),Z2477,Z2477⟩,⟨Z3351,(R Z7582 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3757,(R Z7811 u40 40),(R u98 (R u65 Z71 65) 98)⟩,⟨Z985,Z5153,Z985,Z985⟩,⟨Z1628,(R Z6100 u6 6),Z1628,Z1628⟩,⟨Z2845,(R Z7030 u6 6),Z2845,Z2845⟩⟩,⟨⟨Z485,(R (R Z4784 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1146 u118 118),Z5386,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u121 Z2096 121),(R (R Z6608 u40 40) u46 46),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7306,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,(R (R Z4887 u8 8) u72 72),Z647,Z647⟩,⟨Z1355,Z5507,Z1355,Z1355⟩,⟨Z2365,(R Z6799 u108 108),Z2365,Z2365⟩,⟨Z3267,(R (R Z7462 u40 40) u46 46),Z3267,Z3267⟩⟩,⟨⟨(R Z799 u8 8),Z5004,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1505,Z5822,Z1505,Z1505⟩,⟨Z2541,(R Z6932 u6 6),Z2541,Z2541⟩,⟨Z3445,Z7634,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z149,Z3825,Z149,Z149⟩,⟨(R Z1038 u116 116),Z5316,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1651,(R Z6324 u108 108),Z1651,Z1651⟩,⟨(R u54 Z2874 54),Z7197,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨Z508,(R (R Z4801 u8 8) u72 72),Z508,Z508⟩,⟨(R u71 Z1190 71),Z5406,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R Z2166 u108 108),(R Z6719 u6 6),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z3118 57),Z7342,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z683,Z4908,Z683,Z683⟩,⟨(R u91 Z1387 91),Z5656,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6824,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3283,(R Z7495 u46 46),Z3283,Z3283⟩⟩,⟨⟨(R Z827 u72 72),Z5026,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1521,Z5853,Z1521,Z1521⟩,⟨(R u52 Z2648 52),(R (R Z6952 u6 6) u108 108),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3519,(R Z7666 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1083,Z5346,Z1083,Z1083⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6418 u40 40),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u121 Z2934 121),(R Z7230 u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4833 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z5441,Z1232,Z1232⟩,⟨Z2228,(R Z6756 u40 40),Z2228,Z2228⟩,⟨Z3196,Z7399,Z3196,Z3196⟩⟩,⟨⟨Z713,Z4946,Z713,Z713⟩,⟨(R u91 Z1423 91),Z5747,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),(R (R Z6856 u40 40) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3308,(R Z7541 u40 40),Z3308,Z3308⟩⟩,⟨⟨Z906,Z5043,Z906,Z906⟩,⟨Z1543,(R Z5998 u40 40),Z1543,Z1543⟩,⟨(R u52 Z2664 52),(R (R Z6974 u6 6) u40 40),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3570,(R Z7707 u40 40),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7782 u46 46),(R u1 Z37 1)⟩,⟨Z935,Z5096,Z935,Z935⟩,⟨(R u91 Z1590 91),(R (R Z6069 u6 6) u40 40),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2806,(R (R (R Z7010 u6 6) u40 40) u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4749 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1124,Z5371,Z1124,Z1124⟩,⟨(R u98 Z1848 98),(R Z6504 u40 40),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2973 121),(R Z7281 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4869 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1307,Z5490,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6781,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3246,Z7433,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z761 71),Z4979,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1487,Z5786,Z1487,Z1487⟩,⟨(R Z2484 u108 108),(R (R Z6910 u6 6) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3357,(R Z7598 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R (R Z7822 u46 46) u108 108),(R u1 Z103 1)⟩,⟨(R u52 Z1005 52),Z5175,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1635,(R Z6206 u108 108),Z1635,Z1635⟩,⟨(R Z2855 u103 103),Z7179,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z491,(R (R Z4788 u8 8) u72 72),Z491,Z491⟩,⟨(R Z1169 u7 7),Z5392,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u121 Z2109 121),(R Z6624 u40 40),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7321,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z656,(R (R Z4892 u8 8) u72 72),Z656,Z656⟩,⟨(R u27 Z1363 27),Z5594,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2374,Z6807,Z2374,Z2374⟩,⟨Z3271,(R (R Z7468 u46 46) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z806,Z5009,Z806,Z806⟩,⟨Z1509,Z5829,Z1509,Z1509⟩,⟨(R u98 Z2587 98),(R Z6937 u6 6),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3469,Z7641,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3854,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1042,Z5321,Z1042,Z1042⟩,⟨Z1655,Z6348,Z1655,Z1655⟩,⟨Z2895,Z7206,Z2895,Z2895⟩⟩,⟨⟨Z512,(R (R Z4805 u8 8) u72 72),Z512,Z512⟩,⟨Z1201,Z5410,Z1201,Z1201⟩,⟨Z2193,(R (R Z6724 u6 6) u108 108),Z2193,Z2193⟩,⟨(R u121 Z3138 121),Z7348,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z701,Z4916,Z701,Z701⟩,⟨(R u91 Z1391 91),Z5691,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,(R Z6831 u40 40),Z2412,Z2412⟩,⟨Z3295,(R Z7506 u46 46),Z3295,Z3295⟩⟩,⟨⟨(R u1 Z836 1),Z5031,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1529,Z5864,Z1529,Z1529⟩,⟨(R u52 Z2652 52),(R Z6958 u6 6),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3525,(R Z7673 u46 46),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4733 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1092 u69 69),Z5352,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6460,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u121 Z2938 121),(R Z7240 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z576,(R (R Z4845 u8 8) u72 72),Z576,Z576⟩,⟨Z1240,Z5457,Z1240,Z1240⟩,⟨Z2232,Z6762,Z2232,Z2232⟩,⟨(R Z3205 u118 118),(R Z7404 u108 108),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z717,Z4950,Z717,Z717⟩,⟨(R u91 Z1427 91),Z5751,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,(R Z6862 u40 40),Z2445,Z2445⟩,⟨Z3312,(R Z7550 u108 108),Z3312,Z3312⟩⟩,⟨⟨Z911,Z5051,Z911,Z911⟩,⟨Z1547,Z6022,Z1547,Z1547⟩,⟨(R u52 Z2668 52),(R Z6980 u6 6),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3579,(R Z7713 u108 108),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R Z7722 u46 46),(R u1 Z9 1)⟩,⟨Z921,Z5066,Z921,Z921⟩,⟨Z1552,(R Z6042 u6 6),Z1552,Z1552⟩,⟨(R u101 Z2740 101),(R (R Z6986 u6 6) u46 46),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R Z4738 u8 8) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1097,Z5358,Z1097,Z1097⟩,⟨Z1811,(R Z6470 u46 46),Z1811,Z1811⟩,⟨(R u121 Z2943 121),(R Z7258 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z588,(R (R Z4855 u8 8) u72 72),Z588,Z588⟩,⟨(R Z1251 u72 72),Z5465,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2238,Z6767,Z2238,Z2238⟩,⟨(R Z3210 u118 118),(R Z7415 u40 40),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z722,Z4957,Z722,Z722⟩,⟨Z1447,Z5764,Z1447,Z1447⟩,⟨Z2464,(R Z6869 u46 46),Z2464,Z2464⟩,⟨Z3317,(R Z7570 u40 40),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R (R Z7798 u40 40) u108 108),(R u65 Z64 65)⟩,⟨(R u91 Z970 91),Z5116,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1598 91),(R (R Z6076 u6 6) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7017 u6 6) u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z472,(R (R Z4757 u8 8) u72 72),Z472,Z472⟩,⟨Z1133,Z5377,Z1133,Z1133⟩,⟨Z2054,Z6532,Z2054,Z2054⟩,⟨(R u121 Z2978 121),Z7295,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z624,(R (R Z4878 u8 8) u72 72),Z624,Z624⟩,⟨Z1331,Z5498,Z1331,Z1331⟩,⟨(R u101 Z2322 101),(R Z6787 u46 46),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3259,Z7439,Z3259,Z3259⟩⟩,⟨⟨Z773,Z4986,Z773,Z773⟩,⟨Z1498,Z5793,Z1498,Z1498⟩,⟨(R u121 Z2516 121),(R Z6923 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3417,(R Z7607 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R Z7836 u46 46),(R u65 Z118 65)⟩,⟨Z1021,Z5191,Z1021,Z1021⟩,⟨Z1644,(R Z6262 u40 40),Z1644,Z1644⟩,⟨(R u54 (R u52 Z2860 52) 54),Z7189,(R u54 (R u52 Z2860 52) 54),(R u54 (R u52 Z2860 52) 54)⟩⟩,⟨⟨Z498,(R (R Z4793 u8 8) u72 72),Z498,Z498⟩,⟨Z1178,Z5398,Z1178,Z1178⟩,⟨(R Z2141 u34 34),Z6688,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z3091,Z7332,Z3091,Z3091⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4899 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1379 91),Z5606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2381 u102 102),Z6813,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3276,(R Z7477 u46 46),Z3276,Z3276⟩⟩,⟨⟨Z815,Z5017,Z815,Z815⟩,⟨Z1514,Z5844,Z1514,Z1514⟩,⟨Z2632,(R Z6944 u6 6),Z2632,Z2632⟩,⟨Z3488,Z7655,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z176,Z3866,Z176,Z176⟩,⟨(R (R Z1067 u5 5) u53 53),Z5332,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u98 Z1753 98),(R Z6372 u40 40),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2909 u118 118),Z7218,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4810 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1219,Z5416,Z1219,Z1219⟩,⟨(R Z2219 u108 108),Z6748,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3150 121),(R Z7372 u40 40),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z706,Z4939,Z706,Z706⟩,⟨(R u27 Z1397 27),Z5734,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2421,Z6838,Z2421,Z2421⟩,⟨Z3301,(R Z7516 u46 46),Z3301,Z3301⟩⟩,⟨⟨(R u65 Z868 65),Z5036,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1536,Z5872,Z1536,Z1536⟩,⟨(R u52 Z2657 52),(R (R Z6964 u6 6) u108 108),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3547,(R Z7697 u40 40),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R (R Z7770 u40 40) u46 46),(R u65 Z19 65)⟩,⟨Z927,Z5089,Z927,Z927⟩,⟨(R u27 Z1564 27),(R Z6053 u6 6),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2748 u118 118),(R (R Z7001 u6 6) u40 40),(R Z2748 u118 118),(R Z2748 u118 118)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4742 u8 8) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u54 Z1104 54),Z5362,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6488,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7267 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,(R (R Z4860 u8 8) u72 72),Z596,Z596⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5474,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2242,(R Z6772 u108 108),Z2242,Z2242⟩,⟨Z3231,Z7423,Z3231,Z3231⟩⟩,⟨⟨Z728,Z4961,Z728,Z728⟩,⟨Z1469,Z5774,Z1469,Z1469⟩,⟨Z2471,Z6877,Z2471,Z2471⟩,⟨Z3326,Z7579,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3753,(R (R Z7806 u40 40) u46 46),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z979 91),Z5139,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1621,(R Z6094 u6 6),Z1621,Z1621⟩,⟨Z2837,(R (R Z7025 u6 6) u46 46),Z2837,Z2837⟩⟩,⟨⟨Z481,(R (R Z4777 u8 8) u72 72),Z481,Z481⟩,⟨(R Z1143 u118 118),Z5381,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R Z6602 u40 40) u108 108),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2982 121),(R Z7301 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4884 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1349,Z5504,Z1349,Z1349⟩,⟨Z2359,Z6795,Z2359,Z2359⟩,⟨Z3264,Z7456,Z3264,Z3264⟩⟩,⟨⟨Z790,Z4995,Z790,Z790⟩,⟨Z1502,Z5813,Z1502,Z1502⟩,⟨(R u121 Z2529 121),(R Z6927 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3437,(R Z7618 u46 46),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3822,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1032,Z5243,Z1032,Z1032⟩,⟨Z1648,(R Z6318 u40 40),Z1648,Z1648⟩,⟨(R u52 Z2866 52),(R Z7194 u40 40),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z504,(R (R Z4797 u8 8) u72 72),Z504,Z504⟩,⟨(R u71 Z1186 71),Z5403,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u98 Z2160 98),(R Z6716 u6 6),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7337 u46 46),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z672,(R (R Z4903 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1383 91),Z5639,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R Z6821 u40 40),Z2392,Z2392⟩,⟨Z3280,Z7488,Z3280,Z3280⟩⟩,⟨⟨(R Z824 u72 72),Z5022,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1518,Z5850,Z1518,Z1518⟩,⟨(R Z2644 u116 116),(R Z6948 u6 6),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3495,(R (R Z7661 u40 40) u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,⟨Z1073,Z5340,Z1073,Z1073⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6398,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u121 Z2931 121),Z7222,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4826 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1228,Z5434,Z1228,Z1228⟩,⟨Z2224,Z6752,Z2224,Z2224⟩,⟨Z3187,(R Z7383 u46 46),Z3187,Z3187⟩⟩,⟨⟨Z710,Z4943,Z710,Z710⟩,⟨(R u27 Z1404 27),Z5739,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2430 u103 103),Z6851,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3305,(R Z7533 u46 46),Z3305,Z3305⟩⟩,⟨⟨Z898,Z5040,Z898,Z898⟩,⟨Z1540,Z5976,Z1540,Z1540⟩,⟨(R u52 Z2661 52),(R Z6970 u6 6),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3564,Z7704,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z7776 u46 46) u108 108),(R u65 Z26 65)⟩,⟨Z932,Z5093,Z932,Z932⟩,⟨(R u91 Z1584 91),(R Z6058 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u54 (R u38 Z2770 38) 54),(R Z7007 u6 6),(R u54 (R u38 Z2770 38) 54),(R u54 (R u38 Z2770 38) 54)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4746 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u54 Z1113 54),Z5367,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u52 Z1828 52),(R Z6501 u40 40),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2953 57),(R Z7273 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z608,(R (R Z4866 u8 8) u72 72),Z608,Z608⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5481,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6778,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3239,(R Z7428 u46 46),Z3239,Z3239⟩⟩,⟨⟨(R u71 Z758 71),Z4965,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1481,Z5780,Z1481,Z1481⟩,⟨Z2481,(R Z6905 u6 6),Z2481,Z2481⟩,⟨Z3352,Z7586,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7817 u40 40),Z88⟩,⟨Z989,Z5165,Z989,Z989⟩,⟨Z1629,Z6186,Z1629,Z1629⟩,⟨Z2847,(R Z7036 u6 6),Z2847,Z2847⟩⟩,⟨⟨Z486,(R (R Z4785 u8 8) u72 72),Z486,Z486⟩,⟨(R Z1147 u118 118),Z5387,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u121 Z2100 121),(R Z6610 u40 40),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7309,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z648,(R (R Z4888 u8 8) u72 72),Z648,Z648⟩,⟨Z1356,Z5508,Z1356,Z1356⟩,⟨Z2367,(R Z6800 u46 46),Z2367,Z2367⟩,⟨Z3268,(R Z7463 u40 40),Z3268,Z3268⟩⟩,⟨⟨(R Z801 u8 8),Z5005,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1506,Z5824,Z1506,Z1506⟩,⟨(R u54 (R u52 Z2542 52) 54),(R Z6933 u6 6),(R u54 (R u52 Z2542 52) 54),(R u54 (R u52 Z2542 52) 54)⟩,⟨Z3446,(R Z7635 u40 40),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨(R Z1039 u116 116),Z5318,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1652,(R Z6326 u46 46),Z1652,Z1652⟩,⟨(R u52 Z2877 52),Z7200,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z509,(R (R Z4802 u8 8) u72 72),Z509,Z509⟩,⟨(R u71 Z1193 71),Z5407,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2170,(R Z6720 u6 6),Z2170,Z2170⟩,⟨(R u121 Z3132 121),(R Z7345 u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z698,Z4909,Z698,Z698⟩,⟨(R u91 Z1388 91),Z5659,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6827,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3284,Z7503,Z3284,Z3284⟩⟩,⟨⟨(R Z828 u72 72),Z5027,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1524,Z5854,Z1524,Z1524⟩,⟨(R u52 Z2649 52),(R (R Z6953 u6 6) u46 46),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3521,(R (R Z7667 u46 46) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z191,Z3882,Z191,Z191⟩,⟨Z1086,Z5347,Z1086,Z1086⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨(R u121 Z2935 121),(R Z7231 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4834 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1234,Z5443,Z1234,Z1234⟩,⟨Z2229,(R Z6757 u108 108),Z2229,Z2229⟩,⟨Z3197,Z7400,Z3197,Z3197⟩⟩,⟨⟨Z714,Z4947,Z714,Z714⟩,⟨(R u91 Z1424 91),Z5748,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R (R Z6857 u40 40) u46 46),Z2435,Z2435⟩,⟨Z3309,(R Z7544 u40 40),Z3309,Z3309⟩⟩,⟨⟨Z908,Z5044,Z908,Z908⟩,⟨Z1544,(R Z6000 u40 40),Z1544,Z1544⟩,⟨(R u52 Z2665 52),(R (R Z6975 u6 6) u108 108),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3572,(R Z7710 u40 40),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7785 u46 46),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z5098,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1591 91),(R (R Z6070 u6 6) u40 40),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2811,(R (R Z7011 u6 6) u40 40),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4750 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1126,Z5372,Z1126,Z1126⟩,⟨(R u98 Z1857 98),Z6514,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2974 121),(R Z7282 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4871 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1321,Z5491,Z1321,Z1321⟩,⟨(R u101 Z2313 101),Z6782,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3247,Z7435,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z764 71),Z4980,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1493,Z5789,Z1493,Z1493⟩,⟨Z2485,(R (R Z6911 u6 6) u46 46),Z2485,Z2485⟩,⟨Z3359,(R Z7599 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R Z7825 u108 108),(R u1 Z104 1)⟩,⟨(R u52 Z1008 52),Z5176,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1640,(R Z6208 u108 108),Z1640,Z1640⟩,⟨(R Z2856 u103 103),(R Z7180 u40 40),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z492,(R (R Z4789 u8 8) u72 72),Z492,Z492⟩,⟨(R Z1173 u7 7),Z5393,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z2112 u97 97),(R Z6636 u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z3052,Z7323,Z3052,Z3052⟩⟩,⟨⟨Z657,(R (R Z4894 u8 8) u72 72),Z657,Z657⟩,⟨(R u27 Z1365 27),Z5596,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2376 u102 102),Z6809,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3272,(R Z7469 u108 108),Z3272,Z3272⟩⟩,⟨⟨Z807,Z5010,Z807,Z807⟩,⟨Z1510,Z5832,Z1510,Z1510⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R Z6938 u6 6) u40 40),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,⟨Z3470,Z7642,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨Z1053,Z5322,Z1053,Z1053⟩,⟨Z1656,Z6354,Z1656,Z1656⟩,⟨Z2905,(R Z7207 u40 40),Z2905,Z2905⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4806 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1203,Z5412,Z1203,Z1203⟩,⟨Z2207,(R (R Z6725 u6 6) u46 46),Z2207,Z2207⟩,⟨(R u121 Z3142 121),(R Z7362 u40 40),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z702,Z4917,Z702,Z702⟩,⟨(R u91 Z1392 91),Z5698,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,(R Z6832 u108 108),Z2414,Z2414⟩,⟨Z3296,Z7507,Z3296,Z3296⟩⟩,⟨⟨(R u1 Z842 1),Z5032,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1531,Z5865,Z1531,Z1531⟩,⟨(R u52 Z2653 52),(R Z6959 u6 6),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3539,(R Z7676 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4734 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1093 u69 69),Z5354,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6462 u40 40),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2939 121),(R Z7241 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z578,(R (R Z4847 u8 8) u72 72),Z578,Z578⟩,⟨Z1242,Z5460,Z1242,Z1242⟩,⟨Z2233,Z6763,Z2233,Z2233⟩,⟨(R Z3206 u118 118),(R Z7405 u46 46),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z718,Z4951,Z718,Z718⟩,⟨(R u91 Z1428 91),Z5752,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2454,(R (R Z6863 u46 46) u108 108),Z2454,Z2454⟩,⟨Z3313,(R Z7552 u46 46),Z3313,Z3313⟩⟩,⟨⟨Z913,Z5052,Z913,Z913⟩,⟨Z1548,Z6026,Z1548,Z1548⟩,⟨(R u52 Z2670 52),(R Z6981 u6 6),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3589,(R Z7716 u108 108),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33588 ok33588)
