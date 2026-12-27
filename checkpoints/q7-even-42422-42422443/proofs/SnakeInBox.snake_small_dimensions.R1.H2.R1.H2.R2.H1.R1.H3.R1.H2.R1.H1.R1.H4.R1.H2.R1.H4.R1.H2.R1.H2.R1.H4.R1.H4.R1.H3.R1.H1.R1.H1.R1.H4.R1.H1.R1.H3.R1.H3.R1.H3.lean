import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s20510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 999920075568562268) (lf 57349) (lf 57349)) (lf 1859747) (lf 7449731087) (lf 141304359002361)) (node (node (lf 1206988890263601156) (lf 891789697402585100) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 11879686285) (lf 6241869851) (lf 3522881)) (node (node (lf 10671546515) (lf 6493992588950267789338) (lf 10671546515) (lf 10671546515)) (lf 1466535) (lf 141302345474209) (lf 864776900026302492)) (node (node (lf 10537312397) (lf 999895880608383024) (lf 10537312397) (lf 10537312397)) (lf 11806492703664705503264) (lf 2056419) (lf 1071955127001006092))) (node (node (node (lf 1089541) (lf 6493947543058389352456) (lf 1089541) (lf 1089541)) (lf 8412526040113757855876) (lf 14430134419) (lf 3227913)) (node (node (lf 927828394321764486) (lf 720654011073822734) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819226767) (lf 68725987057693) (lf 3391829)) (node (node (lf 88520954912905) (lf 1153006175592775706) (lf 88520954912905) (lf 88520954912905)) (lf 8120639529) (lf 13208400242012121219110) (lf 1026915282704957484)) (node (node (lf 88521357615255) (lf 130855172161606) (lf 88521357615255) (lf 88521357615255)) (lf 15369674957) (lf 974951) (lf 891811142845382682))) (node (node (node (lf 1105927) (lf 990866690986868744) (lf 1105927) (lf 1105927)) (lf 31338833158153) (lf 2007253) (lf 3277077)) (node (node (lf 792721505079378060) (lf 140747018862606) (lf 792721505079378060) (lf 792721505079378060)) (lf 97318390276241) (lf 105785658228184424664186958) (lf 3342691)) (node (node (lf 120409073885339) (lf 10738073632) (lf 120409073885339) (lf 120409073885339)) (lf 16845856923) (lf 876645) (lf 9298023796645367906344)) (node (node (lf 8191210140627843104918) (lf 140752387571806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1035945575865442438) (lf 16980599019) (lf 891811143516471332))) (node (node (node (lf 40134925950983) (lf 81373255860236) (lf 40134925950983) (lf 40134925950983)) (lf 128655344124076) (lf 16711868629) (lf 3195173)) (node (node (lf 83418980840616371656237060) (lf 96766955749396) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 11363716797751741530148) (lf 53332690051105) (lf 3416479)) (node (node (lf 51129505521677) (lf 990882084149657636) (lf 51129505521677) (lf 51129505521677)) (lf 1135012671697289372) (lf 1144045712428351662) (lf 990890333439754248)) (node (lf 106113677910173) (lf 1794255) (lf 2089087) (lf 990900781685899334)))) (node (node (node (node (lf 286727) (lf 14899634270) (lf 286727) (lf 286727)) (lf 88255274378863047984037892) (lf 16040845519) (lf 9482770506747171569856)) (node (node (lf 918820095555379332) (lf 9395896332) (lf 918820095555379332) (lf 918820095555379332)) (lf 11142328850567662002214) (lf 16846135515) (lf 3227975)) (node (node (lf 14429642887) (lf 90170288537626) (lf 14429642887) (lf 14429642887)) (lf 2023615) (lf 106993846205060452603936802) (lf 810734804009386014)) (node (node (lf 8117288054694580748428) (lf 120958090969136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953526433) (lf 9224480056518695862450) (lf 16577052686))) (node (node (node (lf 1409392645) (lf 8117288043145546956808) (lf 1409392645) (lf 1409392645)) (lf 11342766243) (lf 64327672045589) (lf 3195149)) (node (node (lf 79724190736521) (lf 7305703364793423233038) (lf 79724190736521) (lf 79724190736521)) (lf 131404458745999) (lf 12839492372788973043740) (lf 3424599)) (node (node (lf 12416393365) (lf 130852219371546) (lf 12416393365) (lf 12416393365)) (lf 12953526441) (lf 1108016365720846502) (lf 1144037460319125600)) (node (node (lf 88521357582479) (lf 1071977664975962192) (lf 88521357582479) (lf 88521357582479)) (lf 125358554284164) (lf 2023655) (lf 990890334647713818))) (node (node (node (lf 4764852231) (lf 1152996279988125704) (lf 4764852231) (lf 4764852231)) (lf 92919941079177) (lf 14832803989) (lf 3490073)) (node (node (lf 1812111379) (lf 84672327663636) (lf 1812111379) (lf 1812111379)) (lf 797232803100295312) (lf 105785658228184424395685918) (lf 3539303)) (node (node (lf 981886983952629915) (lf 8781641058972081029152) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550840477) (lf 1024045) (lf 7822284277342989189172)) (node (lf 1318945) (lf 180324806475784) (lf 17114816699) (lf 990890335318802468))) (node (node (node (lf 110511187370119) (lf 84671790792716) (lf 110511187370119) (lf 110511187370119)) (lf 26941055082509) (lf 16711852233) (lf 3424553)) (node (node (lf 7822122132367603810436) (lf 990873288056635412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973625493) (lf 70925010313297) (lf 3539327)) (node (node (lf 10805813403) (lf 8191345250811324891172) (lf 10805813403) (lf 10805813403)) (lf 8523341883) (lf 909361) (lf 1071955126732570632)) (node (lf 7084274890716363292816) (lf 1810637) (lf 141304358985951) (lf 16577511494)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17181892736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 125906229469349) (lf 6510223433) (lf 3162371)) (node (node (lf 1171471) (lf 122055186694156) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 14967070875) (lf 3195211)) (node (node (lf 18143619751945) (lf 96767358402586) (lf 18143619751945) (lf 18143619751945)) (lf 1515577) (lf 15772475619) (lf 774711504548495400)) (node (node (lf 18144022421519) (lf 990900775847329862) (lf 18144022421519) (lf 18144022421519)) (lf 17248559265) (lf 16712114405) (lf 98416223453204))) (node (node (node (lf 11074084997) (lf 738665111048454152) (lf 11074084997) (lf 11074084997)) (lf 11745419427) (lf 1745107) (lf 3326221)) (node (node (lf 97316511015049) (lf 8781541969884674048014) (lf 97316511015049) (lf 97316511015049)) (lf 4362477615) (lf 8265136760400524181660) (lf 3277149)) (node (node (lf 12416393353) (lf 792721500716531744) (lf 12416393353) (lf 12416393353)) (lf 1531963) (lf 909419) (lf 7822194192156302082076)) (node (node (lf 122608365609119) (lf 15972810832) (lf 122608365609119) (lf 122608365609119)) (lf 98530627489893313900199942) (lf 141303956283577) (lf 98417028759584))) (node (node (node (lf 13355786375) (lf 130851011411976) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 12618104419007622332438) (lf 3277083)) (node (node (lf 10403094675) (lf 6493992585651732906004) (lf 10403094675) (lf 10403094675)) (lf 483379) (lf 8265145767599913156766) (lf 3391859)) (node (node (lf 18143888236565) (lf 140748226822176) (lf 18143888236565) (lf 18143888236565)) (lf 16980074653) (lf 8523735147) (lf 806225706286743560)) (node (lf 53330676293663) (lf 1646729) (lf 8389566557) (lf 135801497845808))) (node (node (node (lf 7379454317793297612932) (lf 87970325725196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686309) (lf 1008923978503880856) (lf 3359031)) (node (node (lf 7822230220957885309060) (lf 1153002877057892372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 516153) (lf 15101321437) (lf 1008892084880957468)) (node (node (lf 10537361549) (lf 130852890460196) (lf 10537361549) (lf 10537361549)) (lf 12819325087) (lf 663601) (lf 1112473779751305228)) (node (lf 8265006124671624741008) (lf 6376005711) (lf 140203773386943) (lf 135804584968272)))) (node (node (node (node (lf 1204359) (lf 78074452492296) (lf 1204359) (lf 1204359)) (lf 8412526040113757855906) (lf 14430150867) (lf 3547567)) (node (node (lf 9961593105864873598986) (lf 81373390077966) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 131404458762415) (lf 1810525) (lf 3211601)) (node (node (lf 10268893333) (lf 990876586591518746) (lf 10268893333) (lf 10268893333)) (lf 4362543145) (lf 15369789605) (lf 864783497096069160)) (node (node (lf 17044242358287) (lf 1153030364848586822) (lf 17044242358287) (lf 17044242358287)) (lf 9445602264933327044768) (lf 16443547829) (lf 16577101844))) (node (node (node (lf 1155205) (lf 96766150443016) (lf 1155205) (lf 1155205)) (lf 8486285992611741450374) (lf 14295916693) (lf 3260687)) (node (node (lf 97317584773261) (lf 120955809267726) (lf 97317584773261) (lf 97317584773261)) (lf 97318524526737) (lf 9298167940976408625308) (lf 3277151)) (node (node (lf 85232590831888008332066826) (lf 891800692518862880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1532059) (lf 16846282987) (lf 9150593952646429409308)) (node (node (lf 122606218043535) (lf 130856648556636) (lf 122606218043535) (lf 122606218043535)) (lf 1035945575865450695) (lf 8389615675) (lf 10738393120))) (node (node (node (lf 13355901063) (lf 5903624713299868942348) (lf 13355901063) (lf 13355901063)) (lf 828755251310133384) (lf 14967038103) (lf 3178785)) (node (node (lf 7748434236364146507923) (lf 90169885884436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532083) (lf 9371950412022486253726) (lf 3424633)) (node (node (lf 51129237069845) (lf 891802891542118436) (lf 51129237069845) (lf 51129237069845)) (lf 16979959965) (lf 1144045712696983758) (lf 74772159815688)) (node (lf 10625756950164884652056) (lf 12175328519692063621130) (lf 17249050869) (lf 16577331248))) (node (node (node (lf 122891) (lf 792710505600253964) (lf 122891) (lf 122891)) (lf 11611185293) (lf 1117015867118911640) (lf 3522875)) (node (node (lf 10268893331) (lf 130851816718356) (lf 10268893331) (lf 10268893331)) (lf 1564857) (lf 15101321377) (lf 711654512695427100)) (node (node (lf 10805813397) (lf 8191246178216592326704) (lf 10805813397) (lf 10805813397)) (lf 17114325151) (lf 2007251) (lf 999897532962947084)) (node (lf 11208532131) (lf 7449731143) (lf 2105473) (lf 2023504))))) (node (node (node (node (node (lf 155653) (lf 14765416540) (lf 155653) (lf 155653)) (lf 1351717) (lf 14966972615) (lf 141304358969569)) (node (node (lf 1206988891270258698) (lf 108861046964236) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1433647) (lf 6376087579) (lf 3547567)) (node (node (lf 14429642899) (lf 7305649328194964455450) (lf 14429642899) (lf 14429642899)) (lf 1466519) (lf 17248821409) (lf 1008892088102420508)) (node (node (lf 121506572181645) (lf 11811815472) (lf 121506572181645) (lf 121506572181645)) (lf 11806492703664302850080) (lf 2056371) (lf 1153019920293822476))) (node (node (node (lf 872488965) (lf 693629114774667272) (lf 872488965) (lf 872488965)) (lf 3154452519) (lf 981902380739747986) (lf 3260681)) (node (node (lf 927837190414786694) (lf 87970459942926) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 68725718556701) (lf 3490133)) (node (node (lf 10805780629) (lf 120956614574106) (lf 10805780629) (lf 10805780629)) (lf 12416622761) (lf 131407143526599) (lf 1135001673762045996)) (node (node (lf 88521357615247) (lf 140750776959046) (lf 88521357615247) (lf 88521357615247)) (lf 125358554317000) (lf 974935) (lf 1112497969947000858))) (node (node (node (lf 1006706695) (lf 999873890375827464) (lf 1006706695) (lf 1006706695)) (lf 10920724719606218145828) (lf 1745045) (lf 3326229)) (node (node (lf 792721505079378056) (lf 5903651739295679725588) (lf 792721505079378056) (lf 792721505079378056)) (lf 106114751766673) (lf 105784551419033653416149022) (lf 3359079)) (node (node (lf 102815008776339) (lf 1071944679627030560) (lf 102815008776339) (lf 102815008776339)) (lf 12953542829) (lf 1024107) (lf 8265096202707324796972)) (node (node (lf 8191210140627843104910) (lf 140753461313646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1646665) (lf 16980599003) (lf 1112497970618089508))) (node (node (node (lf 9740061028098481635332) (lf 5903651734897633214476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 128655344107682) (lf 14430150809) (lf 3227941)) (node (node (lf 86321931657363) (lf 891794095449096212) (lf 86321931657363) (lf 86321931657363)) (lf 11363716796102272647188) (lf 70925010329681) (lf 3359103)) (node (node (lf 51129237020685) (lf 999889283538616356) (lf 51129237020685) (lf 51129237020685)) (lf 4362592315) (lf 9372022478413690945710) (lf 999897532694511624)) (node (lf 123705863954589) (lf 1925327) (lf 70927023726687) (lf 999907980940656710)))) (node (node (node (node (lf 548871) (lf 16577708126) (lf 548871) (lf 548871)) (lf 125905424130211) (lf 14966972559) (lf 1157564759124213952)) (node (node (lf 918828891648401540) (lf 1071933684510752780) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 14832853147) (lf 3375433)) (node (node (lf 7895918115861830975622) (lf 7305703371390492999706) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1368215) (lf 15504023779) (lf 900806796556959774)) (node (node (lf 1302559) (lf 122057602613296) (lf 1302559) (lf 1302559)) (lf 17248559289) (lf 8121131061) (lf 792714901700608020))) (node (node (node (lf 2483134469) (lf 8191075019440519381000) (lf 2483134469) (lf 2483134469)) (lf 11745435815) (lf 12544308438262509879316) (lf 3244301)) (node (node (lf 88520417992845) (lf 792711605111881742) (lf 88520417992845) (lf 88520417992845)) (lf 1450033) (lf 12839492374438441811996) (lf 3539287)) (node (node (lf 101715631349897) (lf 140747824168986) (lf 101715631349897) (lf 101715631349897)) (lf 12953526425) (lf 1108012517094375590) (lf 6198817661073102192664)) (node (node (lf 122606352326807) (lf 1153042459476590672) (lf 122606352326807) (lf 122606352326807)) (lf 125358554316932) (lf 2023639) (lf 12013748250))) (node (node (node (lf 9597689991) (lf 120955406614536) (lf 9597689991) (lf 9597689991)) (lf 97318121824393) (lf 16443416725) (lf 3162395)) (node (node (lf 1812127763) (lf 720657309608706068) (lf 1812127763) (lf 1812127763)) (lf 864788446912544912) (lf 123710025195679) (lf 3309933)) (node (node (lf 981886983818403986) (lf 122056528871456) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980074677) (lf 1639378441198141484) (lf 7896071253637961613364)) (node (lf 18144022470681) (lf 1646791) (lf 2072701) (lf 12013830180))) (node (node (node (lf 6198790635083801870468) (lf 6493974566855176880140) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 14295834777) (lf 3440943)) (node (node (lf 7822230220957885309074) (lf 999880487445594132) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12148056213) (lf 53332555735073) (lf 85771571191836)) (node (node (lf 121506840682651) (lf 120957285662756) (lf 121506840682651) (lf 121506840682651)) (lf 4228243487) (lf 7449747505) (lf 1153019920025387016)) (node (lf 8264866511433774596240) (lf 1679501) (lf 141304358887647) (lf 120958292295760)))) (node (node (node (node (lf 1106053) (lf 7305541231908302716936) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 1513262256791076936) (lf 3195139)) (node (node (lf 9961448981879698046982) (lf 130851279847436) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 97318524477583) (lf 14698569883) (lf 3260747)) (node (node (lf 10330428900450345598996) (lf 891797393983979546) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825639465) (lf 15504007331) (lf 783718703803252776)) (node (node (lf 34636831121423) (lf 999907975236288582) (lf 34636831121423) (lf 34636831121423)) (lf 106115288670369) (lf 16980549861) (lf 135799618797588))) (node (node (node (lf 1122437) (lf 90169080578056) (lf 1122437) (lf 1122437)) (lf 15503515811) (lf 14295916693) (lf 3162383)) (node (node (lf 97317584773263) (lf 990869989521752078) (lf 97317584773263) (lf 97317584773263)) (lf 4362477613) (lf 9298167940976811344028) (lf 3342685)) (node (node (lf 6789122479188201341064) (lf 8117360113933724549152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414197357364863026) (lf 876643) (lf 8264916049926136627228)) (node (node (lf 87421577519247) (lf 17180917840) (lf 87421577519247) (lf 87421577519247)) (lf 98531217785703672605851654) (lf 17249018041) (lf 135800424103968))) (node (node (node (lf 10134610055) (lf 140746616209416) (lf 10134610055) (lf 10134610055)) (lf 101716705222793) (lf 14967038163) (lf 3293467)) (node (node (lf 14161191059) (lf 7305649324896429572116) (lf 14161191059) (lf 14161191059)) (lf 417827) (lf 9371954918371161194654) (lf 3539315)) (node (node (lf 18143888236557) (lf 792723699739787300) (lf 18143888236557) (lf 18143888236557)) (lf 16980123829) (lf 7449960495) (lf 1112477078017802248)) (node (lf 53328528777241) (lf 745551) (lf 17249050875) (lf 11811577904))) (node (node (node (lf 7379454317793767399558) (lf 738667310071709708) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1450157) (lf 1117015867253227672) (lf 3424567)) (node (node (lf 2080579607) (lf 120956211920916) (lf 2080579607) (lf 2080579607)) (lf 466967) (lf 141302345490653) (lf 864785690951942188)) (node (node (lf 121506572230797) (lf 140748495257636) (lf 121506572230797) (lf 121506572230797)) (lf 17114325179) (lf 1007699) (lf 891811141905858572)) (node (lf 8265006124671490523280) (lf 7449747535) (lf 9445881521099734106334) (lf 655411)))) (node (node (node (node (lf 1335431) (lf 666607517010395144) (lf 1335431) (lf 1335431)) (lf 8412490009117514285188) (lf 14698586323) (lf 3383707)) (node (node (lf 81605370723245044522893318) (lf 8781316789903305113614) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 131403519221903) (lf 53332555816989) (lf 3244369)) (node (node (lf 88520954929289) (lf 999883785980477466) (lf 88520954929289) (lf 88520954929289)) (lf 4362543129) (lf 16443547813) (lf 1134999474738790440)) (node (node (lf 34636696870927) (lf 120959567364166) (lf 34636696870927) (lf 34636696870927)) (lf 581699) (lf 16443416757) (lf 1071955127537877012))) (node (node (node (lf 11074183301) (lf 8781442887394336833544) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 1810645) (lf 3326223)) (node (node (lf 97317584773257) (lf 122055320911886) (lf 97317584773257) (lf 97317584773257)) (lf 97318524493969) (lf 1826911) (lf 3318163)) (node (node (lf 85232590957989897477251082) (lf 108862389141536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 2056379) (lf 1958123) (lf 8264916056523206393896)) (node (node (lf 122608365592719) (lf 140752253354076) (lf 122608365592719) (lf 122608365592719)) (lf 963883583378350214) (lf 8523833403) (lf 16577200160))) (node (node (node (lf 13356032135) (lf 6493920523659648335884) (lf 13356032135) (lf 13356032135)) (lf 828759099802157192) (lf 14430036119) (lf 3211553)) (node (node (lf 1220629) (lf 8781388850795878055956) (lf 1220629) (lf 1220629)) (lf 1466531) (lf 1843297) (lf 3449251)) (node (node (lf 51129237069837) (lf 8191246171619522560036) (lf 51129237069837) (lf 51129237069837)) (lf 864793395117523100) (lf 1144045712696983726) (lf 98415418146824)) (node (lf 10625756967207516225564) (lf 1695949) (lf 17249050845) (lf 108857020432435))) (node (node (node (lf 221195) (lf 8117360102938608271372) (lf 221195) (lf 221195)) (lf 1417357) (lf 1794139) (lf 3350935)) (node (node (lf 10671562903) (lf 140747421515796) (lf 10671562903) (lf 10671562903)) (lf 1515687) (lf 141302345490593) (lf 756690508969213980)) (node (node (lf 121506840682645) (lf 108863462883376) (lf 121506840682645) (lf 121506840682645)) (lf 1581121) (lf 2007219) (lf 9395658764)) (node (lf 1351843) (lf 5302181903) (lf 8658083965) (lf 130853897093200))))) (node (node (node (node (node (lf 548869) (lf 16577691740) (lf 548869) (lf 548869)) (lf 29139809902627) (lf 16040714439) (lf 1157564759124410592)) (node (node (lf 9887652997285959254020) (lf 990868890010124300) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 61026184060943) (lf 14967087323) (lf 3162439)) (node (node (lf 10671546503) (lf 738675006653104154) (lf 10671546503) (lf 10671546503)) (lf 1564839) (lf 1153045214564941984) (lf 1116978479159509020)) (node (node (lf 14832345237) (lf 1071953475720052784) (lf 14832345237) (lf 14832345237)) (lf 106115691323553) (lf 1859795) (lf 98415820800014))) (node (node (node (lf 1409359877) (lf 84671522357256) (lf 1409359877) (lf 1409359877)) (lf 6912548903) (lf 1744981) (lf 3326217)) (node (node (lf 927837191354318991) (lf 8781370833098833657870) (lf 927837191354318991) (lf 927837191354318991)) (lf 16040452239) (lf 12839366271999406669852) (lf 3359063)) (node (node (lf 101715094446217) (lf 8781641055673546145818) (lf 101715094446217) (lf 101715094446217)) (lf 12416622745) (lf 131407143297191) (lf 1008911879311720512)) (node (node (lf 105014166282395) (lf 999920069864292432) (lf 105014166282395) (lf 105014166282395)) (lf 116561924391044) (lf 2040055) (lf 98416626106394))) (node (node (node (lf 4764803079) (lf 9127460872) (lf 4764803079) (lf 4764803079)) (lf 10920724719606218145800) (lf 16443416725) (lf 3375385)) (node (node (lf 792721505079361672) (lf 693635711844433940) (lf 792721505079361672) (lf 792721505079361672)) (lf 7084346957107568115856) (lf 105785658228184424664186910) (lf 3424615)) (node (node (lf 837756402579759250) (lf 1153009474127659040) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953542813) (lf 876589) (lf 9298113870836938735660)) (node (lf 8191210140627843072142) (lf 44535120453641) (lf 17114816747) (lf 98417297195044))) (node (node (node (lf 9740205143286557491204) (lf 693631313797922828) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 128655344124066) (lf 15101255833) (lf 3309861)) (node (node (lf 86321931657349) (lf 108861583835156) (lf 86321931657349) (lf 86321931657349)) (lf 12416622757) (lf 53332689952801) (lf 3383707)) (node (node (lf 88521223397525) (lf 11006509092) (lf 88521223397525) (lf 88521223397525)) (lf 4362592287) (lf 1056879) (lf 12013600776)) (node (lf 123705863954577) (lf 1925339) (lf 115457138711704186634747966) (lf 1112511167039520838)))) (node (node (node (node (lf 286739) (lf 15973376110) (lf 286739) (lf 286739)) (lf 125906229436579) (lf 16040714383) (lf 1157564758855778496)) (node (node (lf 918828892453732493) (lf 1152998479011381260) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819243183) (lf 14967070931) (lf 3424585)) (node (node (lf 1253401) (lf 792718202181648410) (lf 1253401) (lf 1253401)) (lf 2023575) (lf 15772459235) (lf 954849992085504030)) (node (node (lf 18144022454287) (lf 130853695766576) (lf 18144022454287) (lf 18144022454287)) (lf 12953460897) (lf 7852433461) (lf 792714906264010772))) (node (node (node (lf 9463472261) (lf 87970057289736) (lf 9463472261) (lf 9463472261)) (lf 11342766215) (lf 1531287650685304852) (lf 3260685)) (node (node (lf 97316511015053) (lf 96766553096206) (lf 97316511015053) (lf 97316511015053)) (lf 26941189365801) (lf 139103053652125) (lf 3178845)) (node (node (lf 10805780617) (lf 738678305187987488) (lf 10805780617) (lf 10805780617)) (lf 12416524441) (lf 1108016365720617126) (lf 7084360455804573614104)) (node (node (lf 105014166282383) (lf 14898937936) (lf 105014166282383) (lf 105014166282383)) (lf 1630279) (lf 13872528070710259515448) (lf 16577151002))) (node (node (node (lf 10134560903) (lf 122054918258696) (lf 10134560903) (lf 10134560903)) (lf 101716705222821) (lf 1761367) (lf 3195163)) (node (node (lf 5570256915) (lf 8117288049742616723476) (lf 5570256915) (lf 5570256915)) (lf 864788446912512144) (lf 140202699612319) (lf 3285391)) (node (node (lf 981886983952621714) (lf 8781650066171335786528) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550774941) (lf 1957999) (lf 9150449850652492824628)) (node (lf 53328528793629) (lf 13490512009) (lf 8389615709) (lf 16577232932))) (node (node (node (lf 7379382255801213173892) (lf 720652911562194956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288702989) (lf 16711852185) (lf 3391797)) (node (node (lf 7822230218758660702340) (lf 9932767252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16443154581) (lf 70925010313249) (lf 86871082819614)) (node (node (lf 10537361557) (lf 8781641061171104284708) (lf 10537361557) (lf 10537361557)) (lf 12953575599) (lf 1056849) (lf 806225706555179020)) (node (lf 8265006124671624773784) (lf 14832738445) (lf 141304358887615) (lf 135804450734160)))) (node (node (node (node (lf 1204357) (lf 630578719991365640) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 5839167571) (lf 3227907)) (node (node (lf 9961593097067773902854) (lf 140746884644876) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 131403519221927) (lf 16846119067) (lf 3342667)) (node (node (lf 10330428896601853558792) (lf 108861986488346) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825639449) (lf 1053968771944571042) (lf 810740301567524904)) (node (node (lf 52229017165839) (lf 13288210502) (lf 52229017165839) (lf 52229017165839)) (lf 141300197695665) (lf 16980549813) (lf 990890334245060628))) (node (node (node (lf 10000375941) (lf 7305703361494888349704) (lf 10000375941) (lf 10000375941)) (lf 15503581351) (lf 14832804051) (lf 3211535)) (node (node (lf 88520417976457) (lf 9530114062) (lf 88520417976457) (lf 88520417976457)) (lf 4362477609) (lf 9298167940976811278492) (lf 3162463)) (node (node (lf 1269787) (lf 8191147090228696973344) (lf 1269787) (lf 1269787)) (lf 1564859) (lf 1007723) (lf 9297933718055750565916)) (node (node (lf 105014032031887) (lf 1153052355081388112) (lf 105014032031887) (lf 105014032031887)) (lf 98531217821735768159698950) (lf 1153058410315284664) (lf 10737836064))) (node (node (node (lf 11208351879) (lf 78074720927756) (lf 11208351879) (lf 11208351879)) (lf 828759099802173604) (lf 14430134471) (lf 3326235)) (node (node (lf 10403111059) (lf 738671708118220820) (lf 10403111059) (lf 10403111059)) (lf 417811) (lf 9371954918371161129118) (lf 3252619)) (node (node (lf 51129505521691) (lf 8117360116132747804708) (lf 51129505521691) (lf 51129505521691)) (lf 12953428125) (lf 7449927727) (lf 806234502379896840)) (node (lf 53330676293657) (lf 647179) (lf 16980599005) (lf 12013928496))) (node (node (node (lf 7379454317793767399556) (lf 90169349013516) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11879686285) (lf 1117010369560772760) (lf 3522871)) (node (node (lf 5838675991) (lf 8781641052375011262484) (lf 5838675991) (lf 5838675991)) (lf 93696104730989123072213014) (lf 123710025212065) (lf 702645114417414168)) (node (node (lf 14832345243) (lf 891809488611885104) (lf 14832345243) (lf 14832345243)) (lf 12819226783) (lf 811091) (lf 98415686582284)) (node (lf 1335331) (lf 5436465167) (lf 9445881521099734106302) (lf 1466448)))) (node (node (node (node (lf 1335443) (lf 81372987424776) (lf 1335443) (lf 1335443)) (lf 8412526037914533249156) (lf 14295916691) (lf 3178761)) (node (node (lf 96216999387271) (lf 693632413309550606) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 68725987057749) (lf 3342673)) (node (node (lf 10805780631) (lf 10335420442) (lf 10805780631) (lf 10805780631)) (lf 8120705081) (lf 134155788370084) (lf 900814493138354220)) (node (node (lf 52228882915343) (lf 122059079008326) (lf 52228882915343) (lf 52228882915343)) (lf 680003) (lf 991351) (lf 1153019920830693396))) (node (node (node (lf 1220741) (lf 891787498379329544) (lf 1220741) (lf 1220741)) (lf 22542605918217) (lf 16443482325) (lf 3178773)) (node (node (lf 720655664502898824) (lf 8781650056275731136526) (lf 720655664502898824) (lf 720655664502898824)) (lf 106114751783057) (lf 53332690034775) (lf 3342687)) (node (node (lf 85232590957988797898440714) (lf 990879885126402080) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16845856923) (lf 1925347) (lf 9297942731852075089960)) (node (node (lf 7010483411371519295630) (lf 9445804943405474496604) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1035941177416278150) (lf 8255266875) (lf 792723697793630244))) (node (node (node (lf 7305658333200028598407) (lf 666609716033650700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102266259734690) (lf 9076798001593970114710) (lf 3277089)) (node (node (lf 83417800140907063963435012) (lf 7305703368091958116372) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466515) (lf 53332690051153) (lf 3187075)) (node (node (lf 18143888187405) (lf 108862657576996) (lf 18143888187405) (lf 18143888187405)) (lf 1135012671697354924) (lf 1076488969238724782) (lf 74774777298952)) (node (lf 10625756967207516209176) (lf 1794253) (lf 16980549853) (lf 108863664291910))) (node (node (node (lf 1155085) (lf 8191147079233580695564) (lf 1155085) (lf 1155085)) (lf 11879686309) (lf 6376104027) (lf 3408193)) (node (node (lf 10268893319) (lf 8117288053041151606810) (lf 10268893319) (lf 10268893319)) (lf 1515671) (lf 17248821469) (lf 774704907478728732)) (node (node (lf 10805813389) (lf 8781541988576371720240) (lf 10805813389) (lf 10805813389)) (lf 11806492703664705568816) (lf 2023651) (lf 12013633548)) (node (lf 15235063971) (lf 7449862223) (lf 8658083905) (lf 135805658841168))))) (node (node (node (node (node (lf 155655) (lf 1071977669606621276) (lf 155655) (lf 155655)) (lf 88253503491431971867082756) (lf 13893165199) (lf 1157564759124410560)) (node (node (lf 774704907479523460) (lf 999876089399083020) (lf 774704907479523460) (lf 774704907479523460)) (lf 61026049777679) (lf 14832853203) (lf 3211591)) (node (node (lf 14429708439) (lf 8117306067439661121562) (lf 14429708439) (lf 14429708439)) (lf 1564823) (lf 7181492323) (lf 756691608480841758)) (node (node (lf 14832345229) (lf 8191345257408394657840) (lf 14832345229) (lf 14832345229)) (lf 141300197744817) (lf 1859763) (lf 12013649934))) (node (node (node (lf 2483101701) (lf 720650712538939400) (lf 2483101701) (lf 2483101701)) (lf 6912598055) (lf 51132995624981) (lf 3178765)) (node (node (lf 927837191354310790) (lf 90169483231246) (lf 927837191354310790) (lf 927837191354310790)) (lf 131403384938639) (lf 12839492374438441861148) (lf 3408215)) (node (node (lf 10268876937) (lf 122056126218266) (lf 10268876937) (lf 10268876937)) (lf 16711622837) (lf 1108016365720846534) (lf 1008916277358231624)) (node (node (lf 122606352326811) (lf 14764703824) (lf 122606352326811) (lf 122606352326811)) (lf 125358017413252) (lf 2089207) (lf 135800021450778))) (node (node (node (lf 1543626759) (lf 1071931485487497224) (lf 1543626759) (lf 1543626759)) (lf 97318121824421) (lf 16443482325) (lf 3408153)) (node (node (lf 1204243) (lf 8117261028144852451348) (lf 1204243) (lf 1204243)) (lf 864788446912544936) (lf 105785658228184424664121374) (lf 3506535)) (node (node (lf 981871590655615122) (lf 120957017227296) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550840493) (lf 1024101) (lf 9298167914032467279916)) (node (lf 8191210140077751713934) (lf 180325276262470) (lf 17114816731) (lf 135800692539428))) (node (node (node (lf 9740205152082650513412) (lf 8117261023746805940236) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1417261) (lf 16711868617) (lf 3375401)) (node (node (lf 6641530511650192507012) (lf 8781541973183208931348) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416622741) (lf 70925010329633) (lf 3441023)) (node (node (lf 88521223397517) (lf 1153011673150914596) (lf 88521223397517) (lf 88521223397517)) (lf 8523358271) (lf 909393) (lf 16577003528)) (node (lf 88521223381137) (lf 128657491869900) (lf 141304358985967) (lf 13289021510)))) (node (node (node (node (lf 548883) (lf 16577839214) (lf 548883) (lf 548883)) (lf 125905692598437) (lf 6510223439) (lf 1157563659344150720)) (node (node (lf 918828892453707908) (lf 120955675049996) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 16846151899) (lf 3162443)) (node (node (lf 18143619768329) (lf 8117360110635189665818) (lf 18143619768329) (lf 18143619768329)) (lf 9076653869361316282518) (lf 15369789603) (lf 963857191340261406)) (node (node (lf 52229017165851) (lf 140749300564016) (lf 52229017165851) (lf 52229017165851)) (lf 17248559281) (lf 16980582645) (lf 891811142442729492))) (node (node (node (lf 10000343173) (lf 9445453616455050592264) (lf 10000343173) (lf 10000343173)) (lf 15503532199) (lf 14832804051) (lf 3293453)) (node (node (lf 88520417992841) (lf 108861181181966) (lf 88520417992841) (lf 88520417992841)) (lf 3288719401) (lf 9298167940976811344076) (lf 3195229)) (node (node (lf 12416458905) (lf 90170691190816) (lf 12416458905) (lf 12416458905)) (lf 16711622825) (lf 1925227) (lf 7084261378811794538524)) (node (node (lf 122606352326799) (lf 1071978764487606352) (lf 122606352326799) (lf 122606352326799)) (lf 98531217821735768226848834) (lf 17249018101) (lf 1071955127940530202))) (node (node (node (lf 11208302727) (lf 8781650052977196253192) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 12618104422856248672278) (lf 3244315)) (node (node (lf 10134659219) (lf 87970862596116) (lf 10134659219) (lf 10134659219)) (lf 434227) (lf 9371954918371161194702) (lf 3359091)) (node (node (lf 1286173) (lf 130852622024736) (lf 1286173) (lf 1286173)) (lf 16980074669) (lf 7449960551) (lf 806221308240166920)) (node (lf 53328528793625) (lf 13490512009) (lf 8658067549) (lf 1071955128611618852))) (node (node (node (lf 7379454313395251101828) (lf 8117288045344570212364) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3020201997) (lf 1117015867253227720) (lf 3506485)) (node (node (lf 7822230220957683957892) (lf 1071938082557263892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9002839869819446395028) (lf 70925010214945) (lf 711654507528044572)) (node (node (lf 121506572230805) (lf 122056797306916) (lf 121506572230805) (lf 121506572230805)) (lf 12953575583) (lf 1056817) (lf 806229005090111500)) (node (lf 8265006124671624773776) (lf 5436465223) (lf 140204578824415) (lf 122057803939920)))) (node (node (node (node (lf 1335429) (lf 76974940848136) (lf 1335429) (lf 1335429)) (lf 6641602578041397330052) (lf 6107619411) (lf 3514795)) (node (node (lf 9961593105863866925062) (lf 666610815545278478) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 105015240155279) (lf 9224371956933029675162) (lf 3178833)) (node (node (lf 84122774184073) (lf 8781541976481743814682) (lf 84122774184073) (lf 84122774184073)) (lf 8120639541) (lf 1876069) (lf 837761899331797032)) (node (node (lf 52231030448159) (lf 1071965570347958342) (lf 52231030448159) (lf 52231030448159)) (lf 141300197630113) (lf 16443547861) (lf 999897533499818004))) (node (node (node (lf 11074117765) (lf 792708306576998408) (lf 11074117765) (lf 11074117765)) (lf 15503515783) (lf 121510330785941) (lf 3244303)) (node (node (lf 97316510998665) (lf 1152999578523009038) (lf 97316510998665) (lf 97316510998665)) (lf 97318524526761) (lf 9298154428528259072156) (lf 3211615)) (node (node (lf 85231410240267290920763402) (lf 96767761055776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12819325083) (lf 16040943843) (lf 8265006121918684200988)) (node (node (lf 122606218076303) (lf 122060555403356) (lf 122606218076303) (lf 122606218076303)) (lf 127008023060679) (lf 8523849851) (lf 12013797408))) (node (node (node (lf 13355835527) (lf 5682263784414951669772) (lf 13355835527) (lf 13355835527)) (lf 792726454291169416) (lf 14967038151) (lf 3440927)) (node (node (lf 14161240211) (lf 8117306064141126238228) (lf 14161240211) (lf 14161240211)) (lf 1482931) (lf 9371954918370892693662) (lf 3408249)) (node (node (lf 15944730714125) (lf 96768029491236) (lf 15944730714125) (lf 15944730714125)) (lf 12148121757) (lf 140203773452463) (lf 891811141637423112)) (node (lf 10625612834976808796184) (lf 876635) (lf 141304224719069) (lf 11812134960))) (node (node (node (lf 106507) (lf 7305703363693911605260) (lf 106507) (lf 106507)) (lf 1417381) (lf 1117015867253129368) (lf 3391803)) (node (node (lf 5838725143) (lf 122055723565076) (lf 5838725143) (lf 5838725143)) (lf 1515699) (lf 17248821471) (lf 711652313672171544)) (node (node (lf 88521223348365) (lf 8117459201921619902512) (lf 88521223348365) (lf 88521223348365)) (lf 17114325167) (lf 111830139851395718072385586) (lf 135799081926668)) (node (lf 6644080675) (lf 6375989319) (lf 9445881521099733975230) (lf 974928)))) (node (node (node (node (lf 89070240841860) (lf 8781316786604770230280) (lf 89070240841860) (lf 89070240841860)) (lf 8412526040113556504708) (lf 14698602707) (lf 3211529)) (node (node (lf 783713206245908614) (lf 84671925010446) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040452263) (lf 53332555767837) (lf 3375445)) (node (node (lf 10268893321) (lf 1071941381092147226) (lf 10268893321) (lf 10268893321)) (lf 3825541145) (lf 1892455) (lf 1008900884195442732)) (node (node (lf 86441664369572614550798358) (lf 8781650087062056714310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 811075) (lf 1040503) (lf 806234503587856410))) (node (node (node (lf 1351813) (lf 108860778528776) (lf 1351813) (lf 1351813)) (lf 26940786647049) (lf 14832803989) (lf 3227925)) (node (node (lf 792713258540826760) (lf 130851414065166) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751766697) (lf 53332690001951) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 999887084515360800) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12819325083) (lf 2056427) (lf 8265006128515753967656)) (node (node (lf 8191075032088930599054) (lf 130856782774366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1035945575462789254) (lf 17114833147) (lf 792723702357032996))) (node (node (node (lf 1122313) (lf 8117234002149041668108) (lf 1122313) (lf 1122313)) (lf 128654538801314) (lf 15101255893) (lf 3326241)) (node (node (lf 83418980732527781374738436) (lf 792714903646765076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 70925010329693) (lf 3219847)) (node (node (lf 51129505521685) (lf 8781541981979301953572) (lf 51129505521685) (lf 51129505521685)) (lf 1135012671697354908) (lf 1144045712696787118) (lf 135798813491208)) (node (lf 88521357631633) (lf 1925325) (lf 1153060609606975708) (lf 108859637760070))) (node (node (node (lf 1206980094170578948) (lf 96766418878476) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 97318390243469) (lf 6241869907) (lf 3440961)) (node (node (lf 14429659287) (lf 87971265249306) (lf 14429659287) (lf 14429659287)) (lf 1564851) (lf 15101304993) (lf 810733704497758236)) (node (node (lf 14832378013) (lf 990888681219424304) (lf 14832378013) (lf 14832378013)) (lf 11806492703664705568800) (lf 2023603) (lf 16577036300)) (node (lf 1368227) (lf 6375989263) (lf 70926889590849) (lf 140754065293392))))))
set_option maxRecDepth 524288 in
private def p20510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1952321c67b0c8518ee33d863a8ce71b7c33940118dbe0042330c6df0cc11a4635f86a28cef1b8433b46158daa1852344c6d50d11184e36e86128c231b74308468f8dba1ad22bbc6d30aed1426360850887b31a4c1ec46738d220f62309c68f07b10bd633982f48023184c00846158c2a0042308c611002127661fd807913b12b5e01983a693db16a44f6425b8b52096a2f9c5a70be517d62d385f481b30b7406c452b8b5214aa293c5a90a4d271e2d489c68a5316a4294445d8b561172153c40d054d1b360598057080e277a35cc6cd0d71284e03b81570192284c0424ad584e2280a569c3cf00d92b46138821a888f00fc1f484470a360eaa567c4ff14d92b3620283e6890f12242434acb87962892536c3e914d928262018a0894030f6c1f084b083df02cc0d18a0103de006406a83850726027c149830e959310ec1d54a278816121427a8a26840b081406e4ac7881a0a6c2ae4a47881a291a562c03307d210ec561c3d107492b061c98abe812f012403c839b0c3e18d4343806500ce025404b83b101ea0dac111867083d701e430f863500ca0254086818b03d52afe0268abe811b09d40464abf809e0c3a338ca4500ca0c7c3384abd85ea19cc36d866b05112aee016808880eb109403a46258cf6189203ac44d021a11c2039c073002601d255cc3e9087600fc1d24ab78a760a4412f4221808a291210cc221002e0862153c055054e028a0d9c1b3061d121e2438588933f267c1fb83f9135d19d617a86830ce9193636f864c94ff09e452e46b18a7a29fa311c6230d612ad630f86298dbe18a2559c01901412ac62e385f6955f0a841874aad8bda0aa42af4aab854a272a554c4ed094d2a9e152853b04bd2a9609681f0954709e42964aa183f6098a362c6db0d892a7e29d8260953b10642c449fb89e227ea543c2a50a762a1a54dca970b11188e366862294a306dc5284a9986f217da0eec62d0cba0772346c6db0d1918fe36a863e8d531b6c3544a978a7a0f9a54ac53f0a7a1622325c64b0dba1962549c04b0152028a548c2a514cd298e2f58a628cbf19ec32f4a8f95160f9a546c2a50ac52a2e29c85370b112a260d78a3c950f099400d80a6950b0fc44ce499f8d42265c1fe89928d430fcc1f8899e8c8f191c3504a838662098a540c491029129fe1008264947b13ec51e4a7d8be2135253dc5eb0abd27f61f489fc94d300dc5344a79890a299253bc1fb042d28560b38a1501110ba617480ec942b0f740a343d587aa0f4c50a4a758036294a539c015029529c61f2826494df12440a646318cf618c2536c43b096129ae00d80a294d309e4047465d8d9a1972357c6df0d5d299e29d855e94cb14ec1f34a6389ee1352530c04b0189297e24285eb09e6135252ec2a514b714ec5014a5981a2280252bc04b015e028252ac33114a714ec1324a5181a212440a34a4f80460202526c5ab0b4e1362525c5ab0b4e133a524c0b3148f0a6c0514a458046019a521c339029129060a98a230192284a328c6cd0ca128fe22b84ce947b17ac26a4a3b806601c22e9c5d30bb2162251cc051079a0ef251bc5b308ed28d60918a33888603a2518c1230886034401e80e8945f0b7416d801e945b0e443074a2b8546157a514c2a50145289e0d784d0944b00f41f484490749288e03b802902ba01fa365c1a9035a0c3a35dc6bb0d9517261f5808e89af00fc1d444d389ae0f8426943738b4e0dcc2e445f78b4e17da510c03307a20ea2435c86b02b624ca50fc2fd05f2071a34ac69507b128760408a1b88262866318867b0d39188636a8620921f058448746e585fa0be40de46e38dca1b8a2dac5a5065e16d250bc483033a04e250ac0c90271284e09c8a1193a6189a507c6890daa18da506c12700d9282e096806c8b1f16942c74a0988ae134236cc12d03d90dde1bb855c8ce3090c17a86710ccd1b5e2d48a088cdb19fc36d86d8838719b436b41bf837e0c1c0e1486382b2218a340c1d90c521b7c32d46198c321a02367c923111e054c4a346478dc2191a30dc61b0d9e15da504c50b0a5519b6370866c8b9317242fb46698db619a2361c6e50d85191608982f50ce219122c7c58f0b69230e0b088c2919b04b4038464982b6054c46646178c2e1922177c2d705dd281e09380708b7316e416846a58dca1a92502c4ff024605ec0f94a0383f6097a320c6cd0c812806245814693ff16a411985130a51276e1ec808513b61a3a12cc2f9060a09624fec17b13f7112425849f9834e27de068814693eb00e404449f3806a02221cac395070e0c3a4f8c457077527be1f68035030602224e4c039139114b601c83eb011509fe13f808a84b708bc296425784ae0bec12d49ed846a142c29449cd8142028c037806d020e0dd419689cc93d70a442ae49e98c5a199636686b0866f1aec33241a5866e06940a249e7850a27824f2c49107cd198e0158663010301dc04049e3808a019a4f0c079012d277e14780a28da30cb412a46a78aee1a9c37086d08d0b1b7434246718dca19c24eec11103b1276e36e862693b3012404b49d78c4e18ce36e863293ab046c18749d38dba192a4e8c64d0dbe18d2331c2090c560cce36a866285a30b4419940e5882a113a071c0e301ca007a4e7c4090ac127362d4822f061d272e20680a68427082c109801e93930fac1d349c7845e14a24e2c0590781) (ReplayFast.packedGroup 6 0x2922cec53b15a90dfe02b840701450d962db859e863b0d942ff831d0b3a19b41bf4bd780f206742418bd701293016242840907cd300e015826f0101273e000807e84ff17ac4e74037806e09fa362c6c50d5214842ba844e97832f044fb4c01816606bc0f841ef82d607ba5ffc16b17fb122c2584bfb850627625fcc0a300a60e525b5c0350306023a225c02516d510e6225843894332fdc50c8be497ef008c5fac16100fd2fce312841297e3122c0a5411d825e04741874b2788122c9a5f7cb210c392fb60ad8481094927e60b289f897d7102c0d780a08d3b18ec34e4be98d2e18cc56c4be7831a02525f2c4eb08251896312869c97c717ac2694be1808a0ba601182e897bf12043394bdd805202025b0cb610b1102661ff819501312f6e3198bce97b312440e24bd78c761a525abc53b16ad2f5608680ec97a302b45e842c984760b225e8c27517a106e60dc80a097a700640764bd1851e022c05183df0036097a5dbc48f176d2f3e02483fb01292f3622d83ba9797136c23c49fb890a060c4fd4bab88862eaa5e4c4c3089a0eea547c405151d1b562038051077a1b541dd4bc780a20f3c2d64ba3805a2e8a4f3c40113cd12ae2e784ed09552f1618b859c978703245c64bc186e2052a5dfc53f16612ef60ca84e116f9190e3218694952302b45484bbb965e2dd45dcc63b0d652ede29f83e6976b09d40614bb380860f525d8c02500862dac30f861d0c9a18cc1ea4baf831a2b625d6c43b17570f2c1d24ba987d629a25d3c275011d2e9601c83eb174702dc13a808a9743018c16f823b042d2e7e27884ae840f0b7c10349df8096277a098c131023e0c3a5cec481171a13844e98b029737164c28e4b9987fa184a5cbc6430d652e5627884b0955f0a7455741bb837206ec1874b2f89c22cba4efc0b113bd2e4e0b780d102952e4630f862915bd0836106801e971f120c3694b8d831e120c09c4b4989fa12ba102c2050c210ba60ae8b4916d504a609482e8836706d40d94b8b8cea1aac22780e508fe12925c4c64b03b12e1e5768ad6970b12040c68b1f02712e0e0928abe970304a45bfc119061d2df65ba81d90cba18e2503c02f140d285e0b78a1696f700c40368071049e03025bcc05b061d2dd61ff8b7487ab06341ea809496ef032406f4b75832a02525b9c45308452dc602483fb031a054c5b7c09513ae01fa568c1fb15a12db6021806496d7044403249e58a7627925b4c25f002e023a5b3c26901012d9610085148d8306743604b638516097a5b0c0e70b3603a252bc1af0816295a5afc0af081a0a9c3658a56945310345144b5d887e03aa524c40d14912d6e06481570c912d661d982830a3e15725abc2a504c92d5636b855c868312541a0814a96a70ffc53e4a33807a28ca5a8c46d03e52d161ff8b4481e30ecc50789d881d703c400a80ea969f293c55a8a44969b068c0534b4b8926162233ec1a30cf92c760ab8b1c968f2d1c03f4b49956a01fa51ac03d14692d1e315862100c92d160ce809496870cbc12a4b4193ae2762594c03316512cfe31a862901052cf631380849677142c2944b398142014c1874b3788860eaa59ac20104c52c062008b00966719441ec4b31886211042c44b2f88fa12924eac12b13a92cb6318807e965700cc2218ac296530f34028806c964f17ac2674b258192056409c4b23861e04160808105003d2c863198094963f194431c8094963b032409c4b1b84760b3258cc01900d92c5e13a8ab6962b07d452949e588122792589c44307492c461d38b0f874a2c362cb851c8137274404d4b0b80a2007a584c3e50d692c1e23183ba9507115c1dc40118192120403c86150506278431a864d00222b840fa8a828c2b097c13081f506621854327813c960b04b40394b038d5a129205cc0b9160527d61f589f4960709d42964b018086279a57fc5eb0522157a57ec397017607c233ec16513ed19de1bf86770cf92bee2b184d30a3e2be622683b495ef120409d44398872162257ac397059919e633c86e895e7058c014808487af0f5c2534af182ca285a577c01704bd2bb628c851b0b112bae24886b495d31644285851c95cf17ac305411b82361b82572c03300a20f340374ae393a6120409c800f0c252b8624080c902792a9605d8aa48aef15dc33c82d095830e145604adf804601fa56ec3e9007a11241d54adb89061b0256cc04301292ab61368a4e95230a6c0524a89880a0eea543c0b3053610340524a7d8086278252fc3e304bd29062038057145128f62038057014d285e06880e894270a144ec49f1833a19244e6c0070129267e00e80e68dc3092c129830e8dbf101c02b80a08dbb010c313863313c11b6e2068a868ce3008c33846d580962732369c07b14811b060148a128d7f103455646b5881228f2351c40d15111a862048a7c8c9301ec50b45e582ae19222d6c40313e114862d08520889f168c22740e58b4603922cec59d0b5911462d184508b3f167c2f243b587360ed209fc07b027d04de03d8136827b01ec09e413b80f604ea1d7c39b075d0ece1cd83b2827301ec09c409980f20262171c2cf05c50b8616782e0812701e4049409b80f2026a04ac07901290ec61cd83b080ff01dc03f408380ee020a042c07701091a0e341899e8d271034548468387de1a8233dc40914bd19e6341867885eb1b6c17a46558cf6)) (q (ReplayFast.packedGroup 6 0xcb41874c9d82c2020a2e1c2a50b85326e01882e504a2085a64cc18714d12d9e0158b668bff122c2ff4c978bba1622521c48b02ea290a336c16d0cd9325602b801e9927116c292830e98730ffc61c4c9195163012647c18707da00d413d808e93bb057c4ee4c8d880e015c36f83bb031611342614c8b8a76158a541c4031505322605d8b048c8b29f41118043012a008c03280f306d6191252fc27514bd321e023819101292fbe5f78064990b006c4ff83bc990700c45684c8180a20ef263fc50b0a4d31f635e863b012931ee12e8c79803a052a63bc481031a04ea63ac14d003a0972639c04b04a6092c365809e98e309ec0be808698df0bac10b4a0384ee280a636c49114c7102453141f9849207e410b4c6b82b604e2634c0330751319e14780a507c60982632c19315b1305e20680570a460ef25e8c33904c12d661fd8c1695df0124319868516b2278252fc0ad051e2bbc0458013002e297c0514aef851e0f6c1ef8aef17a130ce240815502712b0e01683eb15852f2623e868f0c6613845ba819500822f2260bc6850c66012460b8095089a30ca631c1fb0672098a630c0450765317e1368080965b129c59686b293d327a40424c5d879616b262dca1100fd31664f4808298af007406a873703892de602c8b7898ab0fac1d24bfd82e62ff2629c9f10c4d31460db814c8c8b0c7c3224c4f80720eaa626c04307ea2fce5f980649897049c23c4c49803a005c076442b882a10aa623ca1b00fd311629d8acc9887015c20383ba98830f2c1d14c3f87d20eaa61ec3fb182d30ee1fa84129873067456c4c3584f2022a38fc3e907451c761f68187011d104638f84110e3928c6576803f075504f60648029146204f2618c8af033a2452617c0fd01f303e400f4c2d87ea278214fc29f05460c3a610c17f180f176c25949f193a618cc1ff89f0950f05fc5434bf98b5616942394813808601244094bc58206007a57fc2db0402121a543c5db087612ca518c6510c5a02124e2c105038d1ce62eb85970965024e02180928e6f0dd41b88a52887b10f424346f18a46271235ac58b17891a8e1f283e10c9316a42d385588993012402188348973010c033440f87ca0f74047801704c50ede01d80e686bf2744324431d957e01c2177c0150026042a097c45d076e11e2002c3e912d62594002892f09d628c4264896f07be0f6c2b685670ae22bfc4b9400592ca301c1f4896b12ca001426e896f09d225cc20783eb10ea12e446c8c0b0c4e0f7435a86a3185a229a002c3eb10ea12e446c83e912d6302c31389d3025e001431686651462129c0b48909163a062c06485cf12e625941ee85670ae225c44ab86b5150e25bc32488a6825f0fa44b5896508fa12044b789090ada159c0d3897315d625c2002c00514621bc41f4896b07d621d425c88d9181618b4332862713a601dc61584a70852173c4b9812f12120bbc6178c0c85df0f74521412f87221cdc2e581c9163a2b840c5831d066207b439c835f025e16bc17744b9946200141f4896b097224242408bf902f230843168665186a129c2e78c30986f14c41f98612986b05e45fc800507d225ac4b284e9186325cc0918c3097f305e44b28c35097224245fc8c20986b0fd41f888a7035e25ba610ca31000a0fac43a807f0106008c136883312ae04841c68c2097f3062c1f4896b090228c44b283eb0c4e18cc4e98139000e02544538bf901662a4a25cca31000a0fac43a807707d225ac4b283dd02ca12e44fb8083034e30bc313862d12de199423e84dd094e1bc4606c5430c2528c61f5887507d228c44b54b2180862c843134005800a303427b897295ff25c457f8956981b15b44b2400592de0fac43a83e912d60014518c14f02c630340ad88d9125e28c4484400587d225ac23e896507e2136c1f58875000a129c26485cf125e140c4b944c987d225ac23e896507d621d41f88005094e30d431380770c521a642a1861307362574005857112ae159c4b88633186e1ae41ef83db17ca0f0c5ba88a70536015c2af89cb077617840c5844d099130de3168c358a92020a002c0770d5a1acc318807f010600142a286129867062c2684c31872207b2617c1a3034e229c1ff896e985b274c319818b034e0254484800702b6120409c4c2b82c6302c4f4c9e90949309e1ee84f7184d30361ee814f02be05546064c2988fa0fc43394c2788ae2c9a612c4610775308e02483b2984302ec0f944b984ce3042259c4b307ba12e25d8c1511761307e0a98c1d84da020a609c6290c66304c03f422b80da01bc11586d09837178c263408d830e023260cc28f071a0b2a60bc04907611b5601983cd0da92c962408b24982b140c1c881f2855b008c0218a7d012a2914032836b01e60ab41118670824b049417380e69827000404a4c1187be0f7419c814b181f00741314c0d91b219b44844c0b8052058c03f4c098ada25ca5d9c0450761037e08881510192037c31e863313a62eca5fcca9317f20a6c603c56712e12fe643a8bf904ce020c315862115261f343e585670ada25c44b982a7081a028c02080530096015c1ca883312ba0b341e2823b14892fe65fc895704da1bf25fcc7cd0f96159c2b6897112e60a6c153840d17f20b2a549c57112ad19b606885ff8672052a2e1c40d152508c600f8a2f04620c3a2e0c5c10b860f9a2dbc2a9035a) (q (ReplayFast.packedGroup 6 0x93c64147658ece1d941874d69848e0a2c1624d67936635962b289b09ac705ec2594bef80862fba6b0c2e7061d34ee27f8d3a956b293c55a8b6c960b02ec1278b049abf16942d3860c9abb047423c4a81834e05a419c8a80850f100402186270c5618cc310809513c20a1c0324c93880a183c30585b30bda2de41dd8c93077916b65bc85ac9ab7055c48e4671852219c26acc56710a1355e2c58d558ace22fa6a9c18b141119c613982ca850f03cc1b582870ce12a66566855f180a122454c4d5180ae0eea69fc1611553173c5544bd59a7e063c5ea43b785d60eda69cc15700fd32ee0ab8d3916792d7e2708cba8257012c057812b16bd301e0c28c069a9f0e440b481ec9a47033c69144b389fe10fc2594d4d824613fc0bd84b303da0d4c0754d31824610fc6984d4b91da26b456d891c825300ec0944d4987ee33e20d9c1b31479050e0a1826498b7054c62d8d3e9a8f0ce45294d4585ae03b26a1c4f717c53506245814c9a7f054c5c642ef88b20bba606cc0d094d34f60c288e49a7705fc2594cc38a7e097a044ccc3011134e61fe8cf89a6f102c0d780a68293318c19c816907ca052269ac44d03163372661c013002a02ac0d18167198534ce2d585a709a534c60bd80e89a5f048c675c17905d603aa095c031025633aa696c5a508ed34ae047890c9a5314c41fc86128a2b14c41fc8672886710cc28a4d2785060b82648c5d719213496229858888c312bc23086049a4703440e0451581a62dca0e1c23f038507f60fe85149a43114c5934c3780f630da415c4dd1055347e0c5813a9a3b1a6c63e4bd583b2031c5ea4c8b881a169c2d482a51915346e2f08562827f0074063813e986f120461b40d581aa007a2e1c5c31a11261e27589869a33000c6194d178bd6345a043c181010d345e27b860c9a2b012c5554d1384a209241874d1182da052a687c5e10c0d342e0fd8d0a822f045c067810a9a1b028c1f1840b003e099404f81438202050a685c27718dd297613b8a5c9a13159c4c64d078ada263a682c2a914790f0620383c0996b17ac3494ab3881606dc559814c94ab15a44d8413f94aa04fa5b4c4811a092c561988b148ca70fb40c3827b16d1193e0888bc30ca6193c19b8621196934160aa84a4982305d427e8c06898707ec2614a7389e20fb424281870961130e19c827704b9103e0c784830985023e13d833902e230442078a73011d0ede068816d076d33e603d8cf89673124459c4b9386720d8247ec3390381231e2b88838896b15c443f414386e2050c0e04487887a12c42ee8486887b12d421e84b29187122c5c945e5809600c451742158bca08540ae816311f908562f288c3118d083610a820c8373014c0dc482f8902056c25343c18b5216ac02b83c0835b02cc14b81ad013d20a641784e91051340e4a38163119d34062d483c099ff05845974cfd9036208c5e1884299f70fc467cc4830c2533de240847d123533d6241818f027533ce16e82d9029533c628181ec99df102c0db80a10572029a676c48b0cd933ae128806a99d303440b6803b05d603ba673c01d028933961e185ac99c7102c0d780a499c3102c0534b3981a20532365c6cb167131ce2d58107061d046e05d811a98d702bc6394bd787fe2f5a1eac15107a92e160aa8b8495c701ec5714c5782b631aa5cecc57037d1b0624186c0827b055c09e431782aa2e72167c025059d070e18b81c298ef055463b40df804a037a092c02f02492a1e2808a868a130e7c28441f9806207e2044c0ab0111308e1fd8c2298c709dc63146f1880a1bc2610c501184102361f6808c8b6f10342db4b73891a2dca548c40d152127ee1f689fa975700f45d54aeb834e2baa570c15915c12dae1f68b6a99330fb464c4c5580723152627c3eb189d2d9629e8b6499bf03ec0e24cdd88fa130a66dc4910cd9068606881a5071a0594336833904e60f942ce826306b609840d0801b002e0b9c1184cd989be306a66bc29117a10dde1bb8558938f142c4e34cd5879e281a637c03b18dd2c4e01e8b1299a702dc01bc3eb006d172601c85c8859f0b5416780dd8222037252cc16f14b133461e68ad6999f00fc5d64ccd87de0f146304b9f890a2e7a665c48b02ea12da0d2c1690349046e665806d023601ba665c04f009a27543708072999309cc19a828d04b9331e23e8c2a95f3147c57c84d0998b04c40384a0b809602bc5054cc3828e0f840504cc187fe0a0c53e41eb808607aa65fc3f109ba104a63ec3f118f932f60218b74997711f42534bc382a22f0a65cc0ad148d32de0888b7782a22dda65ac063001300241044cb380ae31725dfc3e7152e2efa658c283059132be1cd847d07ee184a59bc03d166d27e624889f8995b122c0b58ace99570ffc5e44ca980660f341d24bad87d22eb25f4c3f517d22f925fec3ed17f931f62728412973300e421d8c5496fb06541ff84e108fa31f235ac45708e119e61fa8be48b770ffc04a456188fa2e622adc04b0162291a1b4c19516f90b461b485bb05a219e42cf42e18ac20f8c2ad41c385c2070c35a459d81a205122c5c2910b390b862c582e0994f0fd4590cb2115bd31ae2408c6b1422020a5c8c5db09692bbe01180431722019a50ac3fb15dd02260d18167142a022400c83db014132960018138941b00bc5064ca38b2216d263ecc7d0985328631d86bc993f) (ReplayFast.packedGroup 6 0x189c316862913a61a3c67c865d0d3233d420784c70b7a076c63e83630bfa167c1e286e70d5211421aec06b05b60b741ae8a5f0f361e3c02b803d003d1da6272876907fa1d3a3cdca5f00d60b6c16c80e11a1e03841f882db05b20f1450c8d108f1f139416b87570ee61e840b08adf0c4e18b44e9865d007a110c5ea477180d61da4070875686bb01ac3b28a5f06b91dbe3cd80e10f1d0d7603584e507e21dc432d86990d6e31f41e183c5191a063c1ae876e8ee30c0417f82f7060618a43268cef0ee22f0c3b64bd18faa0b6c5e84d518ee60384688ccfb0f01343e3b48cfb8536294a677ca2317ee1d421aec06b06ba1d9618082ff05ee0c0c3b2435d82c20f0c27283f115be0f14313862d0d1e19743328b5f0b9632340c587e705b20b5c36f8a3d05720af41ae4c8d99ba27742268c430f1d311e0148c4694371d443b68a1b15bd2c2e16d82dd16152ace2488ab298ff062c5374c6f805e049c6a24c1180a215425e5c0c917092dfe2458cf2859f159c11082cf13290cf6068833d1a210b3e02b8c5d00ae101c167854d007a110c1e583a9077a321459d89ed003e0c146918a3c859f159c1674aa999960702167c8ed155208844ca888916fe015c62e82210fee26b416789a696ff2dfc44445118a2214a25bfc06b0a9a04440ae8a230c5a19745bf471f8af2161420c851d0e3d2dfe02b8407175a10ec1e5803f0e3e35441de89ed0a16147422d8b3b147a164417d818b02662f2c0ec43c78b3216221cfc1d919ba1a3c32c42cf82ba288c315863f059e18b4332862700ee14c42b08b2f16be0e7c005839d08521734174861b0d160f1a4cfc2730161135e68784c08443159c4a080e18ace0384554421b84b631fc4ff821a81c3297c2b380e11112088414782731b0a36dc0118077073601fc3138d29123a12044d34221944a0f0c1f48449030a01dc1cd827319da0884694847b123a12c424184f11359088601186270c3a020403f822104de3622110c02305d600ec022822100ca08ec086899f18dd0b7e1398ce304c2007400b81ff066a03bc07482e716fd08762128c5481c3297c2b388890ace0384554421989aa117c26c4205836e029a070c567040a03844a088ed008a0ba41e18ab881c3159c4768023008a01dc2b38205073614c44a081111b6a0ba451183c30ff21fd44d386270c5634a42b086210c7e11ec24089ad00c6247411d81b701c2102c2b289b309ee134426a84530bd22bb2070c03f09ae109407082df0432087400d8cee96e72bb406b8b72840b08144b2806b106621d41e2892f17c22362102c567128208144444bd1851e09cc19c825c840b23b45e88c1104de04446da8077004e01141cd80850c4e18ac310863f00c6081406380c9134e24742988d290ac211ec4d681b71b453046476826f02ba044421d83e900ee009c022839b010a18bc313862b0d76188431f844b00c60f0c102871f0192145c48e8c110a62152c2e585651996248263dc62917ed2f462b38aa894d70ce45e8825d07c629aa635cb9f16e61752588c3c517c12aa60358844941706dc59c49d581a23442284c48102aa2aa20fbc1f70a11156e1398bd08163122c0ba8c7a80d701ac12780b1058b09c416240b180d600c402580b1051e07ec686406b80d627542ad880e93bf00cc1e88a0a93ab159c3fc806b80961544035452787863232035c0b1009606b403580b1009600cc1478d0d04020f4429346d5809615460198a2e8a4f277c1ed8b1087fb120c0c7815300ee0ff462d807f001e189c3478cfb0aa2131a0d6c3d1141906a601983d1023501ae05886d50066012c0d6855b051e027c63581a9034601ac4ea81ff003e08e406c85850a4d36ee32a86bc9b7300cc1e8813100d9021e14080868373102c0dc47718ee21dbc18742178062085a60cc26718312bf6096850315f936de0a981611231325e2b389a08bab175464b4db582ba36ce0b088e89b6310dc06980e899ab014466a4daf8086112a6d6cbd90295091e146824d048e0c3a4e6c18d139a30ca6d5c43f180d36a60fa86109b4f035c0a54da586720d6a63dc33918f5368e19c814c9b2f056c4f848bd8bd6365a35ac4f90d6922760c7889c87e70fcc45e416587fe2fba073c16501cd2d8610080fb16c136860c68c32839b07340e98bee996312e46588a7c98371004241819d183536760ca8bce970700bc0378b8300e5349e28f8d26852b0a546ce4d4585ba35124fbc16d13ed085e16b82db042d27ae29d89ea9b3f33b44b54d9d85320c3a6cdc24f1a1517fe0ba85fe8aab27642aa8c229b3309cc6c24c7986722f4412e83e518f1365e141855e9b2b0a445294d9389ee2c9a6c8c5eb14cd363e04086290d32189c31983f5156a2b640e78c3a94cf0a445334d8d8b16362e2b3894e9b13054c4824d878d0a189a6c2c66d07ca2f426c1c3f50d321a5c34d86290c66188456f8ad903962db26c0c49109ee28226bfc0fb026535f63428bb29af70b6416d82649acb159c4b24ce384e6097a600c56d1ac92fae4df83938166338c14b84f9035e34cc5f58055081604743658393180135e6059828f19c50b16059838d051e0b126bbc1a7141135d61ff8612858f0a4413982c69ae709cc55b4d718ada268a6b3cd670ada159c4e14d6f8036005c0364b3380ee120c5998b5a9adb01441df4d6b840214f41a582629907)))) (q (q (ReplayFast.packedGroup 6 0xe3c26b4139800a0f144ae8bab11b20f0c3cf896f09fa10ec5d683a300260eec1de845b0e3e142c28e85d70b5e1ce4257812f029e11ec2458adf1212189c06489f10196274c09c88a7125e062c0f386de941725cc1e1879f12de2e6462a89c912d6110423e84dd0a1b0f144ae83c30f3e25bc3ce85670a3a25c4285850d182e10142ae85590772229c14185e1089a010c4f08ca1098125ce3cf896f0f3a104c271897318fa24bc3cf896f197e2a1c4b549f381660a6c57a480d890a10ec5ca48098a160ef2403c03315ae0e942cb87ce9007142c5984801811e21d23f3c4090ab91f8e326863313991f8631a86870aa90a1e313863316020a1a3cfc79f1aca25c23e7c53d0a3911862798485164e17ac2298c9108c11f2662e801317591e7e3cf89648f8308cc4f5479f8f3e255c204856d1b2225ca3dbc4091b211ebe27d8ae68f5306044f9479f8ae225923cec79d114e0fd44b2479d8f3e32cc3ce47a199a22c34654479d8f3a25723cfc96f07e225923cec3ef12c91e6e0ad8ade8d7705c4534451380963382119c2330a2614aa2a5c18d179d0f5e041862f0c5a1aec33283d70a9505de0bb80fd816a27d207dc0fb01fa02823cbc46918491e561f48c048147028c1ba80a08f1f1e3c68188708f1f1e3c447815d11e51e3e0af816110c11e0e0ad807e84ff008c1e2827f04ce363a3c0c3c507de286206cc421020603622ddc0430b751c4e38c82b10e25097616d82d904e209723bcc5670eda2032258c021007a12c23b9c057080e0ef23b8c17b02462d72090c64d0271039e01782d705ba0484073476f87ea29f20d3c49105b20b740d34763881229ea3b0c2db05ba32520b5c16b16fd1d5e0908d448eab0b6416b82810ea9059e1f5816715751d4616c82dd0ea112c609084b08eab0e341ad41a7834e05323a8c169028915fe26e8cc687fb0b6c16c8b56804315c401042f7881a272c53080a484630f1422540cd81862a8a010c7d5019a00843db4217807228ba010c0210f0d00d62218c5480430fd401a8231031a054c653857f05ee0f0c010821707fa288c03f87510002000c5128b850ec1085e1338217182209bc3e0402187ea00d4118857f04ce0eb40248b71000600840158b850ead0bde1fa8035046206340a987550afe099c65382ff060604d40de807d0cf20bdc1d68b71004200ac3abc70b042e2b143e4470b86020c0c02e8a2e85ef1c2c05e82f70ead1d5634c8c130d2d1c2e33c8c11158a1f822bfc0350462054c04183fd07ea063431386330aa202521fec231031a00d40a9862707ea18cc04a8041179e27c465382ff060604d40de807d017a1d5c3b18ce505ef0f2c3854231806a1dbc118804907361eac1fa807905b20b7437b814f0106189c31686330cca02545ba818b0ee205343c083fc84631dbc1d6803504ce09fc133826f0462085c3b685670f9d08c618082ff05ee0b6c2bf830305b20b7402e875504ba00fc118427f80fa0fd402f8023078a02f46c1827f0826073456f476f8f561dbc01a86f7029e1dcc31386330ef21d923c0c47b09d630323bcc2d905ba010c6538b750316053424888088ee7053c5118adf02da1d423b7c0350ede189c3b986f7029e01fc04180210056099c58582170f811dce601835d0f3d1dc616c82dd1a811dbe31983f505b20b742a8809516ea062c608876e8aa301042a8476f8f4229bc3f1474f94e2053210ec2810b9100d63be8035043a1bdc3d5421d82e21eaa046c1710ded00d6046877d05fe0c0c09a81bd031a0fd403c803502a2032410e84eb09022e14619800b0ca2274c1ec86ad0e9d1bb60168b0a843b037c5d2876081bf2ec406f80878786087201ac18d07ea0b6c16e8035016e00b4376801f0082025431a876b010e1e523b5c6af07ea01e42758155090219cc3a7c543094d00d601a8795030e1d4201ac18d07ea00d43b5876109d60554240874f0cb21ab40ec84a5021a10946a2476b9006061e1fa818d15b218d4357804300f213ac0aa8481170a129c00785430ce502363b582db05b20b5c046818705020d6c15e825c8edb0b6c16c8d948ed70b6c1398ab70ace1e023b4c4491a891d3e31989d313991bde17f830305b20b740a28bd919e51b9e5ed86268b7b062c59c43fd85b20b743d48a6f10010d76138821684ff008c1fa86270c5618cc3108cb0842f093c10b40cd8f6e1f54066835d101232cc13f83fd078a1f9a13fc27f07fb16f43b8427f84fe1b9c01e8a2f00821bdc16d80e107fa1e0237bc03d05ae0b74011844301da03bc086814f168d1b9e01e8a2f00820b643b987e30046282c3d0815315be18ac3108065021a12c62218d4484ff1f9c37380e1008a12c43bc876d0f02112c14d861d0d0a33342b6851f04fe1e0a258c3ef00d62f8450c87970f2a0fa421d84f1090a2e7c258814f1436176c277879c8dcf01ac3b1874f0ea21d5c0ae83ef188e13bc275876b0ec20fa421d85fd8bb62e7a1aeca5f0fa903363ea82ff060612ec5e881c106ba03340568a910dbe1b9c4f785fd031e1ebc07087a08dcf201c07087e08bfb1b7c3b8806b05ee0c0c09986f702221dba066c2ff060612ec0e0806b05b60b743d580cd0b7a1dc43b480570042007a2dec2db07fb0b6467d40cd85b60b640658d51147a0a6c16787808197120c0c784e507e2008c1fe8c5b02a6003c06680cb15be) (ReplayFast.packedGroup 6 0x32f2034c53108021a5202ec14b09620d7402e814b00d601a43f5803300ee00ac07187a502b612043b68b0b0ff61f74137877481c71e1403487eb00660b640738b0b0f621f745fa86270c6615445e785bd0fdd01a601982db05ae0b7451284490ed203bc03480e2834f1094510414b834e00cc02e806b0efa02ec5698ac502961e143c887eb0fba1fbc60583890c4e1e943198bcf03161d420a5c0bb07a232245828ac500ba161c2bd87cb0a3a09bc56b83dd07be071c16c82dd029a052c0f18411056e35ea0e3c06b160a1f2c137857b0b0e147405d858305fe0c0c0e38afd0bbe09cc28641a780ba01ac3be80bb025a1c84020803315a60f446448b05158a13e40d387ab0f0e0afc3138c030f950afe319874307ea1f2c04a826f0316104415f81f08e8718cc03b87eb0fba12041cd83fb13b21d0c309477d958a0b6416e80210f621e143c887eb00522fd431386330aa21fbc5e387dd16e22f3c63f87a48aa318cc2a88b748ef30b6416e849118a11dd64538b3c8eb711f426e8b2c8eab1f543bc87f486030f741d3421789ee28fa046c153031a1be202ec77d0eea297c046821707d60c041818ba300b9023601c86ed0ec21d543ad87850f6202343d280df160e1e423bec77d00411f16147825c86bb0d743e246dd8dba293a3bec0b90ef91d1e2708cdc8e8714bc1418d7a8c8b010c1fa80810f9a19145a744a3809e01ba250c935156a24ca10ac2150942219c42f815110dd1286250886310b112860af815510ad127e1378004845b08b4250849f0e8d128625184a10e851d164ea833d1695127e24f87448d9f1b3c5a3886902c223fa599c3ff16652d1e5a386ce96b336cc4654b4782aa056c4384ab589c2137449844d587b60f7426a42c393de0b0c5b549ff9ada0eec20289fe828b36b40a2473583fe0154686473380462ad2398c9a7111e212c4a388b904fe266a24ec5671371027e02a8293013d08b63998735093a1cc2114c22d0451191631586210c4e18cc3224ad380a204b45694b3982be2eea58ec54316bd2b361dc83bb0a1608dc2c48b3b092a14e45664ac980720fb45644b17878a311a4b8c3ff12e105960ca81648ed7275c5ba459b8a9e31820eecbf702c2077229ec017162d0e161fa818d170a0254007876b0c69022e01680a9011501b6206804b054e01b403780a301f6327a177cda904c909c61488a9e845308a400f42538886312a10fc03f03f62b541388cc307be14f45768a310b12166c10f424b825a3224129824b05de06c40d58c731a5a1b82177cc89025a02ec69981f115820e1403682ef0dc12c660138062892f16142c0849684b3096416647e3832a0634493467987ea1f8c33c4b0783020e8a581c40314f12c0629d879495f711341ff816112e127465ad89d118712bd627c84911aed2b9e5928dbb19b91e7e022879e95772a2c3ca4aa196b20f9450a49cb89c230aa154c2a913950e0e0c58b2487031e0c0ad8c5286470b5c191830e85e30e0c1788380952701441e68033165201bc23189c71ad92a465ba86330d2e0f0c63e469d98fa1a745ba4a8d80ae0dfc69b80c493c7009c11f89e294f700cc1e6805100e129c611f800491b3063c46c40e183920382537c2711ad129862b88a54943710fc6a64a118ae23422506c5711a0d059e05a81668eab05f43aa4a0b81a22f023abc02f0ead045e02681168e4714ec39147b180421ec2008c1590021025e1fd80968c2b01ec30a4a0588122bea4e7c5c507cd25ce2128b0292e32f245be8627139d25be1e5812308861ad24b5c0391759259624881b714c525762198aec92af00f4091844315e124be1e78a0c81e301242f584090abe1564141851f01e104e61e283f7090634e409c8627097e35f2484c3ff00f218cc309800b16e923665e184e502a204445c448a7873634a243ac15b08020634571862717ea00040018b848a270a940db85129067334463483db160d1f8e34c87e30d2d2006013823f00cd1f360118d8e8f3f0fbc1e28bf28f3b161428e473988620e92391c27319ad1c8601983d100d91c7e00a8b188baf09dc550450d8e46151c39044d798622672259c15f17790e260ce8b2513a22f3a002c00512c907ce1c481f2895f33fc0b08bbb0d6600043188bf4874709ec2e4433d892a0cf209cc029163a284469c408982ba1a045114005811220cc3cf896f000a04e443a83a312d600cc1e88b2b074a2364212857e86a728140bd877106a612ca1d1c089158a20ca0f3c0c9062d04e60448833000a2e8c54940898f3e25bc3ce800502721a6434b864d0c661a143478089125e13940f3890900f6120c5e1818f175e236426388a70bc22eac4ae839b078a31846a48d290a3e14bc4b8840d1519079e044892f02721a64314880114462fdc6cf88d8811304e434b86330d3218a43ce81e712120224453804313c20a0c400802301022b7c133814f18f1022604481a310ea008c0408c5f04ce255c19c80b318cd079e09c86970c661e7c4b781e710ea30e445380ab815605f44fa41e782721a6431480050f9a1f2c011808115be1e6c69c8267029e25ac46c84ff087e1dc42598d6b090d04e66048973000a0f144ae8bab11b20f0c3cf896f0f3a282c43a856712e2101409c896b181611f426e857f02c6189c3168571084a1a3c332895707460e94253850d0026172c2d783bb089a)) (q (ReplayFast.packedGroup 6 0x19d436486ab089e15d420b88a70a41059608881649277109418b485f82221e7a312c5510c4a0c82036c02d015201b22b5c56b13111bf603d8bde89ab0f442f58a6309aa123c2468b8684230f4401982108c2f10245db40e59276185c42f858b01c9119e37e876281cb119c42f83d10f76185c1278033004207ec13b836f1992086c18e81310516039242fc61708ce01ac42f887111460f443c28ac51b1600144a3802b1806189c31989d9050627543c7856d126a25443b1894a93ab0f44595844307b628844f5850b046e1d2c50349cf88120fbc0408a1d0c4e136c550493580ee1f2c3ad42118886049c51080730e3e0844076493387a2049c38f8a32921f062c1418a04917b056c47f435f86be2d1242fc85f0bed21ae119856290bf185c05b846690b318cc5a247b9963e2bda233c46710591ed65238653803635ca233c93b07de0f1430b885f004e159c4a7846710e209bc6018807143a189c28f856d0c661a144a88bb30ca6228c3a68bcf0bd61ee2329c94f0b2710344f544679276217c2b3894f0c2e01141f783c507362164451856d12a2119c279894b09fa10ec5fe88ff17ae14bc148865288cf01e44a787bb04060fbc1e28021128e1ed443783e50a6e14e42098cbf09b6252c59885eb164e313c62a851d08ce164c30244f3808a121433d84f310d62c9a437c027008a0e6c34b82d305eb1a5c17a86850b423332435c18b089a02545078bb290cf0a0438e47b9897e252a3dac54d07de0f143dc87b5128e0bd42098cbf09d2252c078895090c70f142aa869685eb01e4013804507de0f141cd86990d2e1a6c31986850c4227645e78ccd1766019c113836b01ee090417a86750cae1b2429085070ce630a4240819e90bf00146c6861690b3297c30b474d808a18cc3428c2d1a4e333237ec3e514c5185e2b889368227185c08940cd94fe033223bc4790d5211da16ac0bd0df90b4e16982d50c211d2e11786d68e932c3c56b472d833a0ffc0ad8b6e892b125454746a98b2e2a72335c4810da519a61e18c548bef09ec296459180920fec5c2800316e111b655889cf0bed0c861e289e2863316442208c68862700a40ab808485e715bc42940af90a22c044264061815e01842b888448513054c122cb3f0a9508e611c8153121d08e643588fe81cb013c11c40af84e616e413d827310fe09dc0028061107208ec05788ad01ca189c60140af80962aac5148983031602bc49b83d1147604340938ac511c22624275808881cb09cc030883901ca25ec111c051080a0f341dd40e58c6601241d6853b0a9a09cc03089d9179e0a0c111818b06d60a2433586690d520914179832106320c7c18980e513162dd40ce8937122210de19c816919ce0992072c53b097610dc132834706861d2c396874d08da03943a4443784661f9a030c2730b7209ec139827714e221fc4c18267149e18a434c86270d0a18cc030897b008a0fbc1e28ccd1766104c28f81990812103442b88ad097e02520ccc53b142a157415288ac80c3153413d827304ee29c443f898304ce293c3138633000a090411e87d30fae101421b83c300c2310c1dd88ad00360fd44f0809505060dac5298289067219ac488819905e910de538887f1306293c3148699086e215c65f8c7d131224dc5438a0c886f101429d8983149e189c319805f086e22b41fa804313c222f4506485794e2262a1a3c265068e097a403cccd1b0e293a3eec1610fb91fae0158b6e88df16ac237467786e2099230cc3510fd516e65088a5513050d8e1b186770b710df630c837c84ff072413f45bd82fe16f23fdc05113fd1cd614e873484a70f441294487880a121a13cc40504f1025e0118096850f008c14342df9af60b7a3f7c40515311a466af8c928c9f009432740f187f603c21cfc4e1073d14560148cba84ff024413f40dd804a0372167c1c9059d07be1cd851482d705ac0f7466f833a23fa215c42b0d2219ba3f5c35904c51f760ca8b6e8f97150c65745558c661a142aa47b181920fec0248b848f57219442e815911091e161ef88068efb0fa421d8c408b4b2f4c50344238026005422a842307c20eea237c5a508dd191e18285ed0a5108de02882370a550a6614c876285470a8c29d833504c910563b58a2286df07ec13b8c9a81ab013406a436d86de0db40524115882a0454323842c8b730d8c2dc477587a228ea3b6c01d14a508d62ac82350abd1da65db8a9a8ea308cc00f474f8b5634b217fcadd05fe2bb2244c4890b8212da3a1c1af03d91b8e21d8d3a8b7b14045c84487879e148c64041f38d9604740f9415782ae356a217c43d090e10bc2ea459f8506160e13b8a5a877316ac2d483b88af7317c4eb89e682af055c2bd8163124515ee0ae815711fe10ec610856d125515ce0c08a688aa30fbc1e28be4843b05c410e44e789ce306a292c6e30d4a167c2b98450856f11f415b450d87a2092e27c824a82df05bc2458a5914160712258c4c7050617842af4437854a2a3219fc33f051a1d3a208c35f18710486090863486bb27b43b9433b9a16033c68943038a7e0cec2eb42ff81a600ec0c282eb086e03ba051c0a3038109e602d85250779022e13c808a85bb0e3c30342d788b206f215fc26f149d0ade03c8d7483c70dd459141c7806608a451d414b891e133a084c1091789045607a811481cf172c59640e38c66) (q (ReplayFast.packedGroup 6 0xfbc0408a1d0c4e18cc342836b179e30f42aa84bf158a1914428436b958a20642b380b30f6a2142057c03707860f14137836b144a2b14656881d104a159c36080ae86d70fa40438ac508760e94009856714922142079c049005601dc1cd80810e662d3c3138555048208f4319868505a627645e78c2306d603cc2d08abc8b370e6c2cd40378ae200dc684459b8c261a142cd455187c216f20ccccad02ad00de25a8037000a1544562857110720f14456840d180609bc31388070a3e06622a8c571131222b4002802b075a300c13786270c521a1434c85511072277c0728161126a283465a898a8aa30fbc1d683c5008a28642b68b4f143a2ecc65f80e5131e215c26d844d035e2f8a279c9b71786248a1dacaf90fcd00de01b8ac5000a12d401583ef180609bc31386330d0a15c441c83b5078a262c2798a0c876b2f3c02483ef075a36745a280e5195a20841e28bb3097e287201bc551096a00dc2b880050d8a262c1e8804907de300c3c286270c661a144f08bcf0506062c3f3851f076a11346a18a0c8d8b00ac02480790e5a244435d84b911c11aee26e847d0052058c6058b2d0f96189a355cb090ec50bbe240813d01920cc41774687809218cc34289e1121e2f3a322c9cf109907ae1578b40806f00dc463814f00920fbc1e284b500462b7c2b88b6f0c4e18a42b686850e9a1a644c78c3d082617ac25f898a806f15cc04880bf118e0fbc1d683c503d6072401b8a190f9a15c4137895483d70f141f783ad01ca191425a80230ae207ac1e289550f7e1ef448086870f3519161d680e50a9a19144fc83ad01ca0f141f786ab004607ac00246ab878a01e42b980050ae221ec25b887c8c8b0eb407283c507de191401284b50ae21aac0f5c26f03d6300a355c9550f7e1ef460586878c52025a25ac573096919161e28687004615c43c5878d11a209bc32241eb943a18a40f546878ae615c442d453d8a7a2e9a07bc6350d0e03da2b9c573075a0e8c072457383921aac64c85728d5701f41d683a3006d1a8e198827082fb05f45d44657804a13ac42f462589d603921d1c17d0745089e05a8aa2840b22e4035884a833f15c447040f7979e27646118c3d06d6089c07b819f0d8a195a016c02d04090d7e024835e8ae70eb403e806083030a040c085c883d30e340f444b790de32fa102c0b518e107ae26d81ea8117102c102403780c2022c01b858b096900de2c5803701ca12dc02483850ae2023c488456b87d627922abc5570c0d12de2c5857114fe22b2118c53b18c500de01b83c5109615c46698988806f039425b83eb0092008434e8551006e02dc40289b7109615b44dd80f10bd614e43a6861d046223cc4ae8b368aa315c44c444b794fe22e20c1c4911b25022e030808b032203946aa8049093a0e142b383eb0d7624a2045c0610116064206ac03103f60dbc26180d5155d022e2b380e5030612dc1f5808b10a112de02285510d361884118856707d615cc47c42c386722aca0c1c9b9044215aa0b9c40d14c90186072806102e60b0c1f78183078a01142b8887f096e215434e856d112213cc44a44b7800a060c01383c508761dfc1f7839b0042103414d84b71122139463e879f0d2e043408886850d1e2184666803d142e147c434818f090633e4263852f1a3512de21d83e9173e1e5429b8b9b187e00546354417881a0fb61f48a788643236443042c382e606420c1cac5102d05ce030841702e6024400286250306074e56281708307012404883ef01ca06fc3f18bcf0c6e18cc310869717320f0c34e84130b2615c40138daf16da262c47b81d303aa0b0c0c1872e82e703941f680050c4a323c1908593010e103401c8ac5173210ec61f881d078631f434c864d178620940b9848b096e0f9c29b8b9a8643323c1e2857100721c7414083211316188468e462587da170e29d8c04882f018407285c30ace00140568049078a105c34e8c3b09b610ec4df8bfd13f624a45d888f88b87159c2b8898d14be22fa2d1c48508160f9a190c045078a0c8422588e08b272b1442640ad958a2142043cac51031018607280ad010e01842c985c30e4601242d145c380c212d22d1c38510d1164e0308190834f145c0d3454b84e60ce463a44b9824e03440e5c16d1465064e3b6814c815b01840728087000a2154056881700d612d20c8c567112502b642a85510c4a1a5c43f868504423334449851f0b25021e447806180c202b40c8808f01ca021c1f58571174624420c8c06107d615c45d185c31159045e22c8116810f13ac33c80870a962ee45b440ad80c20fac2b88ba31311019e05485f680c30394002819300c202440248191070a05c44124061800a018440c8a5f118d018607284eb07de0f1402285510c4a009c34b869b0f3e1a1431081111766019c2268061160e14b444c80ad11c1064e00283ef01ca212c1e28045032622e420b869d0ace104c2b689b71372136c4dd80f107ca2c9c3518a62832715c452f898882e308740b880c313e906462a886970c6627643428ccd044e16841e283ef17661a6c31086990d5e2fa40c8819300921a7403c84eb0736009c25c8b6d05a609040e58b8a875f16842d183ae8d4711340c58bb3141e2f3a33ac4090d46292a20bc3c500921a74013807907de0e6c34b869b0c661a14169862113b2321c6328ccd176612e42d082270482) (ReplayFast.packedGroup 6 0x31845228065197e089418f80f50486199c36186a5089e15d423f859b0a4102be12080d7006e07a40574135936e119c4dd40d7875a03941708037015e09f41278031027e07ec2c58c8319920c0c1b78a7703f2035c13b802916e22b1449140d7806e02bc13e824f006229dc1b7830303f6332464182ab0eaa04fc09a84c301ae0a0c5a08a2283f300dc28c82e1009202bc1558755027e164406b84150ace203c49489bf166207e206bc79911922bb455f80d704190b86057806b1aae00da120c241015f15c43ec87d5015e00dc0858a10858f0fa44f240af8ae21f54057813f006e067c0b181571312111c63185ff01ae1f6454a40af8ae20eb405780e5058e23841f7813f009200a45b7818b00fe189c3ec87d500ee00dc1cd8ac513121aec2b6898b131e13e426a898d186e052448842c7875a02bc072857113be22b2057c5710faa04fc01b83ef015e01242b687d911c2263c014841516de262c0c584f709aa2842057c571158a26242b887d5027e00dc1638627015e274c45687d911c2262c5088a0d12ca13dc488838309a90b1e09f82a79816238213bcac511e5092e1ef87388483366c01b423d867a10e467442218ada22520fccb731441042e175803b03f614ec13b85d706de280c0fc8335053e078c55f833b185e042408541f38c2e1622094c0d1025107b62c5803682972cc42f7814a83d30f44582413f896a00dc2c5813e8323110c675413f8ae60642079ca2116ca2cc2078c233090204fc00f40e1853e0d1a040c0bb00c304b43904037875a00dc040806101c2001407981e90ae6223c3bd877f078a0aac3aa81c907de0e4c27c88550ace224c17a841309d222541cb85eb01e218341f285390a6e16bc6928b26824304845e741e981020eb403080f30353121427a817f14d903ce04085731122001407083c5075a01840e481a903d2223c65f886301e507a60408573112206a404880e1000a009c02283c5075a018401b83ef087632b427f8869168a067431b8bef0d1204345d9844d08e605fc371838d184207b450f858e835302042b983ad00c200dc42a8567112606963298a4881e701e41e284b681c302042b980e107a2205a070c037075a020403085730efe205c0d480bb025a0902040c081000902be0b080770c4e18b465786651639021e3138c9c810309bc04380af01c203cc01580810c4e18cc6ce803704fe07a41f7802b010218a434c856d0ace2f941e186270c662f3c0c589d9050636745b880370f0a06940f98763040b1c8c49541f3844224a20d2c7e30e4626fa079c02b0102189c3198087006e03844ec8283015e367404881c90ae60eb439883d1136e15b43c289bb0ec61272070c02b010202bc01b80e101e60fbc3c081610c4e00dc2b3856d034a2064426885110a60a6c4b2876308ce2094297818b15c5069603583b3117503ce015808102c224d431340e1810218a434c86270d0a0fbc10288b9078a31840708a1d18fa147c4dc84ef136e0a6c17085eb137502be1378037047a0eb407282ab0056020431380af01e606940f981e983d221320f9c63313b2012401580770e5a32bc41285530e4621420f4c02b0102189c3198bcf0316276414185670ada21442338852834b00ac04086270c662f3c0c5804905561d541f783d1017604b41258afd1ade07a40d2880b199206a20d2c3d1191204b439681f3034907a609680bb029e07a20f9c47d09ba0f4431686650c4e1a3c3ad84a50bf610942608a21089a328c23a41a5825a02ec1e8871f102224ac0d281a8815f00ac0408037047a0eb407282ab0eaa0fbc16380af067e0f140228b4f143a08ec274856706d502be314869905561d5465f83c5103202cc3148699197e0f143b384bb0c4e00ac2b3856d126a02bc429814f081a0a9c2db850303e50dae1b58393076722fc1d8c7b711810dae45d89bf13e6270219fc81907262132163c2ab0eaa01ac01983d1017604b43c4811b048335bc664423d84de08f20d4c2ab0eaa06a211ec2ab0eaa0eb4072823d009200ac04086270c662f3c0c580f310960f44120824b12462d144db4241900a0aac3aa803307a202ec096811b0e3e35bc19f423d8056081445c80b3072626dc60c8045078a01dc1f78081143a2d3c31384e304761a144dd8bb313e612f42cd89b881e70f1407942218922152a089c3c500ee0fbc1cd87e10c5201fc24d86730aa6153c4ec8a0f18c102be0158c030c4e01dc42786bb126a207c0ad89571049021e01b83ad015e0394043827f158a300c31386331b3a2f3c2b685930316214c2b3867b0159021e1f783ad015e039460186290d3215b431586210c4e1a14137803708760fa4010802b010e0f140228b11100e2d3c5d980650ace287463e851f0476113408684db17f211cc089829104e60b1c4f58a9f068a2802043c3ad010e088413980ad156e10343e04113917e270c47c89bf0b5e121420584330ed102be057826f006e0dac022802b010218ac310806507de189c34283b10766147c5a7823d048218c415581c901e6287465684bf022627ac20684091175044e2a680f50a3e01dc1f7839b097a1a542978507158e148444f86c70272044a25fc04507de00ac04086270d0a0ec42268037055603cc50e84bf0ace22fc51389be897f01141f78685076201dc25e859b117e24a4059813906a623e21b5c26f0056))))) (q (q (q (ReplayFast.packedGroup 6 0x50a066c845008a25044d3847d09c2033442280af000a0824212844311da04440af8b190c461292104c02704d6313c62a85170786200430f8661041207d413d8aa6828721144768005123a09ac327404f809a111453089410ff21fd41e88ac5158600d4054806d009d021e1f58ca919a214b45728087152502a61f58ca908620f3401a8cd10dda00e424384470e91013e2128995134e23b402788b4809b111402680a9111203145308941108a2ab43138633197a290445a40a99112013456283cd00a200cc222826d14c226cc4a089a7080a2a2423e806f02c2138464e844d084a189c316897119520ea43478665116a0f7c25383770b960f340288a89089a101451c87f5006600c4038839315d20ca430385e11a2a062c2624087841e07b2026c889088a0134043843b132a013422280871366250442284fd00462ab4022862b0c4202a460388ec81530444225806307862ae40574087911209b44ca80a90736021a054c941134e211445a8cbd13ae3272043c26d018a26cc4d3805300ee26c44a085310ac2021a027c049167101360268ac5088a110c21289a7009e2222037c47d02c2138462c404f88fa25044e588ec809b2b141e88033088a28841d283db07ba0f7c0a180c114c202a432482f70aba0134517806f045609246dc404d81820064027804d038a0854637812717060c8c07642159b46085217bc6d70e96128a0a1c04b07a200cc1d283df07b6295415282f70aba08cc0a1875080a714ec51482a50d7e006c02982f711fa294a10ac2f90312085437c4461806632a41d483db15d228e2228c01d07651116222898a889f0f44202853b090e0e4c51c8647145511264e48c550ee6142c586444795da01442cb8a89092a0366028846301b2084c53d435d86ba1df2222c571135900c602883d11512116c22a8405077200c42208463151629ec1bb8d1280630f4420283b904f232a451083df00620ddc10543c58b82117c30285c5078a0f9a21cc4fd1b5510d631d8068884314ec2eb441f88022eba20dc6a708a1103e0b48da687df13dc69041b3878206ca17ac49905e903de0aa80f6847301f411c43b3802a0eca10bc403042d0c662d586a882571794095425d87a20c620e3c04f038d01a603c8068843f097410f43e381ca24e21e2c5a70b8e162420f841b08e90ece210836b8212117217dc051079e233217cc16b113a2282038c40500a20dac1e78279198900c617c82fb00620144517840506d60f3c0988070875f0cfc2f884d88727101413c83b904150e0e25084e5130d082e5bc8bcd061d01c6202805106d600c40388a8904160424689437981b2007a1bbc405067e34121b7c37908d90aa622280ea836b06d4154436b8b56340219fc37906ea157a19dc5030d210c7e2f584fb0c190bd6275882885c3044402184b285a7267448a88d911c90b164798111128d0abe0d885f109a50ab6275882a84ff015c1bf8b4d018909de021872c849b0e5c67840a380861f72050c0a30141090e1e18cbe8483149c65f423d87e2139463e840f078611345444137826e001c5f34229800e2dba10dc051125d035e01780d6841b065404441fd92ee19e448541f9916a26b448e819d1a9507b61e68b2915ca09e436841178356045a0e6c22904a9067e240815b13d103de1fd804901ed0666015802911a905ae0ca866e827f06c4350413980461cb2089c78317ea23fa07bc18d0f71035e068801e815f2114538898281530c1436b8376812f02a42964037875a0fbc01b813f015e0f1401180d70ae21d540898139012e2b7c0fc8413039a039407a849d075a00dc09f80af0ae21d5408983ef078a04e404b8adf004607e420981cd01ca03d406b80f68273083409c8037022615c43aa830305fe159c407413981ae083424e411382260fa401b8447027e02bc2b88755078a0fbc1d681990272025c13f8adf03f20394209856709b605ac0ab8bff086a07b44078a9518c505ae2c5824082730664089813f015e15c43aa8023008a0f141f783ad033e0ba407281ed0ada159c40789c3117e14040b5815712522c5c09c8bea833f090401b858b0333044c1d681fd01ca067c508813f03320fa409f80af0ae21d5401183ef162e1f645068461195a262c09c891083fb04fc057857116222382089c57101ae00dc2b389b901ef162c4c440f582f6048c01f83e9089236c427f8bf91402122451840d7827e02bc01183c500ee0fbc1cd8a1901ae025c07a8a4f03f21e0c2098cbf022603da06bc23d015e04fc2b880d7048628440ad8755075a0f141f78a1901ca00dc01f827d0ace086c45f880f03fa24a2121c13f015e15c406b8163047a09062b388f8847b02bc1e283ef027e286403b839b0a9a15c406b815b041a025c52781f9082632fc07bc545093619cc07b420d806e162c2b8803714ba22b2057c20d015d08960c5828308cd06460918190815f02bc6ac420d83da02bc46341fd8cfa08f41f2851903f9025e09f8023008a0f1403b803704060fbc1cd86270c5618a4319868505a618844ec83af148a0abc04b41f9827e293c0118045078a01dc01b820307de0e6c34b869b0c661a141698621075e0ab20f5c38d03f60a3c66482c514de338c12683e30d9503d61e2813f15be035c0f58aee81af04fc0118045078a01dc01b820307de2b7c313862b0c521a1431086991766) (ReplayFast.packedGroup 6 0x148c54141f3806e245408883eb1252227c3d68043079612cc4e48c55124e146c28c843103e509ae5d588ce8143101c02b845b08ae028211bc47d121108be2c580048453152c1f28436844f115c0c141dd89d604440ee837b181618ac31086270c6600a4021876f00c60a0c58d420d890201a20fec331084102d61f880b483ef303c1a041e1806e22ba0d5c037133904fe562899a805b04fc2b6802c827f260c2b7802c81fb00dc4d0402d81fa00c40168037178e25ea08bc15b18ae000c11440fd8ae200b2073c3bb190a0de2016c02d1306295407e803109f22f1c52b853b027e17ac08b81ab110a25fc4c888b301ce0fec47486870c4e09aa0d5c67b180a078425687ae827f03f456289aa825f0fec343412b87ca0fbc54540fd81fa00c42048bc714ae14ec540812b131e266444688b7124209b41cd807700522bcc02486270c662fec177412b8bd60e4408b85590f5e08cc30c41178a7613e433a8409178e17ac3b183910ab208d436c831f0a5606ac2d98587053d03f601884f9178e295c073885d11be23c4471889704da17ac57583fb118a056c29d80830d0e189a073c031022e00bc27c8675081204b429d83d11656110c12983dd0eae04fc073830f053e0c74117855c81cf00bc193832f0b49033617682a8816b0fd41f940ab8dce020a043c03700722eb44bd4031810e00c4026898f056200dc4bd83eb079604ac22440a98c962772043c031010e01344c78445015202ac01b8039175a2b145cc88a901ca132454840ab915624c456284fd087620dc0618bfd13de243406f88de815302a40268988815301344568031088a013404380ab016a0f2c62a8425126e11f41c180a9018627d40a78bbb094a159c02186ad046e20ea054c031009a28443ec80a8816b00dc45480e5011e07f448583c3070a3154003893a8157021c018804d088a24c44bf88ab015625d445583ff08fa13841f583cb1756315446f842502be129459c86ad001632ac05a8405130902d645580690c7619544e68d2a8157065403c83f709c211f45e786350c7207bc35c84c705a2023c07b890c810f0e8c0184053892e2a3a018c04d10fe02ac22282b1009a263c01880c500a6021c2ed843909fa0fa421d83cb175a1df45a48ab90026108c1f083bd07762ba422d812f0c1e0e2c0994087879624dc04386df1886062c226898907e21d1c35b8c7b1071021e1f889891072028c4564053806e0314072883509ca032c4858053019a25da029c037106a039406283f1014622a42b3805312f900c605582b1088a01344c7875501ce0be45628383010e262423e83cf0ee6147c1d6805f07e2284447089370f1e1f5c3e98031144600a46158c47000a18c43ad8429084e0f242e685470a861a2c0fb861a810f0f3c621845b0ee60f0459584430972335404383df144208bc23089c7016a1afc12a81c10716155c51e40e781820be410d8ac516520e0c08688e1126e083445640cd887213f40ba88dd02ba1c0a055c329044e01344c780ab01ce21fa055cc21019a0bec3cb80ab00ae02fa073c04d131e140c1948227088a0ac41b583cb1312263c1c8850303921d5423e84dd01ce02fc07e8a1081cf0eb44c787250e4e0bc433f868d0792008c4708a1102c6039c348436b879605e45d5803d024606442218a3507b60ea423c801915d20ef2194c2b1009a0be2113c2b1009a263c3aa82f9079a0e44281812d0e9e089c50843238a9220ba17dc3db0aa10be601b897a85a716a41df42b1809a260a124c17509160922135c26d17b909465218b9d0bfd092652c8a0b19be0eda11bc405195508ae1ff80a2844f0144544848708aa0422051c0230145085601b899a83f300dc169417d806e220a0bbc48b07d231120b3cc431a6a28f20a1c179146901362b8804c81fb357c07e412b879600fc1d383a50a3604aa00fc051083a10643fd801e815714040bf8391019a2d446104087879a1dcc0288a070062110c4e38a20809b0134043817d11122984136853b015504ae1e08761028504262e9869081fb02d434840ab8322318c52e81f8810f021c026844513660e8c5438a61134e02ac4228889155a189c31980af04ae0f2c28188450ff21fd41c88691016a02fc45a8cc10e2502d66218c1708aa174a055c84511122ab431586210c4e01dc002802704d629840578257132a32bc022852f0a8615040318663021a140c0fa8215116a2a9c152826507220d3c3a082b10e79021e02684451366021c0558227111102ae53087f5136600cc13680ab05f6094422740ab936614ec0fd87f902561fd41e8812d0a0602ac238844318c607e2055c3d10a7600cc1d9836b0212007c2c28431046e0e9423c83db0b660a7c2ae4087845603f40bb8167016a02ac0a788ed123a021c45a80c906be2652115c7f90fea298401983d113be04b428188b5042a265402882fb080a2a24243844f1472115422d832f065204bc348860d0b7e2cc210ac889000a00ac62f86270c6601245e78b450316353c48e40cd8a02176c516404f8af21e72026c04f009a00e41f58445019a0f2c5d68bab1392315422089b30fea1fe44a08845134e23b40a1811102be22d40218bbc8287101c02b8c430ee61e5c22f84630a160f1423b40cd809e01342228a61128226540a180cd0413030c2fb414393662b2421d84fd0a2e32645fe80af180e)) (q (ReplayFast.packedGroup 6 0x16ac169414782fe13fc237842f14022022083c48b02ea332c0a38bf106e2071418681070baa142c1df422590e221a41908890820304040e2410982d616ea051c109014620e210bc755021d028e08482f90212028c659814a81cf0e442e983608143101c02b83cb188602840628039006a039a051c1090146082408482168147085c43f88ad004612641fa8043014608e45b78937031a2442051c3f5126e028c0b08ca70316262c6c08a0c842f085c110c4bb0295085e3aa810f1315052e2b68030821304240a581c083ef0cfc4e241c1806e20fa0a5c1090296297c08481c1029632cc0fb420b8c52193468c8bf483ef052c40b8227109907060848d5882971d540a58819017207041408171030217240a78825105a20742408679031a0f0c5928c5513a625ca0e0c1c1055907ce1f5814083bb2c7411b414b8ace205c42888190ada214c0a587b71099052e1fa84dd0e4620940ce8d97022e1ab4191410f8296043a0e5c04118b9070627581c10ea60f2c541848f04e9070620184db05ea292c10b83cb150617a413a41b182d20e34139833902b20d6c2ca85df0a7e07da084c5670211065e1e582ef18b9061e1ef816787961ce20acc1691725043e1e5840318ba115c27c8a830772004c02d8b3b0a520e9c2c083dd1412133c0d885f50b5a047451b410982b20424087822103ba253c5fb8023079632cc4df8c43089a18a434c86270d1e05842b684eb00ee101c1e0875507e211f4112875b030e07cc260854905260a5c15e82b90a86065c1b2820b0c261ba4188837d0de5043e07e810982b20774087822d0212015c65c8cb311210426120875507e212ec275829b147a062c02b8cb907820f2c6218279182e059c22d84550d7a197c4ee856d10c222545d5839507be04241bb84650382348c0e5424180ae32e4438422d8eaa0a6c51e818b078210341e58cb31886305c22a822d09d62fdc0b0862d044a15b432e81d913ba043447b89c1007a2eac22183df07520ddc2af8d230bce0f1c076422d9966252c113c29b044a300c117410f82b2043c52f817c821f05640ee80e50c4a0a6c08780e50c4a15b401b822717ee18b4332829b0eaa268c3f48915133a1d8c2f5882f0256172c2d782dc844f268c4b2899c821f2fdc01181610c5a197431486990cca189c347856d00ee10341f8847d19fe31f43ad8425078617442a18613073a043c0c580a7002601541d283a907be2d52087c47d07e200dc4ee81d903b6061c263842d021e0d9c292869e844b13741f886270c521a3c34c824302cd07760d281dc8443297c449420581660a3c1398a6a83e70fc426e847d0481077601b86cd1341061e1f884dd19b905660ac818703ba07cc4498205007e008c01b804307ea268411083cb09f225bc62e8a8311f2016c59d8163074e2dbc1ee8d52844326fc3968929032209f40b488f902c615fc2b6875b084a270c2e585490a0608b2102c02300860fd407e83cb000a300c313856d0c66270c53e80950a060a0c0c58205137e31745418a090026016c59d8300840b0fd4319809503161cb4114892883e7162c1108187006e010c1fa81f3040a001460186270c6629f404a828303161aac39184d6840b00dc6b881f38046010c3aa84050796052c13c83b9040a0e5c28181f2840b15b44e0872d0409052e204814b07960ee2110c18702b200dc3aa822111060e5c2818d5f080a0f2c13c81f38d2227ac53385230bda179c3008b311ab907760c38159117e00dc42a88af00461d5420283cb0772052c45d81f3113200f4091844315e2227c0ad81dc83e7058c0eec75b0ada172c46083970675052e1e58279080a13e422b8a83055e148c08e814b0d69061e0ac81f303ba253c01b89a1030e010c1fa88930046028c0b08b6f0ada062c49489bf1b02270a0eec1f300860fd40ac803703ba03940c3817d0046028c0b08b6f0ada062c48a899d18da268a0eec75502b202f40f981dd00860fd4113802304d6162c2b6800512a2300c13787230c4e23fc319872d022e29f4112894a84d7008c02183f50146061c50c8bf702c20f0c3138b6f0ada18cc53e82830b16062c135846711ee1f8c5d583dd13ed09ae20283b904f223ec49589c1007a2eac2218a830922115c1ef83a915d20ebc5c08474844f21c40c3872310d1077601b822701ca07744414227804a010c1fa822702c6302c0ee8b6f0ada189c0c5863314fa0a0c4a8846712961c8c0b5422784d621c402184eb0222057c1b4856d044d09ae0c38870844f21a444a8227112107ce45f815903e62154451856d01960ac20f9c8bf0e46227a0acc0b902b1014e20283eb0796272462a83b9009e165c58682a900a505660f98755053e05640c380e507d609aa0acc18701ca0564064841105da25341e58c5d13920bbe541805b16750bb606481590822061c072894b0f760aa214fc3eb053e229401b88b105da2eac44d42ed806e22c4275802502220f2c62a842516d22e5c5bb429f853e00dc45783eb17562262158c3b111750a7e14f80e50cae22ba14fc29f11450aa61e58c5513920fac541861710050a7e3aa88d907d61e2445d83cb1506185c13ac9c9100631520f9c755043a00dc48a81f307d62eac46441f391fe00dc48a81f302220094275889f0086313425983c313920a7c62a414184ea09c429e814114c90a7e4948927161a) (q (ReplayFast.packedGroup 6 0x26a2156c02113690a7e010898085270084498428f8042247213fc021128909f6010893c84f3008446242758042247a135c0211209097601087a4848f008448d424380422462120c021124108f6010882284730084489422f80422432116c0211305089e0108844844b00844d642218042250210ec0211365085e01087f2842b00843fc42098042265a0fcc021132507ae01088e283cb008441e41e1804225620efc021132907760108880838b00844c841c1804225d20dac021133106ce01088408357008442441978042209a0c3c021106d05f6010875c82f700844b141598042254a0a5c02112cd051e0108830827f008449641378042258209ac02111a90396010887281c700843e340d9804221e2038c0211111014e010877680a3008445a4037804200b449840218042052c0298bc7006d007e2028a390a4601441e681c5151200cc1f589c918aa146c00f8319092a01c201bc571006e00844bd4071806a0362010c07100fa014c02e806b004200cc2c582730e4635cc083827100360cc407183cd15122b140e28005089a046c01586cf00fe189c314868f0d32039444f88a3047a15b415840e580fa1b3c2c58005005601fc31389d30c6610141fa80e50ada04d44e6897112561edc493413591fe25444f8813481cb248c4a3818d026d038e029806b03c20084391858b00e20fd401b813f01ca001448a80e304de063408b413f8042014c05d838d0ce104d63db894a81c704fc029407181c60084029822308b601441e881c500ba01c408386e080e3014c071802100ba00cc0838070825335bc6b9410784e60cd413840fd832a0e7a071c053174a05f2065c25d0b6900860298ac5004102de0b48da480c302ec019812d07a201843a78d6f0f0a046c560828d0cee2a92051c38d04e60562010c56701fa008402980510103020401640218146052c010849c81631e14071825e804302c405185670252014c1e68051016e2dec02980cb0042041a094c129129e127c0b08c9d0c4e18b433289bf03ba22fa094c053016e224a083c27d079a01440e2803303f60c0c083818715d902de1e680b713922a4c62a4107879a01440e28b6304be0a346dc8131057628ea071c3cd040232141ed87a0819701441e68832816b0e842cb87688163014c035814b01472f1c02940a18bf200c204ac3cb1955021e1d1820880b714ec15287e704662a9a02bc48d07dd014e2b880531072015c029808680af014c04a805b01420be41f480570a760a945148aab018a2a1c3f740a180a60be402d8ccf00b6025402982f90782101c1f487550efa065c1e5827f06fe28f43b980a103ca077c2858b9b087902560298095010f021c02d409580a6016c051803712f602540a540a380a622b4051805b00a600dc058822112f102c60588755016902c601b8755044a21da051c05300b600dc3e4897a80b7014c051898880a7014c02d81c0815b02cc0f5405b80a6028c425821700b5022657f8d7280b7014c051884b0ace02b2029c0a300b602c402d80890eaa25ac1f584050282162c029408980b6297c02d80a3011202c601c88670429022602d80a300722eb445c821d017200e45d683eb1756159c4a488f501be249202dc7550146016c11680b1034a0224072821507d2105c065812903f20392065c40d006e06ac07187e501961e8a071c037150a10ec01b80e309ca2672071ca2507860fa401b80230eaa104c50e869904de18a456f818502a6122417f89028113069407181ab07820f2c60b827900ae06d414d81b3020e32cc0d28947011213944db4089928e0a6c51e818b11e60b140444107807a110c5c080d1020e0ea407685990a39038e10b8cb3128e26dc0658922816308b401b805b01461d54058813502f603944578227028e00dc527862701c62672113c037090a13c4536814f194e062c33d8d7082f7085c09ac0b1117204d40a3c26f045d04d61fa8a4f0c4e18cc56c818b0ede0a0c4a38cbd0ada04d2058c227028e07840a38037047210ec1f485c304de0a4429d858b01621f0c0bd82de84730fd452786270c662b6465683e9006e170c26b4227842a22e4087823904de099c148853b0b1609c412f8969003a089c0a189d111ad08e60878a4f0c4e26dc3198c390e46248a058c26f04ce0a442c588d312b602c44e88902845b028c02d888f02fa085e5d680171ae506ae1f48129891605ca083c443025102561f48b0280b7025402d80a3020e32cc1f486cd175a0f2c3be843b032e00fc3b98c430a1628f459d845b17360c14554419787960d72083c9b9059e1b344a3405b80b6025601b8c9680b7028c083805b0f9222e202dc7c90eaa025401f84030796317454183b900b601640cb851115a2091c56a409580860fd40d5856712da0afc3138633012a062c10b8949175e15b44928d81137906ae3e4888e820f028c083821502fa00dc45781ab008600dc11680e5082a1a741e18567144a239a116c0370eaa32b42b389171872274431a88e70c5203d4601895e820f028c3aa849d045a355405ac567028e26fc02183cb175a004c21d8423002a2ae43be8acb00460fa405a8107021205ac31a8b6f0c52055c60188da8203290c2ff828d020108b63aa849d044b0f2c21d8bad0846004c00a877d15960fa40a381070449051e5d680130efa0f2c21d83e9028d089e19c8906838b) (ReplayFast.packedGroup 6 0x365c20940c3832a090c24189f105c6189c0e28c1f1806335418c824f026d025625c80478442007c061804702d6025417a82f9048e00a40ae8043080502561ff809504f20bb40a98b20812b05745118b210c4e274c1c24047808e089200ac07d07d210ec55c83a502f60054137817519962fc41a782d4808f007c06180fd02c208ac1768c0b008e189c202809481fb007c04880c301fa094417740fd832a0ffc0ae8415164201240d9817703c9030e00f80fd058a0bec061816b11fe2b6c136826f028a0a4a061c0fd058a007c562827d07a2302c313811507c601f404880c2822b18cc5e789d903160a0c019819304620ce41ee86b10e9103f656283d10066007c07e816b022a0bd4123866b0601045603e8091037e06241f7816b0df203043778115095e10941d283db0492189c605842d193904561778b8f048503f600f8ac507de036407e8224818708c439180c281fb0424023c0fd008d042601983d1095e10941d283db15f6088a023c4af09c211f40ca83ff03d60d9c1ae8029181610542148427165a189c00580470b9a1a3c15b87470a66106a07ec3ff00921f74118819881b32b1418140c3818207b200fc01f088601c4561809101330fac0c080c30f5101d608a8b7c803f036400f8075044203f41e58c55084a017c04c8411021218d4357864d024213841708b6904f1048627982ee81fb03f416283e305f609f404c838911fd03f602f854d013210440b282e10529026602f809102e101d616f834105fe0b84182401f81b201d420283cb003e0d6c0cb876505f206cc176803907d631544e4815f07fe06540b3842508822cbc35689d30d1e0e143a3844d0775007e243809907d6007c3d040998446113406c82df06820bfc182815f07fe06542708ae7067e0d0418283ff032a1d1c35b86af165e109465483df0d7a18ec04880fd013204341418b290ab6030203ac0d9012201d41ad82f903660bb40f28171071208f203ac0d900ea2b0c212808f02420b141f182fb11fe0e2413e412182ca0e7409081f916722eec0aac15504f107e60038049062e08e2090c2f503f20484123416585de0714180835f048501d61e880d905be0774024816506820c140af82ff00ea0286050850482cb0b7c0ee804905fe0364182834107a200cc5be8b3909661134212810d074a11c423a83db0a0a180c53340d981222b1406c839f00e1036606c83cb173201c206cc3e9158a024406c803903a606fc0b580e5018630d416840e58072219a06ccac501220b7c1a0881306b60bfc0128111197a059431a86370786188455c806301ca08fc21e80d885c72f3c31a864d16e2054c652416f8ee2358c1a588c2820b04146a14119942e04640b742498d1e18cc15b852f0891080e0b088bc837b15bc0da403b887e126401d820301b602441758249030a06fc0b580ef0e1a1c24228858d0e1e10ac17141058e6e04140de42d79b260b5c5314395831a0a3a168c25700421c1a06bc12702da033406b429588fa0ffc2708cbd032a18d431c86af0c9a1ae4263808f04f214241688c76824303240a8818d024108d62f584090abe08d414a83950b66345a03acb7d177a01d45dd444987fe0654270847d09620262216c26f08590ed602483fb0c661a145e789d903160a0c1da4447886e08b21afc0c902a20d7a21ec34105fe19345e18101067d05ae3f1816a886f15bc018442f805a061a211c26f084510b62c58134880f09bc20344238b1605ea210c53b025e189a1bac029019204f458a86108273010c09c41938672064a0a2c58b027d049631f8b7681af03440b681250dee0ce40a2859d0afa0804358837501ad10660468824821714ec2eb82d90215105e0a9824288272f3c11c441185f20bd406f8246881f0a4429d87c119c5101e2c5814688071b4c1e98b6e87ef008c5b843c98d02020a184c24305de0f240e240d7957e035a0a2c0d102da0ce437b8745061a0c240a243f582aa058419f43f385260a1413686dc87e30a0c0c583b2851b09cc19c866d02da0f9437b8263002e0a32080c101133d0a3613980d10cda366419e816d06720f94249828d028a1674131830d16c10fbe0ae8390879b1dac60143c980522dc21e3c9d718050f160ef828985120a3a1e0c6fd0c6a2f9a026c56f0099026e0ce8b3316b6002c04d40d58bca035200fc6ed003d02b63e280ac809b0aac02643bf83fe2d8a1dec493081d0eee1dc8acc876f15a415e43b38ab60f942a543b18ad215944c743af8ad20c621d6c569030d05ae0b582fa8743010c15f8225051e2164313439f93de2ed45b540af81be0a3a010c021015d06660108198873b008467b439380421eaa1c8c02116b10e160108cfc870700843ac437f804226c21bec0210fe90de601087f686ef00843af437180421e9a1b5c0210fd90da6010888a86cf00843ef43658042250a1b0c0210f210d7601087da86b7008440a4341804221b219fc02110c90cee010888c865f0084476432980421ffa193c0210ff90c8e01087f0864300843d9431f8042261218cc02112fd0c4601087d0860b008444243038042269a180c02113490bfe010888685f7008449f42f98042210a17ac02111d50bc601088ee85df008447442ed8042206a16fc02110b90b7601088f085a700843c942c58042232a15ec02111bd0ae601089ae8563008442342af8042)))) (q (q (ReplayFast.packedGroup 6 0x6440a1801d01120204112408984da09bc6b98158810302040ce83ff00ae007c08b830281030044023814300320204069801d0886048c0bc80eb019a064401e8d45003e004c123837104d608f41ff8a8b04de1b741418346808f015c00f80470332021c044809905ea0bb413b82ee8133007c008822513a2024c3604089802204b401680bb07a204a2043c013051d011e02b801f002600440418087008e0bd4176813905dd011e0088083003e0224136809313a2011a049c26d080e10ba044c057003e004c18986c10c4e0c044e981fd15c1021e1238279047a021c136858b045d021e18986270c66167c5a9408383d200b2039c27304e1015e580801109fe004c0488057007a27f469883e107ca00740fb8a1a80b30c4c52782ec80af004c00f8ac500221b8c0bf85dd159e111c044837706e20c8c4e882d2803f01c41d180108027004402c84f9081212445758af5003e1c8c4ab80730026015c313853b076a077a039c02d05e610ba02cc723088d015e55682a6806b32b40d8401f811e01c2009c011195a0c0a008c2210106016403980350122007c008826d00ae15bc64e86270c66274c10e808718ba115c009801b0209021e29d85eb0812079411c818d18ee024c198828310d6294a02bc0350022020c02c8073003e04540848057031a307c01180c30c4e0f4c31989d301a2024a008c035010601640398011003e08bc0e0818d02a61f2408c8319057a04845d58c27131d020e02c8073002200d4041826d0511020e11783f7030d01661108083003e12440398011006a102402c822d0ade09b464e86270c6608740c185eb14c6115c0c581e501260a0c29d85630466351a02cc083003e01643e483028107088401a808302c2007c24880ab006a020c0b083fb003e12440398011030e2fdc06f8b208107020c1fd801f092201cc01a826d0a761e540d98aad0dba189c1418633010e2f3a041c011003e0b1c18c4073806a01f400880910182007c5e383d1158a026404183e3038a070411c81bd04da063427b866b18ae07ac06381270422094c0e38b4300e5020e04c8ac507a2007c5e38033006a01f40088091018201e41cd804901de09f414988ff04da056c24080830c4e14ec31989d905060dd4162844314420bdc3f340ef81322b140088035003e03bc2c8822f0ade09b41208c9d09ee17ac21040ef8632090c084826d0489026600f8bc703be088406c803502c2026400f8491015709b464e80ab01bf189c0c5863313b20a0c0c940998462036401a816100920fec00f8491002205640158c0304de2dbc316818b0cca298c04c898e810f062c0c940358442004401a80710122021a01ac01f178e077c07783d101be03f401a804907f6042c07b836117960972085c37117960b4a07bcc55088210c400f83eb0c2e27245988a8b0a1e09ec131833101ee0a3a07ec04907f603bc1e8803301be004404880c1067e2e145e580c705be110c093821101db03b403982e7039903be038856b003d037e06f83028023004411040d1850604ec198805914ea317202cc40907da071202bc1b30f920792008c01f00221c8c068810b01fa050402b818d01de08e202bc0d105561d5402c820b0c6a051427b80570bd60e3c33a860b0bb2174c09582350ec611643788283012607920a2c12101de06d202cc16105561d541b8823d047209e45fb8b2118ba2eac31683d300b20f7c3328d3f046a09020a0c0110e4602441ca807d0932036c0c480bd02c219ac37c823d0dca04446bf86f48217007c008872301a202445e3810b0472063433581eb16560f741ef8121036a0a6416b41218902058427685cf1a7e2cb4356800313a63682085c011003e1c8c06880fd8b220a3a068c10b0212034407e81150232048407781c4824313c424287c91a7a29b208cc0290da60f4c061411584861f2411c410b85561d54204818b031a0dc412183e909e2121421d8b9f09a217742298aba8213053c0a9824307d2203207ec3fb01562c8420340d1978e2b140e2836b0612090c5b8802b021604da061cb2116de02be0e581e4813313b42e784ab034e0f5a03ac49109e205d45364011803e0aac3aa807506420d0415483e307360fec02480c311fe039413e8ba5032e024404c8281058a009429d801080eb01d439180d1174a0aac3aa801f0122026414080af05a609e41548114815f02bc1e183cb021102be20480af07720aa2057c0af01f904560f586a301ed042607e8bb1051d03f611e87b103c903463918075003e03440ee80ef8ca63172068c33f01ee09cc35140c387d610240a04075812201d406180d101be026418240df9602007a068c0d1060a090c0d980df05dd034600f843b14e601c2061cac5174a0c1203ac01f081201d40f9830480eb02440e98070803f007c110404788460a7a00fc225003e011c03e8091032a01d405e80c3037e0344077814f02a610641218cbd159618d401d8629180609aa077c3ff0df2061404a40d1832a0ffc115823d022e09b420381868187110c01e809101a20464061814f02c203bc0d982eb197a0f1c09b40c381a206541ff8443012a08ac270816d19d228cc0a3810d04de0f2204acb21036501d6023801f00fa2b1404a807507ea105a03acac500be065406d80c309c212bc08480fd0c4e1964356811303b2076c5af80010636174403a40fd8c66) (ReplayFast.packedGroup 6 0x25c1824001806a08b400080e500210006181800100e2004c05c822100b2001c00a400f884a19a4032400b81d203ac0678d60800f001c0058401001e001e240853108020f0403480070caa3682007c00f1709006601281111742037200ac08f051d004e0308058802301c4000c0110002004c03a84f1090a0614536401380b2005402180230af6004c11640158026016400883ac80270c0c0098011044d004e03a80130022000427c812308862fe415587550039004e02c85310802005400982c507222fdc43a8b210c4e015c13c401380b2008c00981130c4e18cc147841f0441004e0088cdb0001004602c8075005e004400c8013079e335410d82c1057602c2009c03700ea00bc56280130076077c01b8ac5009201041e6827c808300ac01b807500f2024423e826f114e189c04280d7040500ee09b81e1027e11f41cd8049086a2dd201bc037005e001201bc037002601d201bc037178e089201bc26f00ea024411080d7078900be03a8d9b003300bc2228ac5012200b403e80c1006e00545e38019058a0af41f781eb142618d43148c1c806f00440178015057200b41788bc706ca2b1410482af0b2212e413a402f8976013401b4019824e00bc10881ad07a2110c00c80ec806f024403e802d01820ffc00a8037057a065410881ad12660564020814f0fd50006000801500fa02441128083010230e431a8629010e02fc044803b06a62d9c15e403b8102089403e8091010e02fc0ce803b00ba06fc168408980fa024404380bf0102020c01d805d002a04d41a981bf027e06140464087844a000404080830076016404380e3002a04d41558755187218e435c84390296139c00e813e810f08940008081187218d431482be8107017414782250002008c1c083028077089402e800100b200ec04180230802110c147819d070202540a98d2f04f9020e011801504f20e04177403b802a0cbc048803f15720f2c385807d01ea02f401d4081851e0176112805d19da01740408059002a024408083b6810300540b7832e80eb0054197405d860600041158059080201741f9805900ea01f404880bf02d2048c60a83b080eb00541db405d800208ac02c854d002a01f4048805d0316020403a85e309be06c405e82c50a0a0cf42f9872881030aac3aa80150122020414682c48103000402c8401002a05a4126812301021b74141822881030b4c0b48267010501760008059080216ec31c86b900ba01d404385030101021e2008b21002a024414683908103016400084010b7618e435c805d00ea18d43148a4f04ce2c840a782ab0eaa005404082d30107028c19c85d9077a039c54a8b348103016400084010b7618e435c805d00ea0e3c6af81a080eb08ac00a827f05ba0ca40d0405d88fa3362000c2f900ba065c0ca807d012202f403a8187002a0bb4146823d037e10640a989f1030a189c0d98bf50416000431a8b7480bb01d40c38765002a0bb41bb801d8886048c0a1827302f2033400e80d3019e03ac54a8cc905ce017203ac2ab075a016202bc18b0c66015c53e405d877e0c3a01ac56900b10056008837f002a018403a8c0b0c56188431386330a62100402e8875046e00d404182830101020e53e89e113b202bc17c408188020ecc0c58ad9044d00d601a807d012202f4014823d04e6010c53e811105060b24031405d812200d403e8c0b0c4e18cc31880bd0802058c24c80db00ba062447f86eb041901d601a82210a62288c43a86270c6608dc1478225178e077c4ec83f1179d01862b4822c80bb065c59083f114f9015e14183b2802b0c0c01a8221158a089c0488035158a288c31389d30c66057402182e9197a0f541e1828f00ea005201ac01106fe01741418035050a085c10a8379045a015c0308287000a0f0c01f8ad50496087a030c401006a015c313863315b2062c02e8285045a0a0c114803500ae189c02e82850eaa01e41d0828f021e077c453848103520c0a02ec03500b2100453e86350c52015e01a8c0b008600a42bd8bdd057e01fc3aa8267029e055c65683af071a0dac09b8c79016e00fc0fd814905160b940f1403580b2153402b822700ba08942988401025a02ec1e88d6f01061e1401982ab0eaa018428180351992338c08d828301360dc202cc01106fd015e01683ad0561011e1a082cf06d100860b1815b04f1007e0af8154801308fc0138621066600244004013805a02ec0bc89328023004402384f9002600f42218433024605e40a18bf91a8a03ac066801d019e0b9c54580e080270204008804700ba015c00f801303320c0c1be810f0042099c136826f0126056409a826b03c214ec148804302ae0324240839b0c2900860238011003e02041be810f00ae0c0c02e84f900260164147848102b618ac310819900fa072404880870086022405f802104ae018c38886fb06ae0d641a683550e2a1c6c38b8719062a173c1b1408980e60cc409e832e810f1204313863100f20794043839b07f617ac34a852f025d021e31686650c4e274c318807903660e0c0be82ed03ca06ac0ad848115c22c941cd83fb0b9e1a54254819b0a6614d421484270aed020600f808104da162c11640818022015c023805d0322021c00f801300b2189c3198303090202041be810e810314ec2c185d705060cc44ec813d03d50176016805d0a19011e023801f0022)) (q (ReplayFast.packedGroup 6 0x840c4804b00ba018c19285b30df61bfc0e1870480cb00ac0ea81d1056a1caa015c02b0441018e035832d00b90186181805580aa3004031405587d2015403185f90a7601dc030406388760fa410e85fd00610186032836f06e60182023c073008d017e02680030681017602f8132809b017c02e403780be00da019c3e100650046002801080430014010404180a62a7a01ec00d176d00be002832e805b001416e40238b621822002c005001601b40ef400980060882002cb0700e200bc002802b0442000c0228023007e08fc5b3862b0c42018c086862f066e09a401e805f00fa017410a837d08860024037802d07be01040298a60805f00bc03a402b807e00a402640178056005a019c033002d01de2d180168017002c223405b80b6005a018c00b00610076005801c80eb002c2dc407386da005a037c735002d01b6659801680d703ec00b40698372005a033c1bb002d0196349801680c31b6c00b405d8016031202cc0a7002d015e04e801680ab103400b4053854a005a023c00b073100fe005822c806f002c12b4027955e005a009caa7002d002e00b800b034a005c00586cd002e004c00580290d0602cc01b807d007e01ac113837f051e08940ef853104de120c1cd80270a2a056c19783530605004e002801700160854056400b8442002c01f828e8017004c0298017006e054c0358227004601fc023818f0c5a0a6c10a80551596002c1814055802e10342074053802e00dc0a9806b044e008c03f862713a6004c0238bc3065d011e023822480971c0c02586f4809f322c00b40478a7635cc00b8ac7003631741194037806e01c201fc723006e005c02780470e4600fa027c205002d00fe00b820500fa300400b803f04fe0b3c156403f807e1c8c029403f802e0aac3aa80b303460e5c281809f1abe07c408e8297009e0b2c16680a5007e083c1ed83ab08d60e9a029c221002700dc009801680a3313c23489c8809f005c0358297070e0962025c1d50e0101261618016808705cc00b404184be09941a38335069a2e04075403b8ba60d441ac8b34806f297c00b403388f60f9412f826100360cc468f80a680571264014814f07ea294401b4029802e00a46bc85b880430e4c0ab802105dd00a60d784f91a662aac36d83fd0036015455382a306860d3408e874280030b6c16c8b570001009e1cd80270a6201c403b89da80132c4c59b83c30a2e0022006c40b002d001e538873b05661cfa001c227002e019c02182270006001c00b840b092206dc526804b01162f1c3bc800d06720a8414e814d026210743ba80b50432096c07985e91acd001e0388227158a0c0c003800d084a110c0cc8bf50c5a1994024400380060c0c5628226800701c41fa8007044e00342128029073a000c01584a48007072435686b313a618c4001402b89c20892014c22700520fd40038043001a110c0cc807f0c4e18ac316863f0cca00ac2b482748057089c0068443178e01dc021842509022da402882f1114e07aa014c02b044d001e113800d084a005c0358ac508860c0c0278007005208bc15e81e7053d00a6113801700d610da003c227002e01ac0e4804f158a010c181800d088600dc019842500760c7c178827504da00a4003866b0082067a01dc227002e01ac5e3804f00662b14181800d088610942988569038208bc15e839b07f2120433580290076073c615404f844e005c562804306060034019842500d6013c193831104da15940378329064613dc0db8d32809f089c06a80168067089c019801700a60352019c33f00f6089c00b805300860da42f2800d084a2b14220844308620c0c16f8481019214c418b82ff178e07741cd83f907b2194457083310065010e113801700861b5403883d1191601b2021c227001a072400b8443158a109403583ef00860af418c8029181618ac316863f0cca33fc255829f131e2594027822e80a319ac0e78b768087010c113800d08860cba021c227158a0c0c11381c9158a003422183ef000e18ac31f862d0cca010c0148425051e013e5bb8bed039e19aa021c043044e00340e48425158a110c1f780070c5a1994181804999fe0892021c2270a26005a003c0170086302c0034043810a327401482ee808318ac0e78124807701ec240864316ed00d62708bc3031e02a2000c0010f0d00ce54a85d6805b07d41038c488057005c035822c801b005c0158a5d15860034015c01700d616e200fc1df114e0dfa006c07107a2005c035802d0442001401580330752013c28b80171a2a062c06c816117ea18b432e800d097613840ec810d0069003600b804b00562fd431389d31a2a062c29d82a5006601ac006829f0076317407887e6801b005c68a818b003e09a400b804b18ae19ac00686630476281c197403b802e01ac14f81b7045d00de1f7815f05bd00d61e88035158a00dc238847908c2117201bc01700d600b40504035806a0c2c17e801700d6012c08f82550ee900d600b86d5009601ac1e8811f0eea00d42388475019617e427b8030806b03fc081830d060e0bf401983a904260c72017ca5d002d007e11281b7051d00762b7822c802f000402840038226000c015826b171a05ea009c2cf06fd002e29d86650cba0aac3aa84e1165e0764212810d04e6338c0398107077e005c62483490015004600f824302a20bba003c26704da) (q (ReplayFast.packedGroup 4 0xcec02f801700310006030802f002a1204000807b0056000c012800b00da008400f81df0c3a18f4022800f196d000602a8007003a00ac0478011001609ec2e483eb007a0084006800100a6004c0208043009e006c0ff8201068a0d44246805900ce16240c584cb099a075c32d864d0066008c12040218056009c0014009801600a40108008804f044401740198092062400c402180aa001c00e800b005201f4026800d000a012401081890e02009c016827f008e044419586f4804f0154005802900fa001402680490312008400c802f0222088200cc0070e02002c0348029000a1bd41c5805c800f0154181802f0056000c0e48031009a023c147802b0006001c01a8224800f007410e8061005e01540158003039200c40268039011e004413d806d00b608541be837f051e077c003853100f60324240839b008a07bc1fc81fb07b2187c3208018800f00ac00385d9001a000c0e48031009a0fac01383e50f9e2efc6274027801a00ac00181c9006201341f5827b0b920f9c246803a800f00ac00181c90062013401f827b09ee0dec01b8007001a00e41f5860b0c1e16bc02885b30a3a1f3c2c3850f152e097c2668057004e03e40324031803a087400e804b001a00c2025c01d0bee00c402a801d0056000c01f800503920dec03484f70092) (ReplayFast.packedGroup 0 0xe8055000a002c01480090056000c0108001060a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20510 : (runProg 6 (evenMask 217) (s20510,get4 s20510 0) p20510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h54 h56 h85 h94 h98 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6654,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z875 65) 85),(R u37 Z1974 37),Z3291⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z7001 u104 104),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u94 Z1135 94),(R u37 Z2285 37),Z3619⟩,⟨⟨(R u91 Z550 91),Z7308,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1384 91),Z2477,(R Z4757 u8 8)⟩,⟨⟨(R u94 Z714 94),(R Z7662 u104 104),(R u94 Z714 94),(R u94 Z714 94)⟩,(R Z1630 u30 30),(R u121 Z2939 121),Z6094⟩⟩,⟨⟨⟨Z35,Z6767,Z35,Z35⟩,Z935,(R u121 Z2106 121),Z3353⟩,⟨⟨(R Z348 u69 69),(R Z7074 u104 104),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1188 85),Z2345,Z3708⟩,⟨⟨Z602,(R Z7376 u104 104),Z602,Z602⟩,(R u27 Z1403 27),(R Z2616 u52 52),(R Z4807 u8 8)⟩,⟨⟨Z751,(R (R Z7792 u52 52) u116 116),Z751,Z751⟩,(R u98 Z1755 98),(R u57 (R u27 Z3014 27) 57),Z6258⟩⟩,⟨⟨⟨Z88,(R Z6857 u104 104),Z88,Z88⟩,Z1003,(R u108 (R u98 Z2157 98) 108),Z3417⟩,⟨⟨(R Z403 u104 104),(R (R Z7169 u52 52) u116 116),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1239,Z2403,Z3774⟩,⟨⟨Z654,(R (R (R Z7464 u52 52) u104 104) u116 116),Z654,Z654⟩,(R u85 Z1493 85),(R u56 (R u54 Z2754 54) 56),Z5371⟩,⟨⟨Z773,(R (R Z7845 u52 52) u116 116),Z773,Z773⟩,(R Z1817 u97 97),(R u121 Z3136 121),Z6366⟩⟩,⟨⟨⟨Z151,(R (R Z6913 u52 52) u116 116),Z151,Z151⟩,(R u85 (R Z1092 u69 69) 85),(R u108 Z2252 108),Z3489⟩,⟨⟨Z485,(R (R Z7234 u52 52) u116 116),Z485,Z485⟩,(R Z1329 u30 30),Z2439,Z3875⟩,⟨⟨Z686,(R Z7540 u104 104),Z686,Z686⟩,(R u94 Z1550 94),(R Z2857 u120 120),Z6006⟩,⟨Z806,(R u101 Z1895 101),Z3211,Z6578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6674 u52 52) u116 116),(R u1 Z10 1),(R u1 Z10 1)⟩,Z906,(R u101 Z1998 101),Z3313⟩,⟨⟨(R Z295 u69 69),(R (R (R Z7012 u52 52) u104 104) u116 116),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1170 u21 21),(R u101 Z2310 101),Z3645⟩,⟨⟨(R u91 Z558 91),(R (R Z7316 u52 52) u116 116),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1389 91),Z2511,(R Z4771 u8 8)⟩,⟨⟨Z719,(R (R Z7674 u52 52) u116 116),Z719,Z719⟩,(R u94 Z1644 94),(R u121 Z2945 121),(R (R Z6156 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6787,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z964 91),Z2136,Z3373⟩,⟨⟨Z380,Z7109,Z380,Z380⟩,Z1194,(R Z2354 u38 38),Z3719⟩,⟨⟨(R u108 Z607 108),(R (R Z7393 u52 52) u116 116),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u91 Z1425 91),(R Z2642 u116 116),(R Z4888 u8 8)⟩,⟨⟨Z755,(R Z7806 u104 104),Z755,Z755⟩,(R u98 (R Z1762 u97 97) 98),(R u121 (R u91 Z3040 91) 121),Z6270⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6862 u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1018,(R u98 Z2161 98),Z3437⟩,⟨⟨(R u1 Z411 1),(R (R Z7184 u52 52) u116 116),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1250 u120 120),Z2407,Z3792⟩,⟨⟨(R Z668 u69 69),Z7477,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u94 Z1532 94),(R u56 (R u54 Z2768 54) 56),Z5599⟩,⟨Z777,(R (R (R Z1842 u34 34) u44 44) u52 52),(R u121 Z3144 121),Z6378⟩⟩,⟨⟨⟨Z176,(R (R Z6928 u52 52) u116 116),Z176,Z176⟩,Z1107,(R u108 Z2263 108),Z3510⟩,⟨⟨Z507,(R Z7266 u104 104),Z507,Z507⟩,Z1347,Z2449,Z3886⟩,⟨⟨(R u94 Z700 94),Z7552,(R u94 Z700 94),(R u94 Z700 94)⟩,(R u27 Z1566 27),(R u56 (R u54 Z2863 54) 56),Z6022⟩,⟨Z824,(R u101 (R u98 Z1936 98) 101),Z3240,(R (R Z6588 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6700 u52 52) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,Z924,(R u56 Z2028 56),Z3317⟩,⟨⟨Z300,(R (R Z7027 u52 52) u116 116),Z300,Z300⟩,(R u85 Z1178 85),(R u101 Z2317 101),Z3663⟩,⟨⟨Z576,(R (R Z7339 u52 52) u116 116),Z576,Z576⟩,Z1394,(R u121 Z2525 121),(R Z4784 u8 8)⟩,⟨⟨Z729,(R Z7770 u104 104),Z729,Z729⟩,(R u94 Z1648 94),(R u121 Z2974 121),(R Z6202 u104 104)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6798 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z973 91),(R u108 (R u98 Z2145 98) 108),Z3380⟩,⟨⟨Z385,Z7143,Z385,Z385⟩,(R u56 Z1210 56),Z2377,Z3746⟩,⟨⟨(R u108 Z611 108),(R Z7426 u104 104),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1447,(R u54 (R u37 Z2703 37) 54),Z5093⟩,⟨⟨Z760,(R (R (R Z7813 u52 52) u104 104) u116 116),Z760,Z760⟩,Z1787,Z3091,(R Z6318 u104 104)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6879 u52 52) u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R Z2194 u44 44),Z3446⟩,⟨⟨(R u65 Z437 65),Z7203,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 (R u27 Z1267 27) 57),Z2430,Z3835⟩,⟨⟨Z672,(R (R Z7485 u52 52) u116 116),Z672,Z672⟩,(R u94 Z1536 94),(R u56 Z2808 56),Z5962⟩,⟨Z787,(R u108 (R u98 Z1859 98) 108),(R u54 Z3175 54),(R Z6464 u104 104)⟩⟩,⟨⟨⟨Z191,(R (R Z6942 u52 52) u116 116),Z191,Z191⟩,(R u85 Z1122 85),(R u108 Z2271 108),Z3572⟩,⟨⟨Z511,(R Z7271 u104 104),Z511,Z511⟩,(R u27 Z1363 27),(R u108 Z2462 108),Z4163⟩,⟨⟨(R u94 Z705 94),(R (R Z7562 u52 52) u116 116),(R u94 Z705 94),(R u94 Z705 94)⟩,(R u91 Z1591 91),(R u56 (R u54 Z2875 54) 56),Z6040⟩,⟨Z828,(R u37 Z1960 37),Z3257,(R Z6612 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6744 u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,Z931,(R u121 Z2093 121),Z3339⟩,⟨⟨(R Z324 u8 8),(R (R Z7049 u52 52) u116 116),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1183,Z2329,Z3690⟩,⟨⟨(R u108 Z595 108),(R Z7371 u104 104),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u27 Z1399 27),(R u98 Z2577 98),(R Z4788 u8 8)⟩,⟨⟨Z735,(R Z7775 u104 104),Z735,Z735⟩,Z1657,(R u121 Z2981 121),(R (R Z6220 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z6825 u52 52) u116 116),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z985,(R u98 Z2152 98),Z3386⟩,⟨⟨Z393,(R (R Z7159 u52 52) u116 116),Z393,Z393⟩,Z1230,Z2381,Z3754⟩,⟨⟨Z640,(R Z7453 u104 104),Z640,Z640⟩,(R u94 (R u85 Z1481 85) 94),(R u101 Z2740 101),Z5175⟩,⟨⟨Z768,(R (R Z7838 u52 52) u116 116),Z768,Z768⟩,(R Z1812 u97 97),(R u57 Z3112 57),(R (R Z6335 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6902,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u116 116),(R u108 Z2203 108),Z3469⟩,⟨⟨Z455,(R (R Z7211 u52 52) u116 116),Z455,Z455⟩,(R u121 (R u91 Z1293 91) 121),Z2434,Z3860⟩,⟨⟨Z678,(R Z7531 u104 104),Z678,Z678⟩,(R u94 Z1546 94),(R Z2853 u120 120),(R Z5997 u104 104)⟩,⟨(R Z799 u8 8),(R (R u37 Z1888 37) u38 38),(R u94 Z3197 94),(R (R Z6480 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6974 u104 104),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u85 Z1127 85),(R u108 Z2275 108),Z3596⟩,⟨⟨(R u91 Z541 91),(R (R Z7288 u52 52) u116 116),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1379 91),(R u108 Z2468 108),(R Z4751 u8 8)⟩,⟨⟨(R u94 Z709 94),Z7655,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u91 Z1598 91),(R u121 Z2933 121),Z6082⟩,⟨(R u65 Z859 65),(R u37 Z1970 37),Z3264,(R (R (R Z6616 u52 52) u104 104) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6658 u52 52) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,Z883,(R u101 Z1995 101),Z3296⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7005 u52 52) u116 116),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1148,(R u37 Z2291 37),Z3620⟩,⟨⟨(R u91 Z554 91),Z7311,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1385 91),(R u108 Z2480 108),(R Z4761 u8 8)⟩,⟨⟨Z715,(R (R (R Z7663 u52 52) u104 104) u116 116),Z715,Z715⟩,(R Z1632 u30 30),(R u121 Z2941 121),Z6098⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6771 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z941 27),(R Z2112 u97 97),Z3355⟩,⟨⟨(R Z349 u69 69),(R (R Z7078 u52 52) u116 116),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1189 85),Z2348,Z3713⟩,⟨⟨(R u108 Z604 108),(R (R Z7384 u52 52) u116 116),(R u108 Z604 108),(R u108 Z604 108)⟩,(R u91 Z1422 91),Z2632,(R Z4811 u8 8)⟩,⟨⟨Z752,(R (R Z7793 u52 52) u116 116),Z752,Z752⟩,(R u98 (R Z1759 u97 97) 98),(R u57 (R u27 Z3015 27) 57),Z6260⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6858 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1011 u52 52),(R u108 (R u98 Z2158 98) 108),Z3420⟩,⟨⟨(R Z404 u104 104),Z7173,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1241,Z2404,Z3784⟩,⟨⟨Z656,(R Z7466 u104 104),Z656,Z656⟩,(R u94 Z1528 94),(R u56 (R u54 Z2755 54) 56),Z5474⟩,⟨⟨Z774,(R (R Z7851 u52 52) u116 116),Z774,Z774⟩,Z1818,(R u121 Z3137 121),Z6368⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6917,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u85 (R Z1093 u69 69) 85),(R u108 Z2253 108),Z3491⟩,⟨⟨Z486,(R Z7257 u104 104),Z486,Z486⟩,(R Z1332 u30 30),Z2443,Z3880⟩,⟨⟨Z689,(R Z7541 u104 104),Z689,Z689⟩,(R u27 Z1554 27),Z2858,Z6010⟩,⟨Z807,(R u101 Z1896 101),Z3219,Z6582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6676 u52 52) u116 116),(R u1 Z11 1),(R u1 Z11 1)⟩,Z913,(R u101 Z1999 101),(R Z3314 u120 120)⟩,⟨⟨(R Z296 u69 69),(R Z7014 u104 104),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1175 85),(R u101 Z2311 101),Z3652⟩,⟨⟨Z560,Z7334,Z560,Z560⟩,(R u91 Z1390 91),(R u121 Z2516 121),(R Z4774 u8 8)⟩,⟨⟨Z724,(R (R Z7678 u52 52) u116 116),Z724,Z724⟩,(R u94 Z1645 94),(R u57 Z2950 57),Z6185⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6788,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z967 91),(R Z2140 u44 44),Z3375⟩,⟨⟨Z381,(R Z7110 u104 104),Z381,Z381⟩,Z1201,(R Z2355 u38 38),Z3724⟩,⟨⟨Z608,(R (R Z7394 u52 52) u116 116),Z608,Z608⟩,(R u91 Z1426 91),(R Z2644 u116 116),Z4921⟩,⟨⟨Z757,(R Z7807 u104 104),Z757,Z757⟩,(R u98 (R Z1763 u97 97) 98),(R u121 (R u91 Z3041 91) 121),(R (R Z6278 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6870 u52 52) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1021,(R u98 Z2163 98),Z3441⟩,⟨⟨(R u1 Z417 1),(R Z7194 u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1251 u120 120),Z2412,Z3816⟩,⟨⟨(R Z669 u69 69),(R (R Z7479 u52 52) u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u94 Z1533 94),(R u54 (R Z2778 u38 38) 54),Z5600⟩,⟨Z778,(R u108 (R u98 Z1846 98) 108),Z3158,(R (R Z6386 u52 52) u116 116)⟩⟩,⟨⟨⟨Z188,Z6934,Z188,Z188⟩,(R u54 Z1108 54),(R u108 Z2264 108),Z3539⟩,⟨⟨Z508,(R Z7267 u104 104),Z508,Z508⟩,(R u94 Z1350 94),Z2450,(R Z3979 u8 8)⟩,⟨⟨Z701,(R (R Z7553 u52 52) u116 116),Z701,Z701⟩,(R u27 Z1570 27),(R u56 Z2869 56),Z6026⟩,⟨Z825,(R u101 (R u98 Z1938 98) 101),Z3245,(R Z6606 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6722,(R u65 Z19 65),(R u65 Z19 65)⟩,Z925,(R (R Z2033 u8 8) u38 38),Z3319⟩,⟨⟨(R Z321 u8 8),(R (R Z7032 u52 52) u116 116),(R Z321 u8 8),(R Z321 u8 8)⟩,Z1180,(R u101 Z2320 101),Z3666⟩,⟨⟨(R Z588 u44 44),(R Z7362 u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u27 Z1396 27),(R u121 Z2529 121),(R Z4785 u8 8)⟩,⟨⟨Z732,(R Z7771 u104 104),Z732,Z732⟩,Z1649,(R u121 Z2977 121),(R Z6204 u104 104)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z6802 u52 52) u116 116),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u91 Z977 91),(R u108 Z2147 108),Z3382⟩,⟨⟨Z387,(R Z7146 u104 104),Z387,Z387⟩,(R u56 Z1216 56),Z2378,Z3749⟩,⟨⟨Z612,Z7428,Z612,Z612⟩,(R (R Z1469 u21 21) u30 30),(R u54 (R u37 Z2706 37) 54),Z5095⟩,⟨⟨Z761,(R (R (R Z7814 u52 52) u104 104) u116 116),Z761,Z761⟩,Z1788,(R u108 Z3097 108),(R Z6320 u104 104)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6880 u52 52) u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,(R u108 Z2197 108),Z3447⟩,⟨⟨(R u65 Z441 65),Z7206,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 (R u27 Z1269 27) 57),Z2431,Z3841⟩,⟨⟨Z673,(R Z7504 u104 104),Z673,Z673⟩,(R u94 Z1539 94),(R u56 Z2810 56),Z5972⟩,⟨Z790,(R u37 Z1879 37),(R u94 Z3188 94),(R (R Z6477 u52 52) u116 116)⟩⟩,⟨⟨⟨Z192,(R Z6951 u104 104),Z192,Z192⟩,(R u94 (R u85 Z1123 85) 94),(R u108 Z2272 108),Z3575⟩,⟨⟨(R u27 Z518 27),(R (R Z7279 u52 52) u116 116),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1365 27),Z2464,Z4327⟩,⟨⟨Z706,(R (R Z7563 u52 52) u116 116),Z706,Z706⟩,(R u91 Z1592 91),(R u57 Z2924 57),Z6066⟩,⟨Z829,(R u37 Z1961 37),Z3258,(R (R (R Z6613 u52 52) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6756 u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R u121 Z2096 121),Z3341⟩,⟨⟨Z326,Z7051,Z326,Z326⟩,Z1184,Z2333,Z3691⟩,⟨⟨Z596,(R Z7372 u104 104),Z596,Z596⟩,(R u27 Z1400 27),(R u98 Z2587 98),(R Z4797 u8 8)⟩,⟨⟨Z738,(R (R Z7783 u52 52) u116 116),Z738,Z738⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2982 121),Z6226⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6827,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u108 (R u98 Z2154 98) 108),Z3390⟩,⟨⟨Z396,(R (R Z7163 u52 52) u116 116),Z396,Z396⟩,Z1233,Z2382,Z3756⟩,⟨⟨Z642,(R (R Z7457 u52 52) u116 116),Z642,Z642⟩,(R u94 (R u85 Z1482 85) 94),(R u101 (R u85 Z2742 85) 101),Z5320⟩,⟨⟨Z770,(R (R Z7839 u52 52) u116 116),Z770,Z770⟩,(R Z1813 u97 97),(R u57 Z3118 57),(R (R Z6336 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6905,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1041 u116 116),(R u108 Z2205 108),Z3470⟩,⟨⟨Z459,Z7213,Z459,Z459⟩,(R u121 (R u91 Z1295 91) 121),Z2435,Z3861⟩,⟨⟨Z680,Z7534,Z680,Z680⟩,(R u94 Z1547 94),(R Z2854 u120 120),(R Z5998 u104 104)⟩,⟨(R Z801 u8 8),(R u101 Z1889 101),(R u94 Z3200 94),(R Z6569 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6976,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u94 (R u85 Z1129 85) 94),Z2276,Z3613⟩,⟨⟨(R u91 Z544 91),(R (R Z7289 u52 52) u116 116),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1380 91),Z2471,(R Z4752 u8 8)⟩,⟨⟨Z710,(R (R Z7656 u52 52) u116 116),Z710,Z710⟩,Z1606,(R u121 Z2934 121),(R (R Z6085 u52 52) u116 116)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1971 37),(R u56 Z3266 56),(R Z6622 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6660 u52 52) u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,Z885,(R u101 Z1996 101),(R Z3311 u120 120)⟩,⟨⟨(R Z272 u38 38),(R Z7010 u104 104),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1158,(R u101 Z2304 101),Z3642⟩,⟨⟨(R u91 Z555 91),(R Z7312 u104 104),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1387 91),(R Z2485 u104 104),(R Z4765 u8 8)⟩,⟨⟨(R u94 Z716 94),(R Z7665 u104 104),(R u94 Z716 94),(R u94 Z716 94)⟩,Z1640,(R u121 Z2942 121),(R Z6138 u104 104)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6775 u52 52) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z945 27),Z2117,Z3359⟩,⟨⟨(R Z350 u69 69),Z7080,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1190 85),(R Z2351 u38 38),Z3716⟩,⟨⟨Z605,Z7386,Z605,Z605⟩,(R u91 Z1423 91),Z2639,(R Z4852 u8 8)⟩,⟨⟨Z753,(R Z7803 u104 104),Z753,Z753⟩,(R u98 (R Z1760 u97 97) 98),(R u121 (R u91 Z3029 91) 121),(R Z6262 u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u52 52),(R u108 Z2159 108),Z3432⟩,⟨⟨(R Z405 u104 104),(R Z7180 u104 104),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1248,Z2405,Z3787⟩,⟨⟨(R Z665 u69 69),(R Z7467 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u94 Z1529 94),(R u56 (R u54 Z2757 54) 56),Z5479⟩,⟨Z775,Z1825,(R u121 Z3142 121),(R Z6370 u104 104)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6924 u104 104),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u85 (R Z1094 u69 69) 85),(R u108 Z2256 108),Z3495⟩,⟨⟨Z496,(R (R Z7261 u52 52) u116 116),Z496,Z496⟩,(R u94 Z1344 94),Z2444,Z3881⟩,⟨⟨Z698,(R (R (R Z7542 u52 52) u104 104) u116 116),Z698,Z698⟩,(R u27 Z1559 27),(R u56 (R u54 Z2861 54) 56),(R (R Z6014 u52 52) u116 116)⟩,⟨Z812,(R u101 Z1901 101),Z3233,Z6584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6694 u52 52) u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,Z918,(R u101 Z2000 101),(R Z3315 u120 120)⟩,⟨⟨(R Z297 u69 69),(R Z7015 u104 104),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1176 85),(R u101 Z2313 101),Z3654⟩,⟨⟨Z565,(R Z7335 u104 104),Z565,Z565⟩,(R u91 Z1392 91),(R u121 Z2519 121),(R Z4775 u8 8)⟩,⟨⟨Z726,(R (R Z7683 u52 52) u116 116),Z726,Z726⟩,(R u94 Z1646 94),(R u57 Z2956 57),Z6187⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6789 u52 52) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z970 91),(R (R Z2141 u34 34) u44 44),Z3376⟩,⟨⟨Z382,(R (R Z7114 u52 52) u116 116),Z382,Z382⟩,Z1202,Z2375,Z3742⟩,⟨⟨(R u108 Z609 108),(R Z7403 u104 104),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u91 Z1428 91),(R Z2645 u116 116),Z4980⟩,⟨⟨Z758,(R (R (R Z7808 u52 52) u104 104) u116 116),Z758,Z758⟩,Z1765,(R Z3074 u52 52),(R (R Z6280 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6874 u52 52) u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1026,Z2170,Z3443⟩,⟨⟨(R u1 Z424 1),Z7196,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1252 u120 120),Z2424,Z3823⟩,⟨⟨(R Z670 u69 69),Z7481,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u94 Z1534 94),Z2806,Z5605⟩,⟨Z781,(R u98 Z1848 98),(R u54 Z3166 54),(R (R Z6388 u52 52) u116 116)⟩⟩,⟨⟨⟨Z189,(R Z6938 u104 104),Z189,Z189⟩,(R u54 Z1111 54),(R u108 Z2265 108),Z3564⟩,⟨⟨Z509,(R (R (R Z7268 u52 52) u104 104) u116 116),Z509,Z509⟩,(R u94 Z1352 94),Z2451,(R Z3983 u8 8)⟩,⟨⟨(R u94 Z703 94),Z7555,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u91 Z1584 91),(R u56 (R u54 Z2873 54) 56),Z6034⟩,⟨Z826,(R u101 Z1940 101),Z3246,(R Z6608 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6723 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,(R u57 Z2067 57),Z3321⟩,⟨⟨(R Z322 u8 8),(R (R Z7033 u52 52) u116 116),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1181,(R u101 Z2322 101),Z3670⟩,⟨⟨(R Z589 u44 44),(R (R Z7366 u52 52) u116 116),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u27 Z1397 27),(R Z2537 u97 97),(R Z4786 u8 8)⟩,⟨⟨Z733,(R (R (R Z7772 u52 52) u104 104) u116 116),Z733,Z733⟩,Z1650,(R u121 Z2979 121),Z6210⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6820,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z980 91),(R u98 Z2148 98),Z3384⟩,⟨⟨Z390,(R (R (R Z7148 u52 52) u104 104) u116 116),Z390,Z390⟩,(R u56 Z1219 56),Z2379,Z3750⟩,⟨⟨Z618,Z7429,Z618,Z618⟩,(R u94 (R u85 Z1475 85) 94),(R u54 (R u37 Z2708 37) 54),Z5100⟩,⟨⟨Z764,(R Z7817 u104 104),Z764,Z764⟩,Z1791,(R Z3100 u116 116),(R (R Z6333 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6897 u52 52) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u116 116),(R u108 Z2198 108),Z3449⟩,⟨⟨(R u65 Z443 65),(R Z7207 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1270 27) 57),Z2432,Z3854⟩,⟨⟨Z675,Z7506,Z675,Z675⟩,(R u94 Z1540 94),(R u56 Z2813 56),Z5974⟩,⟨Z796,(R u37 Z1881 37),(R u94 Z3194 94),(R (R Z6478 u52 52) u116 116)⟩⟩,⟨⟨⟨Z193,(R (R Z6955 u52 52) u116 116),Z193,Z193⟩,(R u85 Z1124 85),(R u108 Z2273 108),Z3579⟩,⟨⟨(R u27 Z522 27),Z7281,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1377 27),Z2465,(R Z4733 u8 8)⟩,⟨⟨(R u94 Z707 94),(R Z7652 u104 104),(R u94 Z707 94),(R u94 Z707 94)⟩,(R u91 Z1596 91),(R u57 Z2926 57),(R Z6070 u104 104)⟩,⟨Z830,(R u37 Z1962 37),Z3259,(R (R (R Z6614 u52 52) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6760 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,Z933,(R u121 Z2100 121),Z3351⟩,⟨⟨Z332,(R Z7060 u104 104),Z332,Z332⟩,(R u85 Z1186 85),Z2341,Z3696⟩,⟨⟨(R u108 Z598 108),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u27 Z1401 27),(R (R Z2589 u116 116) u118 118),(R Z4803 u8 8)⟩,⟨⟨Z739,(R (R Z7787 u52 52) u116 116),Z739,Z739⟩,(R u37 (R u1 Z1677 1) 37),(R u57 (R u27 Z3003 27) 57),Z6230⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z6848 u104 104),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z992,(R u108 Z2155 108),Z3412⟩,⟨⟨(R Z401 u104 104),Z7165,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1235,Z2383,Z3757⟩,⟨⟨Z643,(R Z7462 u104 104),Z643,Z643⟩,(R u94 Z1483 94),(R u101 (R u85 Z2745 85) 101),Z5338⟩,⟨⟨Z771,Z7842,Z771,Z771⟩,(R Z1814 u97 97),(R u57 Z3123 57),Z6353⟩⟩,⟨⟨⟨Z139,(R Z6909 u104 104),Z139,Z139⟩,(R u85 (R Z1089 u69 69) 85),Z2222,Z3472⟩,⟨⟨Z480,Z7229,Z480,Z480⟩,(R u121 (R u91 Z1296 91) 121),Z2437,Z3866⟩,⟨⟨Z682,(R (R Z7535 u52 52) u116 116),Z682,Z682⟩,(R u94 Z1548 94),(R Z2855 u120 120),(R Z5999 u104 104)⟩,⟨(R Z803 u8 8),(R u101 Z1891 101),(R u94 Z3203 94),(R Z6570 u104 104)⟩⟩,⟨⟨⟨Z247,Z6977,Z247,Z247⟩,(R u94 Z1132 94),(R u37 Z2278 37),Z3615⟩,⟨⟨(R u91 Z546 91),Z7301,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1381 91),(R u108 Z2473 108),(R Z4753 u8 8)⟩,⟨⟨(R u94 Z711 94),Z7658,(R u94 Z711 94),(R u94 Z711 94)⟩,(R Z1628 u30 30),(R u121 Z2936 121),(R (R Z6086 u52 52) u116 116)⟩,⟨(R u65 Z866 65),(R u37 Z1972 37),(R u56 Z3273 56),(R Z6624 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6666,(R u1 Z9 1),(R u1 Z9 1)⟩,Z904,(R u101 Z1997 101),(R Z3312 u120 120)⟩,⟨⟨(R Z294 u69 69),(R Z7011 u104 104),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1167,(R u101 Z2307 101),Z3644⟩,⟨⟨(R u91 Z557 91),Z7314,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1388 91),(R u57 Z2499 57),(R Z4768 u8 8)⟩,⟨⟨(R u94 Z717 94),Z7673,(R u94 Z717 94),(R u94 Z717 94)⟩,Z1641,(R u121 Z2943 121),(R (R Z6154 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6785 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z954 27),Z2124,Z3372⟩,⟨⟨(R Z352 u69 69),(R (R Z7091 u52 52) u116 116),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1193,(R Z2353 u38 38),Z3718⟩,⟨⟨(R u108 Z606 108),(R (R Z7388 u52 52) u116 116),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u91 Z1424 91),(R Z2641 u116 116),(R Z4861 u8 8)⟩,⟨⟨Z754,(R (R (R Z7804 u52 52) u104 104) u116 116),Z754,Z754⟩,(R u98 (R Z1761 u97 97) 98),(R u121 (R u91 Z3038 91) 121),(R Z6264 u104 104)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6861 u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1016,(R u98 Z2160 98),Z3433⟩,⟨⟨Z406,Z7182,Z406,Z406⟩,(R Z1249 u120 120),Z2406,Z3791⟩,⟨⟨(R Z666 u69 69),(R (R Z7475 u52 52) u116 116),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u94 Z1531 94),(R u56 (R u54 Z2764 54) 56),Z5492⟩,⟨Z776,(R (R (R Z1839 u34 34) u44 44) u52 52),(R u121 Z3143 121),(R Z6372 u104 104)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6926,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1095,(R u108 Z2257 108),Z3508⟩,⟨⟨Z506,Z7263,Z506,Z506⟩,(R u94 Z1345 94),Z2445,Z3883⟩,⟨⟨Z699,(R Z7545 u104 104),Z699,Z699⟩,(R u27 Z1560 27),(R u56 (R u54 Z2862 54) 56),(R (R Z6016 u52 52) u116 116)⟩,⟨Z814,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3239,(R (R Z6586 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6696 u52 52) u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,Z922,(R u56 Z2019 56),(R Z3316 u120 120)⟩,⟨⟨(R Z298 u69 69),(R (R Z7023 u52 52) u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1177 85),(R u101 Z2316 101),Z3661⟩,⟨⟨Z570,Z7337,Z570,Z570⟩,(R u91 Z1393 91),(R u121 Z2523 121),(R Z4776 u8 8)⟩,⟨⟨Z728,(R (R Z7684 u52 52) u116 116),Z728,Z728⟩,(R u94 Z1647 94),(R u121 Z2973 121),Z6198⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6792,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z971 91),(R u108 Z2144 108),Z3378⟩,⟨⟨Z384,(R (R Z7141 u52 52) u116 116),Z384,Z384⟩,(R u56 Z1208 56),Z2376,Z3743⟩,⟨⟨(R u108 Z610 108),(R (R Z7407 u52 52) u116 116),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u91 Z1429 91),Z2700,Z5062⟩,⟨⟨Z759,(R Z7810 u104 104),Z759,Z759⟩,Z1786,(R u108 Z3090 108),Z6286⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6876,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,(R Z2193 u44 44),Z3445⟩,⟨⟨(R u65 Z434 65),(R (R Z7198 u52 52) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 (R u27 Z1258 27) 57),Z2429,Z3833⟩,⟨⟨Z671,(R (R Z7484 u52 52) u116 116),Z671,Z671⟩,(R u94 Z1535 94),(R u56 Z2807 56),Z5954⟩,⟨Z784,(R u108 Z1853 108),(R u54 Z3172 54),Z6394⟩⟩,⟨⟨⟨Z190,Z6940,Z190,Z190⟩,(R u54 Z1114 54),(R u108 Z2270 108),Z3569⟩,⟨⟨Z510,(R Z7270 u104 104),Z510,Z510⟩,Z1357,Z2455,Z4123⟩,⟨⟨Z704,(R (R Z7557 u52 52) u116 116),Z704,Z704⟩,(R u91 Z1585 91),(R u56 (R u54 Z2874 54) 56),Z6038⟩,⟨Z827,(R u37 Z1959 37),Z3251,(R Z6610 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6727 u52 52) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z930,(R u57 Z2076 57),Z3337⟩,⟨⟨(R Z323 u8 8),(R Z7045 u104 104),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1182,Z2325,Z3689⟩,⟨⟨Z593,Z7368,Z593,Z593⟩,(R u27 Z1398 27),Z2541,(R Z4787 u8 8)⟩,⟨⟨Z734,(R Z7774 u104 104),Z734,Z734⟩,Z1652,(R u121 Z2980 121),Z6214⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6821 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z982 91),Z2150,Z3385⟩,⟨⟨Z391,(R Z7151 u104 104),Z391,Z391⟩,Z1228,Z2380,Z3752⟩,⟨⟨Z639,(R (R Z7430 u52 52) u116 116),Z639,Z639⟩,(R u94 Z1476 94),(R u101 Z2738 101),Z5141⟩,⟨⟨Z765,(R (R Z7833 u52 52) u116 116),Z765,Z765⟩,Z1799,(R u57 Z3106 57),(R (R Z6334 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6901,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1038 u116 116),(R u108 Z2201 108),Z3463⟩,⟨⟨(R u65 Z450 65),Z7209,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2433,Z3859⟩,⟨⟨Z676,(R (R Z7508 u52 52) u116 116),Z676,Z676⟩,(R u94 Z1543 94),Z2850,Z5994⟩,⟨(R Z798 u8 8),(R u37 Z1885 37),Z3196,(R (R Z6479 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6973,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u94 (R u85 Z1126 85) 94),(R u108 Z2274 108),Z3591⟩,⟨⟨(R u27 Z531 27),(R (R Z7283 u52 52) u116 116),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1378 91),(R u108 Z2467 108),(R Z4734 u8 8)⟩,⟨⟨Z708,Z7654,Z708,Z708⟩,(R u91 Z1597 91),(R u57 Z2929 57),(R Z6072 u104 104)⟩,⟨(R u1 Z840 1),(R u37 Z1969 37),Z3260,(R (R (R Z6615 u52 52) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6762,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z934,(R u121 Z2102 121),Z3352⟩,⟨⟨(R Z347 u69 69),(R (R Z7064 u52 52) u116 116),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1187 85),Z2342,Z3707⟩,⟨⟨(R u108 Z600 108),(R Z7375 u104 104),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u27 Z1402 27),Z2594,(R Z4806 u8 8)⟩,⟨⟨Z747,Z7789,Z747,Z747⟩,(R u37 (R u1 Z1678 1) 37),(R u57 (R u27 Z3012 27) 57),Z6238⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z6852 u52 52) u116 116),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1001,(R u108 Z2156 108),Z3415⟩,⟨⟨(R Z402 u104 104),(R (R Z7168 u52 52) u116 116),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1238,Z2389,Z3763⟩,⟨⟨Z644,(R Z7463 u104 104),Z644,Z644⟩,(R u85 Z1487 85),(R u101 (R u85 Z2746 85) 101),Z5366⟩,⟨⟨Z772,(R (R Z7844 u52 52) u116 116),Z772,Z772⟩,(R Z1815 u97 97),(R u121 Z3132 121),Z6355⟩⟩,⟨⟨⟨Z141,Z6911,Z141,Z141⟩,(R u85 (R Z1091 u69 69) 85),(R u108 Z2250 108),Z3475⟩,⟨⟨Z481,(R Z7230 u104 104),Z481,Z481⟩,Z1307,Z2438,Z3868⟩,⟨⟨Z684,Z7537,Z684,Z684⟩,(R u94 Z1549 94),(R Z2856 u120 120),(R Z6000 u104 104)⟩,⟨Z805,(R u101 Z1892 101),(R Z3205 u118 118),(R Z6571 u104 104)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6978 u52 52) u116 116),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1133,(R u37 Z2281 37),Z3616⟩,⟨⟨(R u91 Z548 91),(R (R Z7303 u52 52) u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1383 91),(R u108 Z2474 108),(R Z4755 u8 8)⟩,⟨⟨(R u94 Z713 94),(R Z7661 u104 104),(R u94 Z713 94),(R u94 Z713 94)⟩,(R Z1629 u30 30),(R u121 Z2938 121),(R (R Z6088 u52 52) u116 116)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1973 37),Z3277,(R Z6628 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20510 ok20510)
