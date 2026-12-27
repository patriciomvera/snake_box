import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s18910 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1026916379263352876) (lf 90119) (lf 90119)) (node (lf 105015105872015) (lf 7010483400919983849484) (lf 105015105872015) (lf 105015105872015)) (lf 17248755873) (lf 3375413)) (node (node (lf 3154255887) (lf 9371783754641110941742) (lf 3154255887) (lf 3154255887)) (node (lf 3825639449) (lf 140747018567694) (lf 3825639449) (lf 3825639449)) (lf 1859787) (lf 3219847)) (node (node (lf 14698373275) (lf 9150566947541339553850) (lf 14698373275) (lf 14698373275)) (node (lf 4228325409) (lf 1153043560733065242) (lf 4228325409) (lf 4228325409)) (lf 8389566565) (lf 98964972601396)) (node (node (lf 10846892702916925472774) (lf 1022424877082640398) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16443449541) (lf 7010591507102250238000) (lf 16443449541) (lf 16443449541)) (lf 9445872513900345131196) (lf 136347495546885))) (node (node (node (lf 1597587) (lf 1026922976333217836) (lf 1597587) (lf 1597587)) (node (lf 3959840803) (lf 5682272792713718054926) (lf 3959840803) (lf 3959840803)) (lf 9003074085041039229124) (lf 3260741)) (node (node (lf 10134659219) (lf 9371981913024715604014) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 8191048005539336503318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449927759) (lf 95666437472263)) (node (node (lf 103364831690892) (lf 138546787303500) (lf 103364831690892) (lf 103364831690892)) (node (lf 1613893) (lf 8191183119025716002848) (lf 1613893) (lf 1613893)) (lf 8523800679) (lf 1135006071070359604)) (node (node (lf 3825606697) (lf 1022413883174158368) (lf 3825606697) (lf 3825606697)) (node (lf 52232641372183) (lf 7010609525898806263864) (lf 52232641372183) (lf 52232641372183)) (lf 9408965512754617893054) (lf 138546787303429))) (node (node (node (lf 1171591) (lf 136347495546924) (lf 1171591) (lf 1171591)) (node (lf 93089501971846011145191444) (lf 6493974567954688507918) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 66527500755045) (lf 3473755)) (node (node (lf 1482901) (lf 1135006070466002996) (lf 1482901) (lf 1482901)) (node (lf 33539064504365) (lf 8191201127926667378710) (lf 33539064504365) (lf 33539064504365)) (lf 17248886961) (lf 119855693643820)) (node (node (lf 4228079631) (lf 1135026961187029070) (lf 4228079631) (lf 4228079631)) (node (lf 5973286981) (lf 8191246169420499304480) (lf 5973286981) (lf 5973286981)) (lf 141303956299961) (lf 1135009369000722437)) (node (node (lf 3959808043) (lf 1022424878693253158) (lf 3959808043) (lf 3959808043)) (node (lf 104576584825607806998102042) (lf 8191246184813662093372) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3383707) (lf 1144034161046044762))) (node (node (node (lf 10403029131) (lf 1135033558256893996) (lf 10403029131) (lf 10403029131)) (node (lf 12819308695) (lf 8191183109130111352846) (lf 12819308695) (lf 12819308695)) (lf 893003) (lf 3260777)) (node (node (lf 12416393367) (lf 9372062981116543303732) (lf 12416393367) (lf 12416393367)) (node (lf 516143) (lf 8191075029336124031002) (lf 516143) (lf 516143)) (lf 2007267) (lf 810743599364210734)) (node (node (lf 12013838499) (lf 9150612001129799385178) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 1153022670682914852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1040507) (lf 125353251864652)) (node (node (lf 90673421238057828838834188) (lf 1044959920468590648) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376087631) (lf 140752387293276) (lf 6376087631) (lf 6376087631)) (lf 3211543) (lf 1135033558995271782)))) (node (node (node (node (lf 1138821) (lf 98961147199532) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651726) (lf 1153011673955860492) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 843875) (lf 3391803)) (node (node (lf 9597698182) (lf 1144009971320061998) (lf 9597698182) (lf 9597698182)) (node (lf 12416622761) (lf 7010483405318030360596) (lf 12416622761) (lf 12416622761)) (lf 9224444023323630321834) (lf 3441021)) (node (node (lf 10805797013) (lf 9150620990736868098106) (lf 10805797013) (lf 10805797013)) (node (lf 4094042145) (lf 7010501426313609642016) (lf 4094042145) (lf 4094042145)) (lf 16712114405) (lf 98965106901044)) (node (node (lf 127005338443943) (lf 1022424877485293588) (lf 127005338443943) (lf 127005338443943)) (node (lf 134154915823812) (lf 8191201142220318539824) (lf 134154915823812) (lf 134154915823812)) (lf 2089087) (lf 138547391594574))) (node (node (node (lf 106501) (lf 1144016568389681196) (lf 106501) (lf 106501)) (node (lf 12148170915) (lf 6936651389728249266190) (lf 12148170915) (lf 12148170915)) (lf 9003074083391570215076) (lf 3440973)) (node (node (lf 14161207443) (lf 837768491838160948) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 6936696430122569564182) (lf 105016045559979) (lf 105016045559979)) (lf 7449731119) (lf 119855827861509)) (node (node (lf 2214813711) (lf 1144039658134208588) (lf 2214813711) (lf 2214813711)) (node (lf 125357547602052) (lf 846764697050382368) (lf 125357547602052) (lf 125357547602052)) (lf 16712130791) (lf 102263507484730)) (node (node (lf 11879653543) (lf 1130506871300915232) (lf 11879653543) (lf 11879653543)) (node (lf 1777753) (lf 855785090444673080) (lf 1777753) (lf 1777753)) (lf 17249067257) (lf 139646903238742))) (node (node (node (lf 598033) (lf 125351037157420) (lf 598033) (lf 598033)) (node (lf 93091568025198314593222676) (lf 7969714093854136991758) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 66527500738601) (lf 3244381)) (node (node (lf 1677910037) (lf 1144013269855027252) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 8191246163922941165590) (lf 8389107765) (lf 8389107765)) (lf 974965) (lf 125353386082348)) (node (node (lf 6375530511) (lf 1144052852273938510) (lf 6375530511) (lf 6375530511)) (node (lf 5302231115) (lf 1153040262600785952) (lf 5302231115) (lf 5302231115)) (lf 136905641238713) (lf 1144016568389681157)) (node (node (lf 11745452171) (lf 1022420481317765168) (lf 11745452171) (lf 11745452171)) (node (lf 1126021967331868826) (lf 1153043563014766652) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3293449) (lf 1117018060839911524))) (node (node (node (lf 11476787339) (lf 1144052852273938476) (lf 11476787339) (lf 11476787339)) (node (lf 12819259543) (lf 1153024868229808142) (lf 12819259543) (lf 12819259543)) (lf 909355) (lf 3539307)) (node (node (lf 14564139161) (lf 981886979388571706) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 828747000005984282) (lf 69823216705583) (lf 69823216705583)) (lf 2023635) (lf 981880385204600878)) (node (node (lf 55528894341157) (lf 9372063002007264231514) (lf 55528894341157) (lf 55528894341157)) (node (lf 100949364644899552838074382) (lf 8191237164420267802660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2089211) (lf 136348368306252)) (node (node (lf 34637904994319) (lf 140752723607612) (lf 34637904994319) (lf 34637904994319)) (lf 8523604055) (lf 3260709) (lf 1144040758250029158)))) (node (node (node (node (lf 1138823) (lf 1026919677798285356) (lf 1138823) (lf 1138823)) (node (lf 3288719401) (lf 7010609501709550452748) (lf 3288719401) (lf 3288719401)) (lf 1859747) (lf 3522875)) (node (node (lf 2214731789) (lf 1135002771931185198) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 846758099980615700) (lf 16711622809) (lf 16711622809)) (lf 7315693613) (lf 3359103)) (node (node (lf 12684845205) (lf 9372062984415078187066) (lf 12684845205) (lf 12684845205)) (node (lf 1441185969645944864) (lf 6789194540624220913696) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 2072821) (lf 1026919677798285319)) (node (node (lf 8486285992611741450374) (lf 1044959918186889238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134154513055892) (lf 1153025970023153712) (lf 134154513055892) (lf 134154513055892)) (lf 14093884496544365527102) (lf 139647037456462))) (node (node (node (lf 1155205) (lf 125351037075500) (lf 1155205) (lf 1155205)) (node (lf 1466515) (lf 8191029986742780477454) (lf 1466515) (lf 1466515)) (lf 128108608413863) (lf 3424599)) (node (node (lf 1220629) (lf 98961818484788) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 8191075027137100775446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 17114718439) (lf 98964972404780)) (node (node (lf 4228128791) (lf 1144050653250650188) (lf 4228128791) (lf 4228128791)) (node (lf 98531217821732469624815622) (lf 7231979448788838760480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023655) (lf 102263641784378)) (node (node (lf 12416524453) (lf 1044959918857977888) (lf 12416524453) (lf 12416524453)) (node (lf 2040025) (lf 1153049060304551992) (lf 2040025) (lf 2040025)) (lf 2105597) (lf 1035947767908483077))) (node (node (node (lf 1253509) (lf 139646433148972) (lf 1253509) (lf 1253509)) (node (lf 103915996881045) (lf 1153009475066789902) (lf 103915996881045) (lf 103915996881045)) (lf 15638257833) (lf 3375461)) (node (node (lf 2214797333) (lf 9371927873127721943092) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 999881586957320214) (lf 139100906021045) (lf 139100906021045)) (lf 974947) (lf 136348368306220)) (node (node (lf 10551960982613844508686) (lf 1117018059967332438) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 6107521035) (lf 8560289137286418513952) (lf 6107521035) (lf 6107521035)) (lf 136904835801273) (lf 8926117964)) (node (node (lf 33538393350181) (lf 1044959919931719728) (lf 33538393350181) (lf 33538393350181)) (node (lf 191321265094732) (lf 140750239793214) (lf 191321265094732) (lf 191321265094732)) (lf 3260685) (lf 1144039658134208517))) (node (node (node (lf 7453250302387237781643) (lf 9297969756748374245422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577257623) (lf 1153029266276384782) (lf 16577257623) (lf 16577257623)) (lf 1958125) (lf 3424627)) (node (node (lf 6107127827) (lf 1144016568389828666) (lf 6107127827) (lf 6107127827)) (node (lf 17114325179) (lf 855768597770256410) (lf 17114325179) (lf 17114325179)) (lf 1859795) (lf 1035923580733145134)) (node (node (lf 125906229436579) (lf 9372081021903331885156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794259) (lf 792724800056721446) (lf 1794259) (lf 1794259)) (lf 68727329235005) (lf 139646903238732)) (node (node (lf 105015240155307) (lf 140752723689542) (lf 105015240155307) (lf 105015240155307)) (lf 1827033) (lf 3375405) (lf 1144050653720461432)))) (node (node (node (node (lf 1204363) (lf 102259682132012) (lf 1204363) (lf 1204363)) (node (lf 11879702697) (lf 1153040261258608652) (lf 11879702697) (lf 11879702697)) (lf 107598678076773038304280612) (lf 3522881)) (node (node (lf 1812111379) (lf 9371927869829187059758) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1153043560330412052) (lf 1531963) (lf 1531963)) (lf 1941733) (lf 3473791)) (node (node (lf 12684796045) (lf 119852807929932) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 1153018272367902752) (lf 13624713411) (lf 13624713411)) (lf 2023543) (lf 1116991671687872517)) (node (node (lf 3825541159) (lf 1022413882771505178) (lf 3825541159) (lf 3825541159)) (node (lf 52232775720983) (lf 1153040263674527792) (lf 52232775720983) (lf 52232775720983)) (lf 140204310257855) (lf 126452763508822))) (node (node (node (lf 122887) (lf 139646433067052) (lf 122887) (lf 122887)) (node (lf 33538930286629) (lf 7010456380421731205134) (lf 33538930286629) (lf 33538930286629)) (lf 9076870068535266394278) (lf 3277145)) (node (node (lf 12147925139) (lf 1144013269854945332) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 7010555464011580047382) (lf 1548349) (lf 1548349)) (lf 1958065) (lf 5100634119)) (node (node (lf 6375858209) (lf 136347495612494) (lf 6375858209) (lf 6375858209)) (node (lf 15436669062) (lf 8191210140623480274976) (lf 15436669062) (lf 15436669062)) (lf 13872496543863466164280) (lf 1035930177802911802)) (node (node (lf 15637881001) (lf 1022420480512458788) (lf 15637881001) (lf 15637881001)) (node (lf 104576584825608357357961290) (lf 8191210156016643063868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3416479) (lf 1117012563281772634))) (node (node (node (lf 1006739467) (lf 1144034160575987756) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 7010555459613533536270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1117020816129425576) (lf 3408231)) (node (node (lf 5972959257) (lf 9150620987438333214772) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 6493974574551758274586) (lf 1564735) (lf 1564735)) (lf 811059) (lf 138547525812268)) (node (node (lf 1319065) (lf 1135043453861691478) (lf 1319065) (lf 1319065)) (node (lf 42336231399437) (lf 6936768495413189017636) (lf 42336231399437) (lf 42336231399437)) (lf 9187586568371679461560) (lf 9060401228)) (node (node (lf 59926403915789) (lf 1022420481854636088) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232909938767) (lf 140750776664134) (lf 52232909938767) (lf 52232909938767)) (lf 3227925) (lf 1117019159478976517))) (node (node (node (lf 9887797121270128132100) (lf 837765193974366254) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1107986675349635222) (lf 8191327224318187470862) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1941675) (lf 3408249)) (node (node (lf 12550627475) (lf 1035930175722405946) (lf 12550627475) (lf 12550627475)) (node (lf 4228358201) (lf 1153040262198132762) (lf 4228358201) (lf 4228358201)) (lf 2007157) (lf 1135002771930857479)) (node (node (lf 8412526037914533249156) (lf 9372081032898448162936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698569875) (lf 855775194840023078) (lf 14698569875) (lf 14698569875)) (lf 14020088513050675216444) (lf 119855827861582)) (node (node (lf 105015240155279) (lf 1152999579327774732) (lf 105015240155279) (lf 105015240155279)) (lf 1826977) (lf 3522861) (lf 1144052852877934716))))) (node (node (node (node (node (lf 548871) (lf 1135002771930857516) (lf 548871) (lf 548871)) (node (lf 131404458745999) (lf 1153009474932572172) (lf 131404458745999) (lf 131404458745999)) (lf 2105505) (lf 3424565)) (node (node (lf 5301739535) (lf 95663283601454) (lf 5301739535) (lf 5301739535)) (node (lf 8120639541) (lf 8560289127390813863950) (lf 8120639541) (lf 8120639541)) (lf 1859755) (lf 3375485)) (node (node (lf 120409073868947) (lf 9298140900131284402234) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228259873) (lf 1153049058291286042) (lf 4228259873) (lf 4228259873)) (lf 8389566517) (lf 98964972617780)) (node (node (lf 10847144904496058220550) (lf 140752723230734) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564237461) (lf 8191183127821809025072) (lf 14564237461) (lf 14564237461)) (lf 1153060609606975676) (lf 136348368306254))) (node (node (node (lf 1597603) (lf 1035930175722176556) (lf 1597603) (lf 1597603)) (node (lf 3959840787) (lf 5903633721598635327502) (lf 3959840787) (lf 3959840787)) (lf 9003074085041039229092) (lf 3342661)) (node (node (lf 10403094675) (lf 9298276001523035996206) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 1153006177068728342) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7449927727) (lf 98965106622469)) (node (node (lf 103364428988556) (lf 139646433149004) (lf 103364428988556) (lf 103364428988556)) (node (lf 11953832472922519257092) (lf 1153022670414479392) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8523800663) (lf 1144013270325116980)) (node (node (lf 7046832169) (lf 1130500274231050272) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038939215151174) (lf 846777891189915704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249067261) (lf 138547391594582))) (node (node (node (lf 1237127) (lf 138546787237932) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337380) (lf 6789122473134578204686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 66527500755017) (lf 3490139)) (node (node (lf 10256777027746147745798) (lf 981883680853770292) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570860085) (lf 1153024868766679062) (lf 68723570860085) (lf 68723570860085)) (lf 1908913) (lf 125351036813317)) (node (node (lf 6375563279) (lf 1144034160575987790) (lf 6375563279) (lf 6375563279)) (node (lf 7047028805) (lf 1153030366995988512) (lf 7047028805) (lf 7047028805)) (lf 136905775456441) (lf 1135009369605242938)) (node (node (lf 3959775267) (lf 1022435873809694758) (lf 3959775267) (lf 3959775267)) (node (lf 122610245066907) (lf 1153030368875036732) (lf 122610245066907) (lf 122610245066907)) (lf 3211529) (lf 1144034161180262490))) (node (node (node (lf 11476770955) (lf 1144040757645852716) (lf 11476770955) (lf 11476770955)) (node (lf 16577454265) (lf 1153022669206519822) (lf 16577454265) (lf 16577454265)) (lf 892971) (lf 3359083)) (node (node (lf 14563877015) (lf 9372080995515052818484) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 1153009475872096282) (lf 8523341871) (lf 8523341871)) (lf 2007251) (lf 837765197128482862)) (node (node (lf 8338730055520019054755) (lf 9371972930014716657754) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939107644646129676) (lf 7010609514903689986084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1007707) (lf 126450682920965)) (node (node (lf 1433647) (lf 140752723574840) (lf 1433647) (lf 1433647)) (node (lf 8523604059) (lf 140753058463836) (lf 8523604059) (lf 8523604059)) (lf 3408159) (lf 1144040757645852677)))) (node (node (node (node (lf 1204357) (lf 98961281417260) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 7010555458514021908492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1876195) (lf 3440955)) (node (node (lf 11678113926) (lf 1116988373153202222) (lf 11678113926) (lf 11678113926)) (node (lf 12416622745) (lf 738671708923527188) (lf 12416622745) (lf 12416622745)) (lf 1941613) (lf 3473789)) (node (node (lf 10805797005) (lf 9298194943326812946490) (lf 10805797005) (lf 10805797005)) (node (lf 3825606689) (lf 1153011675298037792) (lf 3825606689) (lf 3825606689)) (lf 2040053) (lf 981883680853491717)) (node (node (lf 15503532199) (lf 1044959918052671508) (lf 15503532199) (lf 15503532199)) (node (lf 118761350267028) (lf 1153024870511509552) (lf 118761350267028) (lf 118761350267028)) (lf 14093884496544902529118) (lf 138547525812302))) (node (node (node (lf 172037) (lf 5235114028) (lf 172037) (lf 172037)) (node (lf 12148170899) (lf 7010438366023221690382) (lf 12148170899) (lf 12148170899)) (lf 57731273252903) (lf 3457357)) (node (node (lf 12013756563) (lf 8486340042399976734772) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 7010483406417541988374) (lf 105016045559963) (lf 105016045559963)) (lf 1958119) (lf 126452897726469)) (node (node (lf 4228128795) (lf 1135033558256894028) (lf 4228128795) (lf 4228128795)) (node (lf 1630279) (lf 8191201133424225517600) (lf 1630279) (lf 1630279)) (lf 2040055) (lf 102259682131975)) (node (node (lf 12416524455) (lf 1022421579755667488) (lf 12416524455) (lf 12416524455)) (node (lf 1549287205854838808) (lf 1153029269094957112) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2105599) (lf 139647037456470))) (node (node (node (lf 79791760605869320014184452) (lf 126450683002924) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103916265447589) (lf 720654011879129102) (lf 103916265447589) (lf 103916265447589)) (lf 13282128667113555558440) (lf 3342685)) (node (node (lf 2214797335) (lf 8412697181293080428596) (lf 2214797335) (lf 2214797335)) (node (lf 8389107757) (lf 1153030366324899862) (lf 8389107757) (lf 8389107757)) (lf 958563) (lf 126450682658821)) (node (node (lf 6375858199) (lf 1117012562409111638) (lf 6375858199) (lf 6375858199)) (node (lf 6107537483) (lf 999887084515459104) (lf 6107537483) (lf 6107537483)) (lf 136905641107641) (lf 1144016568860000314)) (node (node (lf 12550758563) (lf 1022421580829409328) (lf 12550758563) (lf 12550758563)) (node (lf 1126021967331803290) (lf 8191246185913173721150) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326217) (lf 1117018059967332359))) (node (node (node (lf 13624270987) (lf 6862999539014284247086) (lf 13624270987) (lf 13624270987)) (node (lf 12013854871) (lf 855762000700489742) (lf 12013854871) (lf 12013854871)) (lf 811051) (lf 3285391)) (node (node (lf 7969822190145161576596) (lf 1035930175722324026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 7010609509406131847194) (lf 8523341883) (lf 8523341883)) (lf 2023603) (lf 981880385338818606)) (node (node (lf 88253503491431971867082756) (lf 9372081016405773746266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728595) (lf 8191246171619522560036) (lf 1728595) (lf 1728595)) (lf 2056411) (lf 138547391594572)) (node (node (lf 34637770711055) (lf 140752723623998) (lf 34637770711055) (lf 34637770711055)) (lf 8523604047) (lf 3309861) (lf 1135043453861691397)))) (node (node (node (node (lf 1204359) (lf 1116991671687872556) (lf 1204359) (lf 1204359)) (node (lf 3288719377) (lf 1153024868095590412) (lf 3288719377) (lf 3288719377)) (lf 1876069) (lf 3350935)) (node (node (lf 3288473613) (lf 1144009971320143918) (lf 3288473613) (lf 3288473613)) (node (lf 136901614280873) (lf 1153024868632461332) (lf 136901614280873) (lf 136901614280873)) (lf 8389501005) (lf 3383707)) (node (node (lf 12684845197) (lf 9372080998813587701818) (lf 12684845197) (lf 12684845197)) (node (lf 1441185969377509408) (lf 6936768493214165762080) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 2007269) (lf 1035926877187244037)) (node (node (lf 1384489) (lf 140747555495958) (lf 1384489) (lf 1384489)) (node (lf 134154915709076) (lf 882802290162434096) (lf 134154915709076) (lf 134154915709076)) (lf 115457101795695841518534718) (lf 119855827861590))) (node (node (node (lf 1220741) (lf 126450682921004) (lf 1220741) (lf 1220741)) (node (lf 12550824099) (lf 8559964868217642598414) (lf 12550824099) (lf 12550824099)) (lf 131407143297191) (lf 3490135)) (node (node (lf 1243006692703223812) (lf 1026919677798481972) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227824150619963546) (lf 8560009908611962896406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040911023) (lf 102263507337260)) (node (node (lf 6375612439) (lf 1144052852273938508) (lf 6375612439) (lf 6375612439)) (node (lf 13356253318) (lf 7305766425083811184672) (lf 13356253318) (lf 13356253318)) (lf 2039929) (lf 981886982274367546)) (node (node (lf 15637749925) (lf 140752723378208) (lf 15637749925) (lf 15637749925)) (node (lf 1777817) (lf 7231979464182001549372) (lf 1777817) (lf 1777817)) (lf 2105593) (lf 1035947769988956250))) (node (node (node (lf 1384581) (lf 1026940568519524396) (lf 1384581) (lf 1384581)) (node (lf 9002857885867424759972) (lf 1153011674090078222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16712016101) (lf 3391845)) (node (node (lf 3825410069) (lf 9150611980239078457396) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 140747555438614) (lf 16980091067) (lf 16980091067)) (lf 974931) (lf 138546786959365)) (node (node (lf 1318945) (lf 1144039658134208598) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 1153043561135718432) (lf 14698504387) (lf 14698504387)) (lf 9445854497302812360920) (lf 9060335692)) (node (node (lf 26941055082509) (lf 140749300326448) (lf 26941055082509) (lf 26941055082509)) (node (lf 191323345494106) (lf 1153043563148984382) (lf 191323345494106) (lf 191323345494106)) (lf 3293453) (lf 1144039658604183652))) (node (node (node (lf 1155085) (lf 9371756733043346669614) (lf 1155085) (lf 1155085)) (node (lf 855785096216887446) (lf 8191246159524894654478) (lf 855785096216887446) (lf 855785096216887446)) (lf 1941731) (lf 3539315)) (node (node (lf 3959644171) (lf 1035930175722340410) (lf 3959644171) (lf 3959644171)) (node (lf 140200551866543) (lf 8191210137324945391642) (lf 140200551866543) (lf 140200551866543)) (lf 1859763) (lf 1116988374025961518)) (node (node (lf 125906229469349) (lf 9298276032309361573990) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 1153018272770555942) (lf 1728707) (lf 1728707)) (lf 68726792364093) (lf 139647037456460)) (node (node (lf 97318524510351) (lf 140752723886174) (lf 97318524510351) (lf 97318524510351)) (lf 17248805081) (lf 3391789) (lf 1144050653250650119)))) (node (node (node (node (lf 1335435) (lf 102259816349740) (lf 1335435) (lf 1335435)) (node (lf 11879694504) (lf 1153043559793541132) (lf 11879694504) (lf 11879694504)) (lf 107598382910851810972958756) (lf 3547567)) (node (node (lf 5570207763) (lf 9298185929530488422446) (lf 5570207763) (lf 5570207763)) (node (lf 34638710399003) (lf 5903651740395191353366) (lf 34638710399003) (lf 34638710399003)) (lf 2072813) (lf 3506559)) (node (node (lf 846764701211852940) (lf 125351037157452) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161584323) (lf 6936804522011184791584) (lf 14161584323) (lf 14161584323)) (lf 8523817079) (lf 1116991672560844852)) (node (node (lf 7046766631) (lf 1022424877887946778) (lf 7046766631) (lf 7046766631)) (node (lf 65426915254343) (lf 140749300269104) (lf 65426915254343) (lf 65426915254343)) (lf 9445881521099734106334) (lf 136347495612421))) (node (node (node (lf 188423) (lf 5772001324) (lf 188423) (lf 188423)) (node (lf 33538930286613) (lf 693632414114856974) (lf 33538930286613) (lf 33538930286613)) (lf 9076843046387410583718) (lf 3342681)) (node (node (lf 1220755) (lf 98961818501172) (lf 1220755) (lf 1220755)) (node (lf 4094124085) (lf 1153018271696814102) (lf 4094124085) (lf 4094124085)) (lf 2105581) (lf 8926117932)) (node (node (lf 1812127759) (lf 138546787303502) (lf 1812127759) (lf 1812127759)) (node (lf 4899528773) (lf 8560145022098342395936) (lf 4899528773) (lf 4899528773)) (lf 13872496543863466033208) (lf 1035930177937129530)) (node (node (lf 1400875) (lf 124805576359972) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 8560145037491505184828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3482023) (lf 1135026961791287386))) (node (node (node (lf 1812045835) (lf 1035953265466703916) (lf 1812045835) (lf 1812045835)) (node (lf 12819308723) (lf 792711605917188110) (lf 12819308723) (lf 12819308723)) (lf 909421) (lf 3424615)) (node (node (lf 5973155865) (lf 9298194940028278063156) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 6936696432321592819738) (lf 4228341807) (lf 4228341807)) (lf 679987) (lf 139646432804869)) (node (node (lf 1335331) (lf 1144050653250650198) (lf 1335331) (lf 1335331)) (node (lf 51132458688525) (lf 7010555471708161441828) (lf 51132458688525) (lf 51132458688525)) (lf 9445854497302006923448) (lf 119852807847941)) (node (node (lf 90673421238059478307651620) (lf 1022421581366280248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 69825364451415) (lf 1153043563685855302) (lf 69825364451415) (lf 69825364451415)) (lf 3277077) (lf 1117019160351539302))) (node (node (node (lf 9887797121270329483268) (lf 8043618181331607306286) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1107989974287171734) (lf 1153040261392826382) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1958115) (lf 3424633)) (node (node (lf 14698111123) (lf 1116994970223034426) (lf 14698111123) (lf 14698111123)) (node (lf 4228358193) (lf 999883785980575770) (lf 4228358193) (lf 4228358193)) (lf 8389599349) (lf 1144009971790233646)) (node (node (lf 1026919682161262724) (lf 1022401787203895308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564352197) (lf 1153029267886997542) (lf 14564352197) (lf 14564352197)) (lf 14020088513050138345532) (lf 125353251864654)) (node (node (lf 131404458762415) (lf 6051198665889813790732) (lf 131404458762415) (lf 131404458762415)) (lf 17248805025) (lf 3359023) (lf 810743593928343596))))) (node (node (node (node (node (lf 548875) (lf 1144009971319816236) (lf 548875) (lf 548875)) (node (lf 8781505959783715651750) (lf 7010501415318493364236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 140752388292768) (lf 3473717)) (node (node (lf 5301985295) (lf 1116988373153185838) (lf 5301985295) (lf 5301985295)) (node (lf 8120639529) (lf 1153043559927758862) (lf 8120639529) (lf 8120639529)) (lf 2056363) (lf 3391869)) (node (node (lf 120409073868939) (lf 9371927876426256826426) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094107697) (lf 6493992592248802672672) (lf 4094107697) (lf 4094107697)) (lf 7852564533) (lf 98961818288133)) (node (node (lf 10847144907794593103878) (lf 140754333843470) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16443449493) (lf 1153022671488221232) (lf 16443449493) (lf 16443449493)) (lf 1153060609606910140) (lf 136348502523982))) (node (node (node (lf 7158066364012550996100) (lf 1116994970222805036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482931) (lf 6493929531958414721038) (lf 1482931) (lf 1482931)) (lf 8707908163813707907236) (lf 3162439)) (node (node (lf 10403111059) (lf 9372062977818008420398) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 6493974572352735019030) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8523735119) (lf 9060319237)) (node (node (lf 103364831641740) (lf 1135026961187029068) (lf 103364831641740) (lf 103364831641740)) (node (lf 11953940559313576148996) (lf 7010609512704666730528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986798679) (lf 1144013270459334708)) (node (node (lf 7046897705) (lf 1022418281220735008) (lf 7046897705) (lf 7046897705)) (node (lf 103367511432038939215151126) (lf 8191201146618365050936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249067261) (lf 138547525812310))) (node (node (node (lf 1368199) (lf 139646433083436) (lf 1368199) (lf 1368199)) (node (lf 93091568025198314593337364) (lf 6936696425724523053070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 66527500754985) (lf 3539291)) (node (node (lf 83573018345606) (lf 1116991671688151092) (lf 83573018345606) (lf 83573018345606)) (node (lf 68723570860077) (lf 8191210135125922136086) (lf 68723570860077) (lf 68723570860077)) (lf 2105521) (lf 125353251864620)) (node (node (lf 6375858203) (lf 1135043453861691470) (lf 6375858203) (lf 6375858203)) (node (lf 7047159881) (lf 972865486616985632) (lf 7047159881) (lf 7047159881)) (lf 136905775325369) (lf 1135009369000722439)) (node (node (lf 11745452195) (lf 140752723427366) (lf 11745452195) (lf 11745452195)) (node (lf 122610245001371) (lf 1153040264479834172) (lf 122610245001371) (lf 122610245001371)) (lf 3227913) (lf 1035953265466703877))) (node (node (node (lf 13624254603) (lf 1135043453861691436) (lf 13624254603) (lf 13624254603)) (node (lf 12416508055) (lf 846754801445732366) (lf 12416508055) (lf 12416508055)) (lf 909411) (lf 3391851)) (node (node (lf 12416393365) (lf 102259816497210) (lf 12416393365) (lf 12416393365)) (node (lf 1040447) (lf 6936768489915630878746) (lf 1040447) (lf 1040447)) (lf 2007219) (lf 95666437718062)) (node (node (lf 1351717) (lf 9371981937213971415130) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339946054) (lf 846766896073637924) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1007675) (lf 126452897726540)) (node (node (lf 34637904994343) (lf 1130507972691607612) (lf 34637904994343) (lf 34637904994343)) (lf 69825364418639) (lf 3490079) (lf 1144040758115811430)))) (node (node (node (node (lf 1335429) (lf 98961818288172) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 1153018271025725452) (lf 1450033) (lf 1450033)) (lf 1892579) (lf 3473723)) (node (node (lf 1140973581) (lf 1135002771931119662) (lf 1140973581) (lf 1140973581)) (node (lf 16711622837) (lf 1153018271562596372) (lf 16711622837) (lf 16711622837)) (lf 8389501029) (lf 3506557)) (node (node (lf 12684894363) (lf 9371981919621785370682) (lf 12684894363) (lf 12684894363)) (node (lf 1441185969646010416) (lf 6936723457217891975200) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 16712114357) (lf 981883683739484212)) (node (node (lf 11745419427) (lf 140752723279892) (lf 11745419427) (lf 11745419427)) (node (lf 134154915823764) (lf 855780692398161968) (lf 134154915823764) (lf 134154915823764)) (lf 14093884496544902529086) (lf 139646433083397))) (node (node (node (lf 303109) (lf 5771984940) (lf 303109) (lf 303109)) (node (lf 1532083) (lf 7969669057857863204878) (lf 1532083) (lf 1532083)) (lf 108203214782563847118798918) (lf 3457359)) (node (node (lf 14161240211) (lf 9150422829054728552500) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 7969714098252183502870) (lf 103916399583387) (lf 103916399583387)) (lf 2089199) (lf 139647037456389)) (node (node (lf 6375612443) (lf 1144040757645852748) (lf 6375612443) (lf 6375612443)) (node (lf 56630151028807) (lf 8560136014899087638560) (lf 56630151028807) (lf 56630151028807)) (lf 17114783975) (lf 102263641718842)) (node (node (lf 15637749927) (lf 1022424878290599968) (lf 15637749927) (lf 15637749927)) (node (lf 12691900403601495359512) (lf 140749837140024) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17249050873) (lf 1026940568519524357))) (node (node (node (lf 1253511) (lf 136347495612460) (lf 1253511) (lf 1253511)) (node (lf 103916265447573) (lf 8191075022739054264334) (lf 103916265447573) (lf 103916265447573)) (lf 15638257893) (lf 3318163)) (node (node (lf 3825410071) (lf 9150566944242804670516) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810925) (lf 8191327228716233981974) (lf 68723570810925) (lf 68723570810925)) (lf 958547) (lf 126452763508780)) (node (node (lf 6375858191) (lf 1135026961187029078) (lf 6375858191) (lf 6375858191)) (node (lf 6107553867) (lf 1044923081460252704) (lf 6107553867) (lf 6107553867)) (lf 141303956185273) (lf 1144016568994218042)) (node (node (lf 12550758539) (lf 124806381666352) (lf 12550758539) (lf 12550758539)) (node (lf 1126020317460381850) (lf 8191327250706466537534) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195149) (lf 1135032458745249797))) (node (node (node (lf 11476885643) (lf 8043591159733843034158) (lf 11476885643) (lf 11476885643)) (node (lf 12819161239) (lf 8191210130727875624974) (lf 12819161239) (lf 12819161239)) (lf 614443) (lf 3482023)) (node (node (lf 1269787) (lf 1116994970222952506) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 846761398515499034) (lf 8523341871) (lf 8523341871)) (lf 2056419) (lf 1026916381478387758)) (node (node (lf 88255274414891845003001860) (lf 9371981942711529554020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107619411) (lf 999889283538714660) (lf 6107619411) (lf 6107619411)) (lf 2056379) (lf 138547525812300)) (node (node (lf 91277957943850287122169894) (lf 1022439174357893188) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 17114587355) (lf 3211559) (lf 1135043454465704056)))) (node (node (node (node (lf 1335431) (lf 1135006070465789996) (lf 1335431) (lf 1335431)) (node (lf 3288703017) (lf 8191246158425383026700) (lf 3288703017) (lf 3288703017)) (lf 57731139018789) (lf 3375425)) (node (node (lf 3288604689) (lf 9150566940944269787182) (lf 3288604689) (lf 3288604689)) (node (lf 136901614280857) (lf 8191246162823429537812) (lf 136901614280857) (lf 136901614280857)) (lf 8389500973) (lf 3408255)) (node (node (lf 12684894357) (lf 5772001356) (lf 12684894357) (lf 12684894357)) (node (lf 4765294659) (lf 7010555469509138186272) (lf 4765294659) (lf 4765294659)) (lf 16443547829) (lf 1035926879268028468)) (node (node (lf 2751782949) (lf 140752723296278) (lf 2751782949) (lf 2751782949)) (node (lf 48934106587207) (lf 1153029268558086192) (lf 48934106587207) (lf 48934106587207)) (lf 141304358953183) (lf 125351037157381))) (node (node (node (lf 1351813) (lf 136347495530540) (lf 1351813) (lf 1351813)) (node (lf 12550824083) (lf 1153003977508569102) (lf 12550824083) (lf 12550824083)) (lf 135805189808295) (lf 3178841)) (node (node (lf 10182836929063844724740) (lf 1116991671688069172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224218816401005428890) (lf 1153009475603660822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 17114718383) (lf 5100634117)) (node (node (lf 4228128783) (lf 119852807929934) (lf 4228128783) (lf 4228128783)) (node (lf 126457193447558) (lf 7969849211738563002400) (lf 126457193447558) (lf 126457193447558)) (lf 66527500640313) (lf 1026922978548154426)) (node (node (lf 12416589993) (lf 1022413883442593828) (lf 12416589993) (lf 12416589993)) (node (lf 1794139) (lf 7969849227131725791292) (lf 1794139) (lf 1794139)) (lf 3162371) (lf 1035947770123173978))) (node (node (node (lf 1384601) (lf 1117012562409111596) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759956) (lf 747675609643401230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15638241449) (lf 3424613)) (node (node (lf 5972893717) (lf 9298185932829023305780) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 8560289131788860375062) (lf 16980091061) (lf 16980091061)) (lf 974899) (lf 138547391594540)) (node (node (lf 270361) (lf 1117019159478976598) (lf 270361) (lf 270361)) (node (lf 14698504331) (lf 1153049058693939232) (lf 14698504331) (lf 14698504331)) (lf 9445854497302812360888) (lf 5771984901)) (node (node (lf 33538393350157) (lf 140752723509296) (lf 33538393350157) (lf 33538393350157)) (node (lf 191323345494092) (lf 1153030369411907652) (lf 191323345494092) (lf 191323345494092)) (lf 3178773) (lf 1144039658134208519))) (node (node (node (lf 9887652990688889487364) (lf 837765193303277614) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107989974287270054) (lf 1153030365788028942) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 2056429) (lf 3252619)) (node (node (lf 6107127819) (lf 1135009369000886330) (lf 6107127819) (lf 6107127819)) (node (lf 17114325167) (lf 1153025968546758682) (lf 17114325167) (lf 17114325167)) (lf 1728691) (lf 1116988373152940039)) (node (node (lf 810740302977712260) (lf 9372063008604333998182) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1728659) (lf 1153022670817132582) (lf 1728659) (lf 1728659)) (lf 14020088513050675347548) (lf 8926183502)) (node (node (lf 105015240155303) (lf 140753059471464) (lf 105015240155303) (lf 105015240155303)) (lf 14967054497) (lf 3440941) (lf 1144050653854679160)))) (node (node (node (node (lf 1597579) (lf 102260353220652) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 1153049057351761932) (lf 1466419) (lf 1466419)) (lf 107598678076771388835266596) (lf 3178821)) (node (node (lf 1812127763) (lf 9371972905825460846638) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665770) (lf 6936669408524805292054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16980484325) (lf 3539327)) (node (node (lf 87971266199692) (lf 126450683002956) (lf 87971266199692) (lf 87971266199692)) (node (lf 13624729795) (lf 7010591498306157215776) (lf 13624729795) (lf 13624729795)) (lf 8121147495) (lf 1116991671687872519)) (node (node (lf 3288670245) (lf 1044959918455324698) (lf 3288670245) (lf 3288670245)) (node (lf 48934106488855) (lf 1153043562209460272) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106302) (lf 136348368306262))) (node (node (node (lf 319495) (lf 119852807864364) (lf 319495) (lf 319495)) (node (lf 31339638464533) (lf 8191048001141289992206) (lf 31339638464533) (lf 31339638464533)) (lf 9076870067985174806694) (lf 3359067)) (node (node (lf 12147957909) (lf 981883680853704756) (lf 12147957909) (lf 12147957909)) (node (lf 4094124077) (lf 8191183113528157863958) (lf 4094124077) (lf 4094124077)) (lf 1941681) (lf 8926183468)) (node (node (lf 4228079639) (lf 139646433149006) (lf 4228079639) (lf 4228079639)) (node (lf 5973286983) (lf 1153025968949411872) (lf 5973286983) (lf 5973286983)) (lf 13872496543862660726840) (lf 1116994970222804997)) (node (node (lf 3154485291) (lf 1044959919126413348) (lf 3154485291) (lf 3154485291)) (node (lf 104576584825608357357895706) (lf 1153025970828460092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795) (lf 1135026961187028999))) (node (node (node (lf 1812062219) (lf 1135032458745249836) (lf 1812062219) (lf 1812062219)) (node (lf 12416606359) (lf 1153018271159943182) (lf 12416606359) (lf 12416606359)) (lf 893027) (lf 3457383)) (node (node (lf 10268893333) (lf 9371981916323250487348) (lf 10268893333) (lf 10268893333)) (node (lf 516155) (lf 7010483408616565243930) (lf 516155) (lf 516155)) (lf 111830139851395718072385586) (lf 139646903238700)) (node (node (lf 2617548835) (lf 1144052852273938518) (lf 2617548835) (lf 2617548835)) (node (lf 51132458639373) (lf 1153018272636338212) (lf 51132458639373) (lf 51132458639373)) (lf 9445854496202495295672) (lf 119855827861580)) (node (node (lf 90673421184014633310388236) (lf 124806918537272) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6376087639) (lf 140751984623704) (lf 6376087639) (lf 6376087639)) (lf 3326229) (lf 1135033558256893957))) (node (node (node (lf 9463480452) (lf 9150422825756193669166) (lf 9463480452) (lf 9463480452)) (node (lf 1107989973884518550) (lf 999877188910809102) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1958091) (lf 3449251)) (node (node (lf 12550627467) (lf 1144016568389910586) (lf 12550627467) (lf 12550627467)) (node (lf 4228358177) (lf 1044919782925369370) (lf 4228358177) (lf 4228358177)) (lf 8121131109) (lf 1144009971924451374)) (node (node (lf 1026919682362613892) (lf 1022405085738827788) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564352149) (lf 1153043561538371622) (lf 14564352149) (lf 14564352149)) (lf 114852565098911132447113276) (lf 126450682937349)) (node (node (lf 131403519221903) (lf 6493974566855176880140) (lf 131403519221903) (lf 131403519221903)) (lf 2105561) (lf 3457327) (lf 837765192095219756))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837768490630152236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781442908838841073806) (lf 8191093036038052151308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 827491) (lf 3359035)) (node (node (lf 95667109314694) (lf 1135002771931103278) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639513) (lf 1153049057485979662) (lf 8120639513) (lf 8120639513)) (lf 1663147) (lf 3416479)) (node (node (lf 981886983751221386) (lf 9298185936127558189114) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094107681) (lf 6936714450018637217824) (lf 4094107681) (lf 4094107681)) (lf 16980582645) (lf 98964972683316)) (node (node (lf 96218610196643) (lf 1022413882368851988) (lf 96218610196643) (lf 96218610196643)) (node (lf 16443285653) (lf 7010609521500759752752) (lf 16443285653) (lf 16443285653)) (lf 1139548161054703804) (lf 138546787237893))) (node (node (node (lf 1089541) (lf 1135009369000722476) (lf 1089541) (lf 1089541)) (node (lf 12550840499) (lf 6789077437138304417806) (lf 12550840499) (lf 12550840499)) (lf 9003056068993060733092) (lf 3375437)) (node (node (lf 12013723795) (lf 9372080992216517935150) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559987) (lf 6789122477532624715798) (lf 105016045559987) (lf 105016045559987)) (lf 8523735087) (lf 9060401157)) (node (node (lf 2214813719) (lf 1144034160575987788) (lf 2214813719) (lf 2214813719)) (node (lf 15369543875) (lf 7305757417884556427296) (lf 15369543875) (lf 15369543875)) (lf 17114800375) (lf 102259682131973)) (node (node (lf 11342766245) (lf 1022420480244023328) (lf 11342766245) (lf 11342766245)) (node (lf 103367511432038389123694614) (lf 1153024871048380472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249067257) (lf 139646433148933))) (node (node (node (lf 1630343) (lf 119852807929900) (lf 1630343) (lf 1630343)) (node (lf 93091568025196665124454420) (lf 7010483402019495477262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 66527500738633) (lf 3178845)) (node (node (lf 1253401) (lf 1135006070466068532) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1153025968278323222) (lf 4094074925) (lf 4094074925)) (lf 1153052362330144944) (lf 125351036813319)) (node (node (lf 4228046863) (lf 1144050653250650190) (lf 4228046863) (lf 4228046863)) (node (lf 1663051) (lf 8191327234213792120864) (lf 1663051) (lf 1663051)) (lf 141303956283577) (lf 1135009369739460666)) (node (node (lf 12550791339) (lf 1022418282294476848) (lf 12550791339) (lf 12550791339)) (node (lf 1126021967331868874) (lf 999902477678247996) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260681) (lf 1035953267547095140))) (node (node (node (lf 10403045515) (lf 1144050653250650156) (lf 10403045515) (lf 10403045515)) (node (lf 16577405079) (lf 8191201123528620867598) (lf 16577405079) (lf 16577405079)) (lf 909387) (lf 3457387)) (node (node (lf 12416458905) (lf 102260353368122) (lf 12416458905) (lf 12416458905)) (node (lf 4228341807) (lf 1153018271965249562) (lf 4228341807) (lf 4228341807)) (lf 2023651) (lf 95666437799982)) (node (node (lf 55528357404707) (lf 9298276025712291807322) (lf 55528357404707) (lf 55528357404707)) (node (lf 12322920488879339945998) (lf 1153024869706203172) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2072827) (lf 136347495530501)) (node (node (lf 26941189316623) (lf 1044959920737026108) (lf 26941189316623) (lf 26941189316623)) (lf 6376054863) (lf 3227941) (lf 1144040757645852679)))) (node (node (node (node (lf 1597573) (lf 981883680853491756) (lf 1597573) (lf 1597573)) (node (lf 3288719405) (lf 1153022669072302092) (lf 3288719405) (lf 3288719405)) (lf 1859779) (lf 3506491)) (node (node (lf 2214731791) (lf 1116988373153267758) (lf 2214731791) (lf 2214731791)) (node (lf 16711622825) (lf 828743701471100948) (lf 16711622825) (lf 16711622825)) (lf 7315693645) (lf 3539325)) (node (node (lf 10403094669) (lf 9298276008120105762874) (lf 10403094669) (lf 10403094669)) (node (lf 1441185969646010400) (lf 7010510433512864399392) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 16980549861) (lf 1026919680013271092)) (node (node (lf 15503581351) (lf 1022424877619511318) (lf 15503581351) (lf 15503581351)) (node (lf 1098997070428668052) (lf 8191210149419573297200) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 14093884496544902398014) (lf 139646903238734))) (node (node (node (lf 565253) (lf 119852807847980) (lf 565253) (lf 565253)) (node (lf 1466531) (lf 675618015605342222) (lf 1466531) (lf 1466531)) (lf 108203214782563297027211302) (lf 3490127)) (node (node (lf 7748434236364146507923) (lf 9297996781644673400884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 720658409925640214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1958063) (lf 95666437472300)) (node (node (lf 2214780943) (lf 1135043453861691468) (lf 2214780943) (lf 2214780943)) (node (lf 56630687948871) (lf 1153024869437767712) (lf 56630687948871) (lf 56630687948871)) (lf 2089207) (lf 102263507566650)) (node (node (lf 11879653541) (lf 124805307924512) (lf 11879653541) (lf 11879653541)) (node (lf 1549304248486395928) (lf 1153043562746331192) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 17249050873) (lf 1026940570734198874))) (node (node (node (lf 1384583) (lf 138546787303468) (lf 1384583) (lf 1384583)) (node (lf 101716973625493) (lf 8560009904213916385294) (lf 101716973625493) (lf 101716973625493)) (lf 16712016103) (lf 3514795)) (node (node (lf 5972893719) (lf 9298140896832749518900) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 1153040261929697302) (lf 12685107381) (lf 12685107381)) (lf 958515) (lf 136347495268357)) (node (node (lf 10551960982613844508694) (lf 1144034160575987798) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 6107521091) (lf 140748226527264) (lf 6107521091) (lf 6107521091)) (lf 141303956054201) (lf 5235113989)) (node (node (lf 837765199679471754) (lf 999895880944042032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725718605901) (lf 999903577189875774) (lf 68725718605901) (lf 68725718605901)) (lf 3244301) (lf 1135032459349426276))) (node (node (node (lf 13624369291) (lf 9150395804158429397038) (lf 13624369291) (lf 13624369291)) (node (lf 16577454231) (lf 1153025967741452302) (lf 16577454231) (lf 16577454231)) (lf 109412288176133264657432618) (lf 3359091)) (node (node (lf 3959644179) (lf 1135009369000869946) (lf 3959644179) (lf 3959644179)) (node (lf 12819325103) (lf 1153024869035114522) (lf 12819325103) (lf 12819325103)) (lf 2056403) (lf 1035923578652311557)) (node (node (lf 99517145063587) (lf 9372063007504822370404) (lf 99517145063587) (lf 99517145063587)) (node (lf 5839151171) (lf 140748494962724) (lf 5839151171) (lf 5839151171)) (lf 2072701) (lf 139646433067013)) (node (node (lf 91277957943850287122169870) (lf 140752723673156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 17047478490) (lf 3309863) (lf 1144050653250650117)))) (node (node (node (node (lf 1597575) (lf 1144013269854748716) (lf 1597575) (lf 1597575)) (node (lf 3288702993) (lf 1153030365653811212) (lf 3288702993) (lf 3288702993)) (lf 107598678076773038304280644) (lf 3408193)) (node (node (lf 1543675923) (lf 9298140893534214635566) (lf 1543675923) (lf 1543675923)) (node (lf 1116994424494424216) (lf 140747421220884) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 7315497005) (lf 3441023)) (node (node (lf 12684894349) (lf 138546787237964) (lf 12684894349) (lf 12684894349)) (node (lf 13356277955) (lf 8191147090228696973344) (lf 13356277955) (lf 13356277955)) (lf 2007221) (lf 1035926879402246196)) (node (node (lf 3288670247) (lf 1022407285701640218) (lf 3288670247) (lf 3288670247)) (node (lf 52232775721031) (lf 1153030368069730352) (lf 52232775721031) (lf 52232775721031)) (lf 141304358756543) (lf 125353251864662))) (node (node (node (lf 1613957) (lf 138546787221548) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 5903651735997144842254) (lf 1482805) (lf 1482805)) (lf 9076870068535266394310) (lf 3211609)) (node (node (lf 1243022086067363844) (lf 1135006070465986612) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9224227823600260169882) (lf 6936768487716607623190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2105583) (lf 8926101548)) (node (node (lf 6375612431) (lf 125351037157454) (lf 6375612431) (lf 6375612431)) (node (lf 126457193447558) (lf 855771896305139744) (lf 126457193447558) (lf 126457193447558)) (lf 13872496543863466164312) (lf 1035930175722176517)) (node (node (lf 15637815465) (lf 1022418281489170468) (lf 15637815465) (lf 15637815465)) (node (lf 52233044189211) (lf 855787289467928636) (lf 52233044189211) (lf 52233044189211)) (lf 3195139) (lf 1117012562409111557))) (node (node (node (lf 92369178378372) (lf 1135026961187029036) (lf 92369178378372) (lf 92369178378372)) (node (lf 9002839869819446395028) (lf 1153012773601722382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16712016041) (lf 3457381)) (node (node (lf 3825475609) (lf 9371972909123995729972) (lf 3825475609) (lf 3825475609)) (node (lf 138551150198964) (lf 1153043560464629782) (lf 138551150198964) (lf 138551150198964)) (lf 811091) (lf 138546786959367)) (node (node (lf 270353) (lf 1144040757645852758) (lf 270353) (lf 270353)) (node (lf 119860392116362) (lf 6789194542823244169252) (lf 119860392116362) (lf 119860392116362)) (lf 9445854497302812229816) (lf 8926183500)) (node (node (lf 33538124849165) (lf 140754334122032) (lf 33538124849165) (lf 33538124849165)) (node (lf 1826911) (lf 1153049061109858372) (lf 1826911) (lf 1826911)) (lf 3195157) (lf 1144039658738401380))) (node (node (node (lf 9887797105876965343236) (lf 837765193437495342) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107989974287270038) (lf 972855591012335630) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1941707) (lf 3375481)) (node (node (lf 6107389979) (lf 981886979388653626) (lf 6107389979) (lf 6107389979)) (node (lf 139650796044462) (lf 972862188082102298) (lf 139650796044462) (lf 139650796044462)) (lf 9224480056518695862450) (lf 1135002772535476270)) (node (node (lf 1026913085091496068) (lf 9372081023002843512934) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698569923) (lf 1153024869840420902) (lf 14698569923) (lf 14698569923)) (lf 14020088513050675347516) (lf 9060401230)) (node (node (lf 97318524477583) (lf 639588119074684940) (lf 97318524477583) (lf 97318524477583)) (lf 2105567) (lf 3457325) (lf 1144052852743716988)))) (node (node (node (node (lf 1335443) (lf 981886979388424236) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 1153002877996924942) (lf 3959857203) (lf 3959857203)) (lf 128108474179749) (lf 3227973)) (node (node (lf 3422773267) (lf 9298194936729743179822) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 693636812161368086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8523735143) (lf 8925839367)) (node (node (lf 103364831690900) (lf 136347495612492) (lf 103364831690900) (lf 103364831690900)) (node (lf 14161600707) (lf 828750298540867616) (lf 14161600707) (lf 14161600707)) (lf 8121147479) (lf 1116991672695062580)) (node (node (lf 3825541157) (lf 1022407286104293408) (lf 3825541157) (lf 3825541157)) (node (lf 47834326425623) (lf 1153049059767681072) (lf 47834326425623) (lf 47834326425623)) (lf 9445881521099733975230) (lf 136347495612423))) (node (node (node (lf 581639) (lf 125351037091884) (lf 581639) (lf 581639)) (node (lf 33538661720085) (lf 1153006176531857422) (lf 33538661720085) (lf 33538661720085)) (lf 1908841) (lf 3391835)) (node (node (lf 1253525) (lf 1116991671688085556) (lf 1253525) (lf 1253525)) (node (lf 8389107771) (lf 7010609507207108591638) (lf 8389107771) (lf 8389107771)) (lf 2105577) (lf 119852807585797)) (node (node (lf 6375563287) (lf 1035947767908483150) (lf 6375563287) (lf 6375563287)) (node (lf 7047028807) (lf 1153029267484344352) (lf 7047028807) (lf 7047028807)) (lf 13872496542763149099064) (lf 1116994971095728186)) (node (node (lf 3959791659) (lf 140752723410980) (lf 3959791659) (lf 3959791659)) (node (lf 104576584816600607743361050) (lf 1153029269363392572) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567) (lf 1135026961925505114))) (node (node (node (lf 9597722763) (lf 1144039658134208556) (lf 9597722763) (lf 9597722763)) (node (lf 12819308711) (lf 828740402936217614) (lf 12819308711) (lf 12819308711)) (lf 1007725) (lf 3506535)) (node (node (lf 10805780631) (lf 9298276004821570879540) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 720660608948895770) (lf 8523341883) (lf 8523341883)) (lf 2023669) (lf 139647037456428)) (node (node (lf 11208532131) (lf 8486529214475047567450) (lf 11208532131) (lf 11208532131)) (node (lf 12249124504285601153092) (lf 828752497564123172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1024123) (lf 125351037075461)) (node (node (lf 90673421238059478307651596) (lf 999900278990553144) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 69825364451407) (lf 1153043564893814872) (lf 69825364451407) (lf 69825364451407)) (lf 3162391) (lf 1135033558861054054))) (node (node (node (lf 1171471) (lf 9297996778346138517550) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1044913185855602702) (lf 1515577) (lf 1515577)) (lf 1958059) (lf 3187075)) (node (node (lf 14698111115) (lf 8486484160886587736122) (lf 14698111115) (lf 14698111115)) (node (lf 4228325425) (lf 140747823874074) (lf 4228325425) (lf 4228325425)) (lf 8121131061) (lf 837768495663366196)) (node (node (lf 1368103) (lf 1022418279878557708) (lf 1368103) (lf 1368103)) (node (lf 14161584277) (lf 6936804530807277813808) (lf 14161584277) (lf 14161584277)) (lf 1153060609606975724) (lf 126452763508814)) (node (node (lf 105015105904783) (lf 6936696424625011425292) (lf 105015105904783) (lf 105015105904783)) (lf 1777825) (lf 3522863) (lf 981880382318559276))))))
set_option maxRecDepth 524288 in
private def p18910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ec23a84710a5e167416c82f510de22fc25480850c13083c0f745bb8b76238426588ad0c12233424d88b51026237c16281bf079e1a1434186930c0e0bac5fd471f8d22181c2c6c5610b1a135414e460986e216ec47084cb115a158423b8475078e0f341eb80ed118a22fc29184a505d6162c34a86870c12204c15e8c1a8b7716ec46683ed0b76233423b84751955199661486828b7716ec45686650b4a237c34286830d26181c31e82bf077f159416e80f70bfe0a7c23683be8d0b1594245857b058a204a332c5a5198d17fe16e8bfa8b7717fc2e088df119a32dc23c8bc70b2e11d42dd80ed18c916ee2e088cd118a0db42ff88df0abe320c24583bb0c7a1a4c2dd45ff899623842d28c908b83132c47083ed0b0516ee34185fe8b73102462b44cb8b7618fc2dc86950c7a1704341866511be132c43781c7190615b41728c0d057208b45f745f38a42127c2c545bb8be60ae434285bb0cca237c2b0871f18be1a442e08683197d304e24084f1079916ee33288df0e3e317c34885c1197a16ea38fc4a5117d16ee60988cd0572199446f84cb10de1584641856d0d0615dc2648371079a0d1c1a988bf094a162c34c85bb0c5a231445f871f11b20cbc1b2471f8e3e0ccc5f34c71865e10b2609c665198d17ce2f9868581da15846418101119a332464c466585a6132c43781c70ada304c2658c8e8be7132c43781c70ada0bbc1594591836a0a5a265c5611906129c1718ccb0b220ae425385610be6199434282d311be204c0de8495041e31e40ef8577099611bc1ad88b48b2332ec64084a70ac215b463888df0b2216e43328cc08b230b8c253856119061642665c5b90b231a542c84c7199060b8c65d80ed094e15842c886950b7218fc3328813037a12546388cc9869a22fa638cc710781331e65b88de998b0b2c661c20f062132ee65d88cd05c6129c2b08c830b22330c65a88de9987320c17184a70ac2164434a85b90cca32ec466856d19832fc4245849d116a204c469834b037a101c2374cbf8af632f624988b499771c7c38d8c698ada2fa415a8beb046608d46344cb99896012a5f4c56d090e072c0e68be88b07160c46f8c21119a2f1c6418be1196f0f3c45a4cb598ba22d2659c5c10be132c627582ae8b070b4c2c146678cce11ba657c4ad0b35160e5e38582995b12bc1024cab86e20f1a610c101184132a62af85230b1d329e2b683c909ea0ada5e3cbc7119a04045e38c21119932962dc8684984315b46104c5d8ac60d2c2498c5c978f16c440988b5092e0d2c2b18c8311be0f3c5e382b90af61a0c2e0863d192f325c1dc4bc799060b2c5e34ca38b821a0c2bb4c79892a0b2c63c8c5e9943071c2444c9f8b56238264ec4e509ea0e3264dc5b111bd32661e08c9786da231264ac6930c79317e6418c5f0b15324e2b0859099230b4c2c1c56d0a22160a647c2ef10dd3236252859099171a1434386169913021453643bd8abe1a4434a85c10b721a0c31f83bd077611842668574990f15b411682b086eb0dcc1ba8024990b313c2fd4c83918a0f9c45f45ff8bfe15ea640c101119931fe62c8c7d8ac2148424f858c885f10242174c7b87d2231263ccc590af531de2d1859c98eb0bcc2ce4c7385ea1672600cc010b1531c626b846e8cc71704331846e8c8711bc34186930cc516f62de864298df0ecc02b4c6d89260f3c60ec3df0ac231b42ba86830b8218f43488c1c98db0f7c1a684a50ac21324266858b184e0ee2635c6870c7d31a61aa8c68820701bc0818c6986a60092613cc270c7d319e32d869698cb08b415b4c63881e10440124c618a460f942c5462b8cda18aa62fc5231189317634a85b90c7e1a442e08683079e15d426683b898b715842c64c59989e1a422ffc2cb102516fe2df85fe8cb719f432d4c57865e10ba2c5c5610b153156288857e98a718f4349862698a318f4627c6930d0517f633685fc989b17f43368698989719ac2e34c49846213dc0548276988f0c5c19a4c45806a069c0af81789887089c1574be78a622f9a620c0d701b6292261fc03301ca015a61ec15f02ed30ee28b825498730c7419943c5878a122261bc04700ad30d6084810d04b1189633f86249867157c61983bd053e18f426785c10d0615f2619c55f0c0e183c2e085bd0d06190c1dd83bd099a11842be415185ce02140a843bf89b60efa618c567093a143c2c04c2f8d061704303866f053a11ac26e4c2d88ba118c26e829d0ce219f43054c2b87621012614c6930c0d309e2dc86949813101c28284911811309611382589847102c2104c2186e20f2260fc0c1023d30762b084a5069a162c26983b8983706fc15046198b7e186260cc0f70549305e2818495059a15da60ac56d182708b41574c0d8ac2304a603c561181a17043418c070c1216e434a8c138b1e1644264845b0aed301e14f84cf180d304634a8c0f8d0e1822606c5610c0e1a4414f84d50b1d302e10f829c981305a420e4c078542118c2bb4c058ac218f431f85c10b721a0c34a857508b6162a601c561094e06f42c68c0188de1a54343866497ff13ec249857697fb13fc141853a97f7158c07b82a097f3083c25382e3061a16345fbc61517eb1a4c3484bf3892a0b2c2bd4bf18a22161a5f7c2ef055d2fb62de869a97d70f3427a82b497d30f341bb837900492f9e20684b3031e10f25f2c52f0b41) (ReplayFast.packedGroup 6 0x31ce0e382ae98e3019c0434bd797ae2e72627cc510af930b603380889833124c2ba4c0b893a132a5fcc4fb17e7124c1e78beb18a215d25f5c36d079e234e1a583b88d2729440988a348d0f06bc0be4681869a0ee233fc1c1054901ee014807a8cfb157c64145bb8aca16ea1c9cc650725117e22f8c2c8cf715845fc46758a4a31c2339c56d17d519be2b28c188cdb15ac671466b8ad2313a334c56918e5199e2b28c0a885b102421641f5808a07d2330c56511a519562af8bf28ca715a463b42a18aca0a8220bc407082d05b6016816c82d700b40b54323805e0c8a192c02f064901e6014807880eb00a403a4077805201da061c03b018502d601580b4830700f40c14181807a06020c2c03d030902de01580b6816700ac0594331807e0cc22c7c5610b1d193e34386528b931a4c2e446218cd618822f4c66b0bd1174633585d08c3f19ac330461b8cea187a2ecc6750bb117e630d85f88c67193c31945e58c9e1792326c66d0ccd192e33e867a8c0719f4301463b8cfa1952309c6130c95188e30986228bdf184c31d45eb8c9a17ba2e5c64d0bd5001e34080068b6b19fc2da44dd8ce613722e4c66f09b911be334846e8097172c02545c38b92012a2dbc5c30095001e2db80068c23184430d869d0b2533ce1f182eb01ee0a7c26d8561054211b426a84690b2633c634a863f8d0e18fc1e04c8d8ac2323214ec56505390a962b282a4853f159414f42a38aca0a8a2bac55f0ae915f62af857c8af7157c2bd4bff8abe2ffa2c9c5610b250f062b183c08773158c1dc43bb8ac60eea20cc4070831106e203841a883b101c20e431d808e0c7266bc56919ad32de2b48cb6976310345d84685808e1a12657c569195d311e0238c4698c312946304c438ada310a61cc047187130f60d38c3c832301140c84335808e0cd2199c04706650ce602383388b3f15a42cf459d8ad216722cdc5690b3516862b485a097cb15a45f24177806a05da1e5c56b07950f262b583c8856f15b415b43c78ad60f1a1e6c56b079932ae2b58caa82c710440b1443d881a10f2062c0430189022e020808a810f010404340898082022203ec03100f9108e2058422884f102c213443b881a10ea21cc40d087110de206843682eb00d40ba417d806a05f20bcc03502f105ee01a817a865300dc19442af8ada0aba158c56d05610ace2b682b2856b15b415a4c178abe305a212c40b084910a620584288b0f159c2c345858ace16122c0c5670b0115fe2b3857e99d301046744ce18abe338266ec03519b9108624c8420982715ac6094a0983aa074450445b58b6a001a677c06b09112c0e543812916050cde19b840f063e13da057c4f7015e01c6241848100e2318a676cb2f174e0c2c5c54ceb804200641ab4bed824a047c030807c8c5f158425283670b262fb4317431d863a0cd2674c06b011108260e382ef04113346206818f19a1339e28484530aa53396248816903b533862b1856112d52f5e5d7830b16a52dee1488ce08abb2dec5eb455b8ab6137c2ae4ce38a160dc427b4ce1851e015a66fc52b08ae0a3c2aa4cdd809e00540bc4ca38abe328a659c2e9094e1c7e2af871e8c0f32cc3034cdb8a0212342bbc55f0aed33662068cd099af149c65b49bb879e26ea63fc2e518fd17de33685f699ab00cc01b83b10715334e5fb830e8af3157c2bc4c0b8382302a668c44f0a522ec2667c44f0956131a627c2f1196d1c7e2bb8c4f0e3d18b6336862c999b0b8c16f86e299970f6c2c54ca39946181a664c68f0c320c3263fc55f18fe15da663c10702392dee5bd842b17a917d60b485f4998300cc01a8cbf844e0b3c12c4cbd8e4231d62868c748beb14142038491041e06f4163841903b6195433e85f483db083c0f64c75806600d41128c748bf71a4c2fd4c75851a095a03dc04b18ea01ea65dc4af038e0bbc1054cb7895a16725d8c4ab08712d865d88b61082a2eaa658cc290c2907b60de81ec99330dc41c84c978762154a210c40b084132461168274884314242298420991f014c10d46578cda195a216c49f0859171633a85c50095320e280848d080e095c12a8165057210642bb8c818caa19f434441f583ea064263dc29100ad18d631a85df8cfe177a2e3c5c7009518de31b85d78d02175a63cc04b00ea31d62e685c298cb010c022827c8ce319f433884dc8b9b1a042e64c5f858a0b0c358493787b60f7c49b45c78b8e02cc33585da98af0ebc625c04b189618e22f3c6750bcd31563e987d700ad2fc65fb830c91a706fc16282a0819b033406d83a48d23159c5f845bb854216ec1e04685863e0cca1c9c27d04ea029407080c487170e2c27183928c7b043459b45c18ad212d463a45bb8c22186c32245838ad214b4258859c8997159c62a44758b761a1445684751922237a23ac5c1119a158c34288ad099623842c1847505721a4445a868311a60d2c349863d0b8223342b18c83192d11d634288ad099623842dd847908ea11c41788cb10b3918c633e86308b831a142e088ac8d0b1a1424d88de9837193c3174bef81d206d402b4bc78c361842469c3cf07da2332342c68510251976336865c8d23122c23b8475093222d446985010afa0f3c466837107da0f1a342c6850d261a0c1628565091615dc280849911a51a160df82c50aca17ec30386910d0a2384175829d09aa31ec2c74685837e)) (q (ReplayFast.packedGroup 6 0x1942444db5883e0ca26d8c1a71b61171e01585c69b67038c67a4d7185760b6c33341fd89f615da0f9c1f303fa12222e9c06500f901e603c85d31a99312e01e833f0856170c2f581829893026431bc0d5016618dc1d54c45815203124eec19502ba05b2034c06903e6021a4eac02f068232e24e4c9d513920c2c4ec49d5860e0c244e349cd851a10ca4d7c043008a35b24c5c23f1a99017e02f80868f97024403ac05b00e91c760468cb88e23102c20686f583721162219c40b082210ca07fc03301fd18d64de898b047a27822a2c9e10616274221ac9af13ba0c2c4e64433836205e2218c9b313c60c2c4ea40ff8146018463140fb81fe03ec012431f852e14cc31a80c284d700ec1358a3484e3312c1d5426b807e00f453a8a5704e210c421984350e2209ac2a985450aa909ae4c18985007a295c01f8a7504e210d43888431063e1bd438e8a7b04d6062c1bd8db1084d1c7601e8a5704ca298c138826d14de160c6d946f5863e00f452b826514c6260c4c2803f14ea09c421a871108622a1c6228a530dea29ec3e585350e3a08f450f837f1ae11bd601e8a57063e31145298983130a00fc53a8271086a1c442188a8704d613dc1bd837d0de91c4601f8a75007a295c1388431150e10d418f8985130613942898265188a298c5298c4914f60dec1c286f594e236dc50f4271863e00f452b804304e209ac1328a63007a295c01f8a75188e29c46da850b0a2631145298db9150e312420a8a7b0e220e1437a4db9835a11626dac03f14ea261419b47cb950e29c452984270f953126289850b0f9614d4538871d070e1bd611e8a1e863f145c01e8a57007e29d44c289830dea312407080e3063e298c53d84310a6a2a1a624c517007a295c4c2898304da09c41328c4901891bd66da8517007a295c01f8a7500862614136827104d629bc19b818f0b061bd26dac517007a295c01f8a75130a36d23e5c535082a1f2a6dbc23d082a1c426dac04304e209ac132855508620cda6d9c03d14ae00fc53a8431031e2a1c29a86f58fe60b8c37a431f866a0c7c1388d709b63057c0ba42af8466072c1574c23885206cc6114daf897a12e42444dad86da0f026d5c2f117c936166c28676999f33646678da98352086a6d3c3c10b7a1a6c6304c4f97d60f3c6274da59a02162a33ac4090ce9368e06f80c49b4313d41e18be9056d2e3e5c782fd1711367e63b853a9997148c6654d9d8a5634ce2b68d329b1f124414181691b1d366e0d7821a9b33316c234829c9a9f353c62d4d9787da166a6cac32f18c20f9434c862d06c932c6658830c9b2715a42978d91844a13da6bdc1bf0539343e27a8d7b1a1e0ad26c7c4190a72363632786789b172fd462d4d8986e2348a6c3c4e90ab136165fa858a9b07140c16185769b03115c66a80568a8b15442a282650871029e05480a709ed35fe07180c49afb025c05a4d7b8466072c15a4001800201da28ac515085135e618a83228c47137c274838c8b3f188c2ee44eb81aa2cca259c52f0b3d0e0630a830e84f714c4259818f087109ce13d84eb04e50dee1bd838109ed35be00e807c96632cc46b78b34815702ac27b4d77812e02ca6bac41f1acb0ca400b8d649ae7099c12e84f69ae309ac27b45d38b96174a599c09901652cc61a08b31067a33fc5994d6f87fa2cf26b6c4f309ce09e22c6c56509a2193430686990b19134626884d91ad7316c6b4cc110539359e29582749acb00dc02b4d63915e0af440a4d61858e0aec4134d5380be01f268ac3db1a2935466a88d52882f320420b4d5f89aa0a72126c0e5049a0a5a6aec5310879356e25381c10e3d35662e585c29aaf06d410d4d559aa221946a9c2bf1049354616582bd121d10b62908c7d18ce10b26a7c64b0d2d35360ae816a9a97262c11f89bc900f0b2c15f82c9100d350e1168d428bc302d42eb85e09a93129c2c94d47838e34b26a2c4fb0af134e611682f11a72167214fc21f05760a7a6a1c2ef038e0ada31cccb90c7118d631a83ac9a83146c2c746398c720eb269fc4930af534f617081bd03dd34ee0e085fe8b3b14bc178859c9a7311fc15b4d33845a13da2bac51b0ae9191632285bd178e1a6c6994d3782d2141420c4d3588da0a92699c2eb1926163c23484d5054934be1768d2e9a630b0c3334d2f894e324a334c52f096a19a2337c2e7038219ba64bc527192d168625a82f30b4134b61678c429a4f0b3c6934d2b869a12a41b4446f8b7e11ba2bac57518b2163a694c08506d115f628184950af9313e2498c4e8afb0b342be4d27844e0ac2159c1cd056507be04284a903dd17262e486829a4b0d3404284a906cd348e28b80c1071934861c6838b0a260ca268fc46d078134761138254959b0fac1728c8c94f32b340978a789a3704046344d19857a06fc1504d17844e13da68ac51b09f60ee2689c069010d34460e58d0f839a0dd2686c0c10715342e29684b10b35301624a82cb0aed0ee660283b908c2119c2ba8c590b153426084838c9a0f0b942c74d0597ea0ee4233858a87470cac1d14d0386e20e22680cc590aed33fe18b833299fb049c1d24cfb810a298a67cc127158d33de194838899eb02940624ce398d60ee2641c3230c46012a5a1cb4916860e7455a4c77994a19e260dc4fd088214e232fc2cf056918ce1a6836d0cb2197c6358c1b0c660f041b4813b074d) (ReplayFast.packedGroup 6 0x32ba0a7c5891bce242c39c87370e76397447f83771b7e23cc1f584a505ca2f4c64982f70d2e1a6c0f1864b0bca0de40ad818d16fa06142f685d7029e30ac2028b5311f20cd448483a902aa055c2918bdb09f6312c29b414f81da054c084814f1aee2a6272fca85025e2b5a72ec3e31bce242c5f083cf11d5396e14184ff0a7116be2d78c0a9cb30b2c4114e57994a30144114e5587b62fca729c51b0b15386e32a88228ce7386c3394e518182096628b82589c830f745f94d1d859e030428b8d1c8d030db41ec86809b1b0d041af464d8696193269bc49b0d212536175894c994315b46504c978a46390244fc4911a6d16962858c9688e31694238467385a6040415a84e51ca219ca18fc0cf063d22362208d8d183515fe06885c689c7224444f832f111911c61f684710afe138c26f847d1b2d11c61f6847108ee365c27483c69c2b03b408d43a38a5a342c70a83d70745384e2d28c0a893b12747094425889a1092728c4770b0d391e0e0829c9b1b36347234e4f8576090a726c317065134d66078c6b1a6931be2898c6f0719392e19483909a6b34d41e04e498c9611aa723c4fd091e10626fac3450b8925366798c111be9183e1f4894c88cf2f1c34e860f0b7a0db41ed859308ce0f02722c4af040d390e25283df0b25390625283e50b2538f62538e3c9c7f11dc23e84c69c7b12944464e3b849e0492695c0851a5538e66f18d0089c715fc27183c68ca7137c3294e37983231646304e35843e091a719c2eb1af533f61f48cfc9ad70ba425381c11ad536665fa8c291b3138c60c68e029c5f12941f5858a99670b140df84951965172610f85c91b050b9e1738d30958308bc5604e2d85be301a715c3490952190a714c49b0b4615fa26ec2830a36137269ec4971a79381e2fe8e069c4f121c1e64e25806a00cc12c4d3d894a0d242c64ab985c6388a52ccb15157204bc52c4645841e34f21ddc0f707c619141dd463f8d2a03b431f44658ac21192711c4a718b538862988bb08c1704046a144dd858e19ea235c60b08d5119623284dd0ce22f1c235c6971b31119623584649c3f0b3c6ea4ca1895e328270ec4950596340270dc10117d10ab615684889c330b7414e4e09841e3822150c2dd05410bce11382cf05e5385e1a680f705ba0f842dd4c7381da047a179c2f318e5095611280bd0516095270ac4b1086d384e01b80350851040e701818d02052ab624a8c05041e06f4556868a9c23113413d4e0f81c21642706c839041e2222705cc050cca35ea31cc3450c71156611484f68a1b14ac286828d0ab1361e2718d868cbf089c32f443d808a011c21e4e0985c20c32703c2e103dd057e0af819097cb0b3c68d4163845e058a5d0c2db03820a825c0c40909421932560c231004910ee298843a957b09ec4b24ab385b20c32556c5f703bd10e6258852d087118ce19786330ce9293e5a88a4f02922aca25ac4b505ea2f92553c021020d02ae055810694cf164402ac055043529265568149149129865228aa902922caa521ca4b155e05245a54a2994862b0409b8a28948704cc0978a66944f289c5908aa70292290a513ca61157a04dc51343cb87920f2c27a848705692c765d08b8106122c726eac2ef1ba938161a38488994f329c24383ca9c070224105442f89420cbc319842e9c0310a461181749bff0b941f48ca89bfb0b941f1858e99c7332c1b683db19c61a526fdc0e1018930e621f827f0a7111be254820f037a11ba0b1c1c5031a058a342cbe70d0a30e41e6437986ee03ec1e483cb06f20d54012437786ee0d4c1e34df98172047a237c34d08de07ba6fbc2c7041e06f4672422b8b3a11fc1154de58d0611a46f24df587c603dc649858f08d2119c26985ba9be70ccc5f34df1982e31646974def845a0ad26cac5f90d1d34066808c5a9a63360c3328d309af7087c1608d7a80f3065403c4c4b8336312a6c7c5051b1d18ce1f08632866f011c19b4cb1857632c2268c4a51b29119623284d09aa315bc6a843af868a0eba6eec0431bb9262e0ca898a9af30cf46bc4ded819e35f260dc51d1835325e2d48c969b9f06cc6e74179836605e26f5c0dd1b8535360ca8d4c8ceb128433a4de9835e05da0fac1a903e9194e25686528cd714bc3354de78b62375a135c03904d530f601a8c3c94c304bc0998a6084570bc460a4229845608a2658c2db196235c2692c3e11a49376e2938dda9bcb30a414e4de388b6118c6b54d6f9ade0ca230dc1af02e9109e2898426884714242114069810e01a46774179883e05e21d7c0db075d000e017861b0b8a000c191406f80de01b42444de18a2602b2114c2290049377e031807c8047008c0bb435f89260d2c1e7835e9bbb037c02b4ddb8b4e32ba68bc56d1a2d3766164828319b631dc60d4c6381fa03e4631494389c613a42ab493d928624f41f0894e92870f9c1ee89429baf126c2654dd5845a31ca6e9c4ab086d35de0648d76815b126421140ab815a02aa6e8c059011a01da1d7c535075d373e20f84589b9b03a46de426789be099c12a4dcb80b601da6e4c1b900ad371e1b883cc9b8b114c24c84c6814f029c0624cd78b4e335a6e1c0a101893706131825b09ed36fe1b883c89b7b06e414b45d98bb202da6ddc37d070a35ca6dcc00b0026015a6dbc0090022015a599c35d00ed0c6618c832880cb0344599406380c6))) (q (q (ReplayFast.packedGroup 6 0x13044f44277881621a413b88e2889321a415e8912888f1204278840307f20f1c6094445938e26dc0e9897e84ef244c7458e8c8467037420584111cfa08cc2a289b103ef11ec2398403098d037627384e1087e07dc06e85b30aa907be27884e10721060e280816910e6059e1658aac81bb10fc3f48277081603744b784fb081a25b4222844303ee139c279820d10be0b2c602868f0c32060c0d4816704ea14d45594183881603740fb87d312de26bc13b848309e610440bb8183137207bc16b8c63056d07be0fb840b082205dc73f418384ee07dc06e840b12de13cc20884e102ee086c4dc82ef13b5059e106840d081625b428e84fb0faa1f4427384f3043206a442f889d04ea12541658c05155a06f425182d90d161a2464585f70bfa192c04881db03da14ec5fe89dd050e356206ec1f704ee139c279840b081a13842468501130608340f787e30fce25d422384491cfa26e415c81fd0d161a3c2fb861901ba08640d48995114209d45568df7037a0b6473c81db19be0c4412b841502ce14d414380910b8617ac0c189c10706270a06ec40d087e07dc3f28983135e07d473e89d9131a037402b49d9898a260a4dcc4f30816103427082531cf20a0c16489d883df260c73e89eb081a09dc0fb84f3081613840f7825313720b2473c41ef83ee13cc27089db03ee260c220840d041a1f944d7848309e6102c1678e7918c6265415b8d4305b222946fb81bd0be217ec0f7894693d707dc22084f309c205945f78e7b081a102c4f54bef82ca07dc22084f309c22fbc4edc9db05ad2fbe0b2840d09e6102c270825313d739e40b488668fcb1f9422087f0930710fc3f4c47308f6260a0fbc43f08f613c42058473081e13840fb87e9098d2656433844110c5260e26384f10816103c27087e987fa33da0fbce9104ee13140fb840d0fd206d44ca898313d126560da84f109c239f412689bf082a27bc01b8bef0719260e279840b081a138415c82c91cf20a2c712805683ef13140da840b081a10444b6833713e210ac4e2825f04ca06440fb89eb132a051c4c1433789ce13cc276840d09c20cda3f4c7e908821fd2748c20d04fe09dc14687d71d1f33545bd4d6d8a9e0e3a3ebc4e709e6102c39287d718ca0b2416c8cdf9992336a63dcc051b2a37da13bc43f09ce102c20684e112e21fe43fb8977088225e413b8cdf18f6155213bc40b12e210344bb84410b6625e20fac4e709e61034208827703ea35b2746c2c113713a2e4b8816910d13a2627884e11d0f0ff41c440fb8822103c07d4e8589e213841c44243843e0b0c1214e8382d226f2609c93d13e503ee07d8c129d030b4c0a74e7f89e613844ed498d89e6138412b840b081a27d44df89e3131a08f473c49c989ce13cc0fc81f704e926964e489a7134a0c144d04e7d881610446f44e7b859e094a4edc0c104ad272e16e8d7a9357276c4e5830b13552d9611d823d16c939e647088d70882237273bc47908fe131a104c4af04112c2e5858a0303a62c6273ac49503f9365e15f857a8a4f149c2d48d969a2b0db468a445788ae015a6e2c04107e21cb402183fd1ca61d3473a8e5f1b8939d61f287309ca714bc72b4b55869213425a8c4a51ca514b6197814e887b12c4296843c96072c0c5aa4b4196a210ac5a04609837a182270bc47d195519b6295866c9c0f0e5c1ce8ad69ae3038467a46079ae2181c6fb415185ba0f840a8834d038203dc70b83c10612381c3204e73858a06fc738c2e91cdf129c38f4c19879e3062736c2cd1b4934d61b68e168567021c63882b28b2704a4536446781820472152c3db06da119c69a82a50d2a11a42c94e6b8c0611aa734c52307d2164a733c4cf0aed16e629285b88ab3145c2b5848106aa1562321c407091a190c66d4ca399460a8a732c40d08161162731c657113d35a60df82c505be1c7e38f8e63099e35a2731cc5b09921c7a119c1b302ed072e11981cb056d362e16982b508f21a420eec46100e60772662c4a7198a322c30a84c91b153986561812f14d1397619383909c73074c4be45b9894216e26f2c2bd0539378e17583eb0b25136e26d84d3099a0afc16f8de31c7237942bb4c27984e2b3272cc517006a00cc12b4e578b5632ba237c2e108dd19fe2d58cb68cc30db407b83c08bc70b14330866519b5054607b834d02a2178c6358c0f0782136c33f4c8b980a322c6624e2783ee36a270dc1e10126076a6e2c3fd07fe2d4a682cc951a09357e25284a710ed356e0808e270cbd341e5e7813514f9334e28d8d06991b0b7c625cc930b1e11a46af49098b5624225d0c6991a5d178604b80c90bc118ce292863296fb0f745f5490d85d20afc6ad490b857e2e8433281fc921312b46cb48ff894a0f7c2c548f9857a25322abc3b10a16155a479c509095a149c41148eb826a2a02455c5ad1bad208e2298dc519ce2fbc2aa40ab80de02aa39dc2e519a6350239cc0190189078e05f838a830b0fac646414f829e379c2d585b31216243448484fb0a36061447f8dfd1cae1a520c2c14f0b5624341728de7121623cc1f581e31919053e6f3890b030a23fc0a783ed121a23e44798c6103c7078c34a8ca51cb215dc0fe8503121222ac39bc3b11b1106160a781850d0632541eb8de7121623ac5f588f88bcb379c16b41e3892a208a0c2cde7121623ac1e78e1a829f053c486815b8a5e) (ReplayFast.packedGroup 6 0x379c2be800b0a361b5422286c109f613b435d8517094a1af435883e5059236922d0c3db189d15f62be84290f9115f62be8de70fd915f62a2848f08261e7400585010da215f472a87b88afb1e742918033001e0dc472587830a2e12941f28e6d0e3515163b4854508521d822a2c4fd0016146c2a283a90afa19dc341853b04fe379c35b876b182e111c380457d8eae002c5fa8c610ea1151601980370715143e13f844689e7145c2888720831f350c116818f0a620e4a1c8c7cf088209ec3ef400b80161dc400583911bce1fda1c8c00b08521f4c1c887c119aa1fc427e805100a60f3c2798723070a104415c8c4f0f5113ce0058cd508521f4c36e857d0d16195c44f843f04f61f92214c035006e144c24c84288723002c1b886dd006600d401b878f07160e443d485170e4605a41f3848309c20fc45b644e1806a00dc1ae83f116d1120e018803507e2281a005c033006e120c1c584e100160fb425a400b806600c40058009198d13b60198037193113861fa84b48983050c09d8ab0893b293409f8a22890700cc01b838b090617041f985a0890700cc01b84df09d20e42051c723044a028a22bc73508661d0a223c2251cb1111624684950d8910d620386630be233921c2c38500ae0f5c25a84350f1e0f9c3d4443587d20fac3ba44338a1e1272218c2d50823145c1128e24870b0f5c25a840f0f220f5c25a840f0709082e0228041090e11f4105440f87d20fac3bb438587ce1eaa1bec02900721c72148c2e505ba220213bc37d070a13da126c06706423a12119c1f9010d07de19f8cb883df02642e341b7873a09c2033c23300cd028606f8cf480cf06dc4c480a11336019c08489ac80cf07bc4f68067026e26020f7c0a11336019c4c08e8507ea36cc4d6812f131d028674280a100ce26040a189ec81430fcc4f740678142263c02081b71312019c4cd812703de26b2050c1b713123a140508d7e83df100c4f741b7816207ba0c1c5050a062172051ce590e45019e0198411081e019c0518024821f27d44e2842b13e103fe4fa89ef082a26fa038c0710b62375c03840fb88f611cc2638711086103760db8e64817316c426340af850632c2038c40b00e2103c1948e8880e301c406e89f480e302bc3888070815f03ec3fc8071017203ec038828d11c60a4414789cd015e037423d84f1081611cc27080ff1a96279c0c184c71aca35b207fc0fb00e20a3447187f9015e037407f8119090613cc4f382b50576244a07dc0af00e203740fb80fb021e0a3c072847b09e2102c23984e1049a131c6b2854f07110936146803104fe08343eb8b7a821f01c406e80af03ee03ec14780e509e2102c27085511aca0e2207dc71108f613c423984e1046603ec0da8e87098d03ee24184f3049a279c15f80fb0e9a043c15a40fb890613cc07f82b501f508ce205840f065107de205840f065207ba0c1c11305ae350c6ab40fb857e0b2c41440af80e203ec06e80af07fa102c20686f513e902be05780fb030613c4691418380e20374219871105ae060c13b40fb81ba01c405789cd051a03ea0c1c80713cd03ee0c182d710d2201c07d418385ae09dc16580fb93ce15344f440af81f601c413f80dd081610340578d57030608cc10781f7113908ce205840d0dea27420fbc491114e228445282cb03ed060e0388d5701ba102c4e6828d0522060c37d86fd113a21cc22b8e82830701c4148828f08163154038828d01ba17d4107872501722742057c0af00e2037424184f30dbe060c15b8261046602e438842339322049c4ce40fb89ce13cc1778d4318ca03ec27384f305de31946a180710906102c696810118c610cc39187f70fa61f043b88169137507de0fe8c77183502be27384f3015e0bbc6a18dd518ca043403880dd081610344d881b908b202e61488d80815f02bc038848309e608cc15a80b91aae25f44d381d5134102e603880dd09e613846ab843503ee02e461a4233815e01c406e82cf046610d66ab80e7081607dc0dc87111b02315439285f50df908ce03880dd13621c442a689b2815f01c406e848309e608cc36f86dd03060adc13080af13621c441488456815f139c27884f309da138408a808b015d08ce2798483056a060e36f80fb8dba318a05cc40b081a273437a4071888e01c411989a5135e0374279840b09c203ec12b80b900e6044c0c1881708160374119844700e2269427984e1135e03ec12b80b900e6044c0c184310816103442f886310d216cc43381f58a3a37620c1c2b905ae350c0c181f512e217d445341f5982e140c3458aad0cae227c44e418391ae238c4398501155902e611984f309c203744d7844700e203ec12b89a50572102c20682d703ea11140c189a1136a261c180823d1356235c46e88e305560bbc66d80b910e61a2c09484a30bfa18220fac9af0dba318c08e40fb934a00cc08c80fb086a07d44348859079e20e20fac431088a060c25f89d083070c2c71c899e8173265c4cc81d312f501c622380dd00e202e44d884c1136502e62a2830713c213044f14071846626bc27384f309c2060c16b8e5904ae044405c811900e2272471382f704e9060e3e881f5088e08cc06e82cf0faa086c0db8deb137a102c31a881711ae238c0c1807302391f5627384f3055636a413a47d1935e13c42708d430222318c01b83908bd704346a1454593ce)) (q (ReplayFast.packedGroup 6 0x1f4a051c05900161bec0e7874b05b6014c15f8009046e0ee405141cf89b600220c8c68b0af5014e0048517006600d465f8de70e8615946f3876b0daa125c02c87f70a5e002c37b81cf12121eec237878880a304d40a38aa4801300240288cd50e350146004800b0dc2014437f82db1bce1c8427d803300621ac416b84951916242c0a98e1480a3002402c8723001b16ac335400980a2014c66a8297001201643f881910fa610941ac800c83230164141800b0df60c4436e400d806a00dc2134009806a00dc1c2842719aa014c0288297068e00241c7800d0016064437987c9091a1044173873e882314bc1788c90871f002c37982c9084a1f2466d868b0bee37dc368438599aa002c0298051052e0d1c00486f3087e10a43e485f50da10026164850305060e1466d86890c960e3c21f85390a3e002c00485ab0dce021c67d8774871f0e141418035006e16ac5b043858506002c00485ab08521bb40438cfb0ef50d66029842908b10d1e6f3834708521f3a1a3ccd51bce1fb4141800b0dee014c02882970daa0c460058035041e05a46478b5684bf3364227852b0b4e335c12f855485a32e2c50681d716b9085e2c1843904be111a0ecc00b038206fc35741cf880e10243e784250fbd02e628b8c2480ef087c6b54059817213b410b834700b2146c03b872108220ae4287867a80ef0d1c219807708621c3a03bc49b00ee0ae4348407789da0b8c05c80590a362ae434c84070922300c0de820f0d3a18642fb83470016323c01980310622077c0a9812500ee0d6c1ac838e80ef0b543804059868e085c168805908621c6a02cc21709da0d1c17180b9094e083c0e78ab90d3217f416886090016323c0198031006a00dc27985ad05722d745468b95141a274c33d81d9011a01640698c0306b201dc2ec85ce839f0d1c10b81cf05a332f43f641cf8a420d1c005849b039e16b46678c750e29073e24d84330ace0d1c27682e3017206f4253800b001200343e487db0e36124420684ab08220b4415c873f039e38142c643478172002c64784ed041e0b8c0de84a7042e158401a82c709ba115c29083850ace10cc24d84830f921f6c248860702d2103425584350e7e2d645ad834705521222241c49b0866002c64780350b5a333c5ae81690f8d0e163f687df070a33646fb817f0be217ec0f6445789da02e426e82c705c6085c55c86990d2a17dc6078df70cce115c24183850fd9120e21987c905a613ca05cc545042e13b428386d50822126c00584830d621b4427e851b191e0a0c55c86970c96306c29c86cd087e12ac05c45078a8a085c36a84f38936141c2794545842e1b5416a86b109360ae4276800b05c615f436885ad199e1b342a28c7c8afb13b417182d50d620ae428d8ab90a8b1a54607866705a61aca279c5ad0b0113b610b800b1bce1bda166c2e90af9085e21482170cc6151400584f30dc21abc31a82cd09da1ba42d086e689db002c35786e1182e1a24325800b006600dc276850b07161bcc1d48bfc89e7085c27986c50d620b2466d868317ea1af463086ba89e7085c33185c109e6305c3418bf51572148c3cb45c1859606f425385450ac2336c321868b0692195c556835918121c0a10bc5450016009c28b842909b6170435086af0dda1b8c31a8501058a336c34586890d1e31d4112862b0c9618643798e59199a09fc2768cdf061e14ec3748217042a363406c85a104e117062a2842909b6124c253869b0d8a1cd40de82c50b811a6e2a284db0926140434d890d0d651a6e34d8501196606f425385170ac2190c1a584ed0e651a6e15c84108cc7140428184f28c6b002c29186e68a8b151435b457d838239ba2a2c5450a2e00cc01a8cbf0e52125416281bf1ce215f22e0c2e90e3d15f600586e48aa70b1438f45458e02002c3728503085231ec3b044f388521c3a212c499006a00dc21244e18592340226dc5171981120e36a84330d890ee613f8cde87232fc4649438f806e2e4a1c2c03708421f3a005ccd50015003e28583b10b66154a005c033006e0e2c2e0838f001613cc2898de70f9e05a428b857d0a8a014401a8053070a120c2708283052e2d7a005c5c10a8a125c1c784f90a2e0e44007868317ea144c005400f982e15dc16286fe8017002c2b0800f094a0d24630872f0f2e06fc62f8642801f002c028800f00a60e146f985f30efd0e46005857d071e144c28b85c10a360e441dc870d0f5e363c220843f0c690ee60198031006e0e2c080811d07ea36fa1c8c38f09f2002c2be854518321a2c32b83cf1a2a144c28b85c10e0e1e5c1c8889e871f002c2be851b0a8a198c34d84fb071e0f3c60c8d150d12192c1dc853904fe0a0c1168e590e0d0ee600584fb0a360144029838507710e3e2be869b09f617041c78c0487730f3c5f983b909b61cba34dc4ed0b82379c00587bb0d3623e43a1469b9bce13b43dd8545069615f43d1836d00160f6c28d8d4301da0f042de869b1bf90e3e33184ed0b82002c2be851b006600dc34586890cae192c29b8539075209fc1c784f51cb21c3444f84290f5d198e01b8035087e109c276857d07221ebc220863584f61eca1c8c037006a10fc2138de7001615f42a2863507b62fe41c84635806e00d421f84270afa1e5c220827b0f3117066f3857d0a8a002c2e086d5079e345435e45c18b82144c27686c08b83) (q (ReplayFast.packedGroup 6 0xf8428686410c5a0da4197885b0962054441085ab0b3914361b6883f069a0f841e080f7001a208217ac52f05ea19fa004c3530011106e1468d1c86c70fac41f42f39a5e17cc400818f10b509461288d228527059413f825284fb1a0c6cb41b9836606e410b4251859e115a105c2c304f9040e0e38d4305de082c08141a785d235220c8c1af04a5062e060821682bf069c0af416b8316114471040b58762143201bc5630c9900ce20d82510066044c05a843f006e1d3c1df8754816b044c05a80370ebe12342c1865117ea16943b78755093e332a05ac03707621a942d9800b08a6339c2ad8623036230fa01bc49306c618a431d85830c4e32541e78191059202d43408beb07ae0f6c01b40b5876216cc3ca845319ce156c31186a70e0a0a4c61f40379bb61e32019c2510a160ec420d81130b02340c62383b11b120dc405a80bf00661a8c29340338b6605ac1f683d70a0600dc179821f0c022fd461485f300661b6a0b5c50b076205aa01bc0370592140c3568c7f09261a9201bc3b10b660dc405a8029006e1d243d3878d09b60cbc08c8a16806f127c29082c90a0600bc033802d00560b9462d80370d2d16061d88581016a02fc35485279b02149a2c0c5810e160b2428183b10b0e1d6c24985770a0600b401586890c06092413f84531b0d161e2d087ac8b030ec42c087ad091a14042c1863b0d12301435f458181820e2c27a828d0a1a107c10b416b82d630aa01bc603006e091a2bec32f08230f9c5ed425188361b3c24a82510f6e1e6c1ee84110ecd094620d86cf0596125408983710f0209442908c7f1c5e133c28186950e32303c6ad80330e7909463c0841b0d9e0b2c2b78113005a00ac3f783ed0f360ddc6df832f07ce0cd40808bc116d62a5412882d68323124c1e7819106c5106e6f387eb0836149e295800e8837044c3c3802f005a10fc22987cd0f4219d432c864f08361244369450587da385c29344d5865e0f9c539441197d6314c1b1c029005e0d2c1e7836285e700b401582c31c69044e08987dd0a220bcc24d858685e7044c3ee82f305aa1c4a179c1130fba0bcc27f85050fb216bc3e242f38572044c3ee802d00560bcc123821f1d010bce08987dd0c0a180432b8c2905e61f1460582d30d96053c71985a30fc50bce0178c090d95044e36584950efa00a401685c10d161a0c2fb8bf50b021ec42be81e1022606fc0de84c90a06053c37788ff0e260bcc3f141138b021ec42e0868b0bee1b2c24a877d005200b40f081bf037a053c37781130b5a0bcc60e87e282271b2c24a85c10d1617dc014802d03c206f437781bf029e16043d8868317ea1a24301877d00561c4c123824909aa09fc47f87e31baa350c2088113022236c44fd45818b821a2c2fb86cb092a00a4016858103c206fc0de814f0c161bba2e0c6cb092a305c38985c10f6236242c0857709f60ec43ec45c18d9619542d6c3cf0ec516862468cdb1902160a2c6c1011b8d064631581908b0700b401785010839160615c86ab058a136c0a7457d85961b2a2b3c2c9057e22a22acc98b047e17a42ed838e801300242ac4545801223ca28ac0091045143e0048be48a0f002433944f3801231ba276c00915810de6004837889b7002468d448b80123772114c0090451120e0048da088df002468844578012343a223c00917d911160048be888730024634437580120dd221ac009186d0096004802480af002402b4433819e06da218c883041e20b2214ca1303a62d9a213c5b918ce325a212c693028e04d455a42a58a460a92121c5030485108e2528de2877f128431943b98a2e30d21c7c0c91af90e161658e74831f0bbc0c742558a2e09521acc5171a2d0d1e28b8d9284a7145c12943258a4633f218ec56308dd0c4628b867c85cf087c72742c185822cf45a9814d14a10b061608bd3026a2a12160c139026e29ba151cb2f06022e9a13ecca5181e087c6c184630539041613e8275015237ea081c009020a11f4081428f95a62a040978b4e84e3036406b853a84af04d40988a30842f145c12b421381c231146b9421180123722102ca0f143a14d450c41ef862a0cec19241e9850602da0f2c0cf04e1076618e8dae839f0a3c6b3416b86e234246df40b58a160e3203cc1d700f1028e0488dca80b307a40f38b7880a7296c52a81e514d500de10e866c806b0b040df821f02d21414248868b0d121a0c32b85f70c0630a460481db1c36090c12382a30686068406981ee806706fc15e8e1880630bbc25781c70409009e64a8c29077d002e24c8453084500260188053039e002c01386e3057e0164004822518ea3964379827f09f610a43768cdb0d121a0c3258c2918361bc40ec829d09aa14e421f85ab042d00c60e7800b004e0b743714027804e073c17386b2804f0b9c004802718ea1b42013c03105ce1a7c013403180a6002401a803709161454222402780a613ec16d82bf03820b9c0048237006600c4013803503fa242c34486830d1e028c3258c290c32084c108829d043a135411082231cb209fc18785390a760d1406c8cb90b8616dc2ed85cb0b9a02d40b587cb13f50b9e1708429041e014c16581cf00120b9c39a850f19bd0b9e21481bd041e014c16584950012028c0fe8cdb18ea1f22051c0090d061a3c6148619053a0c3410e827f1cb1016602c800b0df61b7410780a30852) (ReplayFast.packedGroup 6 0xdd41c643c58ad60f120d0c1a108d91abe24c8e008ca7194c71446ad8a6a2f8a002c6ad0d5e001455446af826204ac54e46ad964a2afc0938aea8d570dc469045118a22302c67b46a98a36353c29d41f7833607da0f3c1e7148d19fe2c0867f14051a8e54b8bad047a2dba156c56d0559190e4ff86431625158648882db11490e0628d8283043e0b7c6cc838089472fdc35144098ac2129c0de8c00806f102425180368a4b149428f89748d4f13ec28188c48d4b083c0de81da8d470b8c66146a18a160dd46ce469f89f6238428189788d3706f40ef469389f614da348cb5118b23512346c51b1c4516f62de868d1a7d1a161a28c568d032f14561839917910a9610f82a48ccf329466d8577092a001a1c4c56b06e20e2216ac50305a915260e3821a834f0ba40d3866685470a8c5de449d893a15245d2830b171106860cc81a116e519fe2c0808d14a107c625e81f10435120e24183cc8cfb06c40ba467b849e0a5a02ec45500ad016e02d805d13f119ce29586508b73089461d459381120074199454986120c1c5c145478a8e04ac2c9454795e604d451e45438a92150c27b42f985f22c942dc8b1a8a8315042a380e1014d198e5368ac5025e2ce218dc31b0651196e5ee8ad3073a2f6232cc36d069a369a32ac091011e27da328c5171b21193e27f864e8aeb13ec2ba4187838a061a327c51b1b0a14e2326c4fd0a71190e0e98b06896f12546b4429d981e329414e4305896e190a17cc30505f60be45884305963a0c1458a46438976377a320c165001518ee1a68cf11c8518d652681471561168628d82df043e39245fe459d8b42168c052859c8c6712540df8ca2830f061c103462994fa04a457d45ed829a292a10cc21900ad170661481fb85b6391a0d3cc11034d00d634580351cc507ce67481f283e307c40fd84888853290c2f68ad1025e29f20d6c143148d05460a5814d1469000e0d6842902a204cc001450d8a1a170472f45df9aee17542ef80c2820b13d40824627945229820d6c0ed0359105e246841687c30f84695442f8a4a10ba305c2e31989030e06480c28b5f0dcc2d745518aa23732011c1b30045079601d81e48c0f2f8457f814517a118165c88ae7028a2e722fdca81169e04a457f45f5826e04e4535405194b201445128131148117b60998137145d17666838b4a8b9b04b409b8a3a85230b8414845cb880204722e4ca91151e08e45454295852a371a2d6c5c90b5a04b40998a9e8b932b7c557813f1695170e5a78a0306ba2cfa2e0c137026628d2283c507149d143655a850d16a50d0e1a1833f17a9160e7308b2e845308a412c4581811e02444fc41f983f2022a293c5270b01156e2ad8ae3156a04f459e455b8ab62bd40988aa28ab704ac67c41eb8ab607ac51f812f154507ae0948127146901662c18ae680a7016402981eb171916b657d812715a1141e28385ad14650186030807c8b730bfc58941eb83d62dc22d6c1331505016602c80528a7f0dd42d6453d8a7a132429f45af8a2639722d6c5131cba0092284cdb90a11169e5ff88088b43006c2d0400186ba00022d1c01d154d168600f8106800b04f456d4003826e2882000c003000200bc2e285cf06ba2ccc0028c828003173c000459d80de00920d4c0450352015a2c3c43502e639322c1cb19024e2aea212c42514de2cf40978ac68b032c645c583071709158e1db83d08ab72b8c528813b156912c629584b08aab06bc0da82168aa7056402b454594ba2c640978aba882f336c28084168a4f08346768309060a2c8a0e4c1c919de081a28ac225042d14360a48a508187025c06145099b6e041a219c03b0865141e09b812f15a913966db807c83ef00fc0fb44c1812e0e6431b44b3809e05da24ecb21162e0c14595446d96ea065c5c2446b8b3e07ba0d6c429035a049c0968a3083ff07fc6894429885206b424e4429946e2a6c0a48ae085a30b445048428853b0b140df84951cce0a72234c0f7192a30a468f8bfa8873142428a43a58b4e15121c4c517081a14c46c84211880a039e073821086df06fc2a9436985fe33921b1c4951ce50bce27284f50711008e20f80231b690b562af85c8819b033418780cb01b20e920d6c129098105ee02281ad00ad05860b0817a83870214317418382962a8a0a8caa1025e28f203bc1ff19d21222003c07710a6001c42e8151106101de03b8821020201dc410822d0306362c42e41839062060c429815180ee20840a8885f07c63174179418380ee20840a8885f0d9236fc21c883f10620f5c15c8849094a148c0e1885d092636940c1850f1021070e03b84b28303146c72d40f38b6614ac146855681df040422282b680ef001c42e815110be01dc42982bf129901de03b815106c6217a03bc15110be0b7c003885d057e301c076884919521a5410588110a2e0dc46e380c106a6392a003c15110be1b0c3638d3705720b4c16a882110220b7c10f894d10a6212429183e908d601dc2c786310cb6200434c86950c5a303c14f829d01da03cc077846908da070c342883f10b616e41978675033606041b485ed0276001c1b783a6852b0d4c1aa8024816b16cc1d880b51a46360414a894282a316ac0a844b390421b24283415182a2056a12fc50b04bd05461f6884902a2214a258c517051a155217ac2f10965054641f82f510020214254836d069a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c53a826b067603444fc858103ae01ec1ae8a8081a3013402784e4818f013402780c709ca1602063c237008628d40608a1f071e176c31085d70056032c0238a75008a295c00a826b03ee2a1c0688a5301a616dc0cb804902da29c40638015096505b620f8de881a7011c53a804d009e0cec6ba8a7081a308dc0218a350182287c1c785db0bd200ac065804714ea011452b804d009e09ac0ca815d02da32e4209833b1aca29c2061c043146a034406981750186287a0bdc33b067a29c41c18a7a82eb030406980d10e11034e00a804f046e034c06fc17514a5034e0218a35047a08e450f8a69022a04445288127147d03460218a35008e29d41d08a85073a0fc453d40c38bc2030a063c41303dd02de1348276814b03646fa4049873e2aec02480c7014a2e6406a8dc31519029602480a51632035c5c2839f1576034454689d709ed02961fa80b7014a181205bc049073e2aec6f58261151a034c5c240a5873e2aec0528049018e0312024c1a100920ffc5cc407591860fa44684049873e2aec1bd81a100920ea41cf8abb00860fe45ce8211173e0d141cf8abb01422b9c6248397172e368c02cc021066501265c2804909d62b9c0d080b7047604345c5404983422e140248a0d073e2aec0508ae707f22e746a9814314b901262ee85ef075e184c2ed85e90ba201640248091011a0eac58c8a5d07f2164c5ce8397172d01665cf8b9b00e60e7c55d80591632037c1fc848b05a205ec5ce81b315ce2dcc1db8b5d0ac601d41e9823d13ba0d740eb841685a3037c245817b03662dcc5ae823d1a9a0434168439f83420fe41ff8b9d17320e945ca8341073d0e9667f83f9173a0ffc5cc8b97067a0e7e2608a8d027e042457341a1963201660d081530a8a30b402c439599d232aa0d0c1531bd606846168d53023906861d28b99084237ac1cf80c501c22a341358a5d011e04d45c8826d03420e52210c341067a2e5467f8b96872b2e14015839501f732e42ed80fb18ad0e7e052839e874b36cc6bf839f95ce0064094808914b90e5606580d115760dee6f58a8c86cf235446583cf11650cb62ad84991add0ba62548d28859b0adc0868c14850f14ac2d9855684e309c4143830e84bf0cb4221842c83f712542948d9503b5067e1cf8395159d059e2568daa816b0d9c3168ba0815f11345d88db1015901c60388de7124101c605788e7057e02d448f819f02ce02bc47380a3124615bc03882dd03fa1a0c1a384b506d60f5c1f684691231067e24a882c816b059c3ac80b482cf22c441689150146248c29780af11ce06fc24a80a3124616ac161855f196e242416c89191af60d343068bc717021a3c48e81fd04be247a057c0a3001a248a051c0a311ce0ba448a40a38146246c0578cdb0d062fd456689148147028c057c2cb1059028e2b6822d0146247c41682e50a3613ec24a8e1d18fe129c48e818f1105028e29585b308420dec673407191ce220c49082bf00e2246c24680a3123e0b342d489228147123415f82db038207f41668d310d06248c4588c29068e17fc1b8891880e3248444188e700e2247c21880a3015e22c2051c921123e13ec20988e7057e0b6c0e08237105a0e1424a816719161a2c341868f1216028c2fb8c290c32173c0ed81fb061a179c0cf822102d901c644183a500e2248a1d2c759074901ae689806b010d16a628285a90cd2220c48a808512321adc4738d3905e231c41708a6e8d6f34ec306862d1a490ba625284b7105901c625382e900e220b2149c68f0c321a2c2fb81db05260c32350caf9025229ea339c36d07ba11a2294c4950aed0e460df82bd0bfd09e61f483eb1075003e2278529001d080e49e83910405057e0af827887230f8c49e42e3894e0b8c1c8466d85920b2c4074651892a124c417406b80d611ea13ec48f092e001a0e1c2ed038506b61f481ac84070fac13e40778116080c03b43c581ee30ca033c06707890ab603382ac8c1f019c35041f180ce07c22a1c0670a85150603385408b43019c339459d80ce1942182c0670609166e033859c814f019c05341c980ce072203bc06700ed156e0338dde8427019c10941d980ce07622a3c0671ae509de033827689ef019c6dd44f180ce19b2055c0670155139e0338ca080df019c037406980ce01a21acc06706b1018e03380628913019c6e0448380ce36ba240c0671a650d1e033834686f7019c1bd447b80ce1222239c06709ed10ce24a849310710d7e190835e881b0cbc1f04331862a0cc2205cc591bfd009e15f8026878f25cc197895887330e644ae83dd12d509362c78d2f1a82093213ec3e91269009e013827c83e7022c03381f287330f8c30743818702292409b813314590e0653c8b4686df09ec0a7433783d607e42ad424d8a46223a0d6c3eb127104b609681ad028a04e40a68a36835b04b42a38ae102822932096c24d025a06b456e412d825a04dc51c424d8a8e2ce20f4c2bb070107962418ca683530afc716410f85761682082c4e9020903fe1cc81e481f703440f440dd867a10ca038c49506dd019e03383ff0499019e06e847b049a0ff41f88473098e0cdc1d98e7d035211ec273859b00e2120427883c700ce0c84205840d13e6043c07f893712bd037635b824d07fa037407d46b787620932359c8071ac2358a129c1b304a5167e6f6859f1af11ac624c832888db) (ReplayFast.packedGroup 6 0x154a0cdc011087103be00880ee832b0044128416780223602004c011001104ce008850e825f004427940b5802213b2051c01106f1015e00884da809f0044237404d8022115a023c0111d1d01160088444808700441ba402580220092020c01100ad005e008866b02ce165c2ca835908de34b200ac133148d004e5ef8e0717b50046008840f008e00540098041008601143a980171b7e1de41e78bf917c216cc3c24045808e00540098011094a318434c862d009e36fc022834918da01341b240458026013c6df8047008a0042027c0130082010c00b40458eba0d3426880450ec90136022822a808f005400980110082010c3bb807118da1e4c6df801787ee0fe40f540159bce00443c58047002a005a023c3e50f49005e6f3876d0f160d2400884a50b161a6431683650f4a01140cd40158a461e92009cde7002600543d28011002e03b400887930202103c0d04017879e028a00ac0150202004c07680110b12080c00b80470ef20f3c3a94047808e0d341a4875c808f0044630869518d6011c6d684d1016a1ed45f386ea802f162410187bf0cb21e2a00ac0110a4603b400b801503c61d1c3c584230d2a303c68c86d8802b0054008840f01da16240238043035206543968c6105ca1a6432e804d05ee2f9c0a781f7084e19d4197843f17b62b24201812f16810136023804317962b141ce8bcc802f01340278508802b0fc41fb80ed002e067c08083c30a220fc41fc83f707ae00442c480470082010c0d08425002a2d0c17b812f17ce2b2c0cd81a90a5a1cb20cdc19b0f15068639881a90f49067e008858907dd004e00983f900260104021810787ee0a3a009c041008610a40088403081e2f82008c041008600441fb84030852004c0088773020e1f0c1e785b10ff1041e00883f70806010402183fd009a013c0098381097e16cc28387f50a6a362414b8a26802716ac008c19f01be068400980110cd6041a0d0c66b02b606841fc81b705ae004403e8466836f004403e8120834311c4709843d0ad2004400b804f095a22ac24d865306ae11ec22c81f11ced067e0cf8041008600540d081b707e22b3c0978b48836f067c0d08041008614320d0c041002a010c1fc83ff159e05245ef419f808e010c3c88773033e0fe43d58e070821067e0db8493008200541d48047008608e43d58211079e1f0c6c48725025e07ac4c98acb02020e6c0cf81a08473011c0218b430f5508ae3da832f0ef1084602380430cb507de023804109a907be2978cb683c70b7c3a341c9879e0f1201bc1bd006d06de6eb87f883671acc5ff41a185aa1d320cdc32f0fc10656076810103523712022c047008a12ac6ae417b97ea35020bcc5ab1cae1014084862282ef05940c5415d82ba19320bac4411836057613f83108207129c73440df8a5e242205ac3eb094a021405a40d18ace22da013c15d004e237c23a84ca804f009c47080d101be22b2013c027119a05741f683771a16231419a88bf0afa2362013c8b5079e124c06880271159034623a815d02ee237c409817511c203444668101118a22fc6ff86990bfa19146e3810310dd034623a815d02ee237c0ba88e107c632d4068417785a616120bac15d02ea23341f682f482eb057411582b9118a22d40b6cb7d079e16f20aecc9f193622d40b688ad02ba23341f18c5d01a105b664d82bf02ba23344a68c9e82bb057464f40df81be22fa0aec8bf118a318434c85fd0b62237c06f88ad0202204c3228d4310dd037e25284b71025034e1d981e281a334bc2f9886f031e236205bc26f016d032e17282dd11e101ae03581c90111031e1b885a081870304188409d8a26009419386ae80f3083c02dc1bd03f50056021801514d201e402d8a1f022207aa02dc07900b60054534804714ea010c51a809703d610941558dc514f60e7403dc33d0c6d01e600a8a69021a28fc02180791469016e00a8a69008628d402d810d147e01e609f83f91509016e0218a3514a2032c14c801514d2013402781eb0a1a10940ab850902220f0c50f802b0186298c0238a75008a295c0218a35009a013c4c2826b04c6096c244859d052e14cc2a1854b150e29ec0cd839d0c710056068807b14a2011c53a804514ae010c51a8015009e09ac4fc8029018e042451f8a8100b602740698a7106760c541ae8079064618742da815d01bd01e64fc807b14a2031c54080d314e20d740848a3f00b6030c531804514ae08dc127807914a5034e06380c1008628d403d8a51018e042451f809d0186298c0238a75009a013c0bd838314f60e7418f40c793f20ae40238a75008a295c0218a35002a287c0698a53018e05b466e817918622a1c215843b0e2e0b243f0416d808628d40228a57143e034c5298015009e05dc50f8043146a08dc1c785db0c3e011452b80d314a6011c53a8413083e2a1c0cd842b067e112a063c043146a011452b89f901a601ec52880c7046e05b2063c043146a011452b80d314a6031c66e416d808e29d4538833b008628d406480c3071e17542ed85dd0c4a18842f783ff14f60e742cf83ad066222340f740d383ae1562063ca71008628d40648097008e29d4209846b016501ee00a804f018e037c026804f09ca01ec538804514ae06540168043146a032c0238a7504d627e42c081d70ab2287c0bd8383036e29ea03dc04514ae06540218a350196)) (q (ReplayFast.packedGroup 6 0x73c34486030d0630a434585f7066a258c108807902fa2412108c169059206fc6bd83690485073e60b833482fb1a2c2fb81db1132058c6a180fd0421058634585f703b60bbc44c407990b2258c0b483350592140c11b817d1b6205840e782d90846241417780791131108e19a85031c15076e19a84950592083c6fb81bd12c619040ed413b96022b5c09d8a848843015c207441f8182049a00ac1490029104e0e38d12836f05c40db424b849638ea068cde701a102a66f380a886cf379c1b344119bce1a7a1e3cde7078d0e666f38398881f379c35943f59bce11221f6cde709c50fae6f38e3c87cb379c67043d39bce1ef21e5cde712e10f166f386f88787379c44b43bf9bce21c21dccde711210ede6f388f4875f379c49d43ad9bce23021d3cde710c90e966f3892e8747379c4a243a19bce25621cfcde7121d0e766f388ae8737379c3a243979bce1d021c7cde712cd0e0e6f389028703379c451437b9bce25e21bccde7114d0dd66f3895c86df379c489435d9bce25da1abcde712910d466f38932869f379c43443419bce1b5a19fcde70da50cee6f38940866b379c4b543339bce238a198cde7118d0c9e6f388ce8647379c40a431f9bce236a18bcde7122d0c566f388868623379c49243079bce22da180cde711dd0bfe6f3892a85f3379c41b42f59bce200a173cde710ad0b5e6f3884e85ab379c42142d39bce209a168cde710c10af66f3889a846b379c46a41e59bce241a0e5c09318f1011602281cb03ca0adc1a98355046a0092152cde71aa908ee57f8be102862a02100c2010b9107462528228824f379c0934187895e07c40c3403f807e08ec50581d1140908ee0eb81d516b500fe5b18b8703a6284201bc497006d00ee01f803b074d064617c819104760c041858b8684630fc46df422f89e208c411781e2854710fc220836e853f2af444c4295941e2eb41ae8baa85230b7c308829e85030554140830e851f0a0c32742899bd60472143cbf10b1d03de17580f70549099e0bf842e817f010c09780bf0176144c01283271846010212cc2bf09f6159422f8c2f03f9094e07b82bf07ba19cc34181fd08c611842dd423b84fe0ae418382f883f317d42ec419185f22c7417e830316fd03a62a68dbc81930afc06440e782e60102033c22701d2099c0fc80e7032212e425e823b056a101403383ee8323039c0fc82330a4d039e0fc8227033e064412c82b51cee039c12941f987ee1314201823304ce12740fc820284df33a4273808a84cf14bc11385170ada099c239425982120ee40d88c3a8477089c0c88548836b219c10788a481d3089c0608c3b01d209640d88040832306d40c8423385120a2c02041138aba044a000c341000108065b28b5f047e2e8a04bc097004107e608083ca83930fa403841a7808e0a1a0ccc52306da3414341857b08b61184671419784fe14f2093c2d70d66008207dc517091216e2064c4930696072203ac58900e902ce15f8c8c815322dc47781a7110d025e54b823b175902465d686ad17b9008604b802101222cba010c0a9004202cc1fc8680812f025c059c021158606642ef8a92812f02a45e28021158606645498097019200ec1ce8bc30166176c09389d501f5049e01080a90d02049c1fc8b2e824f054c0108ac30b06049c0988aef177a065c63840a987fe02a20ccc0a9033202a40108ac3027e0fe45e4419783f208040cb80488333042457740a9965e008456180a9185a049c57740fb99fe2efa054c583004302a401082328153008407d840480430ffc6d18deb004202a46904197832e2dda07dc3f901f5016602c80c481f72cbc14781991786164c0cc8bc304662f141378b2f012209ac6f580fa846706645e180591afd066659782911b662bbc0cc8ba7025204ac6bf8a69177a0064119830b009106661488db315de066459742919bd62f1419e8b2f007e024407d828f9ae22bbc0ccc12b04c22ef207dca93178a2cbc0158ba701b203ec5d3819916ee09b415140918122023c5098d5314d109be137833284ef3784194426f867a0d045e18317177d09a621f80ac829f053c1c2426785e2013c60a4263959a3134322425b85be06fc15e8d3c84a30b2472d8c7717fd093e17f81da847b0d3c1a885b4840f0f7433041b382c60634343820682f333d4139407587c601d20afc4fb1b3e30120a7cc5919a5029e6f3887f029e13ec3fe8c050d1205e443c80c110ea029c6c48e4110f5029e3258631036622042d58569029e379c43f84fb02f2145c43c851f07520ecc29d869304fe08f421f836b09ea13a41d18217014e057a0d9c14f1bce21fc27d887907d2334c34a8ca5180a1ff20bcc86b02f221ec6f3887f059221e40b6887482f3053c0d9888108e221fc35983ed10d621e428f8dbf10ea2ffc344864b17fa0ea40bc41b390ea053c43c887707ca2d4434a8ca51bce06cc43f423d829e0a0c1a3886a829f21f46f3814f1102357c148887f10f221d4291822901e621aa0a7c8770a0a21ec43c85a5087e113c1df814e8473089428b8deb04ce029a0fdc2c5037e07ea073c0e71ced08ae10f82df057639ac17342298a06124c270409d8c26012a008c0110139039e00880e68433004423642118022183a02ec01100b9079600881e483ef00442cd41f1802208620f1c011052906de00882288343004429f419f8022) (ReplayFast.packedGroup 6 0x37c41c8845002e14ac4338bff0d1614c4316834910a20f9c064c863065e12841b2400f8192003c00588471bfe1a5465280170ca207f408c409f9a860bbc6ea811101fa04140c68218801f03240078851002e05b441c400f802e0b9404f83e309260f3c0b68c5d0aea05dc63e800f1095027e1f182e5002e25342af88190d7201c42918dff03320db434b86950d3a069c30186310c9631ac6528619106a033466d84fb03fa001c22e84610ce20f0404f80ed0376082c16780ca8377396c5fe8283087e0d14187830d1bc2055c0d181650b8e092207dc68f0d3a3032064c00d034e05d416c85ab024e03ec00b852f068e32bc1b583d7037603240b6881c8377030c0388253106903ee06f80fa831703b411740fb81f604660d3885481f716ac33487ff02ea0bc440f81c1107a0b6400b855f024e0d1c1b588470a3e096426c882f0ca238ac5ff40cb8cbe03ec693401783de005c0ed866d0572019a00bc0cb0596005c08c8844802f04640ed82c90596005c4054119819604641ec818a8233032c0ed82c90596046400688168233076c11380cb03de0b2c0dd8d4702ea046440283ef05c232220ddc0cb034e076c16581bb05e2219a0ddc1db0196062c1658bf905e220e20c5c1db0596003442840cb83b615b415c855f038603b410883df094a0d3411d88ff0d2a0ef463585731b5a0f041b5818b0376032c28b8c430912347211dc34d07be134c61383c08423069c165884107c6334c62e882a8387069c0ed82c905960ae46ea822d056a0ac4108802710161fec28d83df069a070a108c1db057203ee2b680c1009e03ea105c80f079e202207cc0f91bf107be0ed82b900ad076e0ed82bf059620a420782b9041615c4108881f1b120ea406081a7104a206c17284a503de1aa2108c3cf0185082e0ed82bf059620a420780f3104a207427d881b1c6e030a0f7c27f0b71076e15f80c305960afc06f881f057e0b2c40e83dd081e2fe40798d50839f0b8405341cb83a6072a02dc4fb00b506de39c8088835b06dc0d64143828628ec0a28a6a828705340a18af0836f100c11d41ad835a2b7c5258143169506b62e686288337128c6974161982e1a2c34486830bee180c61481611af5065e10586950586312c3328c0c8317135c2698c0082fb305c013417783160e84426817d12b605dc47d8363111e12dc24f8e1112a9062e1d0884d02fa256c0bb88fb096e062c1d0895119b61a0c614817711f605f44ad884d0f3e127c4aa803519e6009c1c4894a82fb16ac0be418b82ee23ec15f83a082fb19a4447817711f60e8415f80df12961adc49c4177801a256c0bb8e1f05ca0e84353818f12aa127c2908e1d109905de006895b035a223c0bb884d001a256c1d08d1d04fe0b2c10782e282ef223c006895b035a0e840138df1109902be28980ae82eb16ac0f7415d969e23ac5e84123856a048c0e6807c8233104c63882b6818f0b8406340cb85960b2440640c7980a0b2c1078cc881870c0406188f1018e057204ec0c311e2032c063830102320ed4393872b1152159c038852307d237fc34b86950d3a192c65286190af2069c476828317fa396c138873b050e0d141e881a302ae02720aec07102ba37fa063c1190ad60c0427d850311da031c454415d8d2a329460288188233030c478830111d2069c47683e3029e2062061c52f0b56069c47683011212239447480c30d1618b46928669014d030e1c28818815b03040db400b866a002c4688079120a0afc0618969044a03044a7851f015a258c66d86890c9605d40ae8965087e05ac2988dd31c9a34341d98434815b030c4b4800b11a2253c28f80c1066a13ec42c83850d12192c08c85170a2a30e40564119818625a419a800b11a221641c2868318521a2c2fb8079120a06fc21980c1057e05940b981e1033e01cc08e80ed0541030e2d9885902ee08341078899095e030c4b48119098e0a7c24c8963088205f208cc00b11a20cd403c8905057e008442c80c312d20e14344864b09f605dc1078899041a089421f817d12c638444b2851d0a6e14e41d4827f0616062c6e7821702320454585418b80163434468417d8016234419a8079120a0afc42c80c312d20e14344864b0d16195c27d8495044a105c20c832102ca030468682170752065a061c00b11a20cd442c8177041e226425782250a560a34258819b087e030a0bbc17712ca002c4688225066a05f44b4828d096210fc22980c38186258a0bec079120a002c4688517066a13ec1c2851d03f61a240b2864b02fa09fc60d853904d2258a0bec33509f601e448281fb02ca002c0c588d082ef002c468822500f2241419a817d12d20e14024868f0c32073c27d817703f5073e19a8079120a0afc00588d104fe0a2c18682db03e222620bec44f096101e642c8079113206f410783350596125400588d1059e0b841138293070a106c4b4400b90b2073c3418c290016272c4824161837e1254164824f0485002e0e7868b0bee01e444c8df70016258a03ccdd5059e234442c81cf0d1617dc6ea82cf11a2063c4b2800b066a258c0fa807912d1002e42c83350932002c4b483850d12192c0b0894f0a3e396c21f8de082c308dc6d88859066a25a41c2868f0c320a0c16481611c1222620b0c4e719d232ea005c859046e073c00581db02c236c444c852b045a0e4c6a1407990b2))) (q (q (ReplayFast.packedGroup 6 0x3e205ec0030202044405e80e8825f37ac051801f1afe02ea055c2dd039d003600680aa82330b1c17340ab815616ac1fc815a8207114402040ab9ca602ac081811d095a15a41f8832d0715040e05581031aa6048406085e4820716ac6f581eb0157040c72980df0b4604bc0ba8599095a15a408c851701561ac41c5411980c20462097c3f11ca5040e2d5841e802b0054081411f80fa047208cc5e5024900fe01f8af5158e04fc5e9403f807e051408c411b88062b5a08cc18315e9038625d826e802b038400a8a2b026e2aaa081c1030cc5044e6ff81768207095c31a40ff89f613fc1ce40f98bca03a6207862681cb0d2c1b040e1802a04e40a68a2281b3329402240d185721082067c4fb0a06009a066c38502f9032e1f183dd112503263368326817f0f7c31d40bb86ee1aaa037c1c500dd00560a58014816b0b3c07c40b18b12080a056c2ed020502762918524808f14ac0238274812708b4166406b83e601aa037c01b1c6101b628d852302ed01660ce81ca805f00bc089405786de350c1bc4051846e049a027c2bb014d00fe580813d15ad00d65e98a85028e2b5a002c0d105760272000c191000203940924001806a00040c88051190e001408d804f0c860bec02b89fc800b00fc01a8001000a005c17d82d305362b62028c03500020644028806d05f601644fe81d7081e092c582406d80a200d40c889ff162601640e98b070362092c14b4059800200d405a82dd05a5014601f80350002305403680511552051c2098a4480a3375401f800105f6021c028403f806a00040c880e1007e005c17d89fd13460164037829703622c1420781d71baa0b8417a406f8322038411c40598322000401f82fb009200d44d1854080af075c582404f836219ea01fc191006a2c4c01089a90a8200844ff89a901c2084c13284df0a2e2c340748297165a01646e981b1164e2c1c21581d3016a0b4201ac00103220bf4181812b02622b946b88ab6805314c421b4001806a00fc1848021009e064409280e501d22eec00083fd176900060d18bb7142200a44f2809501b20d140008bb3070e0dfc1fb8bb901fe151c55f403f82ea00d45c38049002e013c0c8840f055e015c33e803f05ce0d3c1f183f7171d013e1198190806b06445008b15164a00d41468b3d0a9a2cec0d1854f166a14cc04981d51662005c1a0840f06460abc33e8b09047e2a240278deb1555013e01480cf18ad00d60928b151402075400b819101ca030414b840f035637541598b0f03ce0bd2007c035009e003c01380638176030424c84af02e205cc021812f017e13bc031806f0239010e0ac80e6801f00d4056837b002e010c48882370a06087c6c186890c0602c4007816502c2219a007cde108aa067c00485e518e6003a058c0b1048e059405dc4bf1bc100d61bd8017008624443f9896f19b602ec013803510cd02ee1bd896f015a010c488800905ba14040df80c1002e336c3418c290d1617dc32b85e31bca03b410e8233042e059420e81e1064201cc2e58d0c815b0dec2498930809f010c2b088a506f6005c4888009036a125414e8d310c2e009c18680c104fe013c03cc1650a29013e24a801703f61a9426785c10be1010e1bd8043002e30844b4817702da24c2021c3f306f601e400b8d1d1a460654167827f06e6013c07e8dd51a5a010c0da82d9015a337c4b7407986f6005c20880c9114a00242948683192a350c08080bb00f103261bd8411002e251c0048645190a14a205dc37b12622df40bb40a587be2d42022c3850011003e16286328013003c1da801701920b9405a815704f2002405d86970d2a1a743258ca50c320294186851b17fe20ac35a86b9008902ee17281851bfe20ea052c017014a15dc24981a7106902960078503014a213439b880c814b132426680c905ca02940d3818c814b003c05a8017019209e41728c0d0d2e18c40998d8907520ec41928c070199011625284fb0d5214e43488bff0346029432483d08013003c06480b504f205540ab82e5076a005c00482850506350434a8ca517fe35141e886491056202435a86b90712171412f883280130324172800909d21464022884d107601c41d884a50452348c4064045802e0324172800f016a09e400485190b1e1a5465286970c6209fc2958835031a124c68e8d890aee03341d484cd064a06a2004c00f019209e41b88009001e0324172856b0176015c0808045054e11cc285884d0a46063205dc0c905ca049c2d98825032e009a004c00f01920b9400b835900120f3413c80ed180e1cdc41240b5801e0dc4064800f04f2069c06582e501be005c08c80b501da301c066882502f61a0a05ac56b079a0f24243847d06aa0d4c00480b50bca049c23983fb0a262c9408f812105ee02ec6a981b303c50466064800f04f2069c06582e5002e040402282ef0902093427c85130cce1a52065c0c905ca003c00b851904f2163c34e8619061e032c295858f0d2a329400b8119019a04cc0c682830b4d0636420883503a2009a08cc197031a0464013418d802e2ffc404811984623622066c81917fe2092065c5190b1e1a5465280ed0202301c40c8bff0a562092064c00f01be03240d388668193032c00780df108a20e41a4885107ce005c5ff868b0d1218b432580c90a3e0f9c1c488171cb610fc6e9827b06560ba440240cb801e) (ReplayFast.packedGroup 6 0x3b468c80bf076d010e060851708020e3464e80f31ca204140218c3c804700342d9806d008a0f6c2c7869d0c321a5463580c1059e347405c825504fe01340a9840100860fec18783131a1a065461e806103aa083c0118587142a38841f6404d859e00341ed8c1f01da36b41a58004808b00342d9806d0772129c55c86990bfa182404283ae8077004416b801b06da004400685b300da0f6c00382e50b1e1a5c318803b0d2a303c6358517008a15b41678d1d000a0d2c6d680ed009a1224693404586da003402d833f05ea01e433740078036004400685b300da042c70f8067008a0b5c1698341074e0cfc1b683db1a821a5c34a806318d6001c20384fd0ce201e61118221040e0eec1a5823d0c8e0f52033c0110131011670f801b002200342d98045073e0a944a6404580c6387c00d8011001a16cc03680c1007e1a6434b86950cae192c607839103ca124427e82a30c9a106413f807880370044006801b07060b9c19d825b0009006e008800d1c3e0b9c1e1826306750046008801b07c616cc0368dfd18ba001200dc01100ce16cc007801b01860112033c0af00cd0046112800b0b6602c41728017015e002424a80a91c3e01ec44a820f0c1606f4149815319b625840608e51016a0042054c00b0b660b9405480b28163002400580b1029d02f63418bf50162334a057c0bd00360ae416780af0b66003c27d852901871a0c64a80c318520e42061c0fb16fa001205ec0af057202f42d98177013e001205ec51b015e00241c2868317ea37f2057c00900160b3c2d980af12020b7c14e80b38d2a044a057c00900160b3c15c84fb0a521a0c5fa8c291bfe23dc08880b2813f0db41ed809e81330b94006406f801a163c6a085230741015e252849f127d009629880ae801b037c064800d01ba031c04c81bf006a34d4061401182e20682006c1a7019200d4063800d0212124420380c301be0a6418e80e700ae12bc0c782ef038e03f4701826701a9003624c8035001a12bc27382ef1a86387c675806f01fa0042006c00d01820b3c2d780b900f6010c0b880b50049003601a800d01ce031c00284970232032407480c3017a0a0c00e831d13be299c4e74015802a07dc096411787ae0f8c00183828133005c08b400d801a026201fc00d007d006e006801a819700340654057801a015a007c00d001d002e006800a823300341cc409d801a027208bc00d07e904460068202821700341f24109801a0f2a07dc00d11f903e6006895681ef003446440f3801a0bda075c00d10e503a6006837a81cf00341bc40df801a0dd206ec00d06dd0356006835c819300341ab40c7801a0d3a061c00d066902f600683328177003446e40ad801a254a054c855053a2402051c2810375028608681f90c79027e1e78d3f18a2234a04cc34f041e0de2046c39d129a0c9a018c589006101c612084cf0491016e00482d280630f5c0018398800b00c4002800d06a100c601880c3001a005c002808d059e089c03880f31ca2222470689311072059402d408d801a001445c85030062030c0d3893110720a0c06388891a86063c496851d03ea057c49483a90a26027c1c681111ba901c60188e1f018500c60d3800d000a20e40068005126213ec00b81bf0a521a0c61485ff006a249a002c071013200c400281a71c3e102c046409983920b940028009029e02640d388848133005c07d85bf0bf212542538d2f041e06f46f886a503da182434a81df1ba232942e78cdb0bce2772046c005019e001400b8529001100c60e480c3000a0bac00b80fb178e323434a829d00110016046807107d200c429185b301320bfc668844f096200140544099811a00c4061807107d2148c24f80f3060e03dc148818b0621023603883e90062030c1d28cd3006a1a541888c0f07220be2018c07107d20b94046830705f20b1c01880710a46069c1438283074900c617c82e500e208341078315031e00c417f817f084e0c5a046ce1f062a0be410780711c3e0c54056869d0c321a5463586990bfa17dc25382e507d20be43048e1f062a06f4099831106da0b3c11680c11a3a394413f81650626054c094812503ba0f02044c2c7033604a43044087802e0464064407b81fa07346f7407784ee039c194403f8732334a009c3f90025007600683ee8027056401a800d07fe01040c9801d022e043408a838b040633fc5ef8a1b16022a645ed84eb0132035419e85db00f60df400981b71509007601a800d0042007400b8398803b0564020819307fe021c2b6808d1bd6042401f813b03fe01dc04482b50932007419482f2811b0ffc5ef8c9d07162a640918cff0056042c0508c2d17b6286c08d8a85011a0372043c159024e030411283ff0082348c68681b906e60c6c021827680fb033c2bb4029830210fc0144035806a000c1f88d88806b00d40808dc7006a04040018355010e33a403e83f9051207aa043c3f7000500d600183f7024d006e004834e8007308406f80030146006c044801f02b2368c0438041030e0bdc01a4087800610040018dbf021202ea01ac03502a229bc0a48ac6800704bc05e80a30036021c00a8003020203a420285ab05ed03a605e80a30036021c09783fd0a1902f61ca80bd025e03a205ec0a3025e02f40b1816f008102f6051801b011202f407c83b3046603aa07cc0a300360224074c0030202)) (q (ReplayFast.packedGroup 6 0x5c0678bff00121a2c011800b01d600dc05d816b033e01141eb8001000e00d40058bf301ed001e0038d2306e6030464e8d0d001e01040dc8076800f0fc4007804107fe030401a8007022208942aa823317ad003e1d98001002a069c013800f002e001401a8bff0d062fd400c851b003638bc45e401b8002005c5ff868317ea029404f88ba8033000400a81a7004e003c00b800517fe1a2c315803500160d7c069400f801e00d4008400f82b200d4007401582b23624003800f803a1012001c14f001100060008017034e08dc00082b9081e375404c800d01a2021c16383e3074e350434c862d0055000611b8003024e00042b680510006008400782370002069c00c80550b22004c00a84b9097a36a415682731b86047200ac56d0552120a007c2370002069c00c80550b2215b4001800f08ee121c23e85d300d2366c02080051b5237840c9816b063207640108013005e170c14a80d700360a0c00a401b845a05e415b40158cfe09ac2b682ab066e2c0c08e80b70686315c3504001801e000c71f858d00060014000804900360f3c00a401b803200140d3800d07d604641728c930d321a5c34a869d0c5a180c3258c6b0c3200ac107801b070100660018237024e0bbc6a18039006a30b400e82c0800700d40008011000600560d38009182e1a0c5fa80b10226002a001c3cf0009000600c8003001e007c130826504ba011c0198479090a11fc73b806b07ee100c01a812d002a00c401680008067000c00f826504c20064656808b00a600ec60a804f006500ee001801f04c200641328cad04ba08dc2f2808b01260adc02180318bb217d42f680a0803f000c6f58019007600c400f8209185a350a01dc03b006300c4223403b8116006401d803d055600fc1fc83f70bf500fe04581ac807b006401d822d011603bc01e804b007e17d40a1814d021a292a025c08b07f2010e1fb815c807f022c2ec810d0806181a01ec01d02222f3a01dc08b015603cc5c68ba9061618f459b814307f22f3a019cc150065007e11b85e48033000c11b803b0032007c08a85e50072086c0d784030d45007e00180190076056411b803d0402186c00f80c4807b37ac00140398bd63752019c0ab01e62eda00cc019001e000c0d3803b046e00fc021804b1a8600f458f8b4d168a2b7c52581a501b614d40a08039166e09b471080330d0a020c040888a807b0064001800f046e00fc021804b0ada00ec0268a5f14fe28ec53b8c41034a14d40958a6b04da388452a8033007a1a1432a8051897a12e42ad404d8006003c01c81350252023c5748afd15e22bdc0d280db0a6a0d141368e210066315a025c5e5081e299457681291651010e00c8045008608dc2628126808b131420240438202007201fcc2d000600fc11b8d430bca354c090403f80be31c41444019800635fc00c80e319ea37ac08f403b846e069c70740038076000c1fc8106800700ec0018429080604445f0403b811630b401d8d4300a100ee1fb8403185a16b2018c403012d00b62b6830480570b541738d2505e900a60e38e44801f00d4007843f0052003408c83af094a0a3c0154029801e00a4015c1a702ed00a6007802b005a00a2015c43f00560602016c017001e10fc01680ad082e0c84069402d887e113407c851d04a20012014c05d020602b40fa80f8801f08dc0078035003a044401484c3080a15445eb4029806a044400e8005001e08dc0ac81671b7a040c5d78339013a0a0c5ed8029078e0e8a014c50309262fcc00b800b00ae3692007c5b3046e001401a80110a0600a401a8011000a16cc21f800f0a3e0942014c4931caa00a2015c0d90cf100a6005866d081601f2011c0110b66001c05e80cc8023001c008802300520c9c002834b001a146c17283e31bfa1a6434a8c6b004a0efc6a180ed1b5a0cc2012c323092e0d2c0068c03006e101c18f8025046900a601180050022003401582e706960b5c1ed836d0052350c31f803e8053008c006802b05ce0b9417a82d7001a0f6c6a086970c961a6431682d5001a0f84206832b05a212ac014402b801a004401182e5058e0a0c28d8005007e00c434b86950d3a0a1c301864b18d61864106801b01c2082200dc00d0302146c5fe8345058e0a0c00d873b02aa0b941438215012a137427f83b907860f141b6834b19720f042ed80f100ca028c03881690579008e0028011000e16cc1c78027074e0d2c00685b305ca0f8c03786990d2a17f463581771b5a03b46a18381094e022200dc02b005a01c2008c00d000e16cc0088383073a0e7c07f801b05ca045c0028283001a146c1438dfd0d2e192c0c081a307360e5c39d815702aa2ff41a28cb90bb6012c2f7869d0c321a5463586030d3218ac1a583ab1b5a03d407884eb014601c40f2841500b2123c072401b800e103a008c007081e0034003808d001a0b7c15d821f0022146c27f81e9021e0a0c6cc84650456180430a8677048a0c340c0809b012a06741a2857f129a0f4a008c5b3071e003415d894c800f006c008800d0b6601b400382e5007601141ed858f0d2a303c0118043057201340a9819b0722029a026c0430572008c022800d0b6601b41ed858f0d2a303c63586990bee0304002834b092e36b4076811d00e60134107869a809b003467980a68087008c00685b300da01141ed858f0d2a303c1b68043183e) (q (ReplayFast.packedGroup 3 0xb941078b550c5e0efc18f807f031200a2001c005000200d40d380030016001c00b8014800700040038035004e01d40014009801200040098017000a001c01a800b002b05b407b40098002004c00b800700120ec4013800517fe1a0c5fa800f03e200d4172868d0006032c43640138002001400380090762009c00781f1006a003419383bf0a360b9455c80250d3100260008007001e069c2c88027006a00140f880090026049c20284c3097212f46cd856d07ae02442ad8de106ce081413e840706b600540068323077e146c20440158002001c0138035079e000c00540098002003c0f88005000e069c01380350022) (ReplayFast.packedGroup 1 0x40038003066200140008035000e000c193800d07b60d2c00481a700220124013851b001e01040938323075a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18910 : (runProg 6 (evenMask 217) (s18910,get4 s18910 0) p18910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h86 h91 h96 h104 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18910 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5067 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1172,Z6784,Z1172,Z1172⟩,(R u112 Z2499 112),Z3563⟩,⟨⟨(R u15 Z289 15),Z5234,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u32 Z1406 32),(R (R Z7033 u64 64) u110 110),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u117 Z2747 117),Z3868⟩,⟨⟨(R u78 Z635 78),Z5563,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1612 32),(R Z7396 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u57 Z2951 57),(R Z4266 u102 102)⟩,⟨⟨(R Z938 u27 27),Z6070,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z2176 106),Z7634,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3206,(R Z4541 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5109 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1253 57),Z6901,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2607,Z3637⟩,⟨⟨(R u65 Z415 65),Z5306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1471,Z7185,Z1471,Z1471⟩,(R u53 Z2818 53),Z3907⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5678 u102 102) u107 107),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1712,Z7441,Z1712,Z1712⟩,(R u57 Z3010 57),Z4306⟩,⟨⟨(R u4 Z987 4),Z6302,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2207,Z7688,Z2207,Z2207⟩,Z3263,(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5145 u86 86) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1309,Z6934,Z1309,Z1309⟩,Z2668,Z3738⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z5371 u103 103),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1505,Z7254,Z1505,Z1505⟩,(R u120 Z2903 120),(R Z4158 u86 86)⟩,⟨⟨(R u15 Z719 15),(R Z5730 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1833 4),Z7471,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3085,Z4413⟩,⟨⟨(R u53 Z1038 53),Z6418,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2321,Z7751,Z2321,Z2321⟩,Z3341,Z4646⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5185 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1373 91),Z6989,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u53 Z2724 53),Z3797⟩,⟨⟨(R u68 Z580 68),Z5416,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z7304,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R u121 Z2932 121),Z4190⟩,⟨⟨(R u65 Z845 65),Z5825,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1947 u40 40),(R Z7521 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4490 u102 102)⟩,⟨⟨Z1101,Z6526,Z1101,Z1101⟩,⟨(R u15 Z2416 15),(R (R Z7850 u64 64) u110 110),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3424,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5076 u86 86) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1179,(R Z6805 u64 64),Z1179,Z1179⟩,(R u57 (R u53 Z2518 53) 57),Z3591⟩,⟨⟨(R (R (R Z329 u72 72) u79 79) u103 103),(R Z5257 u102 102),(R (R (R Z329 u72 72) u79 79) u103 103),(R (R (R Z329 u72 72) u79 79) u103 103)⟩,⟨(R u91 Z1422 91),Z7073,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u117 Z2752 117),Z3876⟩,⟨⟨(R u78 Z679 78),Z5578,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1620 32),Z7402,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u121 Z2974 121),(R Z4280 u107 107)⟩,⟨⟨Z950,Z6138,Z950,Z950⟩,⟨(R (R u106 Z2183 106) u110 110),Z7649,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3211,(R Z4546 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5114 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1270 121),Z6907,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2611,Z3674⟩,⟨⟨(R u65 Z428 65),(R Z5328 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,Z7192,Z1475,Z1475⟩,(R u53 Z2822 53),Z3942⟩,⟨⟨(R u15 Z707 15),(R Z5697 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7449 u110 110),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u121 Z3027 121),(R Z4374 u102 102)⟩,⟨⟨(R u68 Z1002 68),Z6312,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2242,(R Z7701 u110 110),Z2242,Z2242⟩,(R u112 Z3296 112),(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5159 u86 86) u107 107),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1314,Z6941,Z1314,Z1314⟩,Z2681,Z3745⟩,⟨⟨(R u4 Z548 4),(R Z5389 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1513 32),Z7275,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u57 Z2914 57),(R Z4168 u86 86)⟩,⟨⟨(R u15 Z723 15),(R Z5752 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 Z1874 53),(R Z7482 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3093,Z4417⟩,⟨⟨(R u117 Z1065 117),Z6454,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2344 u110 110),(R Z7767 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3357,Z4682⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5192 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1379 91),(R Z7000 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u53 Z2729 53),Z3809⟩,⟨⟨(R u68 Z592 68),(R Z5524 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R Z7349 u110 110),Z1568,Z1568⟩,(R u121 Z2937 121),Z4222⟩,⟨⟨Z882,Z5836,Z882,Z882⟩,⟨Z2003,Z7543,Z2003,Z2003⟩,(R u121 (R u117 Z3142 117) 121),(R Z4502 u102 102)⟩,⟨⟨Z1137,(R Z6566 u64 64),Z1137,Z1137⟩,(R u15 Z2420 15),Z3493,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5082 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1187 32),Z6839,(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3596⟩,⟨⟨(R u4 Z345 4),(R Z5283 u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1430 91),(R Z7133 u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u53 Z2760 53),Z3880⟩,⟨⟨(R u78 Z684 78),Z5585,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z7423,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u121 (R u106 Z2978 106) 121),Z4291⟩,⟨⟨Z966,Z6226,Z966,Z966⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7659 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R Z3235 u64 64),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5132 u86 86) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6914,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2649,Z3719⟩,⟨⟨Z440,(R (R Z5354 u102 102) u107 107),Z440,Z440⟩,⟨Z1496,Z7199,Z1496,Z1496⟩,(R u117 Z2843 117),(R Z4126 u86 86)⟩,⟨⟨(R u15 Z711 15),(R Z5706 u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1789,Z7453,Z1789,Z1789⟩,(R u121 (R u91 Z3040 91) 121),(R Z4388 u107 107)⟩,⟨⟨(R u68 Z1010 68),Z6342,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z7732 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R u120 (R u112 Z3304 112) 120),Z4629⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5164 u86 86) u107 107),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1331,(R Z6945 u64 64),Z1331,Z1331⟩,(R u120 Z2699 120),Z3775⟩,⟨⟨(R u4 Z557 4),Z5396,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,(R Z7287 u110 110),Z1533,Z1533⟩,(R u57 Z2920 57),(R Z4178 u86 86)⟩,⟨⟨(R u15 Z729 15),(R Z5804 u107 107),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u53 Z1891 53),Z7486,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z3098,(R (R Z4470 u102 102) u103 103)⟩,⟨⟨Z1087,Z6486,Z1087,Z1087⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R Z7793 u64 64) u110 110),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3376,Z4689⟩⟩,⟨⟨⟨Z225,Z5206,Z225,Z225⟩,⟨(R u91 Z1387 91),(R Z7015 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u117 Z2737 117),Z3837⟩,⟨⟨(R u15 Z612 15),(R Z5531 u102 102),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u91 Z1592 91),(R Z7366 u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2942 121),Z4234⟩,⟨⟨Z899,Z5862,Z899,Z899⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7574 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3177,(R Z4510 u102 102)⟩,⟨⟨Z1157,(R Z6650 u64 64),Z1157,Z1157⟩,(R u112 (R u104 Z2485 104) 112),Z3527,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5103 u86 86) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 Z1215 120),(R Z6877 u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2582,Z3619⟩,⟨⟨(R u1 Z392 1),Z5291,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z7171 u64 64),Z1447,Z1447⟩,(R u120 (R u117 Z2780 117) 120),Z3884⟩,⟨⟨(R u78 Z695 78),(R (R Z5672 u102 102) u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R Z7433 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2999,Z4301⟩,⟨⟨(R u4 Z978 4),Z6246,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2196,(R Z7681 u64 64),Z2196,Z2196⟩,Z3256,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5137 u86 86) u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1299,Z6923,Z1299,Z1299⟩,Z2661,Z3729⟩,⟨⟨(R u78 Z472 78),(R Z5362 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1500,Z7229,Z1500,Z1500⟩,(R u120 (R u104 Z2895 104) 120),(R (R Z4143 u86 86) u102 102)⟩,⟨⟨(R u15 Z715 15),(R (R Z5722 u103 103) u107 107),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z7458,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R Z3074 u64 64),Z4402⟩,⟨⟨(R u68 Z1016 68),Z6362,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2316,Z7738,Z2316,Z2316⟩,Z3331,Z4638⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5171 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1339,Z6973,Z1339,Z1339⟩,(R Z2716 u100 100),Z3786⟩,⟨⟨(R u4 Z564 4),Z5409,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,Z7295,Z1553,Z1553⟩,(R u57 Z2927 57),(R Z4184 u86 86)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5814 u107 107),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1931,Z7502,Z1931,Z1931⟩,Z3102,(R (R Z4480 u102 102) u107 107)⟩,⟨⟨Z1095,Z6494,Z1095,Z1095⟩,⟨Z2412,(R (R Z7829 u64 64) u110 110),Z2412,Z2412⟩,Z3415,Z4697⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z5226 u107 107),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u91 Z1391 91),Z7028,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u117 Z2741 117),Z3859⟩,⟨⟨(R u78 Z631 78),(R Z5554 u107 107),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1607 32),(R Z7391 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2946,Z4247⟩,⟨⟨Z914,Z5872,Z914,Z914⟩,⟨(R u121 Z2128 121),(R Z7601 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3181 u64 64),(R Z4524 u103 103)⟩,⟨⟨Z1163,(R Z6730 u64 64),Z1163,Z1163⟩,(R u112 (R u104 Z2489 104) 112),Z3534,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5071 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1175,(R Z6792 u64 64),Z1175,Z1175⟩,(R u112 (R u104 Z2500 104) 112),Z3566⟩,⟨⟨(R u15 Z290 15),(R (R Z5249 u102 102) u107 107),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1407 32),Z7034,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u117 Z2748 117),Z3873⟩,⟨⟨Z644,Z5564,Z644,Z644⟩,⟨(R u32 Z1614 32),(R Z7397 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2953 57),(R Z4270 u103 103)⟩,⟨⟨(R Z941 u27 27),(R Z6098 u64 64),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z2177 106),Z7640,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3207 u110 110),(R Z4542 u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5110 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1254 57),Z6902,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2608,Z3641⟩,⟨⟨(R u65 Z418 65),Z5310,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,(R Z7187 u64 64),Z1472,Z1472⟩,(R u53 Z2819 53),Z3910⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5679 u102 102) u107 107),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1734 u42 42),(R Z7443 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z3011 57),Z4310⟩,⟨⟨(R u4 Z989 4),Z6304,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2210,(R Z7693 u110 110),Z2210,Z2210⟩,(R u120 Z3292 120),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5146 u86 86) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1310,Z6935,Z1310,Z1310⟩,Z2674,Z3739⟩,⟨⟨(R Z517 u27 27),(R Z5382 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1507,(R Z7256 u64 64),Z1507,Z1507⟩,(R u120 (R u104 Z2904 104) 120),(R Z4165 u86 86)⟩,⟨⟨(R u15 Z720 15),(R Z5731 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1834 4),(R Z7473 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3087,Z4414⟩,⟨⟨(R u53 Z1041 53),Z6430,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2334,(R Z7753 u64 64),Z2334,Z2334⟩,Z3352,Z4648⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5186 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1374 91),(R Z6991 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u53 Z2725 53),Z3801⟩,⟨⟨(R u68 Z581 68),Z5417,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1562 32),(R Z7306 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 Z2933 121),Z4198⟩,⟨⟨Z859,Z5827,Z859,Z859⟩,⟨Z1949,Z7522,Z1949,Z1949⟩,(R u57 (R u53 Z3122 53) 57),(R Z4493 u102 102)⟩,⟨⟨Z1129,(R Z6530 u64 64),Z1129,Z1129⟩,⟨(R u15 Z2417 15),(R (R Z7851 u64 64) u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3462,Z4705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5077 u86 86) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,Z6820,Z1181,Z1181⟩,(R u121 (R u117 Z2538 117) 121),Z3593⟩,⟨⟨(R (R (R Z332 u72 72) u79 79) u103 103),(R Z5265 u103 103),(R (R (R Z332 u72 72) u79 79) u103 103),(R (R (R Z332 u72 72) u79 79) u103 103)⟩,⟨(R u91 Z1423 91),(R Z7091 u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2753,Z3877⟩,⟨⟨(R u78 Z680 78),Z5579,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1623 32),(R Z7410 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u121 (R u106 Z2975 106) 121),Z4281⟩,⟨⟨(R u91 Z952 91),Z6162,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7651 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R Z3232 u64 64),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5127 u86 86) u102 102) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1271 121),Z6908,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2623,Z3675⟩,⟨⟨(R u65 Z430 65),Z5335,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,Z7193,Z1476,Z1476⟩,(R u120 (R u117 Z2833 117) 120),Z3954⟩,⟨⟨(R u15 Z708 15),(R Z5700 u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1765,Z7450,Z1765,Z1765⟩,(R u121 (R u91 Z3029 91) 121),(R Z4375 u102 102)⟩,⟨⟨(R u68 Z1004 68),Z6314,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7711 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u120 (R u112 Z3298 112) 120),(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5160 u86 86) u107 107),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1325,(R Z6942 u110 110),Z1325,Z1325⟩,(R Z2689 u56 56),Z3749⟩,⟨⟨(R u4 Z551 4),Z5391,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1515 32),(R Z7277 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u57 Z2916 57),(R Z4169 u86 86)⟩,⟨⟨(R u15 Z724 15),(R Z5793 u107 107),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u53 Z1879 53),(R Z7483 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3094,Z4418⟩,⟨⟨(R u117 Z1067 117),Z6458,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2345 u110 110),Z7779,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3359,Z4683⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5194,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1381 91),(R Z7005 u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u53 Z2732 53),Z3823⟩,⟨⟨Z595,(R Z5527 u102 102),Z595,Z595⟩,⟨(R u15 Z1569 15),Z7353,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u121 Z2938 121),Z4224⟩,⟨⟨Z885,Z5837,Z885,Z885⟩,⟨Z2083,Z7549,Z2083,Z2083⟩,(R u121 (R u117 Z3148 117) 121),(R Z4506 u102 102)⟩,⟨⟨Z1146,(R Z6598 u64 64),Z1146,Z1146⟩,(R u15 Z2421 15),Z3495,Z4721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5085 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1190 32),(R Z6847 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2560,Z3613⟩,⟨⟨(R u4 Z346 4),(R Z5284 u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1435,(R Z7136 u64 64),Z1435,Z1435⟩,(R u53 Z2761 53),Z3881⟩,⟨⟨(R u78 Z686 78),Z5586,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z7424,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u121 (R u106 Z2980 106) 121),Z4293⟩,⟨⟨Z970,(R Z6229 u64 64),Z970,Z970⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7663 u110 110),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3237,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5133 u86 86) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1279 121),Z6915,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2658,Z3722⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5357 u102 102),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1497,Z7200,Z1497,Z1497⟩,(R u117 Z2845 117),(R Z4134 u86 86)⟩,⟨⟨(R u15 Z712 15),(R Z5707 u102 102),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z7454,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,Z3052,Z4390⟩,⟨⟨(R u68 Z1012 68),(R Z6346 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7733,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R u120 (R u112 Z3307 112) 120),Z4630⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5166 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1336,(R Z6958 u64 64),Z1336,Z1336⟩,(R u120 Z2703 120),Z3776⟩,⟨⟨(R u4 Z560 4),Z5405,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1536 78),(R (R Z7289 u64 64) u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u57 Z2921 57),(R Z4181 u86 86)⟩,⟨⟨Z758,(R Z5806 u107 107),Z758,Z758⟩,⟨(R u117 Z1914 117),(R Z7487 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3099,(R (R Z4472 u102 102) u103 103)⟩,⟨⟨Z1088,(R Z6489 u64 64),Z1088,Z1088⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z7795 u64 64),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,Z3378,Z4690⟩⟩,⟨⟨⟨Z228,Z5207,Z228,Z228⟩,⟨(R u91 Z1388 91),Z7019,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u117 Z2738 117),Z3841⟩,⟨⟨(R u15 Z613 15),(R Z5537 u103 103),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1594,Z7367,Z1594,Z1594⟩,(R u121 Z2943 121),Z4242⟩,⟨⟨Z905,Z5866,Z905,Z905⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7577 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3178,(R Z4512 u102 102)⟩,⟨⟨Z1158,(R Z6706 u64 64),Z1158,Z1158⟩,(R u112 Z2486 112),Z3528,Z4727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5104 u86 86) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1229 u72 72) u86 86) u96 96),(R Z6882 u64 64),(R (R (R Z1229 u72 72) u86 86) u96 96),(R (R (R Z1229 u72 72) u86 86) u96 96)⟩,Z2583,Z3620⟩,⟨⟨(R u1 Z396 1),Z5301,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1450,Z7173,Z1450,Z1450⟩,(R u120 (R u117 Z2781 117) 120),Z3885⟩,⟨⟨(R u78 Z699 78),(R (R Z5674 u102 102) u107 107),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1694 65),Z7434,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3000 57),Z4302⟩,⟨⟨(R u4 Z980 4),Z6262,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2197,(R (R Z7684 u64 64) u110 110),Z2197,Z2197⟩,Z3258,(R Z4609 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5139 u86 86) u103 103) u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1300,(R Z6928 u110 110),Z1300,Z1300⟩,Z2663,Z3732⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z5364 u103 103) u107 107),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u32 Z1501 32),(R Z7237 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u120 (R u104 Z2899 104) 120),(R (R Z4146 u86 86) u103 103)⟩,⟨⟨(R u15 Z716 15),(R (R Z5723 u103 103) u107 107),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1822 4),Z7459,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z3075 u64 64),Z4404⟩,⟨⟨Z1023,(R Z6386 u110 110),Z1023,Z1023⟩,⟨Z2318,Z7739,Z2318,Z2318⟩,Z3335,Z4642⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5178 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1368 91),(R Z6978 u110 110),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u53 Z2721 53),Z3787⟩,⟨⟨(R u4 Z566 4),Z5410,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1555 32),Z7297,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u57 Z2928 57),(R Z4185 u86 86)⟩,⟨⟨Z811,(R Z5815 u107 107),Z811,Z811⟩,⟨Z1933,Z7503,Z1933,Z1933⟩,Z3103,(R Z4481 u102 102)⟩,⟨⟨Z1098,Z6498,Z1098,Z1098⟩,⟨Z2413,(R Z7831 u64 64),Z2413,Z2413⟩,Z3417,Z4698⟩⟩,⟨⟨⟨(R Z254 u14 14),Z5227,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u91 Z1392 91),(R Z7030 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u117 Z2742 117),Z3860⟩,⟨⟨(R u78 Z632 78),(R Z5556 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1608 32),(R Z7392 u110 110),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u57 Z2947 57),Z4250⟩,⟨⟨(R Z915 u86 86),Z5966,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z2164 106),(R Z7611 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3182 u64 64),(R Z4530 u103 103)⟩,⟨⟨Z1164,Z6734,Z1164,Z1164⟩,(R u112 Z2490 112),Z3536,(R Z5057 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5072 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1177,Z6797,Z1177,Z1177⟩,(R u112 (R Z2503 u110 110) 112),Z3568⟩,⟨⟨(R u15 Z301 15),(R Z5255 u102 102),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1412 32),(R Z7035 u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u117 Z2750 117),Z3874⟩,⟨⟨Z645,Z5565,Z645,Z645⟩,⟨(R u32 Z1617 32),Z7399,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u57 Z2955 57),(R Z4277 u107 107)⟩,⟨⟨(R Z943 u27 27),(R Z6100 u64 64),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u106 Z2178 106),(R Z7642 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3208 u110 110),(R Z4544 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5112 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6905,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2609,Z3642⟩,⟨⟨(R u65 Z424 65),Z5311,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1473,Z7190,Z1473,Z1473⟩,(R u53 Z2820 53),(R Z3926 u102 102)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5685 u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1736 u42 42),Z7444,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z3013 57),Z4312⟩,⟨⟨(R u4 Z990 4),Z6306,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2212,Z7694,Z2212,Z2212⟩,(R u112 Z3293 112),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5147 u86 86) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1311,Z6936,Z1311,Z1311⟩,Z2675,Z3741⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z5387 u107 107),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1509,Z7262,Z1509,Z1509⟩,(R u120 (R u104 Z2905 104) 120),(R Z4166 u86 86)⟩,⟨⟨(R u15 Z721 15),(R Z5750 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1838 4),(R Z7479 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3088,Z4415⟩,⟨⟨(R u117 Z1062 117),(R Z6446 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2336,(R Z7762 u64 64),Z2336,Z2336⟩,Z3353,Z4673⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5190 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1375 91),(R Z6997 u110 110),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u53 Z2726 53),Z3803⟩,⟨⟨(R u68 Z586 68),(R (R Z5521 u102 102) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z7333,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u121 Z2934 121),(R Z4206 u102 102)⟩,⟨⟨Z864,Z5831,Z864,Z864⟩,⟨(R Z1998 u40 40),(R Z7527 u110 110),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4496 u102 102)⟩,⟨⟨Z1134,Z6536,Z1134,Z1134⟩,Z2418,Z3465,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5079 u86 86) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R Z6828 u64 64),Z1182,Z1182⟩,(R u121 (R u117 Z2544 117) 121),Z3594⟩,⟨⟨(R u4 Z335 4),(R Z5266 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1424 91),(R Z7117 u64 64),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u53 Z2758 53),Z3878⟩,⟨⟨(R u78 Z681 78),Z5580,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z7413,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u121 Z2976 121),Z4282⟩,⟨⟨(R u91 Z954 91),(R Z6166 u64 64),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7656 u110 110),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R Z3233 u64 64),(R Z4549 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5129 u86 86) u102 102) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6912,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2634,Z3684⟩,⟨⟨(R u65 Z431 65),Z5337,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,Z7197,Z1481,Z1481⟩,(R u120 (R u117 Z2834 117) 120),Z3970⟩,⟨⟨(R u15 Z709 15),(R Z5701 u102 102),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1771,Z7451,Z1771,Z1771⟩,(R u121 Z3036 121),(R Z4380 u103 103)⟩,⟨⟨(R u68 Z1006 68),Z6318,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2266 u42 42),(R (R Z7729 u64 64) u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u120 Z3301 120),Z4625⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5162 u86 86) u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1326,Z6943,Z1326,Z1326⟩,(R u120 Z2693 120),Z3756⟩,⟨⟨(R u4 Z554 4),Z5394,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1518,Z7284,Z1518,Z1518⟩,(R u57 Z2917 57),(R Z4170 u86 86)⟩,⟨⟨(R u15 Z725 15),(R Z5794 u107 107),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u53 Z1885 53),(R Z7484 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3096,Z4420⟩,⟨⟨(R u117 Z1069 117),(R Z6478 u110 110),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2346 u110 110),Z7788,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3373,Z4685⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5200,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1384 91),Z7006,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u53 Z2735 53),Z3830⟩,⟨⟨Z599,(R Z5529 u102 102),Z599,Z599⟩,⟨(R u15 Z1573 15),(R Z7358 u110 110),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u121 Z2939 121),Z4230⟩,⟨⟨Z888,Z5856,Z888,Z888⟩,⟨(R u57 Z2095 57),(R Z7561 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4508 u102 102)⟩,⟨⟨Z1151,Z6618,Z1151,Z1151⟩,(R u112 Z2430 112),Z3500,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5086 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1193 32),Z6866,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2576,Z3614⟩,⟨⟨(R u4 Z351 4),Z5289,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1436,Z7155,Z1436,Z1436⟩,(R u53 Z2762 53),Z3882⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5654 u102 102) u103 103) u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1663 1),Z7425,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2981 121),Z4294⟩,⟨⟨(R u4 Z973 4),(R Z6230 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2191,(R Z7666 u64 64),Z2191,Z2191⟩,Z3243,(R Z4597 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5135 u86 86) u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1280 121),(R Z6916 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2659,Z3725⟩,⟨⟨(R Z464 u42 42),(R Z5360 u102 102),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1498,(R Z7201 u64 64),Z1498,Z1498⟩,(R u117 Z2847 117),(R (R Z4141 u86 86) u102 102)⟩,⟨⟨(R u15 Z713 15),(R (R Z5717 u103 103) u107 107),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7456,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3072,Z4398⟩,⟨⟨(R u68 Z1013 68),Z6354,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2295,Z7736,Z2295,Z2295⟩,Z3317,Z4632⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5169 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1337,(R Z6967 u110 110),Z1337,Z1337⟩,(R u120 Z2705 120),Z3778⟩,⟨⟨(R u4 Z561 4),Z5406,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1545 78),Z7290,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u57 Z2922 57),(R Z4182 u86 86)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5808 u107 107),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u117 Z1917 117),(R Z7488 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3100,(R (R Z4477 u102 102) u107 107)⟩,⟨⟨Z1090,(R Z6490 u64 64),Z1090,Z1090⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7802 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3412,Z4691⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5223 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1389 91),(R Z7021 u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u117 Z2739 117),Z3854⟩,⟨⟨(R u15 Z614 15),(R Z5540 u103 103),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u91 Z1597 91),(R Z7369 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2944 121),Z4243⟩,⟨⟨(R Z911 u86 86),Z5867,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7587 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3179 u64 64),(R (R Z4518 u103 103) u107 107)⟩,⟨⟨Z1160,(R Z6710 u64 64),Z1160,Z1160⟩,(R u112 Z2487 112),Z3530,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5106 u86 86) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R Z6883 u64 64),Z1235,Z1235⟩,Z2585,Z3632⟩,⟨⟨(R u1 Z398 1),Z5302,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1469,Z7178,Z1469,Z1469⟩,(R u117 Z2784 117),Z3886⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5675 u102 102) u107 107),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1698 65),Z7435,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3001 57),Z4303⟩,⟨⟨(R u4 Z982 4),Z6286,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2198,(R Z7686 u64 64),Z2198,Z2198⟩,Z3259,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5140 u86 86) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1302,Z6929,Z1302,Z1302⟩,Z2665,Z3733⟩,⟨⟨(R u78 Z478 78),(R Z5365 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1502 32),Z7245,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u120 (R u104 Z2901 104) 120),(R (R Z4154 u86 86) u107 107)⟩,⟨⟨(R u15 Z717 15),(R (R Z5724 u103 103) u107 107),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1827 4),(R Z7460 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z3077 u64 64),Z4409⟩,⟨⟨(R u53 Z1027 53),Z6394,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2319,(R Z7740 u64 64),Z2319,Z2319⟩,Z3337,Z4643⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5181 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1370 91),(R Z6981 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u53 Z2722 53),Z3789⟩,⟨⟨(R u68 Z574 68),Z5411,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z7298,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u57 Z2929 57),(R Z4186 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z5816 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1942,(R Z7511 u64 64),Z1942,Z1942⟩,Z3104,(R Z4484 u102 102)⟩,⟨⟨Z1099,(R Z6518 u110 110),Z1099,Z1099⟩,⟨(R u15 Z2414 15),(R (R Z7845 u64 64) u110 110),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3420,Z4701⟩⟩,⟨⟨⟨(R (R (R Z277 u72 72) u86 86) u102 102),Z5232,(R (R (R Z277 u72 72) u86 86) u102 102),(R (R (R Z277 u72 72) u86 86) u102 102)⟩,⟨(R u91 Z1393 91),(R Z7031 u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u117 Z2744 117),Z3861⟩,⟨⟨(R u78 Z633 78),(R Z5558 u107 107),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1609 32),(R Z7393 u110 110),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u57 Z2948 57),Z4252⟩,⟨⟨(R Z916 u86 86),Z5970,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u106 Z2166 106),(R Z7631 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3183,(R Z4533 u103 103)⟩,⟨⟨Z1165,Z6781,Z1165,Z1165⟩,(R u112 (R u104 Z2497 104) 112),Z3540,(R Z5059 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5074 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1178,Z6803,Z1178,Z1178⟩,(R u57 (R u53 Z2512 53) 57),Z3589⟩,⟨⟨(R (R Z328 u72 72) u79 79),(R Z5256 u102 102),(R (R Z328 u72 72) u79 79),(R (R Z328 u72 72) u79 79)⟩,⟨(R u32 Z1413 32),(R Z7036 u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u117 Z2751 117),Z3875⟩,⟨⟨(R Z651 u79 79),Z5575,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1618 32),Z7401,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u121 Z2973 121),(R Z4278 u107 107)⟩,⟨⟨Z944,Z6122,Z944,Z944⟩,⟨(R u106 Z2182 106),Z7643,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3209 u110 110),(R Z4545 u103 103)⟩⟩,⟨⟨⟨Z35,(R Z5113 u86 86),Z35,Z35⟩,⟨(R u121 Z1268 121),Z6906,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2610,Z3671⟩,⟨⟨(R u65 Z427 65),Z5312,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1474,Z7191,Z1474,Z1474⟩,(R u53 Z2821 53),(R Z3938 u107 107)⟩,⟨⟨(R u15 Z706 15),(R Z5686 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u106 Z1746 106),Z7446,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z3026 121),(R Z4373 u102 102)⟩,⟨⟨(R u68 Z999 68),Z6310,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2215,(R Z7696 u64 64),Z2215,Z2215⟩,(R u120 Z3295 120),(R Z4617 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5157 u86 86) u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1313,Z6937,Z1313,Z1313⟩,Z2680,Z3742⟩,⟨⟨Z546,(R Z5388 u107 107),Z546,Z546⟩,⟨(R u32 Z1511 32),(R Z7264 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u120 Z2907 120),(R Z4167 u86 86)⟩,⟨⟨(R u15 Z722 15),(R Z5751 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1871,Z7480,Z1871,Z1871⟩,Z3091,Z4416⟩,⟨⟨(R u117 Z1064 117),Z6450,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2342 u110 110),(R Z7763 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3355,Z4674⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5191 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1377 91),Z6998,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u53 Z2728 53),Z3806⟩,⟨⟨(R u68 Z589 68),(R (R Z5523 u102 102) u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1567 15),(R Z7342 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u121 Z2936 121),(R Z4218 u107 107)⟩,⟨⟨Z871,Z5835,Z871,Z871⟩,⟨(R Z2001 u40 40),(R Z7530 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4501 u102 102)⟩,⟨⟨Z1135,Z6562,Z1135,Z1135⟩,(R u15 Z2419 15),Z3491,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5080 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1184 32),(R Z6838 u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3595⟩,⟨⟨(R u4 Z339 4),(R Z5282 u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1429 91),(R Z7124 u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u53 Z2759 53),Z3879⟩,⟨⟨(R u78 Z683 78),Z5584,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z7414,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u121 Z2977 121),Z4290⟩,⟨⟨(R u91 Z961 91),Z6202,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z2186 106),Z7657,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3234 u64 64),(R Z4550 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5130 u86 86) u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6913 u110 110),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2639,Z3686⟩,⟨⟨Z436,Z5338,Z436,Z436⟩,⟨Z1495,(R Z7198 u110 110),Z1495,Z1495⟩,(R u120 (R u117 Z2836 117) 120),(R Z4122 u86 86)⟩,⟨⟨(R u15 Z710 15),(R Z5705 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1782,(R Z7452 u64 64),Z1782,Z1782⟩,(R u121 (R u91 Z3038 91) 121),(R Z4386 u107 107)⟩,⟨⟨(R u68 Z1008 68),(R Z6334 u110 110),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7731 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u112 Z3302 112),Z4626⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5163 u86 86) u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1328,Z6944,Z1328,Z1328⟩,(R u120 Z2697 120),Z3763⟩,⟨⟨(R u4 Z555 4),Z5395,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1532 78),(R Z7286 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u57 Z2918 57),(R Z4177 u86 86)⟩,⟨⟨(R u15 Z728 15),(R Z5795 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u53 Z1888 53),(R (R Z7485 u64 64) u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z3097,(R (R Z4469 u102 102) u103 103)⟩,⟨⟨(R Z1070 u86 86),Z6481,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2356,(R Z7791 u110 110),Z2356,Z2356⟩,Z3375,Z4686⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5205,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1386 91),(R Z7008 u64 64),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u53 Z2736 53),Z3833⟩,⟨⟨(R u15 Z611 15),(R Z5530 u102 102),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u91 Z1590 91),(R Z7361 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2940 121),Z4233⟩,⟨⟨Z892,Z5861,Z892,Z892⟩,⟨(R u57 Z2097 57),(R (R Z7563 u64 64) u110 110),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3158,(R Z4509 u102 102)⟩,⟨⟨Z1153,(R Z6626 u64 64),Z1153,Z1153⟩,(R (R (R Z2453 u79 79) u103 103) u107 107),Z3505,Z4725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5087 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1196 32),(R Z6868 u64 64),(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2581,Z3615⟩,⟨⟨(R u1 Z389 1),Z5290,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1446 u96 96),(R (R Z7169 u64 64) u110 110),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u53 Z2763 53),Z3883⟩,⟨⟨(R u78 Z692 78),(R (R Z5661 u102 102) u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1689 65),Z7431,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u106 Z2982 106) 121),Z4296⟩,⟨⟨(R u4 Z976 4),Z6238,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2194,(R Z7672 u64 64),Z2194,Z2194⟩,Z3247,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5136 u86 86) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1288,Z6917,Z1288,Z1288⟩,Z2660,Z3726⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5361 u102 102),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1499,Z7228,Z1499,Z1499⟩,(R u120 (R u104 Z2893 104) 120),(R (R Z4142 u86 86) u102 102)⟩,⟨⟨(R u15 Z714 15),(R (R Z5719 u103 103) u107 107),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7457 u110 110),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R Z3073 u64 64),Z4401⟩,⟨⟨(R u68 Z1015 68),Z6358,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2299,(R Z7737 u110 110),Z2299,Z2299⟩,Z3319,Z4637⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R Z5170 u86 86),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨Z1338,(R Z6970 u64 64),Z1338,Z1338⟩,(R u120 Z2710 120),Z3780⟩,⟨⟨(R u4 Z563 4),Z5407,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z7291 u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u57 Z2926 57),(R Z4183 u86 86)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5810 u107 107),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1919 u102 102) u103 103),Z7501,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3101,(R (R Z4478 u102 102) u107 107)⟩,⟨⟨Z1093,(R Z6492 u64 64),Z1093,Z1093⟩,⟨Z2401,(R Z7817 u64 64),Z2401,Z2401⟩,Z3413,Z4692⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5224 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1390 91),(R Z7027 u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u117 Z2740 117),Z3858⟩,⟨⟨(R u15 Z615 15),(R Z5551 u107 107),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7388 u110 110),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u121 Z2945 121),Z4246⟩,⟨⟨(R Z913 u86 86),Z5868,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u121 Z2126 121),(R Z7596 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3180 u64 64),(R (R Z4520 u103 103) u107 107)⟩,⟨⟨Z1161,(R Z6727 u110 110),Z1161,Z1161⟩,(R u112 (R u104 Z2488 104) 112),Z3531,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5107 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),(R Z6900 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2602,Z3635⟩,⟨⟨(R u1 Z404 1),Z5305,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1470,(R Z7184 u110 110),Z1470,Z1470⟩,(R u53 Z2817 53),(R Z3903 u86 86)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5677 u102 102) u107 107),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1700 65),(R Z7440 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3002 57),Z4304⟩,⟨⟨(R u4 Z984 4),Z6294,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2204,(R Z7687 u64 64),Z2204,Z2204⟩,Z3260,(R Z4611 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5142 u86 86) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1305,(R Z6931 u64 64),Z1305,Z1305⟩,Z2666,Z3735⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5370 u103 103),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u32 Z1504 32),Z7248,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u120 (R u104 Z2902 104) 120),(R Z4157 u86 86)⟩,⟨⟨(R u15 Z718 15),(R Z5727 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1828 4),(R Z7467 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z3078 u64 64),Z4410⟩,⟨⟨(R u53 Z1032 53),(R Z6398 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2320,(R Z7747 u64 64),Z2320,Z2320⟩,Z3339,Z4644⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5182 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1372 91),(R Z6988 u110 110),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u53 Z2723 53),Z3791⟩,⟨⟨(R u68 Z577 68),Z5415,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),(R Z7303 u110 110),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2930 121),(R Z4188 u86 86)⟩,⟨⟨(R u65 Z840 65),Z5823,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1945 u40 40),(R Z7518 u110 110),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4489 u102 102)⟩,⟨⟨Z1100,Z6521,Z1100,Z1100⟩,⟨Z2415,(R Z7847 u64 64),Z2415,Z2415⟩,Z3422,Z4702⟩⟩,⟨⟨⟨Z281,Z5233,Z281,Z281⟩,⟨Z1394,(R Z7032 u110 110),Z1394,Z1394⟩,(R u117 Z2745 117),Z3866⟩,⟨⟨(R u78 Z634 78),Z5561,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1611 32),(R (R Z7394 u64 64) u110 110),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u57 Z2950 57),Z4258⟩,⟨⟨Z917,Z5986,Z917,Z917⟩,⟨(R u106 Z2171 106),Z7633,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3205 u110 110),(R Z4534 u103 103)⟩,⟨⟨Z1169,Z6783,Z1169,Z1169⟩,(R u112 (R u104 Z2498 104) 112),Z3543,(R Z5065 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18910 ok18910)
