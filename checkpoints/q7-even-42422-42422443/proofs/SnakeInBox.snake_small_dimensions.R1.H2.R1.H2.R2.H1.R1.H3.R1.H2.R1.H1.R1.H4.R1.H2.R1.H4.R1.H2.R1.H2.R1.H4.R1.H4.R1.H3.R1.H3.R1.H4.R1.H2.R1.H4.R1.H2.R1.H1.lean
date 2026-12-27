import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s34819 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 2007251) (lf 7305703364793423233038) (lf 155655)) (node (lf 34636696838159) (lf 3285391) (lf 7305793463174249873470) (lf 34636696838159)) (node (lf 16711622837) (lf 9150611968144450551838) (lf 16711622837) (lf 16711622837)) (node (lf 102762974726248130400632900) (lf 1022405085738827788) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 7379454317793767374980) (lf 1040507) (lf 7231979442191768993812) (lf 7379454317793767374980)) (node (lf 8412490009117514285188) (lf 1144008872278605868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 9298086850338686091310) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 124804636934166) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1204243) (lf 3227927) (lf 7969840201240773361690) (lf 1204243)) (node (lf 103915728511147) (lf 963883578881130574) (lf 103915728511147) (lf 103915728511147)) (node (lf 127008023044291) (lf 9371873833230728282170) (lf 127008023044291) (lf 127008023044291)) (node (lf 761945) (lf 124806381764656) (lf 761945) (lf 761945))) (node (node (lf 50031738707987) (lf 3260741) (lf 7231970443788607258660) (lf 50031738707987)) (node (lf 3557187619) (lf 1117019159478976517) (lf 3557187619) (lf 3557187619)) (node (lf 130305886822541) (lf 8486529207877977800782) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 7010483400919983849484) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1597579) (lf 8121131061) (lf 7674728318260832927758) (lf 1597579)) (node (lf 87421577519247) (lf 3441021) (lf 8191291225207982391364) (lf 87421577519247)) (node (lf 94905178124557991190806554) (lf 9297969755648862617644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038389123694614) (lf 1022399588314824718) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1155085) (lf 2089087) (lf 6936696430122569564182) (lf 1155085)) (node (lf 15503581351) (lf 981883683739484212) (lf 15503581351) (lf 15503581351)) (node (lf 855787295642878112) (lf 9150620984139798331438) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16980353243) (lf 1022418281220735008) (lf 16980353243) (lf 16980353243))) (node (node (lf 1220629) (lf 3178789) (lf 8117306070738196004896) (lf 1220629)) (node (lf 8707709976289488486540) (lf 117656670355540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047159881) (lf 8486529196882861523002) (lf 7047159881) (lf 7047159881)) (node (lf 1892579) (lf 1022435875286089788) (lf 1892579) (lf 1892579))) (node (node (lf 102815008776331) (lf 3440975) (lf 6789194543922755797030) (lf 102815008776331)) (node (lf 33538930286629) (lf 1144052852273938437) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364644900102929432590) (lf 1026940568519524436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389500973) (lf 8191291194421656813580) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 188423) (lf 8121147495) (lf 7010438369321756573716) (lf 188423)) (node (lf 2214846489) (lf 138547391594503) (lf 2214846489) (lf 2214846489)) (node (lf 16980091067) (lf 981879282807242796) (lf 16980091067) (lf 16980091067)) (node (lf 1777753) (lf 1022439170734014478) (lf 1777753) (lf 1777753))) (node (node (lf 81604190059559036492267526) (lf 3195139) (lf 7010609507207108591638) (lf 81604190059559036492267526)) (node (lf 11879653541) (lf 102260219002885) (lf 11879653541) (lf 11879653541)) (node (lf 55531042021443) (lf 9298086853637220974644) (lf 55531042021443) (lf 55531042021443)) (node (lf 52232909938719) (lf 846766896543399972) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 118208171548823) (lf 3506479) (lf 8117414157129253093408) (lf 118208171548823)) (node (lf 105015240155303) (lf 981902375437156438) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698520779) (lf 1026932871938080844) (lf 14698520779) (lf 14698520779)) (node (lf 65428391796839) (lf 1022431477776384068) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 12684894357) (lf 3359067) (lf 7969876242132420296752) (lf 12684894357)) (node (lf 9002857885867424759972) (lf 8412526032412612132894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8781650092566125265038) (lf 8486529212276024311894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 7305586271203111387150) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 79791760605869320014184452) (lf 8121147481) (lf 8117306064141126238228) (lf 79791760605869320014184452)) (node (lf 8338730055520019054755) (lf 810742499986800684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576082975) (lf 9150395804158429397038) (lf 34638576082975) (lf 34638576082975)) (node (lf 52233044189267) (lf 1022439171136667668) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 2214731789) (lf 3244301) (lf 999881587628425238) (lf 2214731789)) (node (lf 11745452171) (lf 112159246417996) (lf 11745452171) (lf 11745452171)) (node (lf 1026932878649892996) (lf 9298185932829023305780) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140202699579551) (lf 1022425978204897318) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5972959257) (lf 3309881) (lf 8117540257918819696672) (lf 5972959257)) (node (lf 26941189365777) (lf 1135026961187028997) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947140) (lf 9150621000632472748108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738633) (lf 1022439175968505948) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 18144022454295) (lf 3506533) (lf 8117423179721670639676) (lf 18144022454295)) (node (lf 16577454231) (lf 963857187447930910) (lf 16577454231) (lf 16577454231)) (node (lf 5704933443) (lf 9372081016405773746266) (lf 5704933443) (lf 5704933443)) (node (lf 15973843120) (lf 6936696425724523053070) (lf 15973843120) (lf 15973843120))))) (node (node (node (node (lf 548883) (lf 2023635) (lf 7010609502809062080526) (lf 548883)) (node (lf 86441664369572614550798358) (lf 3424627) (lf 7674737351848366751806) (lf 86441664369572614550798358)) (node (lf 16711622825) (lf 9298194927933650157598) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400518164) (lf 1022418279878557708) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 2885787659) (lf 2089211) (lf 8191237155624174780436) (lf 2885787659)) (node (lf 1368103) (lf 1116988373152940039) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1135002771931168814) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 1022413882771505178) (lf 6241869909) (lf 6241869909))) (node (node (lf 5570207763) (lf 3162395) (lf 8191210137324945391642) (lf 5570207763)) (node (lf 103915728511141) (lf 1026933973664432206) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 1116994970223018042) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 761889) (lf 1022431476971077688) (lf 761889) (lf 761889))) (node (node (lf 10404369013426501148682) (lf 3211591) (lf 8191201135623248773156) (lf 10404369013426501148682)) (node (lf 12148170915) (lf 1135033558995271782) (lf 12148170915) (lf 12148170915)) (node (lf 8707854109071898132620) (lf 9150621001731984375886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 7010501415318493364236) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 7852564565) (lf 8117459183229922230286) (lf 7158066364012550996100)) (node (lf 122606218076303) (lf 3359103) (lf 990899677141106756) (lf 122606218076303)) (node (lf 9224227824150619963546) (lf 8486340038001930223660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610110881991) (lf 1022408384407977998) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 9887797105876965343236) (lf 8523604031) (lf 7969714098252183502870) (lf 9887797105876965343236)) (node (lf 3288670247) (lf 1035926879268028468) (lf 3288670247) (lf 3288670247)) (node (lf 104465954111648) (lf 9372062977818008420398) (lf 104465954111648) (lf 104465954111648)) (node (lf 6376087639) (lf 1130507970812559392) (lf 6376087639) (lf 6376087639))) (node (node (lf 10182981044251920580612) (lf 3162407) (lf 7674638256163890004000) (lf 10182981044251920580612)) (node (lf 34637904994343) (lf 125353251864660) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027399365) (lf 9150620990736868098106) (lf 14027399365) (lf 14027399365)) (node (lf 59930430971941) (lf 999902478013808700) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 8043618172539877081226) (lf 3375445) (lf 7969840207837843128358) (lf 8043618172539877081226)) (node (lf 93091568025198314593337380) (lf 6641602572536254922782) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858300559) (lf 1144034160575987796) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941709) (lf 5903624714399380570126) (lf 1941709) (lf 1941709)))) (node (node (node (lf 1237127) (lf 7986798679) (lf 6051252713483388846100) (lf 1237127)) (node (lf 10805829777) (lf 86870344761374) (lf 10805829777) (lf 10805829777)) (node (lf 16980091067) (lf 9150566939844758159404) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 1022407285298987028) (lf 8120901719) (lf 8120901719))) (node (node (lf 113810124955787) (lf 3416479) (lf 7969840199041750106134) (lf 113810124955787)) (node (lf 1400875) (lf 981886982274367546) (lf 1400875) (lf 1400875)) (node (lf 55531042086981) (lf 1026919677798547508) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364418639) (lf 1022425978070679588) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14429642899) (lf 3244337) (lf 7674701306558673305632) (lf 14429642899)) (node (lf 105015105904807) (lf 1035945571099918422) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197963) (lf 1144026463994544204) (lf 13893197963) (lf 13893197963)) (node (lf 57731273252903) (lf 124807723941956) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14832607393) (lf 3490139) (lf 7674692312553558081592) (lf 14832607393)) (node (lf 9002857885867424645268) (lf 8486340030305348829214) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436465225) (lf 9298194958719975735382) (lf 5436465225) (lf 5436465225)) (node (lf 2089199) (lf 675618016410648590) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1384583) (lf 8120901689) (lf 6936768486617095995412) (lf 1384583)) (node (lf 55528894275619) (lf 94566926155820) (lf 55528894275619) (lf 55528894275619)) (node (lf 1432179320012783646) (lf 7600896323561772761134) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 104576584825608357357961290) (lf 1022407285433204758) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 5436088337) (lf 3162383) (lf 7231844337501482516506) (lf 5436088337)) (node (lf 1417261) (lf 1035940071326973957) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 9371981916323250487348) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915530088606) (lf 1022439172344627238) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 12416393367) (lf 3440955) (lf 999887085186564128) (lf 12416393367)) (node (lf 1369121227842846736) (lf 1144034161046044762) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 100344827939107644646129676) (lf 9372062994310682837068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196222757233557544) (lf 5903597691702104670220) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 18144022421519) (lf 3457383) (lf 7969876248729490063420) (lf 18144022421519)) (node (lf 1107989974287270038) (lf 1134993975838146590) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6107586579) (lf 9298276031209849946212) (lf 6107586579) (lf 6107586579)) (node (lf 15839396016) (lf 7969714093854136991758) (lf 15839396016) (lf 15839396016))))) (node (node (node (node (lf 1335429) (lf 1859795) (lf 8117414147233648443406) (lf 1335429)) (node (lf 88521357615247) (lf 3252619) (lf 8191291221909447508030) (lf 88521357615247)) (node (lf 16711622825) (lf 9372080983420424912926) (lf 16711622825) (lf 16711622825)) (node (lf 65427317923927) (lf 1022424876948422668) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 11476770955) (lf 8389500989) (lf 6789095455934860443670) (lf 11476770955)) (node (lf 10847144907794660253702) (lf 1135002772669693998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12819341473) (lf 9371909855430677545006) (lf 12819341473) (lf 12819341473)) (node (lf 68725718605909) (lf 1022424877887946778) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 12013707411) (lf 3473695) (lf 8191291202118238208026) (lf 12013707411)) (node (lf 130304812916909) (lf 1117005966346223694) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416071) (lf 8486466146488078221370) (lf 5436416071) (lf 5436416071)) (node (lf 663585) (lf 855787289937690684) (lf 663585) (lf 663585))) (node (node (lf 14698143899) (lf 3342663) (lf 7674728330355460833316) (lf 14698143899)) (node (lf 1466515) (lf 1135043453861691397) (lf 1466515) (lf 1466515)) (node (lf 44535523139655) (lf 9372062995410194464846) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859755) (lf 7674638245168773726220) (lf 1859755) (lf 1859755)))) (node (node (node (lf 303109) (lf 16712114405) (lf 8191327224318187470862) (lf 303109)) (node (lf 122608365592719) (lf 3473791) (lf 8191345269503022563398) (lf 122608365592719)) (node (lf 33539064504365) (lf 918828887621337132) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441649815) (lf 1022420479036063758) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13758472331) (lf 1148555360443547838) (lf 6936714444521079078934) (lf 13758472331)) (node (lf 3825541157) (lf 1135006071070359604) (lf 3825541157) (lf 3825541157)) (node (lf 13356277955) (lf 9150422829054728552500) (lf 13356277955) (lf 13356277955)) (node (lf 6376054863) (lf 1022435873407041568) (lf 6376054863) (lf 6376054863))) (node (node (lf 810731505810817156) (lf 3309863) (lf 7010591498306157215776) (lf 810731505810817156)) (node (lf 34637770711055) (lf 138546787287045) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 9372062984415078187066) (lf 5302231115) (lf 5302231115)) (node (lf 107598678058756990325784612) (lf 1022424880303865918) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14832378011) (lf 3490133) (lf 8191345251910836518950) (lf 14832378011)) (node (lf 101716973740181) (lf 9150368773764572102686) (lf 101716973740181) (lf 101716973740181)) (node (lf 113813078204559) (lf 1117019159478976596) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 8191020979543525720078) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 204807) (lf 2040055) (lf 7969714097152671875092) (lf 204807)) (node (lf 1319065) (lf 981871589245796382) (lf 1319065) (lf 1319065)) (node (lf 1548461) (lf 9298185928430976794668) (lf 1548461) (lf 1548461)) (node (lf 136903762043033) (lf 846758100450377748) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 7600842263877932630150) (lf 3178761) (lf 7969849206241004863510) (lf 7600842263877932630150)) (node (lf 3959775267) (lf 1116994971095728186) (lf 3959775267) (lf 3959775267)) (node (lf 97926681115943860034904068) (lf 8043744285419708792884) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122610245099727) (lf 1022439172210409508) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1677910037) (lf 3424565) (lf 855771897110446112) (lf 1677910037)) (node (lf 7010555477762724118670) (lf 1135024762768031830) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388921869) (lf 8412697194487219961932) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 124807858159686) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14832607373) (lf 3408225) (lf 846777891995222072) (lf 14832607373)) (node (lf 12819308695) (lf 918821191039942686) (lf 12819308695) (lf 12819308695)) (node (lf 14027448521) (lf 9372081014206750490710) (lf 14027448521) (lf 14027448521)) (node (lf 16040911055) (lf 7231817309306648477710) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1384581) (lf 136905641107641) (lf 7969822183543728963604) (lf 1384581)) (node (lf 88253503491431971867082756) (lf 1026915281966759980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 8412553062806469427246) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825607806998102042) (lf 1022420479572934678) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 11879456911) (lf 3293455) (lf 8191075029336124031002) (lf 11879456911)) (node (lf 26941055082509) (lf 1135019265209892940) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768226848774) (lf 8486421110491804434490) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 778333) (lf 1022420481317765168) (lf 778333) (lf 778333))) (node (node (lf 14563877013) (lf 3195197) (lf 7231916400593078714404) (lf 14563877013)) (node (lf 11879702697) (lf 1035953267681312868) (lf 11879702697) (lf 11879702697)) (node (lf 114912724082829) (lf 1144027563506171982) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007727) (lf 7305550241306580729868) (lf 1007727) (lf 1007727))) (node (node (lf 52229017165839) (lf 3309929) (lf 7969930291925018607676) (lf 52229017165839)) (node (lf 1515577) (lf 9150548917749667250206) (lf 1515577) (lf 1515577)) (node (lf 14698569923) (lf 9372063008604333998182) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 6125057700878335901710) (lf 974931) (lf 974931))))) (node (node (node (node (lf 1335431) (lf 2007157) (lf 7969849201842958352398) (lf 1335431)) (node (lf 105014166282391) (lf 3187075) (lf 990896378606223422) (lf 105014166282391)) (node (lf 94905178124558541550665770) (lf 9371729710346070769708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232641372183) (lf 1022438071088152588) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 13624270987) (lf 1139548161054703804) (lf 7969687076654419230742) (lf 13624270987)) (node (lf 15503532199) (lf 927840488210939956) (lf 15503532199) (lf 15503532199)) (node (lf 12685090993) (lf 8486529190285791756334) (lf 12685090993) (lf 12685090993)) (node (lf 8389369933) (lf 124804905369626) (lf 8389369933) (lf 8389369933))) (node (node (lf 14161207443) (lf 3244321) (lf 6789140497428692369440) (lf 14161207443)) (node (lf 130304812884109) (lf 1144027563506122757) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973286981) (lf 8486484160886587736122) (lf 5973286981) (lf 5973286981)) (node (lf 843875) (lf 1022425979681292348) (lf 843875) (lf 843875))) (node (node (lf 14698111115) (lf 3457357) (lf 882795693897973796) (lf 14698111115)) (node (lf 31339638579221) (lf 1144050653250650117) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232104501263) (lf 1035945568885194836) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501029) (lf 8191210129628363997196) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 1351813) (lf 16443547829) (lf 5682272796012252938260) (lf 1351813)) (node (lf 8191210140627843104910) (lf 98965106622469) (lf 8191345279398627213400) (lf 8191210140627843104910)) (node (lf 1423205656064065580) (lf 9150512896649229615148) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9076798002144061571222) (lf 1022425976594284558) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7527046280383705464964) (lf 1040509) (lf 8191147084731138834454) (lf 7527046280383705464964)) (node (lf 7046897705) (lf 1144013269854748679) (lf 7046897705) (lf 7046897705)) (node (lf 8338874188302428700867) (lf 9298077846437966217268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6375989279) (lf 124805308022816) (lf 6375989279) (lf 6375989279))) (node (node (lf 10256777027746147745798) (lf 3457325) (lf 828750299346173984) (lf 10256777027746147745798)) (node (lf 91277957943850287122169870) (lf 139646433132549) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107553867) (lf 9298086866831360507980) (lf 6107553867) (lf 6107553867)) (node (lf 1099008066820260004) (lf 1130524465500487742) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 12684845197) (lf 3424599) (lf 7231970450385677025328) (lf 12684845197)) (node (lf 101716973625493) (lf 7527082316872943042590) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125297862) (lf 1144050653250650196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 6789077437138304417806) (lf 1957999) (lf 1957999)))) (node (node (node (lf 598033) (lf 16577781975) (lf 6936714443421567451156) (lf 598033)) (node (lf 11208532131) (lf 1134993976576671774) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 9371981911925203976236) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117012018962432152) (lf 1022425976996937748) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1140973581) (lf 3293449) (lf 7969876227838769135638) (lf 1140973581)) (node (lf 12550774955) (lf 1135009369739460666) (lf 12550774955) (lf 12550774955)) (node (lf 918844288368394372) (lf 9298140896832749518900) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 122610245034143) (lf 846767996055027750) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 2214797333) (lf 3178809) (lf 891800694129475616) (lf 2214797333)) (node (lf 8781505959783715618958) (lf 1026940570734198874) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140421) (lf 9371927886321861476428) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870067985174806694) (lf 1022438076188426328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 990895282853200012) (lf 3375461) (lf 8191291218610912624696) (lf 990895282853200012)) (node (lf 16577405079) (lf 7896134291938117009438) (lf 16577405079) (lf 16577405079)) (node (lf 941365585509941392) (lf 9371972930014716657754) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040714415) (lf 8191048001141289992206) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1646737) (lf 1121531563521802424) (lf 7674692292762348781588) (lf 1646737)) (node (lf 125906229436579) (lf 1135001673023848492) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 9150503890549486485550) (lf 12819226783) (lf 12819226783)) (node (lf 121510733373595) (lf 1022431474689376278) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 14026940557) (lf 3293461) (lf 8191102050933888303130) (lf 14026940557)) (node (lf 90673421184014633310388236) (lf 1144026464464650316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127007486189767) (lf 8412643141396086767674) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376071201) (lf 1022431476434206768) (lf 6376071201) (lf 6376071201))) (node (node (lf 1269787) (lf 3359043) (lf 7674674287159932289060) (lf 1269787)) (node (lf 1450153) (lf 1135032459349426276) (lf 1450153) (lf 1450153)) (node (lf 114912724033677) (lf 9371909873022863589454) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 8191029985643268849676) (lf 614443) (lf 614443))) (node (node (lf 52228882915351) (lf 3441003) (lf 8191327249606954909756) (lf 52228882915351)) (node (lf 11511308765289616048152) (lf 9150566932148176764958) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133264076869) (lf 1022395190134030348) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 8191093037137563779086) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))))) (node (node (node (node (node (lf 155659) (lf 2007219) (lf 7969786151448175050766) (lf 155659)) (node (lf 52228882882575) (lf 3482023) (lf 7969876249829001691198) (lf 52228882882575)) (node (lf 1515689) (lf 9298185920734395400222) (lf 1515689) (lf 1515689)) (node (lf 102762089264516544363790356) (lf 1022407284762116108) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 1138699) (lf 1007707) (lf 7969849205141493235732) (lf 1138699)) (node (lf 8412526037914533249156) (lf 1144008872412823596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 9371873826633658515502) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 1022405086678351898) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1543675923) (lf 3277079) (lf 8117414153830718210074) (lf 1543675923)) (node (lf 97318390292621) (lf 963883579015348302) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023109831) (lf 963872580610719802) (lf 127008023109831) (lf 127008023109831)) (node (lf 6241853473) (lf 846777891659677752) (lf 6241853473) (lf 6241853473))) (node (node (lf 50031738707979) (lf 3293509) (lf 7674692301558441803812) (lf 50031738707979)) (node (lf 3959840787) (lf 1135033558256893957) (lf 3959840787) (lf 3959840787)) (node (lf 8707854109071898132676) (lf 9150611994532729618510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 7674566187574735667212) (lf 1941707) (lf 1941707)))) (node (node (node (lf 1335443) (lf 8389566565) (lf 7969876223440722624526) (lf 1335443)) (node (lf 105014032031895) (lf 3473789) (lf 8191327254005001420868) (lf 105014032031895)) (node (lf 105015911211163) (lf 9371756731943835041836) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110882003) (lf 1022401787338113038) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 42334217674763) (lf 8523800687) (lf 7010483406417541988374) (lf 42334217674763)) (node (lf 8486285992611741450374) (lf 1026919677798285317) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 104466222612656) (lf 9298194936729743179822) (lf 104466222612656) (lf 104466222612656)) (node (lf 16980353229) (lf 846764697520144416) (lf 16980353229) (lf 16980353229))) (node (node (lf 46732801122323) (lf 3195173) (lf 8191093047033168429088) (lf 46732801122323)) (node (lf 8707709974640019669132) (lf 117656804573268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 9150611983537613340730) (lf 13490512069) (lf 13490512069)) (node (lf 1859779) (lf 1130522266342981692) (lf 1859779) (lf 1859779))) (node (node (lf 120407194820747) (lf 3457359) (lf 8191147093527231856678) (lf 120407194820747)) (node (lf 33538930286613) (lf 1144052852743716988) (lf 33538930286613) (lf 33538930286613)) (node (lf 100949364644899552838074382) (lf 1035947767908483156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 8191345237617185357836) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 319495) (lf 8121147479) (lf 7969669061156398088212) (lf 319495)) (node (lf 2214846481) (lf 837756401169678366) (lf 2214846481) (lf 2214846481)) (node (lf 103916399665325) (lf 1116987273641623596) (lf 103916399665325) (lf 103916399665325)) (node (lf 5973401685) (lf 124804100063246) (lf 5973401685) (lf 5973401685))) (node (node (lf 81605370651179753903570950) (lf 3227907) (lf 7231970436092025864214) (lf 81605370651179753903570950)) (node (lf 12416524453) (lf 102263507550266) (lf 12416524453) (lf 12416524453)) (node (lf 46734412161093) (lf 9371873829932193398836) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364451407) (lf 1022420480512458788) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 14429659287) (lf 3522863) (lf 8191201133424225517600) (lf 14429659287)) (node (lf 97318524477583) (lf 1026938371710943318) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 1035940071327039564) (lf 13758980235) (lf 13758980235)) (node (lf 61029942616103) (lf 1022435875822960708) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14832378005) (lf 3391835) (lf 8191327243009885143088) (lf 14832378005)) (node (lf 9002857885867424759956) (lf 9150395795362336374814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8781650092016033906830) (lf 9150611998930776129622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 7674521152677973508110) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1106053) (lf 66528440295481) (lf 8191093040436098662420) (lf 1106053)) (node (lf 1351717) (lf 837764097616855084) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 9297969756748374245422) (lf 69823216705583) (lf 69823216705583)) (node (lf 52233044189211) (lf 124804502716436) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 3288473613) (lf 3260685) (lf 6789122479731647971354) (lf 3288473613)) (node (lf 12550758563) (lf 963882479369502796) (lf 12550758563) (lf 12550758563)) (node (lf 1630279) (lf 9371972909123995729972) (lf 1630279) (lf 1630279)) (node (lf 140202699514015) (lf 1022431475763118118) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 5973155865) (lf 3326265) (lf 8191327234213792120864) (lf 5973155865)) (node (lf 11215841098488869093392) (lf 1135026961791287386) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100344237589254090412032012) (lf 9298194953222417596492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 1130525567025397852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 18144022454287) (lf 3539301) (lf 8191210156016643063868) (lf 18144022454287)) (node (lf 16577257623) (lf 981871586225848350) (lf 16577257623) (lf 16577257623)) (node (lf 5704933395) (lf 9150621013826612281444) (lf 5704933395) (lf 5704933395)) (node (lf 130857723101360) (lf 7010483402019495477262) (lf 130857723101360) (lf 130857723101360))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023603) (lf 7305757407988951777294) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798350) (lf 3473779) (lf 8191246185913173721150) (lf 86441664369572614550798350)) (node (lf 12416622761) (lf 9371981904228622581790) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 846753702403866636) (lf 1761367) (lf 1761367))) (node (node (lf 1812062219) (lf 2056411) (lf 882786897804951572) (lf 1812062219)) (node (lf 10846892702916925472774) (lf 1135002771930857477) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17114325151) (lf 1144009971320127534) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 846761398985261082) (lf 6241869901) (lf 6241869901))) (node (node (lf 1812127763) (lf 3244315) (lf 7969876230037792391194) (lf 1812127763)) (node (lf 97318390243469) (lf 1035941172919189582) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 1135009369000935482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 729169) (lf 1022435875017654328) (lf 729169) (lf 729169))) (node (node (lf 10671579283) (lf 3227975) (lf 7231979450987862016036) (lf 10671579283)) (node (lf 12148170899) (lf 1144040757645852677) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 9298194954321929224270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 7231862344203410636812) (lf 1958091) (lf 1958091)))) (node (node (node (lf 1089541) (lf 7852564533) (lf 891790798524825614) (lf 1089541)) (node (lf 122608365592731) (lf 3383707) (lf 8117504250012521594950) (lf 122608365592731)) (node (lf 9224218816401005428890) (lf 9150422824656682041388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135804653084887) (lf 1022413881966198798) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 81000834017446539126980612) (lf 115457101795695841518534718) (lf 8117288050842128351254) (lf 81000834017446539126980612)) (node (lf 3825541159) (lf 1116991672560844852) (lf 3825541159) (lf 3825541159)) (node (lf 103366442483872) (lf 9372080992216517935150) (lf 103366442483872) (lf 103366442483872)) (node (lf 6376087631) (lf 1022424878290599968) (lf 6376087631) (lf 6376087631))) (node (node (lf 10182981059645284720644) (lf 3211559) (lf 7969786161343779700768) (lf 10182981059645284720644)) (node (lf 26941189316623) (lf 126450682986501) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270277) (lf 9298194943326812946490) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 1022439173821022268) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805797013) (lf 3391829) (lf 8191201136722760400934) (lf 10805797013)) (node (lf 93091568025198314593337364) (lf 6862963501421172195358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609573945543) (lf 1117018059967332436) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941677) (lf 6051198666989325418510) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1368199) (lf 17114800375) (lf 6789122476433113088020) (lf 1368199)) (node (lf 1319071) (lf 963857190602063902) (lf 1319071) (lf 1319071)) (node (lf 12685058221) (lf 9298140892434703007788) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 1022408384810631188) (lf 8120901717) (lf 8120901717))) (node (node (lf 113811198828687) (lf 3514795) (lf 8117414151631694954518) (lf 113811198828687)) (node (lf 3154485291) (lf 981886982408585274) (lf 3154485291) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 1116991671688134708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 52232641437727) (lf 1022431475628900388) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 14429708439) (lf 3260721) (lf 7969849211738563002400) (lf 14429708439)) (node (lf 105015105904783) (lf 1117010363385823237) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698504387) (lf 9150548943038434689100) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798918) (lf 1022435875957178438) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12684796045) (lf 3539291) (lf 7969840217733447778360) (lf 12684796045)) (node (lf 12819308723) (lf 9150422816960100646942) (lf 12819308723) (lf 12819308723)) (node (lf 114912858317001) (lf 9371981935014948159574) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958095) (lf 5903651735997144842254) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1646727) (lf 66527500640313) (lf 6936804515414115024916) (lf 1646727)) (node (lf 29140078370853) (lf 963864887183458348) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564859) (lf 837765193840148526) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357961242) (lf 1022408384944848918) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 5436219409) (lf 3211535) (lf 7674566195271317061658) (lf 5436219409)) (node (lf 26941055131661) (lf 1035940073541779532) (lf 26941055131661) (lf 26941055131661)) (node (lf 98530627489893313900199942) (lf 9298276004821570879540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915530023070) (lf 124805710676006) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 14563877015) (lf 3473723) (lf 747687705076613156) (lf 14563877015)) (node (lf 1369121227708629008) (lf 1144034161180262490) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 100344827939109294114897932) (lf 9372081008709192351820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893003) (lf 6051171644292049518604) (lf 893003) (lf 893003))) (node (node (lf 34636831121431) (lf 3178857) (lf 8117450201319434911804) (lf 34636831121431)) (node (lf 1107986675349635222) (lf 1144001175227105310) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14698602707) (lf 9372063007504822370404) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 8117288046444081840142) (lf 958547) (lf 958547))))) (node (node (node (node (lf 1597573) (lf 1859763) (lf 8191201123528620867598) (lf 1597573)) (node (lf 105014166282395) (lf 3408249) (lf 8117540274411494113342) (lf 105014166282395)) (node (lf 16711622809) (lf 783720898799976492) (lf 16711622809) (lf 16711622809)) (node (lf 52232775720983) (lf 1022425976460066828) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 13624254603) (lf 8389369917) (lf 7010456384819777716246) (lf 13624254603)) (node (lf 11342766243) (lf 1144009971790233646) (lf 11342766243) (lf 11342766243)) (node (lf 12819308721) (lf 9150566940944269787182) (lf 12819308721) (lf 12819308721)) (node (lf 68725718605901) (lf 1022425977399590938) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 14161191059) (lf 3490079) (lf 8117540254620284813338) (lf 14161191059)) (node (lf 130304007577741) (lf 1135020364721520718) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286983) (lf 9150548933142830039098) (lf 5973286983) (lf 5973286983)) (node (lf 12986931216839938277408) (lf 882808887701962812) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 12550627475) (lf 3375437) (lf 7969876235535350530084) (lf 12550627475)) (node (lf 12550824099) (lf 1135043454465704056) (lf 12550824099) (lf 12550824099)) (node (lf 52232238784583) (lf 9372081009808703979598) (lf 52232238784583) (lf 52232238784583)) (node (lf 1663147) (lf 8191147079233580695564) (lf 1663147) (lf 1663147)))) (node (node (node (lf 565253) (lf 16712114357) (lf 8191345238716696985614) (lf 565253)) (node (lf 7010483411371519295630) (lf 3506559) (lf 8117540284307098763344) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 9150503889449974857772) (lf 68723570860085) (lf 68723570860085)) (node (lf 122609976533143) (lf 1022421578547707918) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 11611021453) (lf 1148555359906676926) (lf 7231862349700968775702) (lf 11611021453)) (node (lf 7046766629) (lf 1135006071204577332) (lf 7046766629) (lf 7046766629)) (node (lf 13624713411) (lf 9297996781644673400884) (lf 13624713411) (lf 13624713411)) (node (lf 8523604055) (lf 990879885596262432) (lf 8523604055) (lf 8523604055))) (node (node (lf 1237015) (lf 3326247) (lf 7231952427191074488352) (lf 1237015)) (node (lf 61027123585063) (lf 138547391594580) (lf 61027123585063) (lf 61027123585063)) (node (lf 5167996995) (lf 9372080998813587701818) (lf 5167996995) (lf 5167996995)) (node (lf 107598678076771388835266596) (lf 1130517868430622782) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403094669) (lf 3539285) (lf 6936804530807277813808) (lf 10403094669)) (node (lf 103915996995749) (lf 9297942726354516951070) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439694991) (lf 1135033558256894036) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 5682272792713718054926) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 204805) (lf 17114783975) (lf 8117288049742616723476) (lf 204805)) (node (lf 1319057) (lf 1026907585385365534) (lf 1319057) (lf 1319057)) (node (lf 16980091053) (lf 9371972904725949218860) (lf 16980091053) (lf 16980091053)) (node (lf 136354006221000) (lf 1022420479438716948) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 7600842271574581174406) (lf 3211529) (lf 8117423158830949711894) (lf 7600842271574581174406)) (node (lf 3959775243) (lf 1116994971229945914) (lf 3959775243) (lf 3959775243)) (node (lf 125907571876035) (lf 9150548929844295155764) (lf 125907571876035) (lf 125907571876035)) (node (lf 140202699612375) (lf 124805576458276) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 2214797335) (lf 3473717) (lf 7305793446681575456800) (lf 2214797335)) (node (lf 8781505959783715651750) (lf 1135024762902249558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132458688581) (lf 8486484170782192386124) (lf 51132458688581) (lf 51132458688581)) (node (lf 1108016365720846534) (lf 1022435876628267088) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 846764701211852940) (lf 3473761) (lf 8191210153817619808312) (lf 846764701211852940)) (node (lf 16577454265) (lf 9150503881753393463326) (lf 16577454265) (lf 16577454265)) (node (lf 14027448465) (lf 8486529214475047567450) (lf 14027448465) (lf 14027448465)) (node (lf 16040911023) (lf 7674539167076483022862) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1646725) (lf 136905708437720) (lf 8117396136133673811988) (lf 1646725)) (node (lf 88255274378863047984037892) (lf 1035922479140667397) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 9150422825756193669166) (lf 1564847) (lf 1564847)) (node (lf 122610379350227) (lf 1130507970141470742) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 14026940559) (lf 3178773) (lf 720660609754202138) (lf 14026940559)) (node (lf 33538393350157) (lf 1135019264605519879) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768159698950) (lf 9150503897146556252218) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6376103969) (lf 1022421580829409328) (lf 6376103969) (lf 6376103969))) (node (node (lf 12416458905) (lf 3309887) (lf 8191147092427720228900) (lf 12416458905)) (node (lf 1450159) (lf 1117018060839911524) (lf 1450159) (lf 1450159)) (node (lf 112713566560397) (lf 8043744299713359953998) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 8190993956846249820172) (lf 909387) (lf 909387))) (node (node (lf 52231030448159) (lf 3342697) (lf 8191291220809935880252) (lf 52231030448159)) (node (lf 1405154423310975000) (lf 9298122870339612098590) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14698569875) (lf 9372081023002843512934) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 6789140487533087719438) (lf 974899) (lf 974899))))) (node (node (node (node (lf 1597575) (lf 8389599349) (lf 8117423154432903200782) (lf 1597575)) (node (lf 122606352326807) (lf 3219847) (lf 8117459212916736180292) (lf 122606352326807)) (node (lf 94905178124558541550665754) (lf 7527082324569524437036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151174) (lf 1022439170599796748) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 11476885643) (lf 1139548161054572732) (lf 8117261029244364079126) (lf 11476885643)) (node (lf 11745419427) (lf 98964972666932) (lf 11745419427) (lf 11745419427)) (node (lf 12685090977) (lf 9150611976940543574062) (lf 12685090977) (lf 12685090977)) (node (lf 68725718556749) (lf 1022407286104293408) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 12013756563) (lf 3277089) (lf 6936714450018637217824) (lf 12013756563)) (node (lf 6936768500368374268044) (lf 1144027563976278094) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028805) (lf 9150566947541339553850) (lf 7047028805) (lf 7047028805)) (node (lf 811075) (lf 936852083230507068) (lf 811075) (lf 811075))) (node (node (lf 14698373275) (lf 3490125) (lf 8117540260117842952228) (lf 14698373275)) (node (lf 33538661834789) (lf 1144050653720461432) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929465414) (lf 1117010363385823316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693645) (lf 7969876222341210996748) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1613957) (lf 1135043461982748852) (lf 5903633724897170210836) (lf 1613957)) (node (lf 8191210140627843072142) (lf 112159112134663) (lf 999917871512141912) (lf 8191210140627843072142)) (node (lf 12685107381) (lf 9298086849239174463532) (lf 12685107381) (lf 12685107381)) (node (lf 9076770979996205891734) (lf 1022431474152505358) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1171471) (lf 1040505) (lf 6936804516513626652694) (lf 1171471)) (node (lf 11342766245) (lf 1144013270459334708) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 1022408385884373028) (lf 8523603999) (lf 8523603999))) (node (node (lf 10256777031044749778950) (lf 3522861) (lf 7010609512704666730528) (lf 10256777031044749778950)) (node (lf 91277957943849737030778894) (lf 139646903238740) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107521035) (lf 9371873843126332932172) (lf 6107521035) (lf 6107521035)) (node (lf 1062975421309026468) (lf 1022439173955239998) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14832328845) (lf 3473751) (lf 8117414165925346115632) (lf 14832328845)) (node (lf 134702591025301) (lf 7600869293167915466782) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191291231262545068174) (lf 1144052852273938516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 6936651389728249266190) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 335897) (lf 2023655) (lf 7010501419716539875348) (lf 335897)) (node (lf 11476967587) (lf 1144001175697211422) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 9298276000423524368428) (lf 16980091061) (lf 16980091061)) (node (lf 1117012018962432152) (lf 1022431474555158548) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 2214731791) (lf 3326217) (lf 8117540252421261557782) (lf 2214731791)) (node (lf 11611234443) (lf 1144016568860000314) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 9371927873127721943092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699612319) (lf 1022420480646676518) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 3825410069) (lf 3211577) (lf 7969930276531855818784) (lf 3825410069)) (node (lf 8781505959233624260750) (lf 1035947767908483077) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 9150611993433217990732) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 999917871176597592) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 990895282450497676) (lf 3391845) (lf 8191345261806441168952) (lf 990895282450497676)) (node (lf 12819259543) (lf 8043708244528061857822) (lf 12819259543) (lf 12819259543)) (node (lf 1728595) (lf 9298194960918998990938) (lf 1728595) (lf 1728595)) (node (lf 16040730801) (lf 6051252710184853962766) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 1384601) (lf 136905708208312) (lf 7969840197942238478356) (lf 1384601)) (node (lf 125905692598437) (lf 1135001672419213319) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 9298077843139431333934) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 1022435872735952918) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11879587985) (lf 3326229) (lf 8191147086930162090010) (lf 11879587985)) (node (lf 90673421238059478307651596) (lf 1144026463994478599) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 8486430117691059191866) (lf 127008023060679) (lf 127008023060679)) (node (lf 778321) (lf 1022435874480783408) (lf 778321) (lf 778321))) (node (node (lf 50029859659795) (lf 3178821) (lf 8117396144929766834212) (lf 50029859659795)) (node (lf 1450129) (lf 1135032459483644004) (lf 1450129) (lf 1450129)) (node (lf 121510062301325) (lf 9150566958536455831630) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 8191048000041778364428) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 34636696870927) (lf 3457387) (lf 972880880585080892) (lf 34636696870927)) (node (lf 1405189058262794264) (lf 9298140884738121613342) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 51133264076821) (lf 1022398488668962828) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 738668411193950222) (lf 2023669) (lf 2023669)))))) (node (node (node (node (node (lf 286731) (lf 2056439) (lf 8191147080333092323342) (lf 286731)) (node (lf 52231030431767) (lf 3359091) (lf 8117450202418946539582) (lf 52231030431767)) (node (lf 1515673) (lf 9371972897029367824414) (lf 1515673) (lf 1515673)) (node (lf 102762974726248130400632852) (lf 1022408384273760268) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1006739467) (lf 1007675) (lf 8117423157731438084116) (lf 1006739467)) (node (lf 8412526040113556504708) (lf 95663149137927) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911243935) (lf 1026916379263664174) (lf 105015911243935) (lf 105015911243935)) (node (lf 9224371956382669815962) (lf 1022407285701640218) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1812111379) (lf 3293463) (lf 8191201130125690634266) (lf 1812111379)) (node (lf 95119232770189) (lf 981897977390645326) (lf 95119232770189) (lf 95119232770189)) (node (lf 7896134315035445444742) (lf 1026922976333430842) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761937) (lf 1022420481854636088) (lf 761937) (lf 761937))) (node (node (lf 10404368998033136959498) (lf 3342661) (lf 7969840206738331500580) (lf 10404368998033136959498)) (node (lf 1482931) (lf 1135033558861054054) (lf 1482931) (lf 1482931)) (node (lf 8117504253868195217548) (lf 9298185947122674466894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 8117288045344570212364) (lf 1941675) (lf 1941675)))) (node (node (node (lf 1597587) (lf 8389566549) (lf 882783599270068238) (lf 1597587)) (node (lf 122606218076311) (lf 3506557) (lf 972885278631592004) (lf 122606218076311)) (node (lf 9224227824150620029098) (lf 837764094328520748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441748167) (lf 1022405085873045518) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 42334217707533) (lf 8523800671) (lf 7231844335302459260950) (lf 42334217707533)) (node (lf 1384489) (lf 1026919680013271092) (lf 1384489) (lf 1384489)) (node (lf 104466222612640) (lf 9371981913024715604014) (lf 104466222612640) (lf 104466222612640)) (node (lf 138553297944780) (lf 1022420480244023328) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 46732801155093) (lf 3260709) (lf 738678306798600224) (lf 46732801155093)) (node (lf 8707709976289488437388) (lf 119855693643860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399367) (lf 9298185936127558189114) (lf 14027399367) (lf 14027399367)) (node (lf 1859747) (lf 990895278759051324) (lf 1859747) (lf 1859747))) (node (node (lf 120409073901723) (lf 3490127) (lf 792724800862027814) (lf 120409073901723)) (node (lf 31339638464533) (lf 1144052852273938439) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858300615) (lf 1117012562409111636) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941733) (lf 5534689832924518449166) (lf 1941733) (lf 1941733)))) (node (node (node (lf 581639) (lf 8523800679) (lf 5903651739295679725588) (lf 581639)) (node (lf 1297054836638023696) (lf 927828393583034398) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12685107381) (lf 1135001672419541036) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882133) (lf 1022399588717477908) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 113810124972175) (lf 3260675) (lf 7305757412386998288406) (lf 113810124972175)) (node (lf 12416589993) (lf 102263641767994) (lf 12416589993) (lf 12416589993)) (node (lf 55530505183301) (lf 963869282075836468) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232909873183) (lf 1022421580024102948) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 10671546515) (lf 3178801) (lf 7231979448788838760480) (lf 10671546515)) (node (lf 105015240155279) (lf 1026938371845161046) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893198019) (lf 1117004865827668044) (lf 13893198019) (lf 13893198019)) (node (lf 65427989127239) (lf 1022438074846249028) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12684894349) (lf 3440987) (lf 7010609525898806263864) (lf 12684894349)) (node (lf 9002839869819446395028) (lf 9297969747952281223198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712209) (lf 9298185951520720978006) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 8117243010447808053262) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1187975) (lf 8121032793) (lf 738671709728833556) (lf 1187975)) (node (lf 29140078338083) (lf 918828890909671468) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705567) (lf 9371756733043346669614) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909905947) (lf 1022401787874983958) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 5435957261) (lf 3293453) (lf 6936696432321592819738) (lf 5435957261)) (node (lf 12550758539) (lf 963882479503720524) (lf 12550758539) (lf 12550758539)) (node (lf 56630151028807) (lf 9150620987438333214772) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144036915530088654) (lf 1022435873809694758) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10268893333) (lf 3359035) (lf 8191345248612301635616) (lf 10268893333)) (node (lf 11215841098488869093392) (lf 1135026961187028999) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100344827885064449117683724) (lf 9371981929517390020684) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751456828358694338600) (lf 124809334554716) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 34636831121435) (lf 3359079) (lf 855787290273235004) (lf 34636831121435)) (node (lf 855785096216887446) (lf 1026907583170641950) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6107619411) (lf 9298194966416557129828) (lf 6107619411) (lf 6107619411)) (node (lf 130857723101360) (lf 7231844330904412749838) (lf 130857723101360) (lf 130857723101360))))) (node (node (node (node (lf 1138821) (lf 2056419) (lf 7674692289463813898254) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 3506547) (lf 7969930293024530235454) (lf 86441664369572064459407374)) (node (lf 12416622745) (lf 9298275992726942973982) (lf 12416622745) (lf 12416622745)) (node (lf 52232775721043) (lf 1022420478901846028) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 9597722763) (lf 2056379) (lf 8191291198819703324692) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 1135002772535476270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551768223) (lf 9150548926545760272430) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389369947) (lf 1022421579353014298) (lf 8389369947) (lf 8389369947))) (node (node (lf 10134659219) (lf 3277083) (lf 8117450182627737239578) (lf 10134659219)) (node (lf 130304007577765) (lf 1035941173053407310) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 1144016568389894202) (lf 1646665) (lf 1646665)) (node (lf 5973352481) (lf 1022438074040942648) (lf 5973352481) (lf 5973352481))) (node (node (lf 10671579275) (lf 3260743) (lf 8117423166527531106340) (lf 10671579275)) (node (lf 1532083) (lf 1144040758115811430) (lf 1532083) (lf 1532083)) (node (lf 8707854109071898083468) (lf 9371981930616901648462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 8191093036038052151308) (lf 1958059) (lf 1958059)))) (node (node (node (lf 106501) (lf 7852433461) (lf 8117504219226196017166) (lf 106501)) (node (lf 105014031999119) (lf 3408255) (lf 8117540278809540624454) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 9297996777246626889772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610110881943) (lf 1022418280012775438) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 9887797121270329483268) (lf 1148555360443678942) (lf 8191075027137100775446) (lf 9887797121270329483268)) (node (lf 7046766631) (lf 1116991672695062580) (lf 7046766631) (lf 7046766631)) (node (lf 4765294659) (lf 837768492375031860) (lf 4765294659) (lf 4765294659)) (node (lf 8523604059) (lf 1022425977802244128) (lf 8523604059) (lf 8523604059))) (node (node (lf 12147925139) (lf 3227943) (lf 8117360113933724549152) (lf 12147925139)) (node (lf 34637904994319) (lf 136348368306260) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564335817) (lf 9371981919621785370682) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280644) (lf 103361073143868) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805797005) (lf 3424597) (lf 8191210143922015158310) (lf 10805797005)) (node (lf 93091568007182266614972436) (lf 9297933719155262193694) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 114912858267791) (lf 1135032458745249876) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 6789068429939049660430) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1630343) (lf 16712130791) (lf 6936696429023057936404) (lf 1630343)) (node (lf 10805829785) (lf 963857190736281630) (lf 10805829785) (lf 10805829785)) (node (lf 1548469) (lf 9371927868729675431980) (lf 1548469) (lf 1548469)) (node (lf 103972048106303450790821912) (lf 1022413882368851988) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 6420178585566483398790) (lf 3547567) (lf 8191201127926667378710) (lf 6420178585566483398790)) (node (lf 3959791659) (lf 1026922978548154426) (lf 3959791659) (lf 3959791659)) (node (lf 97926681079912863791333380) (lf 1135006070466052148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364418591) (lf 1022435873675477028) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 8117423164328507850784) (lf 7895918115861830975622)) (node (lf 105015105872015) (lf 1117010364258517078) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698504331) (lf 9298122895628379537484) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798886) (lf 1022438074980466758) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14832279693) (lf 3318163) (lf 8117414170323392626744) (lf 14832279693)) (node (lf 12416606359) (lf 9297996769550045495326) (lf 12416606359) (lf 12416606359)) (node (lf 14027448525) (lf 9298276023513268551766) (lf 14027448525) (lf 14027448525)) (node (lf 1958063) (lf 6789095451536813932558) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1187973) (lf 113643491687329514818043960) (lf 7010591491709087449108) (lf 1187973)) (node (lf 55528894308389) (lf 981879285692973100) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 7896044228741662457902) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 1022413882503069718) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 9731956877) (lf 3244303) (lf 7969714100451206758426) (lf 9731956877)) (node (lf 24741897609229) (lf 1117004866700378188) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217785703672605851654) (lf 9372062981116543303732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915261587614) (lf 1022418282294476848) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10805780629) (lf 3506491) (lf 6789194542823244169252) (lf 10805780629)) (node (lf 11879702701) (lf 1035953265466703877) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082885) (lf 1117005965339295822) (lf 114912724082885) (lf 114912724082885)) (node (lf 892971) (lf 6493893502061884063756) (lf 892971) (lf 892971))) (node (node (lf 52229017165847) (lf 3228009) (lf 8191237177614407335996) (lf 52229017165847)) (node (lf 1107989974287171734) (lf 8043744273325080887326) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14430134467) (lf 9372081021903331885156) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 8191075022739054264334) (lf 958515) (lf 958515))))) (node (node (node (node (lf 1138823) (lf 1728691) (lf 7305766415188206534670) (lf 1138823)) (node (lf 122606352326811) (lf 3449251) (lf 8191327250706466537534) (lf 122606352326811)) (node (lf 1531963) (lf 9150368781461153497132) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 1022431474018287628) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 10403045515) (lf 114852565098911132447113276) (lf 7231817313704694988822) (lf 10403045515)) (node (lf 11745435815) (lf 1144009971924451374) (lf 11745435815) (lf 11745435815)) (node (lf 12819308705) (lf 9298140893534214635566) (lf 12819308705) (lf 12819308705)) (node (lf 6241820749) (lf 1022438072027676698) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403111059) (lf 3178785) (lf 8191327230915257237530) (lf 10403111059)) (node (lf 103915460010125) (lf 1135020364117164039) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028807) (lf 9298122885732774887482) (lf 7047028807) (lf 7047028807)) (node (lf 1859683) (lf 1022424880169648188) (lf 1859683) (lf 1859683))) (node (node (lf 14698111123) (lf 3391821) (lf 8117450188125295378468) (lf 14698111123)) (node (lf 12550824083) (lf 1135043453861691399) (lf 12550824083) (lf 12550824083)) (node (lf 44535523106831) (lf 981902372551442516) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 8117414146134136815628) (lf 9224444023323630321834) (lf 9224444023323630321834)))) (node (node (node (lf 1155205) (lf 16980549861) (lf 990869990327156750) (lf 1155205)) (node (lf 8191075032088930599054) (lf 3539327) (lf 8191327260602071187536) (lf 8191075032088930599054)) (node (lf 68723570860077) (lf 9298077842039919706156) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002144061571270) (lf 1130507969604599822) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13758505101) (lf 9408965512754617893054) (lf 8117306065240637866006) (lf 13758505101)) (node (lf 3825606697) (lf 1144013269854748677) (lf 3825606697) (lf 3825606697)) (node (lf 14161584323) (lf 9371783757939645825076) (lf 14161584323) (lf 14161584323)) (node (lf 6376054815) (lf 1022438072430329888) (lf 6376054815) (lf 6376054815))) (node (node (lf 10256524826167014998022) (lf 3375405) (lf 7969822190140798730272) (lf 10256524826167014998022)) (node (lf 91277957943850287122169894) (lf 138546787287047) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107537483) (lf 8412643151291691417676) (lf 6107537483) (lf 6107537483)) (node (lf 134705543946405) (lf 1022435875420307518) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 12684845205) (lf 3359063) (lf 7010591507102250238000) (lf 12684845205)) (node (lf 103915996995733) (lf 9371729702649489375262) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609439662223) (lf 1144040757645852756) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484269) (lf 5903633721598635327502) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 204817) (lf 17114783959) (lf 8191075026037589147668) (lf 204817)) (node (lf 2617548835) (lf 1116979578067157022) (lf 2617548835) (lf 2617548835)) (node (lf 2072765) (lf 9150620983040286703660) (lf 2072765) (lf 2072765)) (node (lf 119311374549144) (lf 1022421578950361108) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 7600842271574514024582) (lf 3227913) (lf 8191210135125922136086) (lf 7600842271574514024582)) (node (lf 11745468587) (lf 1135009369000722437) (lf 11745468587) (lf 11745468587)) (node (lf 125907840311491) (lf 9371909858729212428340) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099679) (lf 1022413883576811558) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 3825410071) (lf 3506485) (lf 8117450185926272122912) (lf 3825410071)) (node (lf 8781442908838841073806) (lf 1144031962022789206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 9150566957436944203852) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846502) (lf 1022438075651555408) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 990879889287708812) (lf 3490145) (lf 7674728341350577111096) (lf 990879889287708812)) (node (lf 12416508055) (lf 9298077834343338311710) (lf 12416508055) (lf 12416508055)) (node (lf 14027432137) (lf 9150612001129799385178) (lf 14027432137) (lf 14027432137)) (node (lf 17114718415) (lf 7969687072256372719630) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1253521) (lf 136905708437688) (lf 7010609506107596963860) (lf 1253521)) (node (lf 88255274414891845003001860) (lf 1116987274514333740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564831) (lf 9297996778346138517550) (lf 1564831) (lf 1564831)) (node (lf 122610379350219) (lf 1022424877619511318) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 10805715085) (lf 3195157) (lf 7231862351899992031258) (lf 10805715085)) (node (lf 33538124849165) (lf 1135019265344110668) (lf 33538124849165) (lf 33538124849165)) (node (lf 113812943986883) (lf 9298077849736501100602) (lf 113812943986883) (lf 113812943986883)) (node (lf 6376071249) (lf 1022424879364341808) (lf 6376071249) (lf 6376071249))) (node (node (lf 14563942553) (lf 3350935) (lf 792723701350400036) (lf 14563942553)) (node (lf 1450157) (lf 1117018060974129252) (lf 1450157) (lf 1450157)) (node (lf 121510062301381) (lf 8412679181188222074958) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 6936642381429482881036) (lf 909355) (lf 909355))) (node (node (lf 17044242358287) (lf 3359083) (lf 936852083566051388) (lf 17044242358287)) (node (lf 1405189058262892584) (lf 9371909846634584522782) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 981902380672499858) (lf 9372081032898448162936) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811091) (lf 7231862345302922264590) (lf 811091) (lf 811091))))) (node (node (node (node (lf 1204363) (lf 8121131109) (lf 8191210130727875624974) (lf 1204363)) (node (lf 105014166282383) (lf 3375485) (lf 7969930296323065118788) (lf 105014166282383)) (node (lf 94905178124558541550600218) (lf 810742496564248620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151126) (lf 124803965845516) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13624369291) (lf 1139548160517701820) (lf 8191048005539336503318) (lf 13624369291)) (node (lf 127005338427555) (lf 98965106884660) (lf 127005338427555) (lf 127005338427555)) (node (lf 12685025441) (lf 9298185929530488422446) (lf 12685025441) (lf 12685025441)) (node (lf 139103053766861) (lf 1022408385615937568) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 14161240211) (lf 3359011) (lf 7010501426313609642016) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 1144027563506122759) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973352521) (lf 9298140900131284402234) (lf 5973352521) (lf 5973352521)) (node (lf 811043) (lf 1022431477239513148) (lf 811043) (lf 811043))) (node (node (lf 102815008776339) (lf 3359055) (lf 972867686445547556) (lf 102815008776339)) (node (lf 33538661834773) (lf 1144050653250650119) (lf 33538661834773) (lf 33538661834773)) (node (lf 100948774286038799349235726) (lf 1135024762163740756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315693613) (lf 8117450174931155845132) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1105927) (lf 2023543) (lf 6789077440436839301140) (lf 1105927)) (node (lf 8191210140077751713934) (lf 136348368306183) (lf 999920070535397468) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 9371873825534146887724) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061472918) (lf 1022435872199081998) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 25840603766799) (lf 1024121) (lf 8117396137233185439766) (lf 25840603766799)) (node (lf 11879653543) (lf 918836587625283642) (lf 11879653543) (lf 11879653543)) (node (lf 46734412128323) (lf 8412643138097551884340) (lf 46734412128323) (lf 46734412128323)) (node (lf 52232909938767) (lf 1022413883442593828) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10256777031044682629126) (lf 3408175) (lf 7674692299359418548256) (lf 10256777031044682629126)) (node (lf 97318524510375) (lf 139646433132551) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893214411) (lf 963882476215369804) (lf 13893214411) (lf 13893214411)) (node (lf 9003074083391570215076) (lf 124807321288766) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14832607387) (lf 3490135) (lf 8191201142220318539824) (lf 14832607387)) (node (lf 103915996881045) (lf 810734799982854174) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781587041621250719886) (lf 9298140915524447191126) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 7010438366023221690382) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 598041) (lf 2023639) (lf 7231862348601457147924) (lf 598041)) (node (lf 12013838499) (lf 1144001175831429150) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 9372062976718496792620) (lf 16980091053) (lf 16980091053)) (node (lf 136354006106264) (lf 1022435872601735188) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 3288473615) (lf 3178765) (lf 8191345243114743496726) (lf 3288473615)) (node (lf 11745452195) (lf 1144016568994218042) (lf 11745452195) (lf 11745452195)) (node (lf 1026930679425286276) (lf 8486529193584326639668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140202699579599) (lf 1022421580158320678) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5972893717) (lf 3227961) (lf 8117504229121800667168) (lf 5972893717)) (node (lf 1450033) (lf 1117012563281772634) (lf 1450033) (lf 1450033)) (node (lf 51132727140365) (lf 9298185946023162839116) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731273498697) (lf 1022439175700070488) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 990895282853150860) (lf 3424613) (lf 7674701321951836094524) (lf 990895282853150860)) (node (lf 12013854871) (lf 9298086841542593069086) (lf 12013854871) (lf 12013854871)) (node (lf 5839167571) (lf 9298276025712291807322) (lf 5839167571) (lf 5839167571)) (node (lf 15906513073) (lf 6493974567954688507918) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 1646745) (lf 136905573990584) (lf 8117414150532183326740) (lf 1646745)) (node (lf 125906229502117) (lf 1135001673158066220) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9371864819434403758126) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 1022438071759241238) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 14027071633) (lf 3162391) (lf 8191183115727181119514) (lf 14027071633)) (node (lf 90673421238057828838834188) (lf 1144026464598868044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118211393151171) (lf 9150512904345811009594) (lf 118211393151171) (lf 118211393151171)) (node (lf 6376005665) (lf 1022438073504071728) (lf 6376005665) (lf 6376005665))) (node (node (lf 50029859659787) (lf 3195205) (lf 828752498369429540) (lf 50029859659787)) (node (lf 1466419) (lf 1144039658604183652) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 9298140911126400680014) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 6051252709085342334988) (lf 1958125) (lf 1958125))) (node (node (lf 52228882915343) (lf 3506539) (lf 8191345264005464424508) (lf 52228882915343)) (node (lf 1515701) (lf 9371927861033094037534) (lf 1515701) (lf 1515701)) (node (lf 48933972254741) (lf 1022399588180606988) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 8191102044336818536462) (lf 2056437) (lf 2056437)))))) (node (node (node (node (node (lf 286739) (lf 2023651) (lf 8191183109130111352846) (lf 286739)) (node (lf 52231030431759) (lf 3391859) (lf 8191237178713918963774) (lf 52231030431759)) (node (lf 2039993) (lf 9150620975343705309214) (lf 2039993) (lf 2039993)) (node (lf 102762974726246480931749908) (lf 1022413881831981068) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 1812045835) (lf 2072827) (lf 8191210134026410508308) (lf 1812045835)) (node (lf 8412526040113757855876) (lf 1116988374025961518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 1116988373153251374) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 1022408385213284378) (lf 1810525) (lf 1810525))) (node (node (lf 3422724115) (lf 3326231) (lf 7969849208440028119066) (lf 3422724115)) (node (lf 103915460059277) (lf 981897977524863054) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486430125394151096454) (lf 1035930175722389562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6241787937) (lf 1022424879901212728) (lf 6241787937) (lf 6241787937))) (node (node (lf 10404369013426501148690) (lf 3162439) (lf 8117414159328276348964) (lf 10404369013426501148690)) (node (lf 12550840499) (lf 1135033558256893959) (lf 12550840499) (lf 12550840499)) (node (lf 8707800064226900869260) (lf 9371972923417646891086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 8191075021639542636556) (lf 1958115) (lf 1958115)))) (node (node (node (lf 1597603) (lf 8389566517) (lf 7969885230639977381902) (lf 1597603)) (node (lf 105014032031887) (lf 3539325) (lf 8191345268403510935620) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 8043618180232095678508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441748119) (lf 1022407284896333838) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 9887652990688889487364) (lf 8523800639) (lf 7674566193072293806102) (lf 9887652990688889487364)) (node (lf 2751782949) (lf 1035926877187244037) (lf 2751782949) (lf 2751782949)) (node (lf 104466222547104) (lf 9298276001523035996206) (lf 104466222547104) (lf 104466222547104)) (node (lf 1826911) (lf 1022421579755667488) (lf 1826911) (lf 1826911))) (node (node (lf 10182836929063844724740) (lf 3309861) (lf 7010555469509138186272) (lf 10182836929063844724740)) (node (lf 1433647) (lf 119855827861588) (lf 1433647) (lf 1433647)) (node (lf 14564270279) (lf 9371972912422530613306) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 1022438074309378108) (lf 1876069) (lf 1876069))) (node (node (lf 120409073868939) (lf 3539279) (lf 828753597881057318) (lf 120409073868939)) (node (lf 33538661720085) (lf 1144052852877934716) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609573945547) (lf 1135026961187029076) (lf 122609573945547) (lf 122609573945547)) (node (lf 2072813) (lf 5682263785514463297550) (lf 2072813) (lf 2072813)))) (node (node (node (lf 1171591) (lf 8523800663) (lf 8191048004439824875540) (lf 1171591)) (node (lf 10805829785) (lf 927828393717252126) (lf 10805829785) (lf 10805829785)) (node (lf 12685107373) (lf 1144008871808499756) (lf 12685107373) (lf 12685107373)) (node (lf 5973401673) (lf 1022405086275698708) (lf 5973401673) (lf 5973401673))) (node (node (lf 96217938911371) (lf 3326211) (lf 7674692293861860409366) (lf 96217938911371)) (node (lf 828759099802173604) (lf 963872583764852794) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 55531042054213) (lf 981883680853753908) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825364451359) (lf 1022424878559035428) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 118208171532435) (lf 3211569) (lf 7305766425083811184672) (lf 118208171532435)) (node (lf 131403519221903) (lf 1035945570965700694) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698537163) (lf 1135019264605585484) (lf 14698537163) (lf 14698537163)) (node (lf 65427989127207) (lf 1022439174357893188) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14832377997) (lf 3473755) (lf 7305757431078695960632) (lf 14832377997)) (node (lf 9002857884217955877012) (lf 9371756724247253647390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436465229) (lf 9371972927815693402198) (lf 5436465229) (lf 5436465229)) (node (lf 1958119) (lf 8191029986742780477454) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1253511) (lf 8121032761) (lf 6789194534027151147028) (lf 1253511)) (node (lf 55528357404707) (lf 927836090164428844) (lf 55528357404707) (lf 55528357404707)) (node (lf 69823216607263) (lf 7527109347266800336942) (lf 69823216607263) (lf 69823216607263)) (node (lf 52232909840411) (lf 1022405086409916438) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 3288604689) (lf 3326221) (lf 7010483408616565243930) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 981896878013235276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630687899719) (lf 9298194940028278063156) (lf 56630687899719) (lf 56630687899719)) (node (lf 1004422578034032798) (lf 1022438072832983078) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10805780631) (lf 3391803) (lf 990879885931806752) (lf 10805780631)) (node (lf 1369121227842879504) (lf 1135026961925505114) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 100344827939109294114947084) (lf 9298276018015710412876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196222757367775272) (lf 124809468772446) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 52229017165851) (lf 3424615) (lf 7674728343549600366652) (lf 52229017165851)) (node (lf 1107989974287270054) (lf 1116979577060229150) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6107586627) (lf 9371981942711529554020) (lf 6107586627) (lf 6107586627)) (node (lf 15973613744) (lf 7674566188674247294990) (lf 15973613744) (lf 15973613744))))) (node (node (node (node (lf 1204357) (lf 2056371) (lf 7969840194643703595022) (lf 1204357)) (node (lf 88521357615255) (lf 3539315) (lf 8117504245614475083838) (lf 88521357615255)) (node (lf 16711622837) (lf 9372062969021915398174) (lf 16711622837) (lf 16711622837)) (node (lf 52232775721031) (lf 1022421578413490188) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 10403029131) (lf 2072701) (lf 5903651740395191353366) (lf 10403029131)) (node (lf 10847144904496058220550) (lf 1135002771930857479) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819341489) (lf 9298122879135705120814) (lf 12819341489) (lf 12819341489)) (node (lf 51133398294605) (lf 1130507970409906202) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 10403094675) (lf 3408159) (lf 7969930273233320935450) (lf 10403094675)) (node (lf 103915728511117) (lf 1117005966212005966) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528773) (lf 8043744288718243676218) (lf 4899528773) (lf 4899528773)) (node (lf 729121) (lf 124806918635576) (lf 729121) (lf 729121))) (node (node (lf 12550660251) (lf 3293511) (lf 8191210142822503530532) (lf 12550660251)) (node (lf 1466531) (lf 1144040758250029158) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 9298276019115222040654) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 6936768482219049484300) (lf 1859787) (lf 1859787)))) (node (node (node (lf 172037) (lf 16980582645) (lf 8117540248023215046670) (lf 172037)) (node (lf 122606218043535) (lf 3441023) (lf 8191327255104513048646) (lf 122606218043535)) (node (lf 1548349) (lf 9371783753541599313964) (lf 1548349) (lf 1548349)) (node (lf 135804250415303) (lf 846754801915494414) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 11610988683) (lf 1148555360443678910) (lf 720658410730946582) (lf 11610988683)) (node (lf 3288670245) (lf 1135006070465789957) (lf 3288670245) (lf 3288670245)) (node (lf 97322144410151951708749891) (lf 8043618184630142189620) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6376087583) (lf 1022431475360464928) (lf 6376087583) (lf 6376087583))) (node (node (lf 12147957909) (lf 3260711) (lf 6936804522011184791584) (lf 12147957909)) (node (lf 61027123601455) (lf 136348502523988) (lf 61027123601455) (lf 61027123601455)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280612) (lf 124807187071036) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12684894363) (lf 3473749) (lf 8117450189224807006246) (lf 12684894363)) (node (lf 93091568025196665124454420) (lf 9371720695450234617886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609573945487) (lf 1144039658134208596) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 7010429358823966933006) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 139271) (lf 16712130775) (lf 7010483405318030360596) (lf 139271)) (node (lf 10805829777) (lf 981871589111578654) (lf 10805829777) (lf 10805829777)) (node (lf 16980091061) (lf 9150611975841031946284) (lf 16980091061) (lf 16980091061)) (node (lf 136903762043081) (lf 1022418280415428628) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 846759200297549846) (lf 7600770206283894702214)) (node (lf 3959808043) (lf 1026922978682372154) (lf 3959808043) (lf 3959808043)) (node (lf 97926681115941660810297348) (lf 1144013269855010868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364353055) (lf 1022438072698765348) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1253401) (lf 3375413) (lf 8191210140623480274976) (lf 1253401)) (node (lf 131404458745999) (lf 1117010364392734806) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 1022439174492110918) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14832607381) (lf 3375457) (lf 8191201146618365050936) (lf 14832607381)) (node (lf 12819308711) (lf 9371783745845017919518) (lf 12819308711) (lf 12819308711)) (node (lf 114912858316945) (lf 9372062999808240975958) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 7010456380421731205134) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1253509) (lf 136905775325369) (lf 7674674278363839266836) (lf 1253509)) (node (lf 55528894341157) (lf 1026915279751708677) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 8043618181331607306286) (lf 12819325087) (lf 12819325087)) (node (lf 104576584816600607743361050) (lf 846759199962005526) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 10805715087) (lf 3260687) (lf 8117288053041151606810) (lf 10805715087)) (node (lf 33538393350181) (lf 1117004866834595916) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821732469624815622) (lf 9372080995515052818484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376104017) (lf 846773493613166640) (lf 6376104017) (lf 6376104017))) (node (node (lf 12416393365) (lf 3522875) (lf 6936768495413189017636) (lf 12416393365)) (node (lf 11879702701) (lf 1035953267547095140) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301387) (lf 1135020364117213262) (lf 121510062301387) (lf 121510062301387)) (node (lf 909411) (lf 6936615359831718608908) (lf 909411) (lf 909411))) (node (node (lf 34636831121423) (lf 3260777) (lf 882808888037507132) (lf 34636831121423)) (node (lf 1107989973884518550) (lf 8412679154799943008286) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14430134419) (lf 9298276032309361573990) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 720654012684435470) (lf 974947) (lf 974947))))) (node (node (node (node (lf 1204359) (lf 9224480056518695862450) (lf 7674701296663068655630) (lf 1204359)) (node (lf 88521357582479) (lf 3473785) (lf 8191345265104976052286) (lf 88521357582479)) (node (lf 34638710399003) (lf 9297942734051098345516) (lf 34638710399003) (lf 34638710399003)) (node (lf 65427317907527) (lf 1022435872064864268) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 11476787339) (lf 1139548161054703836) (lf 7674539171474529533974) (lf 11476787339)) (node (lf 127005338443943) (lf 837768495663366196) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819243169) (lf 9371927869829187059758) (lf 12819243169) (lf 12819243169)) (node (lf 8389369941) (lf 1022439171539320858) (lf 8389369941) (lf 8389369941))) (node (node (lf 12013723795) (lf 3211553) (lf 8191345245313766752282) (lf 12013723795)) (node (lf 130303739076749) (lf 1135020364855738446) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416069) (lf 9371909862027747311674) (lf 5436416069) (lf 5436416069)) (node (lf 827491) (lf 891816086956720188) (lf 827491) (lf 827491))) (node (node (lf 12550627467) (lf 3440973) (lf 8191237164420267802660) (lf 12550627467)) (node (lf 1482805) (lf 1135043454599921784) (lf 1482805) (lf 1482805)) (node (lf 52232238784527) (lf 1026938369496236116) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 8191201122429109239820) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1220741) (lf 16980549813) (lf 999877189581914126) (lf 1220741)) (node (lf 8191210140627843104918) (lf 94567060045829) (lf 8191345275000580702288) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 9371864818334892130348) (lf 68723570810925) (lf 68723570810925)) (node (lf 8191327264458147414166) (lf 1022424877082640398) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 13758734477) (lf 8523849849) (lf 8191093041535610290198) (lf 13758734477)) (node (lf 7046832169) (lf 1144013270325116980) (lf 7046832169) (lf 7046832169)) (node (lf 14161600707) (lf 9150503893848021368884) (lf 14161600707) (lf 14161600707)) (node (lf 8523604047) (lf 1022439171941974048) (lf 8523604047) (lf 8523604047))) (node (node (lf 84023517438318590189256710) (lf 3440941) (lf 8191183119025716002848) (lf 84023517438318590189256710)) (node (lf 91277957880799342247591950) (lf 138547525812308) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5167996939) (lf 9150512914241415659596) (lf 5167996939) (lf 5167996939)) (node (lf 1099008066820260036) (lf 1022438074443595838) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14832328853) (lf 3408215) (lf 828759095439196208) (lf 14832328853)) (node (lf 103916265447589) (lf 6862999530218191224862) (lf 103916265447589) (lf 103916265447589)) (node (lf 131406606491791) (lf 1135043453861691476) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906480301) (lf 6124994650483552600078) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 335889) (lf 2089207) (lf 6493992585651732906004) (lf 335889)) (node (lf 87650737709102135901454371) (lf 1134993976442454046) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685058221) (lf 9298194935630231552044) (lf 12685058221) (lf 12685058221)) (node (lf 136354006220952) (lf 1022424877485293588) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 1187857) (lf 3260681) (lf 7674728322658879438870) (lf 1187857)) (node (lf 11611234467) (lf 1135009369605242938) (lf 11611234467) (lf 11611234467)) (node (lf 125907840344261) (lf 9150566944242804670516) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612367) (lf 1022418281623388198) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5972893719) (lf 3522869) (lf 882793494874718240) (lf 5972893719)) (node (lf 8781505959783715651726) (lf 1144031962157006934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132458688525) (lf 9298140910026889052236) (lf 51132458688525) (lf 51132458688525)) (node (lf 1108012517094375590) (lf 124808529248336) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 990895282853200020) (lf 3514795) (lf 882806689014251576) (lf 990895282853200020)) (node (lf 16577405095) (lf 9371864810638310735902) (lf 16577405095) (lf 16577405095)) (node (lf 14027432081) (lf 9298185953719744233562) (lf 14027432081) (lf 14027432081)) (node (lf 17114718383) (lf 8117261024846317568014) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1384593) (lf 1121531563521802424) (lf 7231970434992514236436) (lf 1384593)) (node (lf 99517145063587) (lf 1135001672419213317) (lf 99517145063587) (lf 99517145063587)) (node (lf 2089151) (lf 9371783754641110941742) (lf 2089151) (lf 2089151)) (node (lf 122610379350171) (lf 1022425977131155478) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 11879456909) (lf 3277077) (lf 8191093043734633545754) (lf 11879456909)) (node (lf 90673421238059478307651620) (lf 1144026463994478597) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118211393167559) (lf 9371864826031473524794) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 1022425978875985968) (lf 778329) (lf 778329))) (node (node (lf 14564139161) (lf 3547567) (lf 7010591500505180471332) (lf 14564139161)) (node (lf 11879686289) (lf 1135032458745249797) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323589) (lf 9298122896727891165262) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 8117234002149041668108) (lf 811083) (lf 811083))) (node (node (lf 34636696870935) (lf 3391851) (lf 8117540273311982485564) (lf 34636696870935)) (node (lf 1405189058262892568) (lf 8412697169198452523038) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 51132995624981) (lf 138001326563388) (lf 51132995624981) (lf 51132995624981)) (node (lf 679987) (lf 7305649321597894688782) (lf 679987) (lf 679987))))) (node (node (node (node (lf 1335435) (lf 8121131093) (lf 7305793436785970806798) (lf 1335435)) (node (lf 122606352326799) (lf 3416479) (lf 8117504248913009967172) (lf 122606352326799)) (node (lf 94905178115550791936065562) (lf 8043591158634331406380) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511405016791359471638) (lf 1022398488803180558) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 7453250302387237781643) (lf 9335178535360133824700) (lf 6789122477532624715798) (lf 7453250302387237781643)) (node (lf 15503515811) (lf 963869285229969460) (lf 15503515811) (lf 15503515811)) (node (lf 12416589985) (lf 9371972905825460846638) (lf 12416589985) (lf 12416589985)) (node (lf 14832853197) (lf 1022413883174158368) (lf 14832853197) (lf 14832853197))) (node (node (lf 7748434236364146507923) (lf 3457315) (lf 7231862355198526914592) (lf 7748434236364146507923)) (node (lf 8707655931444491223180) (lf 1144027564110495822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 9371927876426256826426) (lf 7047094345) (lf 7047094345)) (node (lf 1876195) (lf 972880880249536572) (lf 1876195) (lf 1876195))) (node (node (lf 120407194820755) (lf 3408207) (lf 8191345250811324891172) (lf 120407194820755)) (node (lf 29140480991253) (lf 1144050653854679160) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 1144031961552699476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 8191237151226128269324) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 122887) (lf 8523817079) (lf 6936651393026784149524) (lf 122887)) (node (lf 1318945) (lf 138547525812229) (lf 1318945) (lf 1318945)) (node (lf 1548475) (lf 963864884029325356) (lf 1548475) (lf 1548475)) (node (lf 9076798001593970114710) (lf 1022438071222370318) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 43433863667727) (lf 3162371) (lf 8191183113528157863958) (lf 43433863667727)) (node (lf 12416524455) (lf 927843786880041018) (lf 12416524455) (lf 12416524455)) (node (lf 55530505150531) (lf 9150512901047276126260) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825364451415) (lf 1022418281489170468) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 10671562903) (lf 3457327) (lf 7969840204539308245024) (lf 10671562903)) (node (lf 97318524510351) (lf 139647037456468) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980291) (lf 981896874993287244) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 1022425980218163268) (lf 1892455) (lf 1892455))) (node (node (lf 10805747853) (lf 3211609) (lf 8191210149419573297200) (lf 10805747853)) (node (lf 6936804533563976614036) (lf 7896017198347805163550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8781650092566125297806) (lf 9371927891819419615318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 7231799294908138962958) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 598057) (lf 2039929) (lf 7674584206371291693076) (lf 598057)) (node (lf 11476983971) (lf 810742499852582956) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1022438071625023508) (lf 1794139) (lf 1794139))) (node (node (lf 5435957263) (lf 3195149) (lf 990874388373667862) (lf 5435957263)) (node (lf 12550791339) (lf 927853682484691020) (lf 12550791339) (lf 12550791339)) (node (lf 1026932878448541828) (lf 9150611980239078457396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 122609976598687) (lf 1022424878693253158) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 3825475609) (lf 3277113) (lf 8191291205416773091360) (lf 3825475609)) (node (lf 26941189365801) (lf 1117012563415990362) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132458639373) (lf 9371972922318135263308) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273498665) (lf 124809066119256) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302559) (lf 3457381) (lf 7969849227131725791292) (lf 1302559)) (node (lf 12819161239) (lf 9371873817837565493278) (lf 12819161239) (lf 12819161239)) (node (lf 6107603027) (lf 9372063002007264231514) (lf 6107603027) (lf 6107603027)) (node (lf 15973843152) (lf 6789122473134578204686) (lf 15973843152) (lf 15973843152)))) (node (node (node (lf 1646761) (lf 1024123) (lf 8191201126827155750932) (lf 1646761)) (node (lf 6641602578041397330052) (lf 1144008871808172037) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 8412643134799017001006) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 1022439171270885398) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 14027202705) (lf 3211543) (lf 7010609509406131847194) (lf 14027202705)) (node (lf 97318390292645) (lf 113258758045774) (lf 97318390292645) (lf 97318390292645)) (node (lf 127007486173379) (lf 9298086856935755857978) (lf 127007486173379) (lf 127007486173379)) (node (lf 778273) (lf 1022439173015715888) (lf 778273) (lf 778273))) (node (node (lf 50031738740763) (lf 3227973) (lf 7010609514903689986084) (lf 50031738740763)) (node (lf 3959857203) (lf 1144039658738401380) (lf 3959857203) (lf 3959857203)) (node (lf 121509793800333) (lf 9371927887421373104206) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 6493974566855176880140) (lf 1941731) (lf 1941731))) (node (node (lf 52231030431771) (lf 3539307) (lf 999902478349353020) (lf 52231030431771)) (node (lf 12416622745) (lf 8486529181489698734110) (lf 12416622745) (lf 12416622745)) (node (lf 51132995510293) (lf 1022401787203895308) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 6936768483318561112078) (lf 2007267) (lf 2007267)))))))
set_option maxRecDepth 524288 in
private def p34819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c3aa539b8dc24c3a9ccc7cd06e61f829cbc40710a221d29cac71f272927ee58985c500761e3c9ca8b790e2e1e2c29787c111021f841ba837314f22a343ce82cb0ef627ec4fe8a0313ae28c44d2859b09c64e5c4268752a72f2a343e0888100c600440388b850546211427488ab16a2117c231884f15ae101c1c683e6a72b20c439b53939406277a9c8c8b915014e3e45c8ab6a71b101c1e248d594222354030538b889a0f0a9c4c9dd142a28829c3c341054523f650c88fca6d705cc9b54a07943e281c3fc536fa6de240247aca1b11e94e166119383886630ba9c0c8df11a54dfe45c8b8ea6fb22e454a537b820604da9bcc6a90d561ab46bc4d739ae636fc3588d7e9ae71acc35b8d72a6ef4ddc344868b1a8d4dde6ab86951b4d4dd61b483fb12ba25229b9c04900960fba9b8c82b1413285450487f891d32864474536f9422246246fca1b11bd4db60ba936b81f60202799cf330e223aa29b4c4350866297a402c7fd100a101c43a5367858a103c1ba827ea6cb14b4439536381fa02029b0c0b306414d7e22f84a8a6bb010447f8136a6b71a346d04d758d7e1b0c6ba535986ee02029abc04706b54d565be8b7f01014d4e0798080a6a305dc040534f86e612a29a6c37b06f202029a5c2cd086a10729a4c36f268f1f341ab5345a6561a0c3ca85f30be20b6c16b8028a6870e541c992e2a68325bc4bb89caa503222442987cf115d270694089c0a62b4c5445749b9942a26e299fc9d713494cf60bb82c5267703fc04049d593aa1e9c675533992ee25ba4f4ca0313d14b363bd92cd12d527564ea87810efa215c23b88aea66f1c5c4ec89930e660bd42b553358a061d4a999d28714394cc62f286a90cd14cbe442817f0d5e19b2994c88d26512676515899ca5a31c64968532d81e2033a995c78f10221a0a993c88d264e11b421253278f4e11244469326a6531094993c80311314c963d38898a64722341c6846b08594c862e685bca63f2234235838d084d4b9e44692470856492c1c9839525cd49ee446889b113a200c93d49099432242248dc91b11af235c0305247911a1e4c17182e5248d4c7648c895d9422257298dc43f260527de4fb8a1f133d25864e68960a633179430e53178f521f7a98ac80b08494c4e3e687e4a62327ec3bd530f8f9222b2986c7ab2617151c97b52e5911a20541c9839525ca1a12984c88d05be11b4214530785be1e52982c0cb0b7d4c0e0c78656a5eb4bd44dc53018f6e02dc19052ff9456270297ec50324854bee224888d0f661a8c44e48b38f9222ca4eac8b919d9232e46589d4a5f3190c30e4657911a0e3424084268ca7194c03e86568c7b21740a583ee8c6f18f44048636a5ef1f2c3ca52f5942a28ba979c5490a8a00a23a7c7190e9d4bc639087d10a0621643ac52ef90aa22b2976c2bb0e7127d639087250545233e46789f50ef54bae1b984a69393232c4e452e9943e270a973c54d25cb152c01452e38a8614fc01448c99192270a970c7230e4a00a296fc5eb0daa1a1296eca231333280c4cc52db8bbe1a3c33452d98e3e20d43d68738a5af21740a583e89287205431f48cd919a250a96ac38d08824b2a4f3ca1513cd4b4e1678334a4ab49543bd52d189d21d3a4ddc9e9140626ea967c77b138e4b3650189faa5971e343c4846b08494b261ba831ca58f177430d52c58bd6217436a814b0c7d4b0e4e08a2b13254b06295865ca57f17ac31f52bd938228ac50e493f940624fa95dc881059e118c19d88ab127e280c51852b9821a04c295bc3fb00c2257c46bca0111ad4ad62588506879300e415d825905050efe1df8803079106262f5867e830f062400181868223044c0888816a5670e1c21252b190ba0532957c38507d1490e42d9242a55b188c3158816a55700dc0b780808ea31c843a88794a5530964140827f10720f0a8acc2590501454e8a3851522a1108e21191590a1e455a211c5150a36454a1a4c3490846097c17352a78a4614942c152a5911a0b643ca52a380960afc04052a1836606e4826529f85aa1edc94ec5410f294a6e0df81c5078d248e50d8922930f28644c352999112212c94a496792ce287c487529790fe25944b688cf119628744e4866b0cda1fac3b58894a52b1f5c23d88aea527118405f820aa523221c3d6883511314a3e208841388260202946ca09142a25a2945c0750ca94a264cd877b119627f20d1c7d90b85067e0cf81a30051495e2f5888b24ae1a142a58506a50f28ac4b24293871e100c14983e6a50b0a541b88358a507093409f823aa50328ac4e748c9919228b293fc14b0479159e2e385310acd49169228684a4fb13f4014525b8e2e20ac3ce925aa4f71e1421252798e2e1a543cd84c90c120e9439952779382177c26488cf1352180293ac8870f6a11744178898a4e71c7c39b527192022844476526f90ba205a936c88b0a821a0a935c40f078549a62958872a4cf05fc2105265911617ac36885470cf9498e44585eb0da2151c3425261945a497e50f8966a4bb0dfc20c525b84de1cca92cc17f059e19ac3fb8420a4af151c2f58684a4ab287c4fb52539106177c3488668a4a312c4291883109b9493e441817f083928a65158a28a49b232c519524b8d06205421552498d2a1802923c683248b17c42f98028a4871c843e982a10eb1490642b88b4a47f1ac429884e90b35) (ReplayFast.packedGroup 6 0x1a0644586808cff222c33f442d911a10b2342c88b0d0919f6445867c8d07222c341489b910e226a130c72504c112e639184b881a3011c06840d5808e03523acc7210eb10536024814c81a7011c06940cd808e0332067c047019d02e601a80b8826300dc09847398e3e1ce23abc7210ead1d5639087548ea71c843a9427f807209fa143c039050d0a0e01c8282850b00e414244db8076136a26cc03b09b1137e01d84de89bb00ec26e44e180761382212c88d0849109e446842688532234214442b911a10aa39dc71f0e751cf638f873c913f221c44f489d910e227244cc8871131225e4438896a793011c9e453c590fe4f129d3c87f274d2a5e01c8a96a72b1e949ca53818f564e02995c88b265527d602589f4a4a300ec92853d9886a493a4fbc9f70ef5493e0bf9297249d22fe45f800aa7af033404b93d581321e529e9c5090e4612dc40b53d1902e047c9e553cf8f220b941718817279b17b42f78028a3e347c489e870b227d47c6388870f23e14f2e3c8878f013e4b82926c1dd03ae023c05c474d8f761d324d2c8810f82167c455924d13494f2607985a9278f02640674355808e012c1aa53af8e420a849d753c59106221468e53c3906221ca9ddc79d04de0bda9dbc6bb0d5a2fea9d3c883110237829d2c84f0f964cd63909334a71f1c5c38c8de4a6d314c42e3859e9b9321144238dc8a59b1adc3598d76a4d348f48cf872b244d1cde41892690e6d482e3e187bb194521f635b86ad1af921ee43d87fb10f9455e2a480c9013d43be293852b097143a60b5816910ed42963e5853d0b7d3f96428840910e93e268919055074a44da54bc06900320a0a549d01d242216549054a639fca42940fa90e8947743bc85581f51fd525963e585cd0fc91d7e3e585d30fc900469cc801080c728a44ec4011806e00e496688050ebe018c9dc938f100a018c9dc875f00764e5400888b916f90046402875f0022018c54b93b9152609bc3af87a1100a4ee453182cb12ca455c1bf846308c2296c2038a3b05ee0d7412584a894771c5c413887f126e24ec50a897713ba254451393a492cb0b2c13787170ebe1e8441388052772298c43f8037006a00ac01c803b10be3e2482d918b22ae0dfc92e89651456276449a894f143a4edc39782f7075222543c582b70a360d840ad86870abe4adc2c58a3a952722e4549515791722b6a54bd3b922ad018e3af801100c6298e01a8039085e475c9b48a97086e298a8ebc3750649018e008806323ae11dc9c7539182b64ada8ebc03b272a117c23b88b916fa09bc9d3406380c622848abc0350072455c9c8406388ee475c540401180c601c4008807300de4eea9e0c94f07520fc443a53bf90461e6438b887f13b2253c50e8733075e17fc44a53bd8e424eba9ddc851080e0e34235908b07d227d415187c710f61d4c3188654a773212c8cb53b7926a0bdc1ae87e0a76b254c49cca0312714ece29c9252a7631f2c3f0525d859e49729d7c84d27390c061808794a75b4eac144835d06694eae3e387e0a753120c8cb53a78f321c5c413887f15262b6c167837f0832259451589d9129e28749d2c733075e22542ff8b3aa747179435f866a9347280c4d1515786ea455a9d0c1c90b154e7e20384a8a71b0ea44efc9df1406254a9c0c03500720dbc16a831ea59b103c22683bea51b277450a89369ff720cc7fd519d8f1a1f928ccc2cf06fe4b3420c516ba2921c2c8a550b39fbe0e947d45065a51a1fe27fdc03700720e149c64ff184de3b0a3afc75f1f571ffc9cb4f7d854e3baa3afd3990ebd27ee19f834508591d7e9cb87fb13f61d7c4018063002201c454682a31efa101c9d283e714ae125c05f939f0fc13df64fd8b8500e2018c00882a300764e545bc93970ff620cc9d5880300de01b4006803900e6101c9d2887b07d6033432a86311fe23fec3a48ff6815b01849c080ac8ebf3df44fd8b85272e20cc5588b3300764e545bc803700c6004401c80710ebe09b483291990bfa4674438917d05564e848b54f7da7463df47d5508b880e11ac1f34ff385b2111c1914f7d9fe63df49cb88030ff64e64036800d00c64e940664f7d9efa00d401c8f6b01c23f6a7bec03500723df27f9d39710662ac401d939527522de27d5d3a300764e545bc939713f6422c41990b327564e9c9cb883315622ccc40187fb14820c9c036803700560034031803910be101c9d280cd1f563fcc09292b6a7572ac49d4c26f14f2475e1ba91d6a16742cc9d3d3991519465e3e488aea1672ccc01d939516f201bc007806300724e9c0ef80bf16261f2c3f087df0b9a2bc426493a9223e07a40f8870f2166465c8c9862d02994ea601d939516f24e5c4198ab104de0dd453c53a7a7464e5c40187fb14ae4e96203847507cd488e20384750951475e01a803922af1f843c6831ea1172e144198ab1166600dc01d875d098e488c8459157074a475c438870f24494e8e4fd8063002201c49d0d39905453df606d80d91ef9488e01c803b0eba131c8cc49fba72e2ccc3fd803b272a2de40378073100a1f1c3a987df13f616ac2e68503261e2bc45a88655174613243598643244527ee9cb87fb273a0a843e387df0fc21d4c401800d00c600440098073100a2c4c28293a117461adc20389fb06ea21ec3ca863105ce11ac1f453a1a61e4a0431483cf10f54e7e3e58b12a73b)) (q (ReplayFast.packedGroup 6 0x523e4d589b6a91b023401454678fae519aa45c84d0eb152164269484a8b711b4a2d5489909e5212a43c6450c015216419840f10ed520e13e8738a90310dc44a547f870e109a988c7c5262151f61728428a8b70b7ca2d547b817e1f1419c5479816e1edca3bc2d506da0c82868c1e103ca434248dc91b048951d603f807b0cb951ce05f87c526d14be62ee92f8a7371d64271939aa4d720cc93554718a7202fc3e2859ea8df4a5c20d523f8efa1e1491f546d8ff6200c457946b8f1a1092a34c4ff0051508e2239422a8cf11ec45a54378bba50daa32c19b28bd518e166837f083d518616c8424a8bf150434f8682a8bb025c06a52b385b24acaa2dc43b2565516640b9457896a1362a2ac46d283d514e3db80b70b1151464168a08a61310fc984544f899220a42ee8601135226d430d84e30ea551364e4866aa897066c215544984ba09faa23c19b087e4b9aa22c0f306ad510e2588504a8831e6c32188290bba1a54a1fc4c90c0215844cc89aea87b20742f28645285150ee08a92b0a85f20bca17543992ea0182a1bc6450c3550d63d68835112d50ce92e85bca8631ebc26b9272a85f1154350889aa85b2204232837f1156281c516542b939227e2a05c7ad281550a626493a8a84f0254066542582ee1972a11c2d908555086222842aa83f0b7c212541da82619b2a0dc46512de270aa0cc09501a9505e469894d06d150563ad936b8f364daa9d4c68f275227caa09d2bd112950463d08894a493132432185dd10524922a07c8c111d5503609c88fd118d502e41a9272a81302549965407812a033aa02c4551139500e345853513f9500634593e2a7ff0dfc21053fd8e5a4fee30093f9936227829fbc45525214fd63d9869d112d287e2e38a1ea7e703cc06953e18a724f8492953f19346271a9f7c7b311314fb63ea92eea7d71a8c3d9889ca7d31ecc9f3c6a3112d4f962f2869327c714d433453e1938e268c2cf4399873218129efc2c1050d4f664178874a7af177c9e0c5390cd14ea630093a3935a27129cdc7110b414e1e469894d06d54dee2f5867ca6d7132439653678f3222529a5c2cf08414d1638f92730e761ff441c82c10f2a0bfc13f53378faa22b2998c9a11372186a98ac0f101a54c4616589dc8b771e2c2dd52db939219a295dc8bf118d27ce29a89f2a55320ac9e040ad805a02b2950c88b26894a0e3ce9336a4b3118492c5279905649e2933c2cd27b1497602393d6a48b222c922525780724aa239bc71f0e6d492e01c9366a47f222498a51d78f864aea845c04d24ad3fce446924a945722149334a1f8f7a48fa3a6c7190e99286e44493a893f722344fd4a19910a497250ac04126f52846444939a941f1eac8eb4a0d8f563fca505c04b270d2816162936a94070e348454a0191024e8a4ffc885269527f6441933093e7220c96d49ef835a4a824f6c47525051076442841c8e5b1c5c3964127805e049a3a5c7190e9509ce018827284eb00c413a4271806209c2266c0330999132e01984ca899f00cc26740ab805a02aa053c02d014d02a601680a88273010409c4137808204da09ec041027904ee020813a826b010409a40c1807e0302061c03f01850a36021828c851f010c147428b80860a2a095c02f0255134601984d08523010c1484129805e04a2276c04509d913be02284ee89d7011427544f3808a13ca278c04509e1265650f89949357287c4d549db943e276a48fca2b123d12be51584ae91b328ac46c49e5945627924daca2b1369231650088c4930328044c0492f940224ba492ca011249238e50088e293af28044f7494b9402252a477ca0111dd2636500898c91872844461498b942227b24bfca1112fd24b6508892c9203284448049779422262a4abc97712ad24ee4bb893a937b275c4de49b193ae26c24cdc9d71335244e4eb891293bb280c98842579406095a4a8ca1512a126b650a89ac930b28544ee497592ea26124f8c97513e526464ba8990939b27344f84973939a25ca4a6c9cd129924c64e68930924f273449348c1943623024beca1b12f925c650d8970917f286445f4929943224a23fcca0f0ff127e650687f892f3282c3fc491f940a1fe23bdc9ff0ef524764fe877a91b727e43bd44af92f212ba12bc91f04ad236648e825680c3236c03048d391b20182468c8d300c1231e46880608017231c00548c5918a002a461c8c300152306460800aa7bb13243cd88290ad2028419182630e6525be4b7897727b728d445549c38d8e11940bf841b0fee220420e87790fe61dd44558a2d143e270c3384419910a1062210c8850841106e442841a883f221420f489590fe2252942c473250922ae44088aa8cdb220c3364671910619c2334c8830cd119ae441866a8cdf220c337472f8e2e1cba398c7170e611cce38b8732a78f011c9e350ef8e4643ba9dcc8892771465e4449196a65b011c996539d8e424e72852c5cd214925963d48964a6930b549a448b3911222ca992c88726494c3e444930ea5df222497752b180924ac2965c38d25954bb638f92eca57300dc95c52b5809a4ad296fc88b25bd06264458188a56722349595159857645621a4c09b06914a5644492948547012c1514509809a1422285c04d0a15141e02685068a0b013428248b1911222c2457c889115d22b644488ac916b222445a524191124902140c0390501) (ReplayFast.packedGroup 6 0x56963be878506ad568e3d89272ab4305ac31885270cb1567e25884dcab3b151c2df559b82ca4ae2accc25904fd1d5e15e8756ab2f0e3442d83e887270e4c1718424ab2b1edc19141a7834e51f2ac9c0fd01fe129a7cbcf9723120bc48de52e783361a7c973559181de509aac7c7dd0fb61e5211ec049008e08f2972c81525c956363c982e305ca4912ab3c4c92acd562e2a0867cab130b0c143558791de2432ac2c85107d11fa69a687e78fd21df43f35583905e4c92ac0c167029919ee40a86730cf6491c216557f8b8a16e2972c6850a9a4b92abec50310b218d2abdc441297109f641c827d2af3112c1e0557785460f9a4edc9db0e5d55d636f814b0c6d251e0718363014e237c4a35573871604441e35571871a1092ab7c5612adb17143ef556b8f8e1f7a977c7c925dd25e64ee8978aad34e4c4e355678e5a1584ab2c99b13c1284e166841893b7276c5095563871604b41e1556182e21952aafc19b2abb17aca2f54838f62520a620d55d18821a34622555d8d121a5c625555b86620a2aaacc119022e205a14ec2dd053a555e3e98352aaab05ac318814c8b1b1df43c585868b0b16343c18584aaa70e4c171842aaaa3049caa7c3f32a3b258447c44cb8a1e12b4094951d099555363a4828caa9723f449481350516077caa2c327019954eea9b88d0aa530ee4098551f9322241a2e0c121074a17f41e28cc88b7716ec2e0436591a625341b248e7899625d4473551d92ea23eaa8dc1750cb54e863c5877d038a4e82a83c51511a9454e1c2950a928721740a589430c79454642d87d305421d52893c7830f260c727c0c837113d15f62b8857d0f290fb615880310082055446b43e587da202c1f2462f82ba040c30a81388aef18a432a405f80be449c2bb80ff2a3d15dea94803b00be449ca9d914b0aee14348a9804d01020af416286550c5e18c41f646258b5a034202fc05f0c4a3e028a4c50d0ca9451607695068c4b14348a891530a3e146c8a491450af2547202fd53b229615dc2868ea71d520284aa2911d0072017c827915122a6147c28d804d2292451425884dd09b21cd42a785750caa18bc312881704ba546c7f1954b005202540ea551b80b20214a8d953b2296017430586290c62453c8518103040604da08dc11b102d552e00e801701e616b4068808128864ad43e982970c5e1d52aa4c10302510ef61c2881686d70974141405faa52551488e953b229615dc2868ea71d52017c89d83bd0262009426e873522a60444317865480bf5524873808700b20bcc05388e5129a017c1b55549aa8a44741ae8577021e04c40da83b90941249e02e805900be09c449388f911ca551e0938003014d55168a991510a36451425882632a76452c2bb850d09ba13643d7873910621972aa1c32706c955061ec83cd102d54fe2ba84d8aa7b041409445778aee452ca9dc52122a154e650a88ff2a6f23d409455358cc65482a99c003015154c61478929124154b649388f88aef547c0b590a32a5a15daa97c255051d54b62c780590a1a45448a9851b0b5616b48a2914f1fc612c410184d90a9e15e47c09519810a54622bbc5772a5354a48a25525824e537409b45778a1a15dca219152a28f01d42ec457780ea14342bb95250bb245242888517228e4514a8ec4b109b115de2bb951d0b9a4522a95c391005115de2bb951faa3a45222bbd529228a05dc0b580750a1a15b42bb91530c5e12c495a84dd2a3e1f1c3aa83e904be019c037807b10061ce41c8838500520b6c13f55298a364542a93c80307d15496286915122a6146c27e84d92289548ea7d88ecaa33030ca8c88eaaa43042c0c281371202242aa8fc50d1d4e3aa42ec87a90f2a1f1c2839152aa3b147c8a8551b91fe546646f80a8aa2f021c053818512122372a8ac08d01da033aa89c813100e0faaa88c5470db21a1293ed3cd29e618d40a3927caa1f0b04141550d85860a02a85c85107cd54260f4815329fa042c4768901026d541e04680b8aa0b1a5c3468da2aa0720a4415881d199554062f285dd1b4d53fe0858134a9fb022c06154fb920204d282ec02f006600c482e54f985520a42772cf4b1dca1d247af54f791a627343b454f5903e208466754f3a79a18e2a78c8150c7153be08f802886730b3c19c54ed84aa09c2a75c30b050153a673183a71da5539e23082cf2526259c20e54e5887e4c7a1c0c38104ca0ebaa71c5dd0c09538607780d2a9bf049ca6ec8f511fd536e23394d98f8622aaa6bc1f51fc553564a883aaa91f1874a478600a9a726744c954d188824c7aa67c471087e5332a08c82528215336213842910161e3445754cb8f365272a64c5350ad1531e15083eea98b04540a654c390ae120c45754c18e161582a5fc26309761cf2a5ec7b52977114c44c54b9871a11ac21253358fa2216499a54b784de20ac39754b5909e21caa59c46b080e10fc25254b18fe622aaa57c433143152b623583fd08761292a36c1b10949518621e9460a47f11c4220946d247e2262a55c857252952a64208a08889f20dc2278898a94f0e3c1514a2b88c20b3c51554a5870a10041e054a382fe107aa50c26f0751527e2ef866aa93b1324399547f888a51faa4dc5390f8a168aa4cc535265d525e97987948ef723343bd5495935628b2a35c8b12482202ca35549390b2205aa48c83924e5520641387a12901))) (q (q (ReplayFast.packedGroup 6 0x5ba6b438752adcf4d0420f56e5919222aab71c455264909f61fe827cadc320c49cb56df90b61d629a8c2c526a15b7626d802101715b6e160827ead2b1364b4a84dcadb30234a8a87d901995b5e03f8079061653ac00f80b8adab08bc9f9549184fe524414056d390621ce29eac0f101a2588c9ea56d181e616bc1149406ad9f03c4a1350cf8f1a1e4c2e150c7845622ba862c55f2a31430e86290c30a36433a862d0c7218a1454867561d83c65872b66c77d0f1a0c72259c4b309b14326427863ea18f431c25890cf0a4243242bf90cd2d0e15d437890caad3f03e4b4f56cb813a026c3ca56c98af25a1ab63c3890051431e867851f218d5b1607f85d8ad8712c4b0f56c181e61762b5fc7cb0a7a5af63d48794ad771e7c29a86930ac14d8e0b39362ad7321548cb56b78d463e020cbc19703264b82b5ac33f01e24972b59c5310ac155e61c29578aa4714942834359a9fa042ca91435186b21e341a856b1890251fab57cca9248637c2ad5c7ad2b555aae34086830bd61bb2a30c38d08d65182b52c38d08d65a92a0fc38d283d082eb55820aad5b03bca0356ab922628cab54c373268d5a9e1fe92aead4b101c1f4522fa06248d42ca922ead471f1c3a9537b8daa4deab05c1032c1559ae28b84ad0b2659aaaa4c1512a915a863d287389b2f1cac6cb569f8af202e2b4ec98f12620a42b4dc57909b101ee03d807f0ca95966ae28764823b1414b2c85088237047408d5697810a5a5a7c7c0d91f1d5a6642f865c8aef0cc42bb569781b202a2b4ac7af0e710c161828794acfb164cb3e5693820204e2b48c25505155a3e2938080ab9708bcae5568d8b6a087ca8a568b932201822bbc74905210c9629381750aed0c6e18d878506495a26042805911be23d405484c30251577e09c95d5aa3e13ba317c5fd095a18bcaea84cea7db05d49f655a3abd218faa9bc27f2b460a0a4dfd5df048919363269537137d5a1e258852309b15a162bc85d8ad0714ac32a568181ca156c054567f810e02a2b3ec51109d559ee069847b0dd959e60aa82b9026a0fecb3bc961120959d629687e6ac170544b055673841e5312b38c7a50fc15566aac814cac1704a447988fd2c154c76122931d07f559be2938504acdb0884b23566b8c3213aa1e9c10d045a05321e5c3d30796205ab34ca5d14b60202b33c52d0cb5541e0229506accb003c00b8080aca7003400a8080aa8f0894b2948e791be551a004c0090006157c47380a8acc7157c054566180ea01e432e565f8082078448d565d8a5a03f42ec457f8a5a16ac3148504877715fc26c43b182620ec41dd8816acb707b4aeb56598fa21d52b2bc1592a79595604880930f29594e3169646aca314b40b5862d0ca9593e19880c0ab330aecacc564d80ee01fc05c802109b153f60fa94fcaa7700bca9d564b895a1d242765649844e509a055c0850ab602aab23c16b29894fb601a80f501014dde36e93ec9a7f12d426f4347868e4ddc34b86991a7d0d1e3469376867f0cfc1a38794ac8b04142ff84caac870894a6256418c2a04da2b8c0f90ae2024c05c563f820a0e94093563d80ea01f43d485d8ac77009c27f82a2ac7305ac316814cac6f24c4147563580f601fc26e8025026158ce013802309ba01f40985631804e0a0a945c079251558be151801f019958b6153825504e958ae2da9406ac53054408181f92a71589e2ec96258f52162ab11c097067e0342b10c3430546007c068561f8a5254fab0ec08b0181586e3da87ff2975586672587491cb1585e30a8e80ac2b3d7c37c8f66ac270254970550981b65422782c7912c253afe024804b2a25394e79d86f91e69393e7298ebf1e0a0e9c7274e3b81b638eab09c3232bfa0c82b08ce4702ba3ac2b07c3a302b6049ab06c1512c17040c09a55f58a5a1972af9d5f31e92145c7ab4f7dabea3df476954ed874e53b2b04c16102b23972b03c8f702515816076808d0199580e01c80350645580607095ff810e029aafec71f0e4a543aafdc1710cb957e607580dd1c7557de1d38cc89ca757dc72983a11c9157de1d183a51d8557d615982ad1d7557ce28f851b1e8157c607080e91c2957be46a88d111c2551e47a9546abdb0ee4add55eb811a034276aced51e020aa47754ed5856e0ab476a55c38a4e570aaf4c1770a4e1972af3ce590c2a3912af2c9dd12d6107aaf1ce550bfa3cc26a1c6631cf935066a28d430eb63502af0c8e90181577e48a88fd026956ee38f87252b755776943894eabb716b428355d98e563aaaaebc153026d57564c08902aba7039c9c355d182d2573a6ccc71f0e4236643ad8d96ab9f201c40887210e4618ec31c85ab0a0d571e2ff8cc89e17571c43288671e15571e78788691ebd031606285be9ea7201c40987210e4a0a8c24483e88e1b3d4c38687071eb13d4e7aa87031ea55706ae095c6a7fb1e6c26493fcab9b3aac2fe8eb0ab9716bca8a55c98e3e1c8c26e55c79d5e1c2c75855c5939a234aae1c7210e4618a4284436586560d92ae0c70f0e223d4aad8c0372b6156fe29484dcab7b03e42ec5365900e1ffc9b255bb85860a0aadcc82b0e560ea2adbcea11d360e9472355b59e9e3d7430a8e7eab670dbc3f055b1821e023c97055af8ffe225a20dc9cb2672106aad6c45d2b5720d444f55a98332065401455a78faa1b8c92054839072520a687c6b31a1d) (ReplayFast.packedGroup 6 0x507c1c982a2afb3066ca7255a3ab4618e2bebc37f059e107abead59b03a55f4e16a836d2aad5f4694394a2ac430af4b1057cf81de033abe6c8572f9711dc8cb552b90ba17ac0a586d50c714bbe1c7952a831306440c44459906e1ed422c88988da71b4c97746818a8e1b6434041898daa06224ffd33313fd5c6e39e971aaf9319f40de868491371a8444d88011006066c350842b2f8f1e4c34157c5807200dc1e3570582ca5c12b74c7c72dd149fe243927eadd35ba493957c38f36132429a87c90f4e4c3c35389f3138e55be4cc956eaf83138429487deaf7f27244f957bd8d864f5abddc69d113d4c0e2249302af73216c9ce57b785760a8a94fc88b0f9a4a7abdac5cd2d7e5cec2c180b52867567ca1957b386ba2592464c8c927815ec611d8237012a0342bd7c7cd260d5ac60c796b0aa1f1f34a8757ad900218faa3fc19b28fd5ade3d996b6a5cf111497357ab8baa1372bd4c7ff11315e9e0cd9246af4b122c8cb57a383225baabadc5410d3e517c99585f10be65d6c3ca573b8f521734b9d57a1a682527abcfd59f016a02c406685bcaf3b406c86981e922995e6e2e697998a7a161abcbc52909c15e56090817903ad5e4e0bf9726a9bf040c0a894deaf231124a0f47d78d121f5a1ffc385025e0ffc1e1578f8a561382944d2892d654d76460815126b91cf601d80390e795c6eb8d8738af1b063c21347d78d564f5a246c7d7091a22d2a14c5df28515d162ee9744af1715042c4578982de04c2bc3ca23099226642b057858e321ef429c89dca9531c64a5453cf90ba4f3abc1c69b0d223562bc0c78f102d12f626184bcaeff1f443a9577d8bba5d1abbdc8bf11b95de6099828907dd5dde0e980a105f518463088a08aeeb1cac26657738d22527ab88c6912e2150861c39420aee3200434155e389925aca240c1a509013cd6af18f34aedf21343a9576d8c825d52bb5c7c513b912f625e92ba8eb3012c0268758aed30a2c4978902aecf1a44bb1576580fe0a8abb1c6c527ad5d8612c82a2a9bf537c09a575f805e00cc303575d82fe5caaba3c7192e8d09861c7826092ab26c44aa575b85c20b7401453f9a7f21ccabacc0a103a5529641994a4aeaf121ca63575582421812a18c83928615d4eab294c8aea31c643de89dca4af495c1df574f8bd6205aba6c7bd119d532634794c8ae97052c11b54878bba521aba4c2a107cd5b9eb739726ae8f212450457458c8a1812ba1c10f02615d0629584d8ae4f1a3cb93573f910a05fc967c68f0a6a4b3a8b4d1691fde080c8575241807200d418d44898fae1224920573d816a02c4066573b8a7a1622b9cc02503515cdea48873aa53b1ea494e57258d1e5c92b9ac85927395cce07b80b8ae630efc1e182c110720a02967d2cf2e4d5cbe3228dd0ae5b1e8c4ee4fe19fc242841019142aae33fac855820322c94336ab890cd03e23eeaab8c1ed03d2404a959d2b3226e427c1018fdea56755c485f81f11f71110e22192b2ae57177c36285390ce1420e2ff9082ae5315cc2c08794ae4b20a426497252e4f177cb9353dda72626649ee57278a6a19bab92d5690e655c8e29584dcae4321343aa571f83ba03dc926571da02245040f490caae3709e4014541f88fe507aac6d2732b1a1362b2cc51f2cb15c660b88130ae2f01342808028ae2b4b3c33754338f1a1e443c99432ae2705ac0a655578542555aa63c85b298d5c462ef866eae1f0d4c996835aab1b01fcac652eda5da0a8aac6c27f0e714b96ac692e508595c36065823889030e34240842ca60b1f64982570b85be1214216570986ea5c1e3d587e4ae0b04340a6426185ba0a6c130570386ba1f9ab80c79910461cba33fd6ff2b5219fc34085f30a9a00a2b7fc5f10a9619f2b7ec7ab05b20c72b7dc81d104636dab7cc7a7232e1fec44c55e5910a5792a61d4c30f1a120aacac7cd05aa0dbc3d5835307920c729d6d3ad2779543e16a87ab0f29082e3e186cf017e082c45547b78f6e5654a878320a83b14d4349941cadef1e6c3ce8c30ade710c4b794a1386fe10c450956f5905625ac4b4939312a21cbc43383a8ade70dfc166841912d625a449c8951105609bc9dd83a906ba0fc4251565f82a6597a93ec6df24f95a260ac9688acf708c4b3d464d82ba19321d8c16f07615bc62928654aaa3056caa853cf911a4f3a9e9c04d27a549664429258a18b0364862435983ea0d622bbc2ad0aed18be289862e9a1f1ab468756ef8a521762a0dc6c728354ea62ef93a8a85320a4a1452578576495a9b1c04926c555e61fe9578ac7f056cb1f564b8a36592ab20c1572c8102ae06f80aaa9db0a9ca76562181e25882a8cc0d92a315536156954ca8e71ae4a3944af8e3612ba12bc71d04ad236638e88d8ab5b1ebcad656d58b5e5b52b5bc45b2d6d0f4e0b283d2877714ac1dd4f058efe3c12b15c2292c5554a60b79528a2a710048a955e18f4a55aaa75c2c129d551e622894788e9b21143a64a1582a22852508c8551421282e15e8a0a94072144501494581ba0da4af089449437215c50d56d981da5b62b11c0f12c45567e291959eabd703b4af555a78916569ab76c52b2b91510e2919442a56b148c95a515980724562b63c7d901960d6aab8c1e903da401a241c4832ae10e2e1c596c6ab5b1a8cad654718d8a51c2124c84b261d091e124824701015bae2a0869f0d01)) (q (ReplayFast.packedGroup 6 0x37b2c68c43b28c2495ac67c839106620dc45d8de8b1970ff4c0756e591ae257c1f955c582660ff41f54a018d7e5b945004d2b9a4a50a467a429b853634aaa60c83129814f8605f93e09a330dd43f34d0784de2f22176c2ed0ad10a6ec1b86a30d420a6a678c5c70a62510214dccf10d0e0a6c6838d191a224fdc69054c18f92212c39b4d1193e6271c4cc853509921e6ca60942899f757143b34bc993e655a4a65429b85362f2435c86b50d7633ecc658d10b19b1a7c93258098a4e1422ab6c45106ea4c029b0c3752fc51f5623b87d48e6f1e94b3893c30e6e1f7c99ed33d10e934b63d593609a5734ac45c8d2ca7cf125443a4d29803a0532502c54731410a6e14d8d29140a3464614c6a1280928166948a051a224f9c61486431a0d4f9e3448d069a531e9c14d4c29985234a445d8d2daf9a34b2614cc2919e20a6c98cc82f27cd30a65028d1128064bfc4e789c9146627144dc89c7134614d4354865f18521ee43e487cb1a5a33ec37288471156171c2cf931908be1c4c05d8133047e08ea614ca051a22500c4e389990a6a0a6c41788992ada602469093952ce24b6425d83090ac21e8c61458098a6a281468894411a0d11f694598b0853734ac23e829aaa230644a88447d9a5622f4694847d27715b1e24588b2942304fc20283e8940b28146958a111a5a22ec6949575905e5b8a502c8b9142234b227bc35d0fc90a6e45c8d2c8137052c42e86df0fb2032c243927f04766024b63829b052a6334a7995750c72026c27b881506ae28141f458cd82ea0204293852d0b755b1e24386df128618f4b6384fd05c24bbac04c0cb0fb203f407d9808b1974ddc69658c98f4e1ea467a40c1810a0302c63c7a7318b20bc44b58c390e2189c40b58c18e1e4852bd3c53d0b9a160aa15c88328061794a154ff39fe61a84bd358bf8f525c2c40993432f5d6146a40843704de6144510589f8a6a2772bf0c79d2fc15ebe44697aea93b20a4a4e57758a365dd294ec88b253962163d29884b0ef211cc3b57d388e65f4aa65c82929951d3e422874eaf1b11bcbc6579b8f525e6a9b5c82926d55bee41496faa96f1e74a5b4ff38d4211240cd842b1006627c7f945c187e21702975c24b25d562f63ad87531be561fe1b6987ea71b1e74a5b826f271962ee3d487e0af635ec4078823ab1731e6cb5958b7854a0a32c5ac7a5316721643e393350fc21f7c3a9837b09f61762975c47925d562c629685d8b15f2004a2f58ad88a2317ac55c5cd0b7162a622a93eab14f10c462f58a58bbe17746df473d8f5a1cf2c51c44d30b95ace26496b2b143032c0d152898a624a22b59c5c72d65627e3c1889eb13b1a546b549f78a6227dac4dd33f1281626697f87d6b12f4fac65d5895832208d2a92c1032a49624e1678418b1231a840c4588f8962136ac46c36f0fc5622e3248d9cab671eac3e695b2b1131f2c2de570d849611e436f970cb10f30d434a8c44ae5b1f04b9658858f8e1f8aa4bc7cb292d620e38b879b110a1f0c16789dc919361e436188c8b1031734989587f85aa0c72c3ec44d18c550063569400b0f717143f253178f964c5ac3cc7c10d8622aac3bc7c10d9222aac37c7c330dd61d6037812f2e3d61ce3c1878b0fc161c650c8c16861b0bfc1868794b0df1f04640586d821e5c62c35c375095561a642c97e78f8e13ec3a952e3a79a4b8cbf38028b0cf02c42a18588b07301d4c1c5865817e1b3c80e571b90725c6ac31c2cf30b1524e3909492b0c31f1c42c8752b0bf0bbca3d584f802e613ac2ec37526021e34c2a585b8f561f82c2cc41926662252c2bc7c72ce161563d5985386ea1f82c28c95107515d1640f9744b09f019c098584d8336533ac25c9650b9a5b3c2de5849858a4aaac23c78d0f0a61162e687deb0871e1444c52cf8f464b3ac20c40d08164d3404085d70fc960fe27e84b8a9ab535451057c78cba18ea214c19b2f8e10a2c1ec4551131524e2f59492b0771a84c1b583982820934bd8583788aa2272c1ac7fb264960ce3d388352dd14c5e2e69316b0635454b688588b05f05e4a2f582d859e5fe2c15c7cb0fc960a612597f0b04f2214166972d8a625cb2c12c6a124c9505640f9414b0471e7448e582186e62592c0fc37512c941961bf9064b03b45641f5581ba51a4eeabbfc85b2efd60661bf83aeb02f0d741f884a8b02b09bca5b89df075d5eee3d997baabbb0dfc166826f083e57741d7581388ca284ac08c5c52e054c4e1b99312a4f711ac93d489b8892226ac07c47525ad60361258475094d5bd63ce96f49f03116c7c0580b9412271433453a38c0a4e8c3345809a60a1e4c1ab58078f36527413196cd0fc15bd61bf8431142609bcb7a4979910225e2c02c7a7089d25e638c87bb12f122763d3889cb00745641f2580181760d6abffd28713b15ff61c283fd07cd5fee170835aaff31f1429888ceafef1f3444587a92eb527fe21a89ff28215fd6202825109515fce4e3976b8a725daa3eac857115e22c43ea86e6afe311441ba84a6a32f215c8cb57ef8db25c329b7c37306a104ee9b7813aafdb49940d89262ab171a7cac557eb8b8a167a939c7a524e50c7e3d5831eafd32054977854b0d095f9eb8b84d509715f960cc854d0d095c3e14d970eafc71eac190574d8e325d32bf0c75b296d5e3621f978c8e9f1eec3a757df889a5f761fe84a4afb7) (q (ReplayFast.packedGroup 6 0x99ca568d31086a118420e52838a821a7c9bd42ed90665f346dc97cb04ce1a5c3cc881905da495e44a8435295a34c28dcc6af1a210bb622688332f9a36e4be584c90a9e099c34b8799107220645118a21272626644d694cb2d661d3c1768d911b9e495c654945b06e634c43f384350b8a17442b584e105e246e292bd7cd106636e4be582670f321a5c4cc96b31b224cd46f8887f0e2e200419387bf13ba14d46ef951112794956401978ca3af1eac1ba844b300d0bb63bc82eca36b5dccbca86048c435de431050a5859e5daa67dd3b30d22504a2cfc4c90f361a5494443f5844a074a133c833106e099cbe68df484cf20cc41b8267194e0fd423384630b3e30321fac833106e0fd4a568d2e9723173429e87cb0f52200c400979b0b0607340dd973d0b7a1ba431984fd29dd26ee2e6853d0f9642942dc973d2b3e5e6a2cfd6b11a5d111634a874e87eb20dc4198267194e200c40087fb07ea30342cf84451b9a211c36694db1466244c4dd8ddd305e2e446c780bf23ae083414495c4972320dc4198267194e0fd460684451b9a1b3442394db0b3e26ec6ee8a2f135a20e45c8869f0b9a15043d48837106636dc40c858309761d3a5c8c5cd0f9615043d486872e765e7c2c149bb906e20cc1338ca707ea30342228dcd0d9a211ca6d8a2d25d236dc2ee859f0f5220e43ff87fd02fe5caca4f86711b1e1a1c29797b4888b20cc41b83f5181a099c6538db7088a3774363817f1722536c3f98a2b12da27244dd4b91906e20cc6db8a2d25d226ee344949e888b20dc419844504ce0fd42cf8c0d194e200c40087fb305e562cc6686a71b1e02fc4dd94db23ae28cc14489132b8a08324ddc0bf0f861fcc42284211bde25ac4b687c7127e268c489833b25260a249cd459f906620dc6b3883710665f2c38b83f5181a11141338ca70f861e6c6db973f1bba167c6c784c910321aec34a893d1b9a211c3a7949529b524f622685470f96200c3ff87fd2fda49943689263036e0ff41df84ab06ea5cc4b67825b2b1e56723a7c5dd2369167e3cd87c311021c5c05f85310d9e247492a933f127a167cc08947a8b130644a2f45378d5a1592299c5df09921a3c30343f5906e20cc1338ca71b6e200c40087fb07fa632c23a92af1b9a04cc1fa86bf0d923774a888d8e87eb211c3e1929e84cf20dc419880307ea363c1338c0d0a6614dcc3b98cb1b9914de419883707ea363c1338c0d0ff636dc35b880308be636cbfe98cb2d4e37bc1448dcd1b9204cc27492f913761d3a299c83710661fec1fa8267181a363c3e08803146227a423c98db2ffa632c6f782891b9a37249684267906620dc1fa8d8f1b6e14dc516826725d21f5c6ee42678a6e28b492f82670a66175c2ea8833106e516c697846503be0fd43e6844517262e5c40087ff253a60bc17080cf083a10bc1b9928508e60ff40408251094114de419883707ea363c367945b1a5e11943e088ab108a636c6f74533906e20cca2d8d2f04ce5f2c6db84450f520fd46c785331bba15045c98b972fee1a7c2c481b3035a06e43e6847324ad14ce3e087cd11021c5c29c975d138e1f944ee836f0f3a316a1fad82104cd0e0e34f858284cf20cc41b92f5181a1aec41988372f9636dc2228d6719f64bd460694b11b1e1e6c264945b1a5e1f344408b9517222e4c5cb881910021ffc3fe85651bba151ca878c5b31b637bc42287bb1156523c5188a2f145a28a429b8533272626b492f873326d6098c159826704c24a0c6e685dd2e8e0e0c460895b07ea05e43418687236b190c30043f5872e107417783f506e611cc1fe91b4a507151c93186d124ca05e4ad48687083a13f4abf9282a91f1e6c4408717291d52c63cd88810e2e1f0429886cf291f277451888ab108a45446f752f5a91e5f2c41988371ace1e6c6db84c9088a1c5c40092f50d5a3772a47c8371066359cbe5879b1b6e13242228b9517221c5c40c88010aca4bd46ee544b91021f0429889dd12d628c4a588418a5eb359c4408db70d2a54446c787c12513171c944529fa5f24bd44554cfb906e20cc6db97cb0992516c697881910061fec22f8465181a0ff4c6d980f2d4e37346e481330bba1acc34a8643291d159629a868f0bbe1e6c26488810e2e2f244f99429138e27149c9899913ba26b49b585690ac21eec30382b30a3e03940ae8cfa888b20dc419844518b60b341658d2f28b6329a222c457106e20cc2b28ca706de1eac6db84451bba1db416497cb063a0c8413180a1224e4c046b3512789925d4ca654565906620dc16794611a5d111641988370aca34bc22288371066159469788030592512a2b2c7790eda0b2441b88331b6e5f2c3ff87fd059e0b346538c5b0f9a1eac94f950f06de359c26498e5224e0c8413180a1293a27844cd987b0ac9639641b8833059a115c62d58e388e6128ac68c6431b9952b621d88030ff652b41fe846b263e06acc6857f388ea636292bc8030ffe1ff43fd83fd2ffa12841df830d24ad5d9ebf99766b1a36344bfe58d38d364dac9c48894a8d31f4414f85bf0b720324a3457cb907220ccc6997cb2f9a22e46f55259a5fe4a1c92c58e18f9a4a72c6fc9f112c563762a38684b1b70ff4239974990061fecba458d984965f7aa4dc9c71346526ac6bc04500861d3ac6ac7a92f5d634e45e97cab19f18b432957cb907220dc3fd98cf2f96) (ReplayFast.packedGroup 6 0x4026804913b03d24302942d2ff145219b433587730fe222aa90ec7bd25a1475621f941ea06b023c0144d7d91165d3a5c8c1910d0525be3fb87f108c625bc9a54a178daa5d2a4fbc64b0c86373a4f2c237012a08ea49ec19f007200dc1e24911870a632a487d333083d218623b88b290731aa43588d7c8b3f1c5c2cf48378a7a62aa3a5c17f29461fdc33542678d72099a0cfd7cd033d172638b879b13ee4da2133c46102fe14e43a585c912d6271c13345c9848202fc3e2853908c20b3c442893f13464704a3d833b28e20aa42e495d28e9705fc29c9293121e4ba492f82678ce21fdc9a5419fa50a20dc0cf94e31b75067e13388bd033d1b0643f9766870702fcbb186c52935067ebf99285107220dc3ff87fd1222364c3608de1033e25942e696bf0f520dcc1bd94330705067e94288370d8237844888d93033e5f2c40c8d6b26d613244f089b10e9649942228dd08e9720dc942881904ce5f2c6b584c9033e4dac4f089b10d0e521c6e8874b0d8237844888d932fe624f23a5d285106e35ac3a5819f2f964dac9c98a1713c226c42648837250a24446c986c11bc2151c13388191002192c34a874f10c237441b9886d0da249941f897c9036212aa3a5c19f2f964dac4f089b1099220dc94289111b261b046f085471032200493186831ba21a1c3a746c1a50a20dcbf98c11033e5f2c3608cab0e9635ac9b589d925fe5c9cbc9903505be34ca3a5c837250a244498b8d928d8320dc94289111b261b046b587ff0ffa611cb5f46c18bbe20dc94289111b265fcc608819f04ce5f2c40c88010ff64dac34792f527fa21844ec86a70d8219044f28dd10c6a55f42718df30f7e1d2a488d285106e5fcc60882672f9624449d38de10d8a14e497a8d6b172232ac3eb89c72382628c62f51c18e2e4a2281ac17902fe50846994b91906e4a14be5826712223784bf98c110d8a4bd46b587cd0f521b145d18ba70c961a243eb92ff26260dcc4e785c50baa1c4cc20823f089a12aa488c837250a067cbe588331ad61ea448893991955244694288372fe6304405f97cb033e20cc6b585410f521ae42c78ba3174e206440092e70d3e628cac5945f1a6660c462f817917221e7416784612526539c4889393127e617c3974b918e1240d21c1c5410f520e0a419c79b26d61a545c845a18f5651da2b7c885305914162b787de89f71f7cb6287e0866f210ca1b419fa9c65f2c133875b250a20e441b88010ffe1fec5d18dbb1be65ab43e3939d2b3e067c34386950d1253bc6f087a9253a1504936858b0b06562c058819504be06442e697170dd9067e1339285106e36ec32587fb2f965ab4271875b1be61f1c0cf8de1066e364c35587d70a7250a44e394ef13461ea43ef87e10b8a166c3e2837319550cde99a93171ba235ac354943c833f099c94288371b76192cbe5875b1be61f1c40087fb033e364c99a93171ba235aca888843289e1ad4608419f84ce4a1441b8dbb0c9620e43fd97cb2d5a567c271875b1be64e743e38ba3174e20cc282850109f6067c3ef87e70f5235ac26485c7243a219cb30935123a9067e2c78267250a20dc6dd864b17462e9cbe58839106620043ff85a101fe0cdc2ec86a70d724a742a086851822097c0cf45a19b761f843d587a92c7a317c8ac8d6b2b7a19742648f9b23820bc48c943378b8a163c1448ba3174e0d7407f85d9253a0b2412f833d26f632ac60887c5017e1684c4d83368a0b163c3fd939d0f8e4a1441b8dbb04ce5f2c3ff8dd10d625ac4a7787a9253a1f7c3f0825f0baa0cf428294ad06ea008417356b18c8a210ca2756ad8eb637cc3e398bcab8b0844b5648618fe221849fe557f8d7235faa77d7cd250a099c41b88bd1ad5538e45e8266a11754ac9628527211552c614f9734a92b118c5d94be3a92a2f8c35f8be0a92b1b1c3668d94a91f1f2c2dc539b85fa038c17b537b8a82067c96f52f988ea5f7297ac9f32852271c432939326d54a263ce9310a50b22ec13352578dd6485a8ebd151191d0bb6ad4945e84cf099c45c97cd10660bb462e82671b721a5cbe58799103220043ff87fd24ae36443e5981f2e1235a42e284c923ae27844cd89b12d7615843a78ddf0a5e373ca88950f1279495ebe6883305da317413397cb0f3236e434b881924ae628c6b45257a3ae2e46ab296b285db099c41997cd1b721a5cbe587991032495cbe6883305da35a46dc97cb04ce1e643ff87fd1446287449c92ff250a12ec97a8ddf0fae3644b5f979b059202845c897b305f52e46be6883305da35a494284bb0f52287497f8db925ea377c3eb8d910a7a17342c1979b03a21ffc3fe87cb2caa4a245cf8b9b04ce20e440184351a62516cbc69553172226ea97ad2892f9a20cc17698af1ad14a7e32194e2a5134a1425d8a1d250e4bfcbe6883305da35a43d482671b721a5c400929f1bbe4a24607854102f22e7c5cd92e70d3e562c69885830b1610d4166841d2da206e40d6901103de450294fc1790f5236e43eb97111b2214bc2e6979b0376160a944c179143a4a1c51089b92f9a20cc13381a51a6210d4166841d083e117c3f997cd10660bb46b48db910061fecc6596a7262e373c0998d910d624be2942c8332f9a20646dc82670d2e28844d6874f1b9e287497f82ed1ad21ea44018801262e4e646c88ca90fae377cc658c0f305e0b2c94397cd1066))))) (q (q (q (ReplayFast.packedGroup 6 0x3cba9c1c2ed08261e449c183fd24963cbca5c9384a7070bb43c8877f07fa0dd492595bb06394b2617692c924971e1c3bf924aa5930bb4209879110261c7c79798112b763b4c9c181b308564b249c2979f19dd4e16c0f9384a5931e443bf92c8b03f10dc21a8cb4a707104c17695bb1da63cbc3c8877f1c3a0c8c17a8c5f184652e49c1581187fa0bb2a74d5bb29d233bac03c26f157560069c08a80afbb399471181e91d055e4e15e89f4832f065c21542ed85da57444038813295e3afe24b83e6971b22f462e4553917a33b2176d79308265f742a982ed30025fac2178ebf0e3e10fc254845f171a349c13794b71d362614510870929012e3641387a106fe0b34509985912d64e4ca5b8b8cb0030bb4bee97eb0aa6104c38f8ded296e2764943843f1a664d7c50957eb900e204c24794af07cd0bb61768cef089a5f72176c5532fba104c17654af8e421c94a5742ed900e204c39087252fd6113421f8cb515722adc55a871f19c61e842178ebf0f0e20443bf87250e46123c23984750fca31945e3980119761734661826705da336ac00c71f19c6208cc698cce8aa75f742a98451089a308a2a9d7dd087e62b440388130e421c942a9845f2fd70f9c25494af86f20dcc1514553afba11442a947158f0e1dfc3f24553904e21fcbee842f1d7e104c3c787150e3e1dfc3908c53150231646178799269e30643df94af059e25aca1b939313ba1a1c396974f0976154c6268c370a72160c2e68c3ca69f11cc9a757ddaf26204c3ff83c109565f2c1ba97dd2fd6308abeec81309565f2c3c894b90ffe5e4c1e097dd2fd7566c72757dd8ffe5e4c40983c1082633bc65a84351e5d5e4e38f87252ba20b041ba8280a4df112c2554413900e1ffc937887508254d9614a82c6a6b31c7c392803905824d6414050d78e421c8c31885089d773aec3958ede9fe31a5c34c8d48971b1c7c5be86871719104e3c3877f08261f825c6c68d2f25104e38f84131bd62df49378ff0882749bc3908b8d2ba2104c6f88ff1afba3c2a209d26f2ba2104c3ad880710261c7c39087250ffe0de41b98375050227d49b283e708d6123c69883c1086a3fc486b57ddaf9605ac75f87870efe4d3429687deaba31e1c3bf87e0971b2e343ad8b9aa4df1e1c3bf926f0fc14d9662e875b18b149be1f884130f0e1c7c3bf872106ba0b147d583fd080a12641b9849f06ea0dec86b87df24de27d4ae88de726ca4d54629852d086e3b943878ea4aba35f743ad829b2ba23162beecc5d1a62574621b9698a6cb1c7c5bf8b7d01fe0b144038813101a1c843ff852526aa4d44ae893d29fcb36d43ad8db88827201c3c3871f0efe1c843ff8ded174e2e8c6f9875b1bea1f7c3f08fe510ea4d9407f8412af97201c40987210e4a0fa45059512abb3576474d57b5909250aabd9c68b1bc15ea63bf97a8af3f37b4bcac26f18bd5e4eba78dd8af030e94aa8538b90261ffc9c557798d1a1a646ac456b8f1e1dfc2b5574f8e4a1c8cba7576786fe10cc1d457639c9a17f477a575d8efe1ffc0e281c7113d5d4e0e38582ae9f56a4995574b900e204c1a2834307cd5cfe38f872506125cd61608280ad330dfc41582cd04de4eec9da83a8ac273b3c3958f44a9ab0454b0953f587460e948c353538f9a5cd2990cb9b117a2e8a937c77f0f221e1ca5c924b89321f82919d24b0e221c3c919524ba2c21c2c8ae50d799da338c3ad8ce895a71e143c687e0959f0384565c15904892b162969352957f535444a4abda5de49ba425d23720661654918477b8ef62b7445c88bb15b255d4569477b8ef6019c03582490cb91dee4258acf0ef62afc8108abd0ef62afc353806700d6190432a8ac50da250a456550218f960134023853d2641212e3bd8abf003601ac4259395262e1362425cad30ef62afc033806b0cb61b7445d8adc8ef71dec4258ad9286a006c035940b0d461362425c019117a22e45698add1062212c3e487a52ce21ce4429d24b10e91dee3bd8ad90b1e01ac03288530bb21ea403393190cb9214e4298ad90ef75f3481045918b221dea810c8b915b9214e4298add14871e9c3e487de90a7214c521902111762b4a810cacf105e1a9c033806b0c82195456286d5159650a49f48abc90a72284567858f0d4e006c023804900d619040ef86eb10a62b4c41793f5158a137455e86950b8e62e426490211332435c0f489d30e25214e033806b2d311f3e3e788530eb15cf63e587830b4e1f7a2dcc5270a5a16e2982d30528a26282b9ac7ab06de4d243f280bb2fd55cc6024804d0c7d503ea0780c2ad8b21741c78816a92701342f5888b102e524c39192e100e6141ab58c33f24b9082e233820aaa3315742cb9518ad1f1b7c11b563d809a5a3aacfd59f17f21aec6ef559f8d5a1abc607557d8d2a62e29bac2b526e908264b38208aa230a24c0054ef945e2544518893927261e74166837f086220ac13794b729c70bdc1d4939b075e1ccc28d82b7272152b64048815142311d4508547d819a509ca3e549b83c64072a43c43f297151de3ba88aaa8a31494284543786fe209cc2c5433908e1b34455521d90924872a10c88b2f021a129bdc84511554cce2ef94508a93152406485c28ad702c42c545638ad61dac2b152e794464b469c994b6a53b1c5c44282cd30454a2623a9828a1830e340cf83fd08760f0229fc53f31a9) (ReplayFast.packedGroup 6 0x39c1ab80a700060214c578e371d8e592415795428e2b110c77a8173051601e446f878f10221dfc3ff81af035a06c478a8e110b163d1444f82f301c6029c0428e372da215de33e8346888705cc03c88f50e3e1c942218e11006a023ca7581b91d8e3c541d381ad1d560564093810102064b840248e7488871c5403c88df088638dc04280a705d24b244778ec688871c5422180790aee3b1c24f8eab02b2239c477c2f52a891c5607098ec89cf06bc7554495868a5922221c3972b763b1c1d3954482e7110c755807911be3a440b98e11092a127c77a449581c60d5caff44439d2205cc708807911be0564b00936306ae139c78a41739d220414c77807911ea05cc7558159024e0e5cadd8ec70e2a110c24a471585161c84391850d00b23d24c0885151cea0edc79f89030a0e23bc2c785ad29fa38da0b9c7151dea05ccc5e9363820a01e447a8127072e0e9cadd8ec682e705cc14580f9006a01e4491815d02a23d0c73a852d25464d8c76f82c31d8e071478a82ef29d91c561458035020a01e447a82c50e2a049c0ae81511e8639d429693628e2b1c9438f94eb1d8e0e9cc5e44959d22041403c88f51d56056409383972b763b1c1d38f15092a139e24c8ef4892b3aac0ac8e91005e039c46a88ed092a38dcb0e832b065a3b7c1e78f30892b00bc755815901ce3a4401a828b0242204440987250e46011c0468029023e572c7a381e712350a2e145871486af1c7c39282e905e25434763428b80f2248c1458edf06ce237c1ab8e3709ce384404297531d56029c17492c9092a3b1aba9c3571c6e139c708808500f2248c1458edf06ce010caf98f4111be00bc0ac98ab1d8e5a5c15388d511da5d4c0f784931e615d4e2e380c289cf1264392871f29d63b1c1458edf00f2248c47a8f15074e53b417484e7011e3a44082812702b263b2273c78f0efe5ccc2c181bb038e3a44755810531590d5e03c892305163b7c1b388f5008e15dc76383571d5605642738035011a4b84080955b1e2a58ae1d38126aab71e3c3bf830f03a2160c8a244e785163b7c03c892306ce15dc7638e1109ce551624c8f14a9f3104c9acc1bd1e8915de02382c500f2237c38f8725007256ec14094eb072e0ba470888e72bfe054474894d51ce90d5e03c892305163b7c76383571c22125624a8f1509cf0bd4a7644959c2201e4491828b1dbe0d9c46f81af03923a447a284132cfd0d5e0e2975306ae3c521b3cf410e3e1c9407580df01ca03a477a8e371c223aac0e294eb2ea63c54763835785d253b2145d5f31e820afc4fa828b01d6037c77a83431c6d0a2e1ab83d51cea054415f89f5064e63bc01788d511ae252448198f305163bd21abc2bf13ea0c9c1e78f3107aa39d438f872506ae2414481894d11de0d9c77a83431c6e08040608e1129d63b1c221c2b31e910d9e15f89f5064e1c7c39282af1d8e0a04174836686af63cc2218ef480f300bc3c3879111fe01e415f83d5079e63ccc7789f51cea0edc7988ef52c1a0d5c0a8820503ee3d1c74896d11e8203ac4688443856e3d221dbce750e421c8c28695f31e92145479f85070a1216ac2d6860b1e8e38dc1018a14851703ac1b440799dbe201c3c3849507a23cc403c989a82d30884a13407987a23cc4495807900b605640ae8eab1e860c9410d96391e7e00747a485770e9238dc14880ef2a8901e61e88f31125600bc38f872500f205a47a4981131e20a2c12a8ec7007256ec1618281076e110c78a93591c6e037406c84e6a6b30124390872329aa3a4420b829b0e923cfc2da86330a150a2eaad828f051638dc3a48327045e034c2da8f3e89cf3844a758ef482d30ab47a4407982d2012403c84e7054e0aa476393591de9139e06b804331d2234224acedf008624ac47f802f100e204c40687210ffe39d41f781510206583409c860b09263bd415498091e8e125403c80d731ca4f4c4688e371e7e0cac27394f8892b58ac24a8e3703d23aaac72c8071026203439087ff00f2035c07993d331ce2342b15c4951d56039c0f088d11d225b447a0962b31c9602630587210e46184c30c8f4330123cfac79c2c5079e27d41ea83431e6239d471b82012c1963c602182ad11a163be02180411dbe0f5473a58ed893e3aaac75c1c9113163a6c088f48b1cf3d04c72c5111e7d604628698110a2a636e86b8f3eb1a7204c3ff973f078657f2c65c95907e53afe1f88289100e204c75f58bd838a3c52ba9c78f0efe5d4c8a258b987e20a240999512b15f57b4add8e57072e62b60ac8126b1574b2417480a6b14f0aac14558a1831a4b82c4dcf4730f722d4c2fc8a905d9611e415882718a1610606d80e71c5552be3c3877f295e1f829abd84103c2078c710419d833a012c3c38791090a4d5c0cec8130339505e3ae9416b083399c0fa8e24b05f00dc3928723012a043c014546f82fe1abc346946eb05b0b34c2c48e991d224541225829a70a34ccc538ceeb04739ac74087491ced5866b0c8e62b03f3ab474e87491d71604628d85211e855ffe79f872b1d915c2e7088e170bfa37ea0cec19d2e155736ae68e468343576475c419d833a06849705763aec63bea0cbc7911026065a176c2ed2fd71ffcb71579f8f0e1dfc3f0924b2fd553a6a5b97ff14254e0e3bf87870fbd4b2638f87252e69104e708855d1e810bb6176841325924e0c1fe924b29d2)) (q (ReplayFast.packedGroup 6 0x472b8003021a0594087828b11ce00dc7a2974f0a39000e73a828b1e86000c7a280011cae043c47383670e2a2392473c80710220124026863a8517239c755810f051618b473a80031201239e087828b0c5a39d40018f450002395c3c788110356235e34187158f1e1dfc3ff87148a3b00dc3bf92e1026215ac7c0834689cf54146d986891bb5043e0008e57021e5c1473a80031e8a14740b884e706ce235a273c51d09ce000472b810f2e0a05c4a89806b080e196a28ec0011cae043cb828e7500063d147a1851d265606ac472c7031d55235e3c7877f0ffe19542968583112e0d1a273c0011cae043cb828e750516012c1b3851d02e2139a28ec0011cae043cb828e7500063d143c7877f0ffe14747558715837e070446b451d8002395c08797051cea000c28e8f428007000472b81b700050d9e0008e57006e1c94391974f2b52000e0e18e911d560d9c00144e7ae0a201c3c386e909ce0f3c45744e7900e1ffc7a9807f10ea196a087c28b0002395c01b878f10221e443bf87ff021e01240b2810d2c8608bc970809f016207340e58f450d061c52087ce75021e139c748451d8e063d12087c28b0002395c01b88071026043c0c6822b26e64b82273c4e70002395c3c7877f0ffe14740e181bf03823d1446bc58b0e2b227c1a34577808e523228eceab03be2404001c1530216000472b81cf039a3c5470880032c0253ec47044e783be000472b865f03223a44995810b039e070c0e68f151d56384407080032a2d104e29695fa86cf000472b81e103d23a441388e3686cb0434970435782aa629c1fd892f12bd0c563bf95ae85173d1c1458f450002395c3bf87ff06ae0c5444f43578f1e1dfc14583570b163d144088576862b070418a43579e8e0a2c7a280011cae06fc18ac6f31d550a2e7a380011cae070c37f8eaa84e3011cc1741738e421c8ca28400385d20bd41798ec725923bd2000c00100063c1c09082b505623bd4c698ec6800305cc7a080031e0e056c0008e7502060a2c7088315024e09c407597cb1de90c560018f070e3e1c941cb83a507463b1c78a831505090a2e0008e75020601040b98f4100063c1c0ad8121005e1c7c39280e504e2049c1cb83a51d8e634c1428ef52be60ba49c34271820601047a080031e0e056c01787210e4623cc47b88fd11ae14342888f3f0a12182c09c400182e63d040018f0702b600bc024828b06ae23dc1b380011c6e00fc46888df12460d9476383a52c7e049c7488101000e09c42218e112d2e0bd420993591e29110e3928723006a40d21b2c1731e820d9c017828b00063c1c0ad80011c6e00fc46888df06ae23dc024812110261c9439187ff00720d941cb83c3024e040408280291d22023c70894f92d2d0d96001812131a63bd401f8f0702b600bc38f872507920a1476f82e906c900060b98f4106ce0d5c47b828b0092000c783815b005e1c7c39284431dea0004763803929aa3a440828127072e0e8c1e482851e2a3b7c7a482e9062a63c470888df06c500061ab88f708863bd40b98f4106ce0a2c02480031e0e056c01783a52c7e049c7488001000e535446880351246384417882708887000c783812131a63b1cb1f8e9104425d2cb67436780063c1c06b80eb01be03940748ef51c6e38447558ebf011a085c76f834301990d5e0b98f41124a0d5c07580df06ce3bd471b8edf076f0af41a189f486af05cc7a0828b00063c1c0ad802f0f0e1dfc46b8043007e3b7c71b835700fe27d41a187e286af00bc0b98f410516000c783815b11ae00fc71b80451e7e1c84391850721ae16d47a186f51e8d0a2e286851d0a22636c7a1417382e63a4408280031e0e0a2c1cb83572aa10a2e0b98e91020a000c783815b0516049c47c896106ae0fca1b1c08701c6029a145c1731d22000c783835702b6048401788071022204c406871f0e421c9439187ff074a0e8c7638f150072634c1418a97050a0f2418a8ef500fe3d241748edf1c22038c02195ff11c22354a8398111e7e576c9e8417380063c1c0b98eab05160e8c0d78f14851705cc755800302421e3c409877f0e4a1c8c3ff828b1c220edc76383c506c63c5478282f514c2297c0d895a91e8a162c60f8c1d0d1e306a1dbc1731d560a2c00181210f221c7c3bf872531a60edc14281af06410ede001881302421ffc1e1836382e6139a145c173035a3aaa0b9c0031e0e056c090817301ce038406d8ef51c2238dcc6980350372011cb6894d51c9e3d1c73a980903da54920b9c0031e0e0d5c38f872505160e5c1d283a31d8e3c5401c8a97050a0f2418a82e91dbe38440b980a701064b8408a98b91ce905ce47088e5129a05ca1abc2b91e910a2e0018f0702b600bc1f9955112be000408188d731d239d20b9c0031e0e0484c698ef5056a056c017871f0e421c94391828507920a0c7a482e91dbe01fca8383631e7e0cac28385ad1c6d01e60ad82b1074a0fca001c07911be23d4145817308863bd438a8eab02b2239c0018919076e3d22001c0e706ae09144a48f31000638440dd8900929307cc0f78f472da238da480c7091e8923be2c784ea876f110c77a82b70e2a3aac073815931de00bc48083b711a9239e2218ef50e2a3aac0ac802f11cd0edec0883b691cf2524073870f0dfe3d0c7a395c31e923cfc15b950686af03e40798e111c6e0d5c04280a68007) (q (ReplayFast.packedGroup 6 0x37043a482431c522fbc5058a5f0465242606d8e21000212b45f18e430e56016406b871f0e42242471e95cf0c2a13ac6e08b4513121d244be8e29099e0af42fe97cb010205bc70f490981b600045f1805701ae1be4714964b0e92263c498952e8df3012c246451d80aa01644c644d197c6035c02681730a4a0c3c2d584d101b604d4292830f0b56390486b86f91c79134601a8807102218e4246d3512f9504d609a81478b5a0c3a09ac77f17c604d40dc87ff0376227c00080472b6220443c796d10cfa043c0bc8035011a4b8408083b70e4a1c7ca7580db00aa201c390863f028e163c246851d09a239147308e491c96396439587490c32370228ece7d1ec207b428e44d180aa0164000871f0bfe04a447988f7130e26044848da11b5a1a4c2684909800212ecbff964b1d7512367408ed31e7e398c7978f5103da1864234c3a72a49051e5f18047006a0234970818b265904d60238035011a4b845f183b70e4a1c7ca75804f01ae201c409813508d24cb40688327068a27ec5fb830f1212572c0a3848d1da2617c7624909820200043c7881110261c84732811f1cd239ac73b9823039a0954256954d05361a0c612892a861f1c843919522828f00045fb872b011a035c23480d117c64cb4023803525c20edc403881110261c7c39087ff06ca572c0a39421091a05cc176830f1cc2392c6828e58861f0234996880701ae034424682ed10261ffc408942100021cac19381df008e00d49708101076e1c7c3908909074e0c3c7958edb1e3234166ba87491ba50c3e000872b008e00d404692e102020edc02a805901ae074418780b90a9e34144c18975126223ec09485ff1dce3d3412a954c9a0b000426884cd0bfe12b47a6490980aa015c38f812711e623dc48489252c5a09d47438ee9000a35d40c24bf797c6023406b846901a20d149968135100e3a0479e95cb091a617c7b34469826a011c01a808d25c204045f187250e3e53ac06b88070f0e163c2d785ad08d22fdc7408d43116a617c79e4bf78e4a2f8c38f94eb011a011c01a92e1020204d42c785af0b5a11a406b8d0503ce2fda682c3b70002201c3c3879110261c847438e851cca3a4cb2582551a861d244c788b5085a3a3414d893105da118caa64bf78e4a2f8c38f94eb011a011c01a92e1020204d42c785af0b5a11a440987ff100e2044a1083b700ae035c00084bb0f0e34846a188b51a0a0bb4066832717ee3aecbff964b0e925a725fbc71f0d5a2fda6a1c22d068a0332690c0011022204c38f8721023e39a4c1181cd0e56350c6e94d05811a011c01a92e10b5e08fc0a28236984b0004019871f0e42095439588c10306374a234c8130ffe201c408942117c60edc02780d7000200cc3c8871f0e423ba47688e971cfe3d3c7b3825508d212b439587492c962ffc6e98989045a230421681831a4111a60ef81e5019a0d1479d4135826a077c0f081ed2a2a16bc74b413597c60234023803525c220444098133023e1c9438f94eb0202073468283b700aa016406b800108d203442c785af0b5a04d47748ee1095a18644c6cc25026d04d60808055026a0164481898d1d7a1bcc7a74ebd800212b4275964b0c323d9a4b9c4ad09d511a63928be30e3e53ac0468047006a4b8440888130266047c1db8057064e25cc482846912623a1cb488e8492e7040402a813488d32f8c1a2832703960edc392871f29d6015c482897312623af42348ec52d223b7275ecedb2d223b0a234c41708d134165f183b700aa015c06b8ecf1dce3a5412a81e10a3a0344193976902691476099805500b200042c785af0b5a14747a68137095a3096481898d09d52f8e07380e91022204cc208ebf1df2011c046803525c23d040998be31dfa06ec0e6811e97c7039cc2080e91df22f8c2d786f31dfd2f8e07380e91df200045f185f91df614b42ff8e4d02e23afcc20804701ae3d046128035011a4b8408087870f22545406886f31dfe08c432e835310be3bd478096791dd92f8e0738ebf308203a477c80d717c530960ef81ed2a2a16bc77f4be38d0e3d040998047006a0234970878710221e444098be30de63bfcb6882310b5e3a2408f842d1de603441a987910e3e1dfc0e5812d1de20f2420b8ebd063a32b4682826f18492f8e01a808d008e201c4089515019a5d3c2d785ad28ce3bfc31f8be305d93d0673695cb0dfe3bfa79fce991c865b447b34f319c72570c7204ed58e3e1c9476a94eb1ef93c56938960c892b03c424a4f07820a54ea77ac7870f221c8439282bf05464a8c1e780ff28893b7e70195ed1c110d9602483649d8f20acc0a4ebf81ce03847034e7b82c2054c73d4eab808a010c770492f925e3d3271dc0e91c753a467af96171ea139d615a95509caf3a6c1db8e9d04aa040404680ed1c8e20444098e67023e06e4aa58ea511e658aa71bceb50e023ac2708c8bb1b1d307610b970480030004ae485292705306e4038787092e22ba4a3c2a905e60cac4a3445788ae0a02530ce130b32386a52fc18b314127d647180a691e324c4478494d8cc61864a90494983f6125c707492f9eb2185473e4901886a2252472c8931d4914767b08f4d0c3239f2221c46305d90d9eada83670c1e184c73b43679e96186473d428b82ce59ca087c049022a110a001cd5719ea05fc5ea40018002395c1458f430006070c3878eaa8007) (ReplayFast.packedGroup 6 0x1e3c409877f0ffe552447988fd026e08b46ff81b1035e162c70c889f068e06540cc9265292508b606b81f703ea383c6fc81470b6a385406980eb068a381a09acdfb009e384c6fe800b1c02015402c8001100e2044409871f0e421c9439186a7026a182c31c81750a4e141c99b82ed045a17fc32e8e19036207246ff8e0d24d607e47829525050a0e9c701422d9bf6040caa488f311fa1aec09b41359bf6040c00084bb100e204c40687210ffe4f4c70e85272e16385c309822c809f37f400088071022138c256804f1bf6040c09a86a70c3218fc121825504e237e410185990a3909c630c8001095a015402c80d7280e163c2758991120e04e212ac2430c321a9c00084ad100e204440987ff1bfe50840fc851d0d562fb2121c6190d4e000425684e300163804403878703be14745308df9043a22d435b82ec826b013c6fe81351c2a03ac7038dfb0206002c7008057093e1274c698e091c9e554209ace1b0016380409a8df9043e011c027805901ae201c3c3880d0efe5b442d780cf01a6003412192952eb61baa121c5af1bfa37ec08184e3000212ec40388112cba5c2c70b863b1c3a1854116cd990c9904d60278dfb000212b46fe800b1c02016406e8e071c3a04d41168e1904861cac701849f31a5090e00085ff099e25d447d9548845b002c70080dd1c0e37ec02a81b1039237fc70689492a4a0e5c1d395fd1c0504d606f8e150016380430586151c2e02360ba810e809f37f40058e0102da013c30586190c2a386c70b808d1bf2037c70a810f8a5a1952046c60b001638043c7881104e2043c10f8e15038603ac3418e0718361ba2027c04f1c2a002c70081c30e0a3862027c00b1c0200042568dfd00aa01640278df901ba381c70e81ab1bfe042c4a4813711fe25f4be583f11dbe1cacbba81c3099e1a5470c404f8016380400084ad09c637f406b88071022204c3ff82711bfe042c027851d0b1e023470d863f2842070c00084bb0f1e1dfc2c58e192cba198c70b85f91b2902360238037000212ec403878f1022087c0e196272e9e14b431d86e6809f09c46ff8047006e077c0fb81f91c1e386c2d781c301a611ecba786ea8017016400080e101b62f8c04695f11bf20edc70e8e05028e384c2568749001637f409a8dff02160784027810f09de547caeb410f828e384c30586151c2e14b4ab0404f811a03840058dfd00b257c406d8df917c60edc7028e1d028e384c3a481351bfe07840278001095a011c06b8dfb021e185470b852d091904d600081471c2612b413896d11bf6386c0f68619021f575450a400b81c202345f195f11c3a036c6fc83b71c0a051c7098749009e011ca6a800a809f000438f87210072043c5b7400b811a03845f180db1bf20edc70295f11c3a051c7098749008e000440388110f22204c38f87211bfe002c01b8165009e3834215829b082e383c1a2822d07a65b5431a8e1b158a079c1608bff021f1cac701404f801600dc1b2808d01c22f8c06d8df9076e3814af88e1d028e384c3a480012e7e380c395848f1bfe201c3c3879110261c7c3908e0f085a079414d8bff045e031c45a84431931002e070808d1bfe2f8c06d8df9076e3814af88e1d028e384c3a4804701ae000438f8721021e5cfc701872b00162dbc6a192e11c1e07940a28bfe801702340708be301b637e41db8e051c06095400095f11c3a1cac6fd8105028e384c3a484ad009e0164019871f0e42020c09a8e0f03ca002c4628bff13222434117964b09de061435e8e1a826b000470e8e030e5637ec409871f0ffe0d1411696d507a2386c70483c503ce0e945e0410f847e074a046cbe301d2000438f872529d6043c765808d0e563d5a046c0e90e4a2f8c38f94eb021e3b2c71d83b71dc609540238035011a4b8408080010976556c78e80550f22204c09a84250486248449288f704e639e41b2962b1cb509ce02a805701ae552a121c25500ae035c38f87ff2c5a09cc1748437086202e49f78d24826b2f8c249810f01d22f8c71d83b71dc6000425d955b1e3a1c9438f94eb1d96015402b8f09074258b4491895b07e5043e3928be30e3e53ac06d8001100e1c843ff81351c86389c39584d11c72090c4848e3d131a012c5058e330c5e043c1ea8e2310f238b44c081e510d6360c60084e90296370a317ce331c7a38e411f8001100e204438f8e210c76185431781eb1c3e2fbcad88232931b036c09a89091c7a134471c800117c6390c392871f29d6389c39588070e421ffc7148749131a21cc6f1498d90ca390a4c0ce3d1c86201c38f87210ffe21e4716886b1bc5242606d813509a238e40008be31c861c9438f94eb1c4e1cac01a80d70e4214b448486f91c521d245b8848c921314b4121800101b604d42688e39095a2f8c72187250e3e53ac713872b006a016406b88070e4201240b58081057a38a43a48d810b825944987898f1c820bb436484ee8b83095402b96368487036c09a84d117c61c9438f94eb1c4e00d43c3878f0b86090cb288035026a1c945f1871f29d6036c71384d1048601242c78e390002390c395805901ae204c3ff8e3d0ba2242471482bd07aa020471681650b82387a484c001095a1cacb258989124625f4b1684cf072e17f4acd8e1e8487163c06d8e3900022f8c721872b047e201c408871f0e421c94710890900d614b471e863b0c2a)))) (q (q (ReplayFast.packedGroup 6 0x2d5493192650d4217ac2448ba3104a1094ac58af8884b12245d1868702f21e7c0cd97c915b609c455b837f0866225450e9287083e0b3454083d386da49021e3c1a301021a9c24486bb16750d1635d86b916350c3e1fe893c84e720d439e424388b609c210ec45d0485072e0d180810d4e12240e5821c84e3067c1c297c48397068c04086ad0395090e16a87b52c05072e3538489039508765b486bb149d072e3578a5a83471a9c2448047009a08740e58b1f0346151c11e8b6b090e1abcb3441cb809a1a9c244821d0096072cb34848712861ac45ab423d8096011c3c9878b06b50876353821d048609c4243823d0d6e2c0c35f8191160d09c61388a4d0d92291a138c6cd0d9e2c0a121c04d00960124353885d0c7e20542f583ef090e08b611686c70d9e2c1a116ca470d86294210ec04d0096011c35387d90346151c867835b090e1aec3568a508397013402486a70d8a1b2c5b58b5710ba4afa0d0c523311d051e0688021003e025c04c87512eca141a08fc1e102a626fa027c79b2acd001e00580011022204c38f87250ffe001c0278e67038e06fc0d681c51cfa391408f8e710bfe087471080dd1cda3a04a758e6925361cacafb40578b560c3a027c0070016000425d878f0e3e1dfc39287ff009e06fc0e681cb1d6a227cae894eb00ae3abc2c1855911ca06846ae40578016001c02781bf0e4a1c7cae894eb03663a0c0e58ea50efe1ffc0e6889f1d6a000425d81a100ae38949ab808b028e224c74193570e3e1c843928c031bca08cc505981e828f002c02a8173061e16ac30595351d6d015e392871f29d6000425d81bf0342204c0d98791039610ac752877f0ffe073444f8721076e08740a3981f025a0a6c66e84331bc9013e00380350016015402c8001009e06b40dc81bb1c8e3ad408185ff025223cc4c380571d3e03740758e251d5e011c0a396d114be3ab475b9515095a1864477405780163a947238007000212ec409871f0e4a1ffca758e9b078e090a027c04f000e00d4005805501ae000425d881110261c7c392811f043a015c7238e251d06040c06f80dd26ae3abc74f852d29d61be474d81a11d3a08b40e88ea5074e049ca96962c845b002c72380011d6a04d62ff960a80af2044409811f009e001c01a805501ae1e3c38f87250ffe05d40e381c52eba1a0c02b80df01ba08b429686550c1604d4a7586f9253609c472f8e951e4e3b3c0fa846884e3000425d872109ce0d1c2a7856b25c20134b0c804d0002040c2ff84cb153a3c641d38ec8826b00047448efd1c9a042c0fa85ff2a71015e4098791038a10ac408878f038e1a0c000975d02ea087402a871f0e4a387c71f8e23020617fc02b94eb1c5657e429683470caa153c30584cb2c523cc202bc001043a071c71f85ff038a38c4bae803510261c9439187ff25360d14713404f800e00d4000878f10221e44409871f0e4a1c8c3ff804f29d6015c138811f04e6071c0e2975d25361a0c21581351c7a387c71f8e311c4e17f41a2c3a7153a32b46638ccd005210d434980af016230c209ac813000e013c02b827104e607140e387ff0e4a1c7ca75929b2eba000406f822d026a3d7c72e8ecd1e423d6439583a72b8d08b6408878f0d06000425d877f0b060d1c7aa41358e4a001c38f94eb000208b40b981351cbe3924af38e630bf2365a09ac00109761c7c2fe81351ea23c6476497ff2bed04d60818615026909ce005805500023ac47238e251d0617f408180df26ae04a475788f3045a05cc47e96411d5909c6392871f29d6000425d87ff0016204c0d681b91d62391c74d8ea5078e17f4121c3a70342332202bc725000e1c7ca75800b00aa015c4088813043a047c0d68e56809f20443ff80070016204c3bf804f1d3e3ac472380dd01d6040c7128eaf028e08741168ead023e18540dd81b9113e04d2027c0070f1e204440981c7035a5d74341811f043a013c1388e3d0c2a090a138c60b01be037477c8efb02e6185477b404f84e2090c06f80dd1df208b402742439c5638e412195f884e3204440384e30c76013c06e8e1f020604d471e421d806a1c943918576826b016400085fd0c9a22f46ce404f800212ecbb18efd1b3a1a346ca40078016015400084bb0f221dfc02780e3043a09c41168173000e3bdc74f8e6d1df6185409a81c303923934bb183210206132c0528c3e826b000425d878f0efe162c09a8efc800f5f2c02780d90016001c1db849f1c49001ebe58271043a08b40b9800b00aa016402b800104e6127c7588e9d303e3ab4256861509de577c4c780072c6d09cebe5800b093e399a116c807102208b431d421d843a09c602780e501c63be40058eaf093e013c07280e32f963be212ac6b716010876ae8821d093e5f2a10ec52d009e038c06c800b01ae000425d871f0e42389474f8047028e0edcc0f97cb26a200e40d08b6e826b157c2fc8d3c809f013c709800b1c0204d410e95c3043e37e406f8e15048705cc116c5252b9d087609a800b1c0208746fc80dd1c0e125c70d88070f0e08b210ece1b001638044038787043a08b6c3d8e0e826b002c700800109761e3c4088135038606ac46b8e18826b013c70987210e4604d470d822d02e6090c285422d800212ec0278e13026a386cae1970b1bf608b46fe42438b6a385406f8df8845b182c081800b1c02015400084bb100e) (ReplayFast.packedGroup 6 0x2d8c01a8039007620a4264825500221a547fd8ab104de496c7c5919513c215444d89191088a1f745a8917124c60bcc0de918084ab00ac31c400d917200ac12a853715e2003454687c3110200d401c869b0f361b2453c8a0f141a1414217844b15ae466455846c9917200ac29b8af10d3613243cd8255001a2a343e188810596236c4c2925b061e2ac2363c039006a155a34dc8b90056087610e863884ab1c5c12a8b788a6f00ac3d480110c7100ae015845508a6560c45d8a7480571b1c22a869b059609cc015983b2b064c9445d8b5d147a20645b9853716591b1e22a93eb1176560c576469b801a22ecaba8a8688a70dd422992408a0b22e4231946115ad13ee28284fa8aaf114450743f5886e1e7c4ec89e3130a233c49d8a2105fa155ca4043d38f8e5dba12ac7a5007200ec39d400d87a60032121c4c90d361afa006d1d5001a1b1c56b400d8d8e0032009c14b07c900369c08a79059a00347fd8ab106fe0fd44168243080e11cc038806f00da01cc0098a4110be0954440802b0d92200c418974916f22e14a7788450f7622ac2328a57301e092c5a884a90bba5d1c1ae893727751b269cb800c8d8f1154ac1800c8d8b10c413784c923011afea40938924b51af63d993188d3b10fc25343f5801a0f4caba8b3287a722e412a4243801a3fec558842f283e2b5c21883d314f1087601d939516f100de2a0869f2c49003e3d2873a801b003412a888f0c71003635f83f50486087453287b3001a0b7c23684412651003634e8037006a003c00684550d4607740ed824b03510fd612a83f511762e4a34ec7b3006a00ec2a0869d0b150fd612183f50d7a2bb4b5b8aab04de1154b5b8aab0d8a10c456893ef10065152362cb2d00de00dc01c803b00e6460482c85fd0cba4612121c2430d7d0fd6139825511762dca121c6c504862a6c10e8a692f222b0c2188273165209bc038806f00da01cc0098255006e00d401c847308aa45fc8c4905908ca2924b05824b07ea42c2362c07100de01b4039801304e6095436282430d8e0874bc886cb13e6272c99c86c9154a29c456684311386294c366c45525d51b26038806f00da01cc00989f3138a26b44e393930bbe207c12a883f11021c5c5e494150a6628241cf86c88d9709cc01c803b15422d645368ac9099209bc218845523011b268a88aa88d8f09cc5b98aab16ba2f24137821d14e91b161398255043a090c3508695117600e401d8b7314ea2aac361c4c904de465235fcb930d7b22ec12a430f870a0c3a331c04128191936adc925a8c7322ec45c8b928c5f1c5c9b8460f85e645ca2dad32f0ef21d2a2bbc79f283914760fe81f5215913467f681f91f69122688c83a7225d106e87394d721450956a558254878f06f49314271883619aa12ac3c704e62df412a8271156e2cec2448b69043a2a04137827316fa20bc01c803b0f4e631444c86a303922be42648bc90dfe447a244c3c7285e09521e3cb3b04e22adc12a8ba330020f1c5be848916d209bc3d08437167620b4037806d006e00d401c803b00e61a5c44a8a232726496ca4e8af90d3e15042c290612c4e17f4c66865523351226c00826f0f4210dc416803500761a4444a8a23143a4e4c97f949d15f21f5cbcd8b1a878f00ec9ca42719ff60956a55825508aa4c8212ac07100de01b403991d52956004c56d8b3b04e22adc12a83c707a62a04990827327d61a845be8af91a0e2da21e3cb3b00de00ec03983c7091247ac2fe865d23ed1226037803b00e617ec2ff865d23d10f1e59d806f006e00ec039907720fa17e432e907a868b057c8384255885e09c41e98ab708622a020e5c4e9258d068e3d0982c80271a9c24481a30102095459d834504aa072c0d18081078e004c59286bf1641132e38b88cf126a4eea009c0130d4e28148a88508878f072c1a280cb04aa068c04086a724fe06443568b24868b068c04083450996068c04080130396121c26892c50a0e0f1c275c19125bd13461a281a301021adc3598b00868b068c04086a709122cec12ac1cb0346020400986a7091209541a291510a0e4b142658b1b0d562da2265c6ad0d6e2c12246c82927f90f1e3c983732aad0d1612a86a70396032c243814b049608ea12ac1a3010200d401d86a709120f1c12a848d2f360d12246c6b315f10d16359834484ab1a9c244825515c511a6a5b8431303509565aa803500765e6c12a43c78396068c04080130d4e0f1c234848d0a8e4544982448d84e600ec3538489091a2d545a89395116e2d32246c6a709120d14139803b0d922c4c9ca88b7161d11a6353848908d212345aa44698d4e122435986a916d10f1e0e581a301021a9c2449151078e11a4359848d8d5a2d02234c6a70912068c04081cb22a20f1c44080130a1228142348b0116862d1c29884c90f364e04535848d2e9a2764a0a925b169a3fec54f448d85920b342408ac688d31a9c24481a30102072c8a883c7090e1b2458484c91616004c284803b2702299c234860f091a1964587875b2449123601c803b1ff62a6413788a9231511a6264803b115248021e3c0130a121a9c5aa86a916d228141a2c6b11635072e0d180810d4e12240e583452cd20f1c23486b3149511a6c1288b914ad0f1e35b8a44868b072c0d18081068a0f1a221c85d033e0e146be44258992496a1a2c6bb0d4e12241a285470d6a)) (q (ReplayFast.packedGroup 6 0x143c4b9453f8e4614fa2f6c5ed307d030606c80c087ff067c1ff49cb833e55e24dfc19f2c6926360cf95628783067c1e043c3833e0f0a41dc19f10752606108959092f31ff43ff88010ff60ec24a5c16f02e221ea4a4c47306e20a541a8443d86ea10f4b7e49438f96612a49ec229306124d64228978924b2204b96490990564e3247cc46730c923be41595dc91c7220cbb548b58f4a5ba2429c19f2ae5049e08181268fb31b7c329467b801a066c33d92e4845b011c026822d0b761f64374854731111f664298047009a08b418488b511721f64c628a58916b22d4116885311c64994023804d061224243ec88f911dd24269328ae7164e1a540338017002a011c024806b0352242432e8b5f0c96444c81781f521b5242693298c711df22e45b348e3916a238c345868915c1238e45a822d24ca214c023804d0612005c00a88ef0352242447198c7124924263ec88b9003601ac26c98c715b22cdc0bf8909221923be0258a0311dd249645c8af491f320bc47c4921905e227a484c4c911724e545bd48f98892227a477c047009a08b418487d910a523960f18fc48fb3019c026804900d622e445d87d9172d238e45d8aee916b4084116480f916a1a3440748b5964e1a5c5b3485390a61f2c116485394ba011c026822d061216ec35385bd0a7a151c57e86e916d6214c5d388e3116a213c4398afd003601ac3208b3f09b250a49ca8b7e91c71a2c45a8831167e46e45bf48b5917a2e7a429c455113e136e4178067009a012403584da8fb3631444b84db8ff62004be343098efa1e0c2de422d8612136c11698c7174d08b61848b1f045a2bf42e38a5d008e1a6481680bf152a1eb63e68355a6260dcc3c28354845b136c1848b1f14ba1ae41168019003601ac2a096ab116a2e9c3d687d90dda213c3d4858309ba20c403888530fcd22d641787b32f7606e4bc547ad8d2e2cfa26dc309173e136c45e8ba689b70c2411687a709b62bf42a088b52f165aac0dc95aa89b750d41848b1f0b8e153c00d806b16fe136c4718b3e861322e445d8309306e2e5a184c8b91176239435d8309045a013400d806b318e2c5c3e083d3171221144779313152202fca6d8a3113464da457a85410f5923be45c98c706122dec58b801b00d61ea426d8af50b8e238c59b48e594b2631c52a48e38d2a132490f48d78ff6200431d48b5845a006c03585410f661eb626e8582861322e418487ad162e1adc38f822d162e012c0248443070a0ff445a83eb10a22e5a3d6c7ad1f01224e026804911250c2645d83092b562e5c00c806900e21f9c1ba827e861322eca1a8b97003201a403887e7061209fa449c5eb112522d642f8067009a011c03586ed16a6196c324922e9127213c31d486f809a01242f590c8845b1bac1168b6b163e1aac3ec868b0d1a2bf4c548ba6845b1bac11688b9306e2c5c5b387d9101f1a2459b47eb8e121c148af47d9809a011c425474b93e655a49b543db87b6205a39ec5b70b661e521e2c19f07891be637c864b0c862fc237ccbe10c922f9a365c19f2b35025e9e480d3019e176404b87cd2d791b2635b86ab17f91a6e0f081368c7312b428784ce8c4b145c01980e902be2342262c5ad019d10260b88131033e54a4295865910de5a5425a83b087eb1024a85436990ba18d431d814b0dd50cbe1f294a707d100266d7826f10561e7438b8b3d110a0dfc1668431001252dc2349815271a53a44ec89e302b60ad4943893b083e4e6c17e81052a7a54ec47b850d1296238cb3f854f098a13848f784551b760fd419783688013189421882cd06fe36bc137882b0f3a2cf46dd86390d8e520434d9767075e1b2415c815b083e25ac9c9893924b64e6c17e851b00111a6e3ce8b3d0d8e52043438431059a09bc4a993931272496c17b82fd09760d74050855f1a921a6c3f389650baa1e2c2eb96268d9336ec218837f04de20acbb383af0572056c082812911f2258442f83fa8d8f10c4166837f04de20ac3ce8a23144228749c9893912a24a1c92d82f727365d9c1d7841f0a360ad40ad8f068c7336bc6dc8fe50f8e36ec137882b0c721a6e21882cd04de1e744a98951272624e4510925b05ee0bf4a40835d0abe62ec6a4463990ce5d9a312c4311b5e55d46dc8fe50f4e1f1c3f0835d10ce5a62304c7a92731180e006880f26864c1a2a8c0f30c4914de23084631815141632586431a25114e0ab8136861f18243f5860280e7003499e40718f4a5b4a037c8250d22504cb88406da8e24fc4b95403b8042150cc3395bf0b1500e63d487c70baa1f7a006c30f00190046413843330c5003601c800d00de01b401d807100e61414229939500221ea43d597cd17462a049aa8af904862cea004c0092a75141600697cd156d114ebe6800d264200e6be6803884e720aca50421d908650aa01cc00d300a2adc2828b9b04e62df40378039007601cc2298a8104de62a459d865d043a192c8c94505801a2cec0068505285e2da2282c00d0a0a1af457c4505801a1a2429a827316fa20bc28289fd16aa213c2658b1b09921e6c2ef882910e6190430089af0f4e1f2cab745058992177c3448829001a27144d684450c022d5432094b4899755f496187d684ab1e9c3f2421d801a2be42648b3a806b1a3cbe1402b8f3a132a006c8b90056087401588b90a6e2bc4599800d0a622c4c3638a790a6a) (q (ReplayFast.packedGroup 6 0x28cc210829b1176250445c8d2f09f722e427d450384e222ec4a0865f0a0622e44d9856513ca34bc35284fb98ea201401c87c70f520f4c9de87c3275a4c5c27d82c90ea127962b282710d5a22ec948958313b7348c52686a319e515964d98a330d5a22ec2818687250a26a42ef888113b64a44ac187a711321fec40c975f28c21a8c2b288ab14021fbc4f28a4d3166352a4f2cd5b189e326c16592ce8acb1dd43e1856493b71a1c32f86a513b622e445d8ca7172e29ac6e6838d08d652e498f8acd07260b940c98adb1075276e01c87a90f8e21349de956b27561d6415e80ff010229b42358251094926ce45d91510a051596ac19833151231e42b28c9a92ab373465392fd1b1d140e3568a33084209c414d86870a061526203846b28da4c7a281c6ad1466108414d949f138e15243e188ab11721fbc6f792910a065184abd8de314a63154164879d1ac2238c98b8d888a931ab4210829b19420b7c45c93271bdd10863dd937a84e31ab434392851352177c519896d0cbe09c421785490eea1f0c3dd87c108421fb41be837f117222ec4aa89572b066014672495799461a94c108d8a92ab22ec2ef86870cbe255c35289b312aa4c5c66049b38f52329cc408d8e92af22ec4874955a90a5db4935490f8f4e560c44c819f18c232fc92182a106e611cc98985ad06a1152634385df0d5a28cc4b68271085e197c45588b90fe6211441f842126960b241668549121e560c4aa87a70f8e614a4aacc1506e611ccaab490f8d4a55b460b93af18b515262a486a52ada315a2a4d2910f4e560c44c8c551942067c239959484e309c420e87f328ed140e98d8c068a03068469f978f0c69095613c92ec849f0aecbb0424d8a02093435686ab0d4e4de43578bdf26363404167814b163e216c193891108ea330cc1c837f0a061f1cbf38299150e0204127823b01e662146c382551b261a34219890f14d1140e0bc8502849b1ab435786a90d4e0932064ca1113da032456b424d85324cd45fa977f09fe13e442d87d10eb215240628081027e284423a824d13ca2b5a062c5d3018916c6b2a80b885330a64bdc418d831a455a2d2ca11150d152642d87d10eb25dfc2d885a50f0613e44f68a870fc9140e12582368a031aac35786ad0d521a9c4aa885b0a021f443ac915119222ed4978850302960a7c2a48aa10c7d140635586af0d5a4de45ef8b1f1906121c0a5924305421f4ca63850115ae031cbfd4955994a372c5c78c0b01363632436c81d13b621b23fbc883313d11c623893b88e6310bc21f844d08a226cc3db8731146e255c53747318f6e1cc44aa8aa28e63209ca408a2112a21fdc3988ac093671144226843f08aa10bc0168031005e2b545578a77059a0dfc4d982fd126e25441d7882d166126ce3ce96e116ed255e57c88b914fd255651c8af911722ad2398c8270e611fde018802f0fed1ede3cc8b0b14d11ece08897188e6300c401784333031116e1bf8a48875b0eb45ad8b0f30762e0a1d6c3ad0d122caa1d6cb2b08b62a9c4aa8b6d10561c5c5878b8314122ba435187b30f6e0a6c1bf8883006200cc01785df2ebe26bc4d489b32726247c4ab8731075e0eb4217886312422e024aacb0f1706282457486a30f6e0a6c22d8aa706fe00c401795ab085e2cac2ef882d2ebe25541d74a0988b62a9c01680330a6a28242b48997135a29cc590882d16552c86baf8b2a94e7177c5954a09961e2e0c3cb879b0f462db453988352975116e5878b8308b62c823dbcb25161e2e0c59682d9089200b4019802f14122ba405b86a32b5a3ddc7ce96330f6d28265878b8316561124016803114124a445b64b2d961e2e0c224802d006629cc5928aa71656177c416975f135e4e4c4cc925b16da20d49f78ae90a6a1e8c2b44b29aaca496a592cb0f17061124590cb0f17065adc574802d00624a445b68a0916552c6e2ef975e96270ebc9da82fc8fef26b44a8975f0fee0eba585d38916152c3e45c97cd17152c2e018803310461cca52fc8f7024d00360068a5e86cb00341b24ac5801a2b120cec00d0339065e006819696130034ba74247801a091a582c00d2c792af60068abc960300349724af9801a530204dc00d01352bc600694688e6f003439b47e9801a1fa2576c00d317d2b9e0068ff295c70034a4b4adb801a4b8a56bc00d25dd2b4600697e8959b00349e74ac9801a5fda563c00d2e2d2b0e006971e8cff003433f438b801a0e2a55bc00d26a12ac6006944695570034ad44aa9801a49f2552c00d29e52a8600693cc953f00349264a9d801a4f2a54dc00d26d92a660069246951b00349504a87801a4d32540c00d25e529e600692e094eb00349224a71801a4a8a014c00d00510206006808094db00349474a6b8f862802179c2f305de3daa534c82326cd142e2f885eb0a150c2e12c830b29d61e94a484a67801a14b499d4a6580fe15e4b26827b09c1298642798c2928714f44a14a5d91064cca08fc10b023d00461bf801086af0aac1ab4a5b886650da52bc79b2bc5294e34491b89403211c5004a5191064292527c82730a129363448d109497209467d4a498f3a3b1a234c2cd08d1291621896989483209cbb349018f42240251ec7252d8925be3e1896e941b1b548454533905214ca504c79b224d23be21888ee940b1e6cb92412782a2049a4fdc1052c1d131607984c492e7) (ReplayFast.packedGroup 6 0x4bec57e8d6918fa064c0c7864b00522f5c1cc86af1aca19ac42d89c711c634ec27f875287331e741378717105a21043ad97e110da27644f0891f13620e621cdd41f193e1a8c6f5864b16fe05e44168d5f032606dc0c79727005230144e389c50d5e268c9d494730976361c2f68dc70dd2194c421839b1eb62972126c955247e093462e495782f25342126d23f18a61c5cbec8c4d0d0e1104abd94d1283e0b240bc8c1913661a8c61b879b0a6a255c3df8c59049a4bd462349b38bbe311a4abc8832e292556220927a9283610cabd43098992338a16dc3090fc9063605782db0319247645e8d6891f34e546f6439f917a373a1cecc1f086a32ba1cdc39d07360e7c83f439da0c60e748c4462f86fe18ba150c6b30d5a36f2065c2a101951dcea818cdf105a36aa089c683022604c2161c2c505860c6a215c1052f010e56215955310260e54571476f8ee61dbcc0547f3821607d40c2456583362c022a4c71f1062205a1c1c0390d5a51321adc0390d5a5efa19ac7b12da50b861c283c084e318b410d970481971f44b6f84ff0196121c1ad82e105ba2b5c01481452ead026e23194d8807322e42a48271007228cc356833507064ebc04d8c8130ee159204dc03904e2152419a83830d5a026c9d78c7508d60f4c271858f262e243c63d88470bca1a2ca019217138a16ac4dc920f0e16186a3bac5250b5a5b021c1c335013609c401c86ad14661084651829b05be1f34236837328b60d4cb388ce70792379421e8c5704de4634c5d868b1ac50cd604d854904e200e43568a330842197c3e188ab108e0cd414d96e1140651842358de509ce315c8ac918d218209bc67343358d5a22841e993bd066a0e0c68a8d771b3a518423593172dc21a248ac9219231a06846e2872b24090e0e32f93a519fe35bc98d846b0d12495a19ac6ad1142163c1e984e3277a197c9cb96e1080e067c928887b07920cd43ba8689070649a490b8d2508de300a3bacd9d1a1618c42359596866b18a4372409b8a9209c401c86ad1466108404d853930ee1f0419a856519465b842398db31bca1f5c94e89c718ae268c9a9456587a64ef49d791d719124e5cb7084070d12067c9288c9d10f60f243149268866b28cc04d98790fde1f0429c8549128222041678565275a1e5c48e409b8136152413886ad146610844a08d8b0f8e4ef49d78289190261bc969835d2ce262ec6c28d39149a35ba04dc54904e228cc4a0896d0d5a026c3ba87c3059e159445593bd0fe6211c144989314560cd42178bf3080e0d74439c47509451dd62a482710d5a1dd49d7931718f65b8464e8a4d19111dd604d854904e21ab4519842112da372465188ab0eea101c1b98473094610bc20c89c306fe3024bf98ce68137152413886ad146610844b693a517121594651809b1812270c21784070ea30dccc7145658a9209c43568a33084225b43e188ab0fe6624c5158407085e140c604454984e21ab451988bb084222e46f785651b9a21cc3568a33117609c445c88f91a5e10846f785650ea222ac3f88dcd0b1e14e42a48d67316a50046f489c7253a620c62d97d3194d15263568a33117609c445c88f91a5e22842108def0aca1d4445587f31b9a00e44b6895512ae30344888ceb1426316c228854892af197c0ef8a2b0dd6329c239921692ab22ec13888b90d1236da47cc27111421ab451988bb117210846f785650532373442c97e7172e00e432f931b08d623e42c786eb242e1a2c38087050e12359c90a9211229e05d42eb808091f309c43568a33117622e42b28dcd084237bc439d3351b1d1d463e187c112a915963568a33084222ec13888b91bde211c45587c322a2329a138c039306d01ce41793ab2ad61d64439852d00e500e601c957500721e9c9cc82710d5a28cc45d8039300a332c2108db10aca366c4b6865f190e1f0c45587f3266a1d446849893142628ac2178c4313662f9a3a8cd6d190e2284a68931b08d6506437588f917cd15963568a33108e22ac3e188bb04e2321c35688470bca00e445d87a704e21a1c22a88990ea2200ca2a8d08807322ec01c827106fb22e46db403984e2197c2b2837d109a22e43e387590d4a367401c98bb080e2a1c328887a86fb1ab451984210cbe211cc3b88ab0f8622e41be490f99024e946474565917209c43568a3309f710846d9437d8d4a255c9d79317190109c645c837d04e21ab451988bb0842197c48786a509f605fc2a48565275e4bac60445658f521594905986f0b9a55aa2b2ca33084225042b28c0917660b3c9d645038496140a2a4c4211bde2e5c6068039049611d425284a7080a2a1a27dc8bb06fa22e4487827102f213ec98f8d2e89f725043568a3308420df4487865f0d4a152414d93af09f5243e1be92912b0609c40bc86ad1176243ca6889da921f0df413886ad117625b40bf86a30f4e22640cf92912b06243c5098cdf149a32da487d2912b06243c5268c4f180226ce1ba980c921f2f4c9448c328ea31e9c44c819f1032560c519842111022324455876f0f8627e41bf890f19c9159612584070a0711d4252437d885e22e413886ad146622ec210896d0cbe10fc22a844d08a21a942b287a902fe140c01c837d18b630849d7987086fb0b34509841919d62f14559837d109a16949d5450398ae284c67342718d5a197c1388503087e11542b2c6a50c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc3c7858a87130f0c1c483be9ac30c5c1d383a322d9350e03580670ca92fc60208bf09a7f14ac2594c4f83da40da191cb2121350c46b7f8b6286030c4418043138efe1e44191430386060c4c3ca4bd997b2313a69ec2d528b9348616695e49a2f1c5c38c8de69a23096c1424a81acca594c0d445bd950216f218bd16f23660e948344305862e0c125d6d18323ea1cac8f34bab975610cc5d64c2b98b610cc6154d078b324312682c159123533466828cd120f20e948c14d0599a20e8c1d0905e99f70e940954cdd93da3e2410390b31fb533560af931c99a345e483783a72391331e00f8cc6991f1144250436baa6e0dac6474c1f983e33425f8c04517e1313e627903b02aa412a60fc0e7183d334660f80eb01c63e0a5b1c0212e71106e5b1841a998f008c0d4485790ae0cba657c08b018527be0dc81b313dd31560208c54995b3f440f49094961f07c47d9441b88362c3c7e58201211d27be24489ee994307840f581ed22112f660ac8bd88277054c09d824499335b2c0144c8f8e4a205a62cc2b1057245d262ac043007e3eda629c2b105724492612c04b057a0202244c48907460e9488d49ef93de412c1d0904894ef1bfc53b4bf7984a2fda1a2cb4d0689314684c81eb220d313e0ad815902a2427a61fc517099d30c6b2980b8984b30940f181e11f49309681d81f51f512d8e5878b6303de07ac7d9494d83f2253260fcc1f01c203a47c84c1f9efe03948944c0b98163f7406c8f7e908321444204bd982be054c81e40ed808e03b40404ba397b22e8c7d24c0b81c2036c7b64c098a9e5a5a603d03d209607a47d647598fa61d625ffc4ab02ea094c04048e982b223a25fbcfa7208a07a481c4523809a148c0404bf383d2425a5f8c03f1f812fbe06e80e31ed12fb6081813897c707c40f490e097c307a47bc48e982ba054485440c391d2030a5edc15302c2410a5ecc1e903de41021e2c7250efe204ca4883c4974707ac7d7412b82b6553c0954b9b8f525e9a544d39906e6569253fca8914fd2e4e50a94dd2a912e2e20180808f131e243c087de970b153cb434b838d5e55fa364c6c917bd2226444888b0dd12e063bf878f0b0d0f6eacd819f07b52df65be8b81056e0aa48d34b8196fa468415691b696fb0aac15c82b523492de61d183a722ed15f62be80b896ef05ac5824b738c2a5904a8f84f096df23f4b204b6d82a25834b3b83f2959b0e3456643838bbe0e0a5b4c8590c7524261bf843108d2605c4844b63a126439c0f48fce961f2c3c0fd81e503ee3ed2587c41b03c607847de43db8c4e0f6a28ec4d10a3a07840f38fc696172c2c58744d196c614742684b639f96423c10190f096bb3fdc80082f11ee12d6e3448ad496b31a2ca4c473790621cda5aac19f0e42216c1de4073909a01ca301c8130c052d4e3489773257a5042562c04715892d4612d827e969b05740b081632095051600e814501992d1e01795ee968703e429496849683040cb2d4b3b82ea195228ec1e30a392cce011801d05cd2cb613793bb251a532a595c67704652ca638c88490c861774592c4e9140e26dc9634b21826628ec0f081e91fad2c3e878871122212c2e37d86ff21d52c06388908c95f343f482383a521ed2ba6887871121d92b6e68b86a91a3d2b5e024804b07c92b56357817f2f42528a560c14b065d2ad641492772e4d097612e8284955f1ba411584a4954f101c2554aa384561ba2550d57d09922ca2544c6ad0d66334253fccdb0d523352307c829105a338a177cf970c1e0bbc17a8f928c1f183c7c6464d8862193253bc7110e1e48d2397c8290e5d277e13989df24b529ce17a8a6f8e5621b2535c26f09fd00266678c470012343252eca5d0d761ad43578dbe94bb29745fe86a917e9297635986ad17d929260198031005a3e2a51cca3923e61bfc89e4a398df61c448a14371ab320a1c1b88352946f4fdc6af4a338dfe1bdc8a5464d86fe53a4509896b12d221ec9c9895107e21932515c6b90d6a35e2504ca0117be1ac45fa4a018d761adc3598bd893f34de46b949eda26244741d2904e93cb45ac38787112419276e35b86ad0d762f6a4e1d09d03d23f624d9c4c913c226c4187499b8e56146ca7b466d8a6a1a2c33649418f965672471d17f238a0e9483a438987120a02436d7cd18a621b445d8c4e90db5f34629957511723142420c19f105f100443a47f5859e118c20e424d888248fc1269805312e48fcc02824d08824a4467197d919b64c0c5e38a53199d0e6692a9324849b11049488441049a20bc4a0424da8c25f6491f8955049a0e646ec8ddf04de48fcbec8dd910562dac34384410d4636a46ac864b29960e6c4f098a5133655f46bf957b259653443c2879305c60b940c980292f8217b227fc5df0a6a1324a658bc90736278437a899b0ac10e6612689550d0e48fc22083990fea17942ef8daf1b3e55eca68941f26360b240bc8c8b17d61abc27f89c70cda14d43518d4889ff1e749c988e3296e35c499a8fe4873348fc1cc8daf07322554351923f1a9253440bc957b05ca0b8c220941f259609344aa8687247e14d433789c72726268ca5b930303262fac59f8c8b1fca00a4a39829910b61d543a9963b1ae10e6e26493fb29950e66441824d12aa1a1c1cb97d9247e1104abd92cb29a2507c164879305c60b940bc828507361c5c137879d140a) (ReplayFast.packedGroup 6 0x1adc70984211ac661cc1e986291c110bae4408cff19ea32cc69287c104de13242cf917105d63e2a208d78f087e11442269575085e37ec1a3887d082221f41a38dad1a8e33346b78d0b0e2e5bdc137837f0f8214c4166944b233e348422f86eb02f236fa208c6410766104465c8cd928523382208c2cd06fe10446ae8dd706b65b9c56a845f02f236fc601441186fe0b34305826f0d8644848cf8d570c5a2b5409d90b4876734ac68e430980c620142e2843f08a21134aba8651109e193c2178309076a1764b2e95bd00ee03cc038800907661a5c2088c3d186e21b453492dd2af91046228844d087e00242179411144626642088cbb1986295c671441188a2113421f8009085e504450e928708220b343d0884f14b61fd422f81bd095236fc4ed841b11f1104667b8cb5185e090c69343b3876633ba1dac3c724c90ece62f8dbb1ad601dc2e980711b262a846f64309900a171421f8451089a55d42178347076a1cdc18498b10f9659c400483b3186e3134436879f0a6a5e1c53443b388a2113421f80092aea0d1c6fd842f0c821e841669411144628745128999250e232c1d9837f14b6107c208823f049623e40ff871291f32f5c1218c0488231e841668a5b08be11443fa8c31082212a21d9ccbb19b6338c26496ba861310bc2268451087e1cdcaba83471bf6201403b85d301fa03e40388451089a10fc0048309187a30dc62684cb10d901c60388831272a0ecca2c4309887e1144226842f0c82002441294111c2a287494387f5061232ea3fac2cd0f4210bc1bf8a5b083e117c0bc84a903aa21c4530473795ba33dc65a8d0d185e386c12187cb0e6e349a1dad575068e37ec402843f08a211342178d6b19de37846dd8c5f1a662e9c3d1837f105a0b3456a96e7182205e412583b514da370c5358dec876b36ec6b585d301f2364c0ea84cb076a23e2031c43f08a21134aba884f0c9e10bc3d485d727562c542f58e050d3e1504a2f86a702f206e40d7858b09764e64b7084dd003629b443a8bb713fe206422f88b911024e3c0318b61182e315c61087f512de21148324b61859a10744b59339272628d42108ce724b63792031cc2d19660a6c692842100c6496a4ffcb611c260024674869713fe308a709c45f273d33a656e8cb51a1a30bc53686971b861afc6934b61aaea33bc62f8d33174e0dfc1668a6d083e370c4b58ded2726496a58ac7a912ca10fc228844d2aea4e9c67488b9275655d443e93991c26101caba885f10ea20644188d8b162a375c66c8ddb16ca2d8470e8c4a9b17117c23184650952092c5d94b15962a2cc459a8dad1b66333470e8c44962b00e44d889c90d12177c3eb975f1b0a30ec6608d8b162a3876a7784209c2755d4616877b1a3a33fc6858c7514da14e43eb8dc3138e47046924ce98f524eac4b2843f08a2113421786411c2633a422f8407095262ec43a93a1103220c425d80091c2b1a5c70a8cdb189a1afc6ec4e158d2e177c30089a9135a4bfc51087d714d2361a674ce132732386c674887514da2a0c58f8b6b1c2a2cfa674c8191062002434b8c230f420b344808a5b1446330c6748dcb19b5308e4368c1918461e640084e1b9a3e34046868c2f1c2b1aac3d08a4a9c2755d46f08dbb1be6317c6998ba71b261ef453685390fae370c4e4929d1bd927fe34b89fe867f4f1c19f4e0f8a860342706d2630d4938262f597c89c0f1bec8ae4e058bd61504be44e0388c251ba5c1d571170643740f490329bff200c1f341fd83fa3f8a6fed2df24c615340684dfb88aa1a92587c4ad0a1e13ba4e1c17f070514764c384ee89a3147426889c303da2c3a5bec2b305722df41e4916c878f0f1c3524acf922e2b3a34dc10b0d3537e658483469bcf17ac936403b816200ea204d6ed0811378e8668fe0868b05641a243838d120e0a28ec1790a39372e441978494571aec5154ab58d1e2ad2062c7cb018901ce3d380728d37054c34d47eb8de21faa153c2a72a5d2fb60a88bec98b30ad462c4bdb82b22f6a41bc5292d3517b63e588368a8b15142f645b58d5e16d255fc827157d3716228985c970707b40f88fc494c311343d949db879a2982364c6c913b62e0a364c9db0d91370e41888749b83515cb43863e9b7f08cc31682389b631fecbd647f381161fca6d7c6890d2e32526cec2b519a9366e8128515203d36661508de09b2f365c91b8fa30ab6489a1a7c4bb00020d3c1a597289b2f365c7cf85591f41365e2ae855f244136563be878506a53636acc944907cd362607380db2009360606d80e11edd35e61608d78866b41f483983a120c109ee13d83349aff00bc9c84d7987120a1a6b0c0f3284d2fce5f9922a995b200c1f54be397c645a2605c57503b92c865908c0a97e7166481645858a5a161218bcbf3062d2ede25481af09452ea65e28ba9086a2eda5f9cd6120ce0e8482b4befa6ae5f72590c0e717dd23964728b2103c62fca590cfd303c23f0a42bc40708ee215a531cfef21e607d48574857a956215a32dc06b00ce196a245c48b250116ce2d996b0876b05c4ba084e128ae00942a483b5026128ee5318cad03c607847df48e5a14e3f9c0fa90ea86470c8c59088e5147535deaf581d487670ecca244c4fa15608047f5453d8a8e14f43524be397c6313c7e442238446591a047c08f017135d633b86a49ae71dfc3c78582877f)) (q (ReplayFast.packedGroup 6 0x44e0f281ef1fa9030e5d58431086e2f32057c113032e343c00084bb0ffe1dfc44f8c311a56077c00681d703b202bc061856b14f204b41508d21000212ec5cd86e48187077c1a391451d6a3d6474a8c4f1c7e002c0b086e50116163c06140af993202bc75a8f5914f20d94005870d02c209140808e7d02e624545b78f4c9a5729743748d219ec23adc3818f5c9a1f2c240894be19f0e2f847b94c4f88ea08e21a1c34307c91cc63988c4f2f3933a623a840509412b6e1fe980305c1172e14184aa89bf2144b52407f89c2137c03f96308a07420c90142c38b961012089cad502260b0c57986e903b21b9428180f90ba21012557d0f103ee42b2551c7dd06ea2c5253fc8b911763732530c5d10ba64aaa161c2c315a90c867fc90b703d2448a161c11305862bcc2e686e485872b54161811306422bca411c15304890c86551882303ba129c07f86e506420b142e892aa85430a845308a7f08662b6a190caaf15a90b0e0898ce915a90a0e1ba87ab141e0c8416182d7050533a655197f094c3343c150843314fd295e5308a5697a310d45e743bd833e0ef25c5cb8b01ce036c8014b8ba25603747f44a8d9fe262746dd482381f2023a2b8c80907d511b64128823104e33221e0c40710f5044e558811284ef0b7c23696a882272bcc2b88a8d24da075c0ec88150be617c40588029022604bc611840b04ee0f02089c5cd24da1504b5594ad02252a362b885cd032233a22b8c57115e501de3d080768ae32e2c0ec81d7151a30845e88d210ae25aacbf981129a4330840eb87ab06ea1f84c3996cd0772044a5e8cb8b03b203e4445986b017215c4048958f09552a360ec80f91116151c3e586830be62a342d887dd1a4212aa546c7cb0a8e1eac5464b8b83222e2c56a8af30dda17442e98a6d10f52e2e5c58af2976f1a5c34c8bd097172e2c0c88195176e33a4690c5d10ba62a7c0b792ab081604c25dbc19119d22e2c44e8bb71a5622e46904d2b8ba62a7c2e8812f150e12aa690c9f71fe260a48fb4bb79716174c54f81210ba2151c0cc8179113a222c25583730fba563c54382e704b661d401384d90e76348445d8bb69a4334bc6f48ceb11de316a5dbd829176d2e2e0c88ce906ea1eac9d84405880a2e2a5dbcdbb13ee2edc6b54ce98dda2b52657ccaf179a119c63a4caf88ca525264cc935068d30d63878f5898633c8479387031d4918be442862e976f1a548fb4401870a1004a528851303927de4fb8d9f0c92190c6dc4af3976e48ca56acad515e50b7616e98e09847175c2ea8080984301f48a34bfb856e53da5eac25b05825242579caf30dee1bfc8b0499b8566266a5dbc7050e121c048ad4ad58de22b525b2cbd50d2a2fa25b0c88b26192cb606d8cae962b03e42d84af3a4721c3c8b24ad58e021c248b14a6ba806272401c42a1854229ac6e84a7b807227243384a6b8d523662530c7010e1244fa52bd1f70e1e4502524ccff0b8e33d24ffc0f33161276e3d592f693a31bfc703437d86fa22ec45e8dba86fb0df46dc499d933a36943458d44933b1a2434a8d54926b000425d80b7077d025e079809690e3366c28d850f205515f607c857c9067331c5b1811519311fd628a851b24351d7e8488fcd03d2438a398c73103d607a480d4731a1a607bc7e246c78f96170a361cddd117637822f0c1712581161629585848b3f000428d850f1ea10a5614a83e4880711d420184a888231a84584400380061e1c3bf84110fc1166e023804d0b7516362ef93a289fb16343ef400380061046328864f0932123c56b8a86878f00e44e497bc876b354c2648dd2818b03143c1875e876713f42f6430f820614543314003af9a000a184d26101350bae0d1985900ef1e64436400380061f9a038c24b2445000e18488b90005018e51186c725a1000e18480630b8a10fc228844d2aea193c217864100e262c43e593a5078e0ed4b3883472f1e1cc40018c35188a21b41878c4a800755d41a3938f10be000c59a8dad1a8e2cdc6668d0b1b4e36cca7796f714da0dfc29a86ad0f7621142108d212836362c0bc970d17d1000eaba8077059a0ecc1bf82eb047e092c9db871313a24ba492f8a13083e119400189f317f50ece65c8cd919c20c3e356942885d70b34aba837f105a0bac6ae8dd71bca1e8c29a85df12690bae416837f059a55d442f826f0f3a0bac2648b2d09fe0e6c4ef915501ce2d946ed87f1056a057c37f922929de026ca0b42ebaaea217c5798d5715ea358ca7786ad14da4d7c21040779a3a1ab41d940718612220403188050b8a10fc228844d2aea213c327864100ee035c2e980fd01e603e403882872f1e29241758c3514f6311461d9887185a308443684c90f8214c435b88332afa611c2cf89971326266416882d3130a26b44ce89d329960c3c300859b0e260acc0ac81230bc2145495d42eb8822220421f8451089a55d4427842f05d636b46a38ccd1ade342c38b96f704de0dfc3e085310d6e0b34467944b2552117c43884a885d75e3c5248881087e1134aba82eb059a1b0c65c8cc119c21f042cf46c3af1e55d421786c31aba361435b8e130e6f1f043d182cd1426512c99c87ef27b51b0e320826f0e6e132488f8ff50dfe1a5413794cb13b228a4166842f165a0dfc26489df056a20b4361839b037a43d43f8808b03c6026c4a24737aaea217c5798d3929de) (ReplayFast.packedGroup 6 0x1dfc3ff979f113208c4bcf80572ba2065c0e9800d1f56201c3c38813115a0b0cc6983c31c9e154a161c787100e22b47d5877f09260dcc3ef8e3d1caa394c753423180ae201c40888130efe1ffc0e881bb28424e0c2bd88990d49015eae88e5d2ba24e0c7d580570586104c0e681cf036e129416295fd259226341b6823115390b16000871f06263804736870f1ebe385c5398ecc8587015cae898d327163eac3bf87ff2f3e393c44c84a508ee154a118c2311c59015eae8938300ae167c1db8fab000200cc4038787058a395424c84932f5222bc16195ed039a06dc700800b295e0dcc5308f7d06ca396471b8e4a86cb1e3c3c883648587201cae88787092622bc9c184992f52065c72a80570b3e0edc73381d308ae19dc00682c30dd5399e3c38fab0e3e1c94a7581bb0af66154a5791451efa2ea47588e831d4a3ae47338ea710ca105c6844e5d8386072424f8c1b0efe1ffc44c98d31c9e204c1e18fab0aa5395607f852d156d0d961b296d5013d2ea67348001006612ec005891b11a22ea447a8e551d1a3cd4b2b4e23af9a1baa5d4cba903ca07bc71141a3886a068a570c8e7009a01245728ae1125d38e66668cb909923382706ce5d00010aae15582b9055a3b5a155cf0f05563baa406ce0d3161115e39287230d4a2aac0e9436b800212ec4038811101a1c7c39287ff08ae0daa71bc1df12350ede71c83b71d55380618980010e3e380261ace370e1230d2736c70f1e4139762fc85ff1cb939ae18a834695cb000438f8ae5164613245a24e599cf6396271cc045007e38e2734d6092c21399e00084bb2b9939967b08f550dfa3ad2700ce9b1d4a38045398eb89cc31e1c3bf988c9cb71b9c86386e49cb33ac40ab8e669caf194c05743e5a55e0b841f2885b2f6d39363a48b489c972ba456dd3150835095656d83fd0f4a0952724c229154509560cf8adb05c25a9c1f2885b04a9391672288bd11722e7a722cba711762e5a721c3fd05c1390636c86d12e0938c64448e309c7f1e343c28a870fbe14a49394e3d95d229bc23084671a6638ee45e8d309c671bac6f386ec9c631ba498586ec8ebf1d7c7188fdf03ea427a718c1e303c23ee2716c5af27e5173e45c8d8e8587173c1614c0d87ca565c1514ae9981a22ec45e8c108ad715ac5744e2b8a4a3882714ce2710d24742713c86710ca472a44bd771112d38960b381169c4315ecade427fa5b2502c13f802709b1387e434816326e938763d4978a9c371eacc154e15af56340a606cc0d1172303a709c6e72d721baa39ec7c90f961baa283d2a70a0d045e0a68023022e55da1a5c34b0e7921de00188769c1f1adc3568d7a9c0f1e148ce4a6f9c0e29bc6534e07917622f46554ddb9bbe1aac6c84bf3917234ba5edd87325bd29be45c8ca885df47fc8c491ed05de29ba197c85d065d0c660ad831896db399c7238ea12b6e2db2474cbdb11d10c660aa903e860f0c1c18c8794954b18dc0268aa4969b2fcc2c98597205127ee0a58475047523a647489fb02ae40ea1a2c345169a376a6cfc85d1b3d3816bcc8e0f0b0d376e89a815b02be41426ebd1c3056e48ea6e9c02f006642226e1c6510c9e02026d9c041007e3eea6cfc14b29e24b5a5bccb7920b60e848364611b06a4c3a306c60d0c21355e137879d05f9072e42481ca9a8b0b34442974c95db22ec6a240738f8e01ca54cc8bb049929fe6ab94e889032a64240439f94fe0e7c6e845538aa622e457645538aa633ba6cdca8709453666023804d0d8d365638c87bf0fed362e3d093108b4713a44d189e90b46544490e423d89d2288c11e8a209adf206c6b1cced104e37d26abc45f12111d664238308852f0a5cb9040cb90b61d640654aed917633aa4ebc8bb1b6d188654393aa890b275c3b2423d93d226e4310921c833b067424298d5047a2bb22bbc8270aed354e23a885b1b1934e61b9921d051236549cc48798f9a0dccb3844f989f25dfa426c84d106221e2695c7830b0534861ea83509a1f1f341b797068613118c1848a1895af101c56b4d038a8258921a1c09501e208841a180d0998b0cb419891a28f171f2c2cd87830b721fa23c1c7830f161f7a43ac80b10e93166400880910e92df6b9e9888955f31645be917d055e46da150caaf0542453a656c70d21ce0814847435981b20d624a3c085128d27ee5ed88e920a10e8e4fd951d07460fda5bec2b716f92e0600084bb1701326664c864b31a13266c458db698a300bc0168f74989f34243248d0297533a0c0fd8e2494ef29dc325864319a529de6628649199504b609690ed229607dc85447f38fe62ea22b5c70f0ad51fce53b87f2975329dc8b186fb22b52e365d48b8d18bd2ea645d88b918b5096e12d97348227044c5d4914a986314a4a2b44b38a5212ca5d4c11321da07ec7f44a71a7921f743ed96b4928b0adc4a2411d94e20472061c0c317512abe1508aae95c32b8459b8ae10d2a2bd25dbc851195a21da5d5c38507852b8634b869915c10cf612f833d05cd2d965db8b6496df46f4809832b23552cb61d18e7494f329e40f2949a94f344240f78fd885430a8453c4aa386e65b3a53ccca1213a07cc84947f38e161bdc8af470d83f207fc851456b8e1643aa181c7db15450a860f281e121a905ce0f18b2c82c303643f9958729f903de07b83030b6104b68688c508227044c88381e32031))) (q (q (ReplayFast.packedGroup 6 0x20cc4129575306e1acc32986a10d0e11542ee884711421e9c94888bb1aaa06bc679931b2f22534423592d517a61ba463c81b72f82119c3f041af88aa4a446ad8717300a32dc99288190c5e0dfc51781af013650b44174833aaea2bb2417cbd30d9a31e22c5c27726264f242c54825af9a2094aba8d4b1176353a412cd4d2f9a20922dac68d0b69209645c8d4e88931124ac14817859a0dfc2188b5a9027193c00186511b350d660aa8358902334bc45d8d3287cb0ff41f24807917631da3ffc19f109e20ba2dcc7830b7116fe226836485431f2c2df4207894a125425541fd854207f410344138f56104a3f0d215240e17f484347d3afaa08da3d9cd0f0f2b14749e493488f2310c439b478f82fe20941bf8433112a01bc50e87792fa11e1e1ba926e8f0b03cca03434ba22a21a487e400180020d2a3bfc0011c610c1e000830681ef000407b4771800229c216ec00105b90c0e00083028edf000458a472580022d82391c00113b50ef600083bc8e430004419457d800215f238fc0012ab10c0600083008b6700042d9430580020c121edc00107b516c600085b08e2b00043d9470d80026352186c0010619025e00080968de30004aa044438002110a32dc001157919160008d7c8b3f0004571458b80025eba28ec0012a1d141e00093d489ff0004b5f411b8002046a1e5c00107950ec600083b089670004ac744ad8002214a22bc00124b90446000811088570004956441380024a92208c0010f290f16000881687871e843cf8c36877f0aa4ae943b7903620946dc43b58f0a1e343ef43a38042009c2a58a7487370004a1d9558872b11942338c7283831eac16c81c086e3389c71491fa86d70dd45534367917637ca19fd315000203c419f42ff99521184698420785420bfc6568ca1212507f60f98cac83e307c40fe81ff03e6081c7e541fd83e229e487881fb1fd907c61b381f103fa439a0f8c1e703e23f3a1b3ca79229d0d961fe8baa868737d4b978dba862b2df42dd4313892a0d0a185c15b0745065e344819685ff079c38642ed8de2274214bc7d3052d0b162b684b284b70bfc12d42c380962bc2155cd1106e108c6018899a8193019c06441c1911a0e520d7c7710edd065e41484fe815b039c6ce4057835a27ba006c51316e5002e414839a800f0ac421540019f56002c03580670cba002c003800d000212ec3c7877f0ffe0b1402b889f2eba07040d7858b1c1a4cac161868b164d015e00582c5001a001c00084bb15c2203c1df81ad2655002e003800b02ea3eacafa93828017003418a8057001638340068b09000e000425d878f0e3e1dfc3908723068e139c2a783bf173606b428380ad076e0ed2056c0011ebe398c74c8f5102ba591202bc00d1612002c003800109761c52005c00b000e05d43c3877f0fbe1f842968a86801700347ac80070efe1ffc00581c10356227c79381971d2a00347b280071f56201c3c3877f10ca1f8424b8f37115e105c5f982ec801700347ac80011cbe17f40038fab0f0e1dfc18a87e118360df2003c00d000212ec38f87210e4a002c034804b009a001c75a981f1d722dc4aec82812c362e2434c893515d5001e384800b1f560b14003860b0cb5001e026859f0092001c025803d001a00040198e7d1dce3d347b28153055a12b43a4851d118d002e0068fab000212ec38f877f0e4a0c4c00580571ae614b449a95fb015a51d432e8e47292205dc2ff8eb9078a5764adb8cc8815b1c240054057801602b4006871f0e420d9402b86950d160d9c5848230815b002c189800d1f56194cb308eb90e0e3d5cc5892651cd5002e0068eb500160c4c7d580010976194cb3094750c160f0c0408b050a5a3d347aa8e65008a12b4c678e7d02a60aac6b980ac85570114000800d1eca146c01984bb0b8e156c4b98e19130e231c15b82b31daa3bf41858ece815b00040068f650a363ad400584bb0f0e1c7c3bf87250fc61044a4896d706d60ba47308e192bda5e4c15580ac8823000428d800d006612ecb098ecf099a0acca1c436b801a1c7c1b596d703b90f0e000800d1eca146c019814f02e205dc0b58e5f1e1a39f408182b90cc50ede3ad935b1b590ed60068fab1b6e1a345848da4846336843ad8da280af0034000871f0e42015c3448367161208c21b3cfab082226721b2c00d1bf10c4e0068c34858b239c026804b009200343908f651dce3d344978e4c858701340248fab11ce2b94748804b0e422bbc57580570c8a3b92118c3b50eb6354202bcfab0e3e1c846a0400d801a015c3bf87ff31d5003602b8fab001a201c3c3877f1c8a22bc24b87e080af5fac0068fab00ce01ac32e800d1f56011c02488070f0e574402b81b717de391445797a509263c2c52a40578462570400688e700ae201c3c382c303a619dc6ba90211cb50b0e00680571f5601ac2bd8e210d4a1b5c7224231801a012c034836b1efa011c02481bd17de073c026859f007a1e1c3bf87e12496123c5d48b6c80af3eac026804b0092201c408871f0e425cc432d8367169e2d145a4875b2c2a607a006c77f0ffe00340e78899001a070c0e781cd2ba23eac02b84130f2208c41624057801a073402b4231a6c24b2202bc8130ffe204402b8807001a06dca108b810d4900363bf87ff001a63acae8800d00ae072424f98d31c9e204c1e18fab100e1e1c4568552801b) (ReplayFast.packedGroup 6 0x1a60b0824900d25f3411698c7272a019403585d90b1e01340258b3f15fa2a343e88b7f0992486c8d78749245101a61248161045a013402386bd2f9a2cfc5d3869707a64e542e6887f26fe2dfc58f879906ae01a4b128d030a5e1e4c5b5956d0d564ecc5258277150501a63cc887f0d2e011c05b8a8300d22dac35593b3149614e413bc9c7086a470456e827726f901a605b8a8300ce0194023804900d201ac941955d2abe59a40dc81ad15ba10d4b8e4357967e01345ab8d4309d2190c916435583aa12440ed424980d6006cb7084dc82c308b400d806b2a7e08b42e2806700ca0134023806900d60d5459f8357174e0f4c9ca8249171e2dfc23782772cd22a540b08a530d5e1efc57e85cd27c22c7a1abc6a10d7a2dac57e93950f4e49d45bf844f15061e6cc03819684930d5456e8b3f0d0e217c116806700ca0134025804900d201ac44783d3272a2e3c5bf82490f32166cb3481610cbe1abc0bf878f0d4a2a04a4f8abb0b9a271c2078b1f0dd6372c528909d21fa43e4168835682c32cfc1168065008e01240358b6b0d3e176457e858f0a8e36642648d750da228ec5ab8d43038e190c86c910b204605847cd459b845a0194023804900d6092c2cd8b6b03221a7c11a86d90bb1166e4478b3f045a197c35285cd163e1aac9d98a4b138e10bc52892eb26f9164623b93b889ef006435243ef94b255d452a43558f9e01240348856845b08b48cb835507de011c0268315163d0fbe45c8355045a0fbc3088b1687df012c0248455264a1fec40183ee86ab08b427b97cd06a90b6e233846305b513de2c787a72aea30a422a98a91486006499284db09ed0d5656b8e4484931c5c38c8b70845b11dc12488b9049208b43d68a950fce0dd4541848f06ba0b2c3d087c510fe117c0338065009a011c034806b155a11ac23a8b8f15ba59a438c8435017e51ec80585912019092623b8249045a163c033804d009201ac1aa87a718521154c5480190cba226446b84f78dca2ad457343558492391216dcad908de2962124c22d08ee55d45d382db0f9a2a4468c8a7d059655d416d87cd152201341e98b890d6e5c0c12442db809a0f4caba8b890e32117cb848a7d06aa2a4416586b7084228c44928af504921ea427b424988be1084518893f28f611d452c422d845a16ec22f8249148e01341e98b0d084228b49748aed318e2b7c57f422d8b7655d416d8047009a62242a3902108ea08b216dc047009a1f2c16d98890a8e40842cd86dd092e019c03586a50caa2bca2ddc04d008e0c542dd4611808e013418a45bb962216ec58b8a4311762c7a2ddcaef1621092602680470d4e16ec124861116212bbe45b8a4788ee2c7a308c8bd11762c5c58f84550c2109263538249148e2c7c576c8b9162d291e3538249148e2c7a575caf516ce27cc59b4adf8d461a8456f89f3160d0066227801900364a44a1a883508ba1a8cac64ae7963e2d5c59f8afd19e22dfa116c6a5045911be0238049049611bc0c7823295cb012c023936e8fa301340258b1f171e1f44a454a478d5a1acc35d8b07160662445234ab5809a0124033806b0cba18dc02386b7245e192655a8b2f0c922c8a55ac64b0c862d3a556c04d00961f1cb6f4a7797fa1a8460849d58d564f02425cb4d1095225e0ec986d03b91b8e2268e428dc3359c6e694031bb914162828c4e8717067c1c583c48b4320b4bbe448b8db25e8a1b7c2d506de1684a8a934687c31abc92c43bf97822eec5dc8bbd19e22efa19dc0bf0f8a51ec1df833a83970f846588aad19d6072c5e1848b19be332c3668ced0dc21a843518cd7196e05fc55a84cb14ee4ddc65f46e1955a33ac4ea94048d9b2ab467589d50d9a30a466b46cd83962f0c1f08cb108ca270c665448b955a4fdc67541cb8916335c0e58aad19d6122c66b8535315232da245caad19d6275466586a131220644a1a88970d02334c66f8541197e33c465b41cb99961a242ef81cb2d8e33b435692db0d99072e66586890bbe1a9c33489c5139226e43668ced0dc21b8c6698a77197e072c2458ce48d9b2ab467583e1196200e423186cd18c12b8e2ef8535287d2ab644797cd0aa50f8655683e119ae2b9c0cd94cf0aa50f8621f83e1298633b21f0c8a107c2154c97d8ccb06b632da1f0c43f26362f0c233941f18c10f6e1f083db2e092b86884849121e1100638f8400959b4c5c3764ac78f9656f255ed66100064a2a553c3b92b312a763c1948e94f31b2c0e9447b8b5e38b423d96ab0dd529ce0b89705021a566c9588627077914762bd851c828f03cc3ba85ad0f52051a538d51f0d3527be0018654929b054ca7f4551810e2532100c0d904010a762d78096844f000c59d418b8006197204ac0950b5a154495a84c52886089c0c5829d158d25e62d59442879b0434b8283d9079a25e431383c493b716c43d296dc8a3b58149e4851d2289274638891d8933727cc4e289ad17920e9c2994973908a082a236c79f08da225227dc4fb1b7508061008f152c9d259e0618a388b7316e43f943238d4a0d1c19149358e1242f238fd0e90e3d0e7649a839d086e10cc61349359a3a312c2188cd8925f21fc6c548e7833e2b3421d94b8915f5bac34f8e3289030b3c230929312ce4ffa0d2c1a5090122b623a889f880e092c22884a490a710c439bc4630e6d20be9ce95992d411f868a88a0c835f)) (q (ReplayFast.packedGroup 6 0x221c3d3807f186e52dc4ec89e113c64bfc46589b112761f5c334866b0c0a34ec3bc852f02421f2c20882f90e261714703835d08d20d6c67b42f982f201fc61b87a7110e08fc17c80a108aa074a17cc26f0f3a355c17c842f06ba074c3b787e4888305843578bd7088201fc61b824d049611d44848cf688831abc5eb86890cbe1a9437f824b22cd013e2ef8161105614d4347874b091a1bd4027439b8bbe1a3c264853302ba18020b0cccf073632ec393860f0d1e50a437d816087371bdc6678a4d19750e662ef82cd06fe23bc20f896b12da4e4c4e4925b0bfe19ba1adc4410732093445d839b06b6110494889550d461e9c2c5980500fe0934aba86cd1aaa2fe46248dd519262a8413784c908ce35ec3e597c12af611ac688918a86b7110494889550d461e9c2c5824d2aea1ab445d86dd06b6293464d846718011b76126957517a631e4233895707050e6e126839b00fe1104aba86ad25f610b434593252522200ca2a978d15322f9c6d58c8718861c5cb7b87c305961fdc4e38a3127c61fc4a6d46d3903e208440e8cc88ca3346c67e8d090996348a2d1c7bd2ea20b242d1464f900e0b6a2ddc64f18de16ecc1d8c748c9f0b6c32788bd18e9193e3278c6d0d520b6cc5484552522319c635943d18e1193e3278c7710aa16ec63a930f0da61e9c36e8c6f18d231acc54983d18ce20d42658c708c9f22ec16d45bb917a0b6e639859118ee0b6c45c8c7485b755d463940198b76000c32786510032564c16d46f98bba1c644248b248d7b4cd452e46a18ff6549a33fc35b08c6326a33dc82927f2180232dc3cf05c119263578beb17ae281460246118c22117652686f702c111664e8913687cb2eb46688bc080ff116493a845d0f6a60141ba94bd307660dc9f592910ff6200456983e508e60dd4be682e926c20c740599605038e07340dd83c900fe12ac1e8840518aa1434b3a88e930aa1cf43e584d12b461b2437c8dd31bae2e2c9c391c28c4335a46ef8db91bd6294c6074611a52237aa2dec85d0779116622e889d2522116423a83e489bf052c99a97b082230444098442d885a20cc6a388b9085911c6202934e87ff0ffc216d7cd1a910ffe03988b91a8d089e11395751b4a5f3445d8da887cb0dd425184a7038e0a0a113c2272f9a36a21cdc42d087e560c45d8da485c7067c446948729ca11ac2de83ff05c60e6c1f2442d9b4e10b46d388b908e236a2216c8bd1b49089e45c8da6809b137c501840708d610b4026822709520af4301887a844f0f042968226809b10b4501840708d6128c15e804c885b52cc26f840708d60e34216828b0b7621ea216c42d084e1274703460382d60daa026c3c1080e14b402684a48b8710c4184438b82225e2200ac0150715069600a81a48b7b005447345bb802a204a0e0c01503810e8e00a83a28b4f005472a45a5802a38fa2cfc0150b79166e00a8e568acb00546e144f7802a188226ec0153091136e00a8a60815f00540574491802a308a202c015080911be00a8ce8889f0054390442b802a2ffa209c0150ac9103e00a85a487df00543014387802a19ea1b5c01514cd0d5e00a93ec848f00541234323802a196a16dc0150fd109de00a859e84930054b8d422d802a2b42115c0151591082e00a867e8103005455b406b802a2ac2033c0151555019600a8aa8809b005454d404b802a2a1a024c01514e900f600a92aa80530054014401b802a020200cc01514d9005e3e585470b85005600b8015009601246a18407176d005e00c801711762cba00bc019002a192400d80170d6600f45af88b9172e60dc3d386a309ee06bca148b74807b22ec00c401b80322284c1d8e44802f005400c88bb169d005600b840f002a0064450822d07de39145b382770d5a2e2459b880f108a177c00d86a50b9a2c5c464845f05b62b94548401b809a012c91891b10e9248f200bc0150032228443783ef1c890056207801507de092c52c823f003222841168065003601ac72282771712211400b8641007a1b4424886770bb22c5c0bc81ad0416385443c8a90807b1a9c00c88a1045a1714375880f20421c4c4e08aea802f0fbc00c88a1002e52d47224017802a0fbc1258a590032013402488d7002e1dec232819f156628fc35388a1007a391445d82771062000c5c48a9716f61084a778a7d008f0dd4b66985a802f01241f780191142137c7224015808e1a9c00c88a107de391413b80150336064444980030ef60d5c1b5846511722e2453e8421145a497c50984431565005600c88a107de08b400a85cd008e1bac0ef88b902f21a9c00c8a59162e0644115818f16ce2b9456c853915220b6c4b78a7a802b08b4124806500d617642d38047002a1b7c00b86d10352104c21f888d07de00644508d75153e613c0cf8387085652247224047889e12441ab846f00322284033804d009201ac32e88d7008e4fa47224047808e01241f7832288df1244227846f06ad1246116806500d61b44aae85d888df0064aba80470092228419190210dd5113e00c8047009208cc36f86d508be0fbc2078b1716ce00e44e4880f2f7a2cda207c8b900310fbe26d96e286af006445d88b907dd09de02683d28493019403587cb0bb10806042820080d311dcb5c4019845a171403497cd167e39145cf881f0c961e9c61498a9306e00645b58afd0d0e2dfc0b0c79b15c5) (q (ReplayFast.packedGroup 6 0x4c243e6847f0a86064cb878028808f01cc023806f1a1901ce03980a7088e0b64044868f0a6a0e34a1181792e4e271c3d593dc814f01cc04484c90f36114405389af27262664a6594c904c6028450740a7811205842ef868f00e601fc0238d33021227cc264882b0e4e181c3008181132e26644c28a23014e532a0c0c68f09921e6c29a86f50ac10426264882b0e4e271c4e289c9272626b451294cb0c0e029e1d3846c8113011c67b806fa8c201ca023c073008e0584415865f02121ca40378a1d0112352403f8d6b2f0610cc44a408980de28744d48993008e0424395816104da1ca4018837f00e60ba441587270a6a0c0414885df0d1e5324299839b0c02158407283a70a42060446888df2bfe029c04496e6830301fc5d2406f808e0424395816104d21ca4018807305d21c9c97f806f0a6a065c59e825705221a4c21983010aee4f8c51181810306179c1684257832e2cf40b0804700e6042403792870e5609a4394803106fe0ba441587270e2e220c1308257123e179c2f486650cc20a4429a837f08660c0420f8a2305a60b464cc88c30ac215a447080e5014d095e59e853525fe197c3f8804f0d260c043378a230302060c4cc85610ad2147c07282572bfd09860cb8b3d02c2011c039810900de14d497f872b04d21ca4018837f05d220ac39387171106197c2f2804f123e1a4c18086170cde288c25781810306266446185610ad2238407295fe84af23844bb88c3095e164c3a284f0832f0584023810900e601bc41580c78d1e0702037c07f06fe20ac38b88831a92177c48f883d250e1cac39482630e4e197c6b5978308661e3c44a8bd7144226b4300806f0ef214e420f8d3b0cce1d3c6a48d6b2f06353c36f85010d4a489a037c37f1106177c48f865f2f0610cc44a8a210f1e20f497f925300de18346a780c7119e1d040cb40c79a9e05e4353864117ae0b3c0638c7c832f359499a86ab1a75031e130814b24fe031c552410982c20dfc039804710561c9c38b88830cbe095c3b68779059e0bf497f81091a9231f42ef891f00fe35acbc184330f1e494c44a8bd70d4e28844a883a907e2218c6b49151090e35944248d4f2b2a000c6cf410985fa4bfc12b82d105a61de43b6816106fe20ac3938197167a2ce4148869308660c045118a212726254439983af075212fc0ad8307021204143374307918a581a148c65f009d095e0b087270cbe095c2ef842d05222874183429184ae177c216879b0a6a2ce459e85e90bce05841bf804710561c9c38b88830cbe4a1c467804f0d2610cc52d8895083e28840c1895114820ebc15c815b025223cc49488bf11b21d0c199829084af05841bf882b0e2e220c17e8257123d0bf603981610e4e197c4ec8a1d05fa532c183c04f06031a4c219846c85fb352416b807f1ad50b5e1bf8433277d095e0b0837f00e6011c943825700fe35ac21982d70831095e41e80470e4e1c5c441865f0a6a1e6c467874104ae065c027c04f1b75095e3cd88830e2e14d446787b902c24bfc1bf882b0e4e1a4c219846d0cde1edc5118a210302060c9c9895129961ccc1d783a9167a36d425f815b02521d54479828904ae22fa16bc45f06fe20ac32f8d4900fe35ac3cc97830f1e10cc44a8bd7144225441d48863113e35a20c6c863057235fa039c04702c220ac39387171106063400485df05ae2bec57b8c3719ee1e74137837f08620b34039831d27764e6c17e82b7060e0c04054812511c20ebc477892d12a6253c0c09393250e247c3998a130982230c46c8329063d0c76218837f04de1e742ef882b126e24e44c289510c5e288c39983af075220f42ff83f110c652046b493d91ad50c1e166843106fe09bc3ce85df105623544708307063a0bf449b89510c5e0ea44318d7e863f1d1c148431d860202a2183c2cd08620dfc137879d105623bc5898183015101ce2ef87610a42146c3ae8d690cf6359434880731ad50c0621880870a760e6216bc727031a00240b0882b05f20b5a0c6c16110561c9c32f818d049a10fc34586a505ae09bc17c8dbb086e461c142825d2aa65e340bc86490aed0be6137879b032d0b5e3458c470383117437d8a4c831b05843938d49186e09bc1268d6b086e1a4421f824d0cbe1a948c3828504ba554cbc681790c922d4a032c68913f9011e0b08047085a01946dd86930cd6311c0c6843328c234320c6c6930cd6311c22883750f561e6c4158717110622545118a1d27264a1cb808263087a0c74507987f1a1a0b240598c8b06fe5fe4a518d951ae22fac6da824b09f211ba032c0470e4e197c027c35b00fe0022023c04f02c2110402386410c96190c6b48d4f00ca17f40c695751ad50636344882b0f3219ac3968c3713b2261497f8a2108a25dcc3eb889502f234ec21981c119ed01960b0884f08821a24415865f0d9a11246b586a50cd630dc032843305f101963cc88951496288c50e8d3b27264bfc3e586df031a1cbc92991fd1ec60194131852f06020c1c16b831e889301fcac18449186e10bc22d8cf68d9b55d45eb81610d1235ac3cc866b0f1e30dc17cd46119ed011e02784410d120584415865f05f235ac352866b186e1a242ef837508a2011c131970113b2278436692ff136208fc8da404788a2011a366c68913b2278497f88cb0fae1c4c69d85c51c3519ae973948085f31a242ef882b0cbe) (ReplayFast.packedGroup 6 0x14c5d583e307ba39440b58df70e2e056409583a51d82057c1e285490e6a56847968f131e2e011431c897b12fa261c312813d2cce3c6a0afc2bb04b205ac40086272d0654da0aec85f19a905661e48cfb1d81055e3888f1a82ab0144a9e413d8e361c6430586311e2e14542774125855a3cb2086c71b0e2e133c02ac51b1e59014eacd812500a63c0c0288df70e3a1c641cb80551db20a3c494895907f2217c539814b0ca5015602982e1024a015475182711e5204340e18f251bee06ac74583df07c6096478883bd041607fc0df86270bea382c60e84b7096a38bc78b8d071e250496029811d9e06017615c8f2c80ab566c0298f0302d601446fb871d0e320e5c02a8929051e3b641f183bd0c4e0fcc539895d03be246412280e900b7047432a405580a60e5c78180513195014e6fb83cd07a20f540a5959b22a6194a028c71d0e32016c0288ea302b2057c0a98e511e0639bc1ea959b1db254c438e871700b9014602a805b0e3a1c640288f1f02ba055c0b18e511cde3c0c0d5810d07aa0f647458ed9051e24ac46f805280bb0e5c1dc817a80a737dc0e181bf1e4a382c04380a92cc6153c2ae8f131e3630c41d8405180a6014402d871d0e361c6402e8e6f02a239440928ed9051e24ac0d58180824b049402e8e6f02aa3c0c0a88e5100aa014c0288df70e3a1c6c38b83d7079e0afc78881c3035606fc7928e8b1c1607dc0858087117e231446e8903121a57fcb3180a9027a06141748f130a9e1a4c305868f154e14ac2048be917ca12b413f412580ba39bc0aa8f0302a2394402980510e3a1c6c0928ed9057e091c0d581bf0a5614b47458e0b1e263c6c08580872ef65a02092c1511ca2014c028805b0e3a1c6c38c828f125624b447681251c5e08440c0ce8b0216230404381bf1c1504960a88e51024a022c0bec1ab1d1505ee13a8ec0824b077c02a805300a21c7438d964f11823c4408582131d15017602a805b0e3a1c6402e81df041e086410b8e8b1e2238bc04581251db20a3c478964e824b017410b8e2f04363ca40a581df07aa3c0c0ad8e51038606fc7928e0b1676546408ec52d1e350176029805100b61c7438d8719023a38bc02e8101022a04347458e510116056c4608f0312560f541478ed880bb017402d814f1bee1c7438d87192b025554958860b0c4e3c5c1de84ef131e24c4147817a823b017402d814f1bee1c6c38c80ef023a5604aaa92b10c16189c78b83bd09de263c498812502f73b641ea8f032b36056c728411d80ba016c0a7871d0e361c64012801d0292051408680cf064e39442c7815b1e060f541ec8ed9051a24cc4c884ed1e2e149c08e41258e3a1c6414741099746413a053d45b08760b8a044c5fb2a91001602082b1074a2d1c093892711ee00144fa406d88ca1e42027c047262e011cc54806d009e1a24393860f008e02240538cc31b2652043cc8895187a10cca308d00814f011c027868900da0224393860f014e1e6444a842f024a02dc1258108824b4e140c78180814f14e402786890bbe1c9c0238717110627544e380a718be1e749888cab22a237cc6e582cd263634ca053c0b7014d04261ba85ca8113177c50e92ff011227546c940898bbe287497f81091442254451193930112049461e9461016e3404317817b04c6155a0bdd4611a025c045208863115a3642092d899143902262ef8a1d25fe042421b8088821327546614089943a4bfc3eb87990e4e183c5108951144624e42ef8cc3163a09bc33586bf098e022409081091a0218bc1668a4127360632084c18f033a320c1658d57049610fcbac408992a20ebc1bf931b1a0101b602786890bbe1c9c30780470a9e197c364806d011204246618b1d17be2c646c9817f02fa05ec3cc8d0128c230f421b948104de19ac35f8a231442287426384c11272254497f86690ef2355c9dd939b01520adc47088d5118604941c041098112013c344806d02f2197c364804727ae04243cc8a4b1b8a0606a7293848213271c4e289c9144a1c9c30789ad1636042467741619b2222f46c94089b152011a036c04f008e0224c5487270c1e197c364949f138a26b458d89c9144a271c3d4871702c22f1c6778cc30f32225429c81810b1601b44978c6483032ae4c148cb528f2099c63241618cbe1b24a4f89c7138a272451287270c1e26b458d871702121e6444a9481086601b4c148bcf1a0255b4a3c88bd05921b0416d406d8cbe1bac36487a928c2162c5d78c3d2832306403680bf0e2240cc0d88fec8213197c37586c90f52220c6c9853902c210bc084946118be470465587cd07de5152084cc11174a0424699947904ce32aa0b0c5391822220c0b081091a6655b41bf82c916b505863939461087e317c0c0918923820974a2a8caa8113197c37586c9009e011c39380890cbe1b2437591170d4605820c0d79519dd058632f86c9293e272451286eb02c2441421f810882c310bc98f9828821360a45348cef1a66304440b8c5e811302dc7bd956d08a20dd45078d3d220a43ec1e48fd9128e43e2037c14b2d1d013e393865f009e01bc3938009199e011c05b808917d6029e1ba84510496172a044cd0d011251e4645408988660dfc701406f80de4c6c5f5406f999e51840238c4703be197c1ad8dbb086e220c98b8d710a7201bc64582cb0f8a00aca43835d15a501be386853f05be))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac6f3862910be24842739453052e1d5c6208daf1e5a3bbc1b0965880c33c6c3778f28800300cc789858101ea14ac03080431cde0104028871d021600bc38d8307011638bc0418df7172658a40ef81f71e525f3c06680011e2101863058b3a80bb06c478d87051e49016e3858f1a80ab037c0198f13008639bc02080510e3a1c6c460805311fe163c2ca81371e2e182ca2140538e3a1c6ca0740458e361c6430a84ee80671c6c38b805300aa3c7c28c8045099a394408680551e3e1c5c38d80530a32133c2fc8f25008a39440218e6f0e3206dc745810b03863a8c055805b00663c5a02dd6412a3e03a2019c05b00a6015478f80451ca21c6c38b8519099a153c26785f91e4a070c75180ab008639bc0db8e8b021600cc02080510e3a1dd42928e2b1c5e17647058d81011603fc46088bf1dde23ac46888dd06c60d7c060405b80a6015478f80451ca21c6c38b8519099a153c26785f91e4a070c75180ab008639bc0db8e8b02161c642c7800d1e2e1dd42d58e2f1e52184ca84405580a61c6c38b805b1ca2018478d852d00ba3a8c0ba80fd00aa1334267854f0bfe197432a8f252b0606c4406405d80c23c6c02e80ab808602ac737405d80c23c6c2968033008639bc02080510e2e017478181770b4e1974777885f01ce3cb428d8bfa80bb016c72880431cde017409a8f2480bb1c6c38b805301b6382c02e854f00aa133202ec0e100c23c6c0218e6f00b63944081803300ba143c78b87751c5e5a2456740db80b639440308f1b0a5a00cc02881bb0af63884745858f01b601742878f170eea05cc717405d80ba03aa06dc7cb1bee039c06d8eef1c5e1f742d480f681d7010c73780411a09018602d8e5100a61c6c38b8517187e13342ff855b1e4a382c0e387111d45016e02980330e361c5c796851b099a016c75180eb1e0604340218e6f0082014438c87170b4e3bbc15b80e700c227c43b140eb80b63a8c38d871700a63cb428d84cd099e05c401987190572049477780eb1e3614b407f836b184a0b0476c8ec110ce0a9c3b289f1126504ae32a884f0cb9016e38b871b00a63cb428d84cd037e382c2af805a824b0ad40218e6f01ce1a54b2f8f25023b06dc745410d9e3603ae2ad85591c16073479240ab83c207a40f68e8b1c5e5b44794405380aa014c751897b11fa25d401980431cde03ac0868e51024a02ac08e4125806625d40298ea301d625f448b8043104639ba08ec94d1d150436019897500a63a8c075897b11fa010cb068e6e81d7010c737804100a207840f481eb1d1638bc78884951dde039c03082b505523c0c1e78ed881d3185458740ab81c206cc705405392f600cc07480531e3e17f403c8e5080a701544bf88e112ea25ec01980431cde0104028871d0e36043478d805301ae03ec07780f500c23bbc7178e0b024a0ad415780ab010a3b647818ec105d222fc55381031ca1014e0868f1b02ea01544bd89870066010c737871b0e3203ac78b966b161e13b4794860b0b1e165402986ed1c5e538494c865281d725d44c180431cde010402887190a4e2c14152806101d63bbc61282c11db21704760410d82ea260c02a89cd0e321c5c07e852d00361974152810590be1d9479640ed9db20a9c76040e992ea23ec0218e6f01d2552472840e992f600cc03cc0431cde010438e871b037e06ac7058e8b010e042c45f4053808639bc020871d0e36085410f8e8b1c5e042c029405b83863c92029c08b117d010e0298ed9024a010c78f805b0a423cb202dc71d0e32014c76c828f0e2e24cc4f880431e3e3cb44328764808b1464022405387aa3c0c0218f1f00a21c6438b8f2d10d60ae4290876513e2258c1fd40458e361c5c2fe84ce8087010c0228ed907aa0472022c1250087014c728802f02d6014438e8719008a3b64021828f125201e475180ed00b638bc06d9149118d016e07680791d461c7438c80451db20a3c494892b0086014c728802f02d61c6cb368e8b020a23040438e0b01d208bc79486fd00b503a6b368ea31ca200bc0b580512e2600940eb83bb1e26043c78d80e90a2e231a076c0790e3a1c640228ed9051e24cc4c880530e36182c316814b0c623ca478b967d09e63c6c2c785991c5e54543c281d280f31c7438c80451db20a3c499899102ba1c7438c80451db20a3c49588f50086014c728802f02d637dc38d828b1d16041446080830116021c7178e0b01de085c06681c72e263c940aa8025072217fc789852b2e821964076834f07e901161ea8f0302563a8c02280510e321c5c3298b3b10be14341fd8f2d090a257a022c12b1d460f5478180531ca200bc028871d0e361c6430586311e2e011403c8f130a1e13bc4c4898f12fa258408685ff1e4a06c40e383f31d16382c0918087118101e62958f2d005e05ac09e8159131e035c4b0801b00f20aec76041598c623c5c0228051027a1454b45412b87be3c4402983d51e0639440b5815f02563c4c29581590c5a3ca40f98acb122a261c0aec13d1e5905660b5817b02ba1962095c16b02be04ac1ea8f0307be3c440298e51005e17fc792815902f633540b1885f008a568478b417b83be0794a628e8a82c7057c02880551235057e07480e71e363bbc15e836a82b3014c728802f00a237dc316814b0c623ca478b81f3008a143c48d80e901c2036c78d8e0b0a3a38ba095c3d51e06) (ReplayFast.packedGroup 6 0xdd4041849d093e125c1ae80892f9a154c5c6808b06fe0b2c2188461312647144b59339127224fc513947b012a025c04688b91ade1e8448082fb0d0e1a64050973b1ad1023604584610aa62e34218837f31264ce451a8df50d761f0c04694330da2373204ac1611176173a044d7cd092e12740418375012a077c1bc849f0aa62e340458461086202a404486e910ba3634028816d0386012c8f085d10e0a4772054c1df0d761abcacf88bd1bc1025e43391e4812b077c70988b30d9202362a98b8d0112022e40888b91c750226230843123c5020e041849d092e0dd41b982548107127c24e898d0496094407d84972562560472197fd184a0dcc04140878726507c6064083b0d2093a03cd46b042a5332030cd79071201440e5405d86ce37ba02dc87b07a605d45824059996622e465a4055979655d45e64053900621d2028cb7911c501163fd8dfe80870bfc6074041909e21da019c52b2e46152432e4031ae0a16f4acd402d8682282c12780230cb65c62012c08d02ea062a006c5790a5203e456389da800300040128e51008a3c7c018800d01563a8c0198f250bf600b470581ad01163a2a016c0451e3e009472880331e4a17ec000800d01563a8c07e80550062010c7378103005a0104028871d0e361c64044830711e6020c04289871c5e131403080ce806700040198f130a5200340558ea30aea03f42ec858f008a3c7c01880431cde00947288103005a010438e871b0e32071c70580531e2e13cc4c488c1010e06c47454053800216ac0298f2880ab077c006c0431cde00947288103008a3c7c018845311fe00cc78980010e3201542c7800d1e2e16ac79480532d92382a02ac71b0e3a010c73780251ca2040c0168041118223d40228f1f00663c4c00085291686382c04480851e4a38bc2ba96c0808b0094000805900b60154717804500663c4c60589fe80b3016c02a8e2f00b23c5c0228e0b00663c4c0008529008639bc0288df72cba571404b85751d16087c79285511e51016e00080551c5e03cc02c8f17008a382c0218e6f004a3944081802d00663c4c29480410e3a1c6c38c858f0b5e3ca430c84f31312263c4c888c11262241c0438a1516823a2c0ef82051d4635847888175064e0d3400d98b71db1015602c8f17008a382c0218e6f004a3944081802d00821c7438d80851182262402d858f00aa3cb202dc71b0e3a010c73780251ca2040c0168041008a382c04288c111fe583400080431cde00b40128e510206011470580410e361c7404288c311c202ac7518c092cb901660228e0b008639bc0128e51020600b400080331e26010438e871b096215fc79480532cde182c02c8e2f010a080c9ae405980b600cc78984b1008a382c000857f1e52014cb37860b2d863c940218e6f01e65bbc2a7805903be07e43c28e8a80b70114705800100663c4c258857f1e52014c6fb80d701c60364b778eef1c5e15b4b1184b280b3009472880431cde285447f86f311be3a8cb3f95c51d15014e0218e6f004a3944081802d000201042c785ad1c5e0364042820300a5015638d87190a2a13b2022c0331e2600042bc80251ca214a40218e6f106e1384010969f008a26444838055142a02ac751817506ae09ec32e4055800200cc7898837004215e429484e12d3e1ec41628df70c162b1c32983052da501160198f1300025b2478b8f2d0a2a1c6c38c84ed0b1e2d0a012c0331e260004294804502e20154705857901f220dc270801b004a5934a41971880ab00cc789804502e2000429480431cde014438b805500b23bbc07f836b184a0b0402e8f2d1db23b0449589310a2a248c4828f172c5a5bc41cb860b2d2604c202cc05500b200cc7898045005a00041ae8f2d0a2a3c5cb6184b12d0e3c942bf854f1e52016c46e80790de63a8a02dc00100663c4c0549697010e38bc04a8e8a80ab015401680431cde0104028805b1252017477780e311a6273479680550e321c5c3b1405d808a05c40198f13000214a438c80ff06d6309416080ec80b7015402280331e261c6438b89eb020a178202ac04502e20004152836b1dde0adc7964045800200cc78980431cde3c7c018805b1c16015479296c31e2e144c02281c313223a8c483869b0239016e018800100663c4c0218e6f2d9206fc0d98f171d463a2c2898a71008901563818ea302fa00c401680331e26000429480431cde01046fb871d0e36042c04388c111fe114c0ef81f903ea3ca414e8e2e8063182c00080331e26010c73786130c2a3ca44bc8f16805b00cc7898001005e39440188ec1005a382c02a8f1f01f215e438c83ad0a52010c73796c914ca30c42708f17007a2da479686151e0621344358b4a80ab03e4294817114ca006a000c00102ae3a8a000c0331e26016c78f852b1e36010c737804100a21c7438d817500ba3a2c08580011c1600b40728087118222fc46e80551c5e03bc00d82a511a21444b3f8b851e2d01560218e6f021607d402a4001800206fc728408b808639bc02080510e3a042c017871b060e022c717812911e6261c0418719172658a40ef8f292f9e5a34030c58f09e63c5a000c0331e26016c78f81c71e4a14ac02e80011a7e5e3ca2b95ab0d060d1a000c02f00663c4c02d8f1f038e3c942958357054a017474581751e36010c737804100a21c6438b85810ae600040308b3b0cba)) (q (ReplayFast.packedGroup 6 0x5e00388412dc20a1c0108407000a01340198851100a5f341939675000601c4044807502e2030c05681b9037a035c188850900a60fac1518cc70106005c2ec87e6815b0c9c4028005009a55d442080070066030c2038021095259d4001807108be5b84be6885f015a035e569877e815b13440568a5d07465bac2848b65002e28041df8c11179e0f0c00840c381a61f2c22b40ad89a202ac7c48af91b12047c85f80ad21710226010967513dd01c60b5865480670084038400788a2001602684072dc22144420880500425f34aba885f0956023411f845f08ea4f9c3f38ad3078261cc0298c590b8a1904b3a842b0532001400381ad038e1a0c01993010e4656f2019c0c330520e7435d8039119622e438986890065001eb3a842b053212ac59d8253011a11d422f823f064e4d8406198290d7622e40038179036206ac4c0803307060e7433e97ed2ca20fac15d8089062e035c61684811875035e21882f3017e33fa044ccc112e6339a019cdad09f6333459a8b311a1653bc6224007818660a435d86410b8a001c34181db073a26fc01c962511960d1c3894007818660a435d86410b8a1a1c406871312ca22bc465803907390016255967516761f9c129808d08ea0c9c00281c7036220344b28575115e538437586c901120f245b74005acea10ac15284ab167661cc3f38253011a11d419380d9000a034c2d68d6108f658140ed83db0c7d0016b3a842b09562cecc398ad30fce023423a8005035a06fc00383c907d659443188b6f0d8e1b22003c0d7068e259471986c9220a462483f8007239d0016128825308ea4d8406d8005137e0f6c0d596272c4a163c1a391cd20223e5486583592205001623a8355198e2d8c1428033058e58941ef8347237641f48e68f952196461c0ad82f10009036630586830cfa5fb40d58981035a5944192965d1b66153c06c80db81b603747c740db9ffe038c7b740d998a2036483590bb23a2471c0a8830e81b3314418c83fb256e25644ad90c311fa237c5f681392a663dd206bd18720fa47340039102819b46b48df832b203903062f884b88043164401040b9887e0232055cbc711722f12054c9b32995029e35e86c880f316dc03c409786265022049c387085102463698772811f4c6c053408d89460064252408986360bba043c8490479020e70a8e1c80f303c42d9405ba23244e4118913280871fac5c1402d83a635d40ee402186f20dec20380210aca21ea010c0790086123c203885106f20dec1e0939710060fac010894b005a2c14b51402180320dd41b9804d080e2144021848f08ea016c1e08079272e200c1f5808306f25b849ef88052aea217c5ec8021040e021c44b80890d4a35d433c84b30542259c5f192b31bc60ae4c1483fb140222e44ad832117c225c41d082f50871022656689bb0d3e331c5b182a32cde5a8a043c079080e21449cb880307d631641e0837b06ea0dcc1bc804308ea5b8402681bb011e2b344dd958b0622331cb3783d30545008600c837506e6013420388510086123c1bd847500b60f0403c939710060fac04196e12aea075c0e99605004202e4566857b09a2259a010c3730032074cb02837527be20141bc957510be008400f80932e460a8c259873f010e030c1f28711209a1224a6f90a0810f2f645fb8a3b0ebe239428b87110912298c62983f731be1d9a041cb3306920cf4b8c809103a501e6203887b008611d442888050e3e0dec1ba848f00b6101cacd837910be00640b5822306d65c4c53c81d7003a02e4566869f14ba28e4585845906162c0482a405badc22144402819f0ffe1002021c407003212942268042808b37b40278de0808755d402684070032129442896e106f20dcc1bd939710f6316440c86a1008a05ac001836b160a19543c183d30a56045c021868717220d1c028c7a90b05010e1bc816b06d61e0c144865506f62c141ba8019094a4f7c217837300861a9c117954731121b94a2f805100b601dc44a8a23272626644f488b9001201e461e8d3b084a330a03cd57d104a48746b2405b80b636ec6c98d6b19e2374202dc42f1b9201e402d8cff187632042e18cc080f332e467a830918f5016e38b842f0a621e6c03c805b30fa305c5508c8880f3342c68a8a492881016e167846328950146436805100b634946ae8ce1193a1cdc6f6405b80ee225450e88b91a2e349c6af856f193d01464368c7f19f232f46c28d8705960dfc23182ea808714aca4797c92c4227e411c81b9037a365c425858524d234d200cc497093e03ec1b983790086014c02d88512b0a21ec00c824b1c49010e021849d0106014424182e506e6125c07d807928fa53343e488b32d720e4c128984d0326012c37380290ba213d42cf40838086018644d835a80a3010c1bc849d093e125c0468087263e0e340ef8167051650ec1f3804b30d25f6a021c083093a022444e81c306ea4a449ef87a7264a125cb7c8373093e0d7404b8043117601840288ce3009e30a466d4061913a5be4447824b307601542308d27009e347a02aca77009e3012021c49d011222740e183752522125cb7c888f06f20dcc24f80610496010c1ca846300a9025e2dd8097039632a460a8c9b0d4210c413796f311520e548c4821b1761025e45d8c9f18ca3064522886708d102261b9809701125f345374097af9a02361258ae88113) (q (ReplayFast.packedGroup 6 0x26740488dab085a310c29a82cd04de009488d8be70dfe1c3c8c487d92309024622a9575315201fc948983b00c260140e580df018e1e9c06d87cb2f82039c99287fb012203846ad886d102e3004bd292eb0cfe37aa070c4552aea4c943fd80db133a01fc0e08c3301c209bc5e9911b2f4a1bfc6b491890dbe06ba073c2271aaa31243628dd481cb20a40e040df80321e9c9d880da818f4f7cac484aa80c355d40308d0908aa4a446918829315233ccc1d80c71a35036ec1d9575300a072c06d807f08aa4a4407280df1af635b461c82f91b05037e22a929100fe55d4c0281cb01be089c6ea8aa11891037e22a93250ff64a44c1b868700fe55d4c0281cb0d56039c6218dab01be2f9cbd2804f25d61e442318c8681cf171c99288190ff64a44aba980503961f5c26589c710da037c166843118020004bd289250c21039622a929100fe62a406d88852aea35542168c331a6e14e43eb80df1ab6271c5e991c125d631e206fd575300a072c06f98a901c310b440b8d5481bf55d4c0281cb08620b341bf854f0a622674012822708aa2a849488dd481b70d6caba98a908aa33cc948865081b340c4380903281af096415d824f30ae0a02061ce0f1bb50306c398684815b48dc38891648157169412d40a7881a102c00d4089998a3ff419490048107177450f84e90c864cc203bc72b0ed101d62cb8593202901a665580bf1b25018e42e94f107d1016e1a896d906a501669fa917b074e4732029c16f2e8501365c685530862022a021c7a90a5634aa00ad7792f6635aa007c00f0042006432981712fe611d4ba18dbe801f05c41bc836b001e0084329983700960dec58280190f060c5403480150f1229ca00ac653002a010c574401582e218ac31186eb21de222cb558199002a5d0a007c17106f20dac1bd8b050042194c00788870f4e29cc3ef81cf18521cf46d89324801f003c0b881cd009614ac1bc836b0f5213f2007c17100960084329852b06f20dac1bd8b0506ea073435285eb111606dc0b883b50f06027c06086850c5600540988715004620ecb6d800e808f1ea47024037804212a2019c0471abd009699793412945005e16684350d5e05fc94b85b5083e27243f68a25120100464c28951296e219c1394007af2e1f9a002c0032b661f3423996e10042101c42097f505561f9c1e08a8926ca2b12001c8052dc20084be6804d080e2144aba885f00c6001400388410066004401280ab00b20b3c23087e7272e2b4c1e08053103259d40018b3b00f6005c32a8abd050e1df43d4814f02d6252c557979707d64174b1782a3004e007c284857d17e22c8401b807511a25b9447a8c0700b6049c49a4075884621c438481e90fea437a01bc42f0d0e06f43af8bf71476554471c810705d5009600880632aea21040028033100a0084be684072f720a643e383d310f61f9cc398c59317614940a38003157a2cec23e8b770b565f246fd8347170602aa008c063000e55d4420800500662014b7080212f9a101c42f80112f720a643e383d310f61f9cc398c5922b262ec292814700062af459d8655155e11f45bb81710b565f240538dfb068e3e248ed8b831b123352008c01100c6001c0269575000a00cc21796e100425f3442f938f004a22049058caf006e3494616829b179a1e7416588450d76536c51893931272277492d8d570aaa1f9c1e098c919ea17540018b3b00f6005a01bc42f14320b3c4b5896926724e4c49c89e9146a00dc03a8de518061aec210407592a210bc03a8845084218bc35393b70d761adc2ed97c90a8e2f7203ac82b06fe0eb462b879d04de538ca744037b1ae2e1a012c42f182234cc6f98ded18be11844428a1906fe19344b480031b7616846e8401180c65b84003804d006601d445c88272dc2001c03b804d1082001421797cd00121a5c44a8a23127200446938c2f009e1afc1658d571a3e12ec050803680235b840038077000a10bc4138697112a2884012887f00665f34008837f08c214dc2d080ad17e901d603b88412f9a01d445c80090106004423088f9175d020e6938c2f048633da03ac6970d3210b2012d6e1000e01dc0269575000a00cc01097cd080e5ee43e383d310f61f9cc398c5922b262ec29281a10006009423e84a90b56117cbe480a71bf60d1c45c92690022349a031d6e100425f34026840710a255d403a80c30f8e4e5c9d5887b108262ec40c87970c82022404180630d2e1a641ff40638b7610cc44a8a2314424e4c4d680d7150a32140318c1281af16ec1bf88b9193e306463e9279149d020e64e8cab182e322463d8aa10d2a243c3598847289d01d6420808900ea117c01087ab27565b84aba80d7193a020c6e28c7a81af22e422897cd004222b45da804d0b7610cc1bf84070956023422f946f192e37143f38ad307821c94b2e40c3809a16ec420808906fe5b84be684072aea217c01980d7104e030c046845f1172306400486970345035e2dd8c9d15162a3c6518cab182e2ecc3dd88450d7632bca7788aa81875b84be680c31172327a061c841011201342dd97cd1172329460c826f015a32444248c8b0e2e209c1bf88850bba247c16b40ad880e000c43d4089af9a55d463188b918c9020eaba97cd1956328c3cd8805004222b45d986bb084228c4569987313321c8c6448c810d2a5aca03ac40708a20232038c1bd15a9) (ReplayFast.packedGroup 6 0x6421f81bd03522b5404e863102d657d4363821e80c3025c2f58499091e1a8406d8060812f089442e8143029605241118499091e0064704854d0a8e152c33c809700522b54149955506d6087a112c14b0bd6088c24780190d0a498c2a6932d03e307c40d742238932123c00c8036843f1fac10f42218442089400c89fa843f212c04a421b800a086a10eca2b1411086ea8d80192ce9086660f96d11641045ebe68116842b456432d4213a8e6534c2b34211880a12a2107c25104a6006a056c7eb0159081e00c87f2840b5a1c42e86370a563702101c06728bd07e61bb8d2c83af074c2bd81d68337066c07441f7811a12ac23b8021033901de28d8076819f34a406741f580322b6a0f9c4730f65028e05189ca83db25e43a940138512004a08ec6ad0d6604720f5c43708620492093c12703d6373a093c1ed1a2652ac6468003024d07b60f58a1b1b9d07ae45c812683cf377c45e80ec83c311340478d1f00de325c00180ec83bb0e3421340178d1a005a0edc4dd06ea2a7a0e7c14b21b6092c38790aa815f1b6c36a80ae80bb106c0dc90088003000402e404d80020132034c00100d10116000804481170004045402d800200b204ac0010129071e00086e08387000429e41c1800238420dfc001068506c600086c2835f000457441ab800220e20d0c00114dd06760008552832f00041cf41938002275a0c7c001193106360008b8c83170004657418580022a320c1c00106f900560008014830300046ba417d800230aa0bdc001305105d600096ac82e70004c37417180025bea0b6c001068d0596000950082c700049db416180024f120afc00110f9057600093a682b30004966415780022e520aac001174905460008dec829f00045d0413d8002325209cc00119fd04de0008de8826b000462d412b8002359a094c0011b1d049e0008dcc824b000469741238002377208fc0011a3904760008dbc823700046dd411780023042086c001194d042e0008df4820f00046404105800232aa081c0011ba103fe0008d3281fb00046f940fb8002364a07cc0011ad503d60008c5e81db00046f040eb800233ba074c0010d49039e0008c1681c3000464e40df800220ea06dc38f2f925f9410586790459031e06380db240a17ec84040db8bfa17e484240c78a06484a052cb2b0475016e00088b3014a07c40fe81df263e5f7c0468407018e581402d804c818f074c0b283fd018d016e16a836d00b60f5464740a5814a036c0f981ff21c9036e89d81e721fd029605291e2818f4ae40e940a5a20a07948a140a388960d94c2a878d08960ee43c381bf00325f8a02cc0590669024600086bb0d6a3742043c1c303561a0a041c6b11092020a03aca333182453a027ca9300ea405c2cc92088023177c1f0801080171ac45944003af9a013c00588bd11720b3c193888f00062ba46ef959f08c21a34933924f18ba2244063948331461882027c8b9001622f419380031bbe36e42ef83b70d1a11d420a887f111e092cbf997f10aa6013cc148b8d06fe37aca408a21143a4bfc94387d72fae36440bc8035073e1aa4ba393e51be235a42e695e08017002cbe680cd117a22e41938003012235a423a88bd1172223c34f8dc504965fcc24592830b125e8c5c685531b220e7c2ed8815101252b435386532902021c5798df105321242048c00b08ea0c9c00197cd019a22f445c82cf082a223c3cf824b03225fccbf885531ac660a45c6837f112a288c510893912a202441f88abf0242028c052827330ae37aa052c191117a22e443f888f1be228341cf85a106f9028e1ae84992eed02463cf88bd1172223cbf98d63112a28844a889ad144624e450e85530322092c5cc8b9d08ea0c9c43f808d09520d7417b82fb04ca09ac05180a5012236e406d839f0ca64a7c2228345024612f206dc6d509be2832048c19103be04840e783ab0d0233546c88eb32ff1002ebe680cd117a22e4193888f00062ba4048844301b635a4447839f070a0ff445e88b90b7e11346dc83b713ee048417085dd253e098c4d6800b144237ac480827d18b9036e44797cd064e22e4066800315d20244221869f1b8a113432989f7171a10d48fb409188c222f445c82cf111e154c6b1837f14b6068c3cf809118b903364478697000a5f341be40c7917a22e41678327111e000c2a98a5b0d3202466e28d6881131c64bda407fa9d209bc3ce882b059a10c41bf896b12d24e4c49c895124b64eec9cd8273075e146c15a8d7e80e71c643dd87f680db1b3c0364049846e08e4acd8d768047008c00e811b009101be1fe875080c321743224055853e1d52019c08901990096b8283648003009445d8000802326a4baa4009859a0dfc38b88810022236a000d7cd004a6014a7a8033049a223c03f8455307660dc99292910ff6200c004806100de349c6ec8ce3059a205c1bf843100aa0004b73824b08ea08740bc84a71b8e103c0a5863d006a61a4b10823280df013c2648cdb1a3e0dfc21889df07e25bd422f808c80c321b40278c4c80675f34c548a37315260ecbe687271ab26014019403588ea092c0374025aaea62a403f8455252260ec03080df300a072c06387a701b64c943e587fb2f82039c01284311866310c436803513361ab40394025aaea62a403f8455252260ec03098050396037c06387a701b61f2cbe080e706fe)))) (q (q (ReplayFast.packedGroup 6 0x23c1ba8373004211dc24981a1002203c4343808b0306065c00185dd0c86042409081b7013e036c0b88605135228a405584751c860e1410a80bd004a098c1f083eb015203b4404945f01f102ae42386b30135027e04b8021021204bc02580f1036e073400886530926123c4c6837b033e00643d294310e7249cc07480ab04f2134cb0f888b04ee09243c187f32cf6027a084c097091e124c5d540f1802211dc010848f0032166a008c47700420dcc0d08097011e004404581830d12000c23a80f108860782008c47700420dcc0d08097011e022c0c18003002211d4078c8bb08ee025c04780210116117c05e84431386048a008c02108ee0dcc0d08097091e023c04580030306124c085881f0c9611d45d5844303c2004405e409788ea025a06dc13711760542015c02b0341031e001808b2fb2567c0784097812e0dcc01084770342000c235808a812f123c249801903ee00642478477017a008404b8375018e036c235804d0d7603c68fc870f2285036e1ba8097004211dc247849301b5031e1ba8097004211dc2478493018e036e085846b02f60dc2063c6a706ea0dcc04b8021017a11dc247849306ba11ac06388bb026a049403c82cb0b86211c0848126818f04340638370812f008405e847706ea036c0e5809708ee0dcc0d08375031a0b2c1ae80f108d604260d0845f0116000c50c810b12d61aec3e18309127e4b4c422947b05120004978812881e306840cb86b508d6022c00187590215036e01080bd091e124c00c81f701b611dc45e88bb08d6022c329847706ba0dcc0d08375031a0b2c22f8a1312d624fca3d8095091e006499a81830002205c3df80ed0672498c3688547017606546f195550d8d036e23b802106ea025e235804c80f3025c03c40c78c9e10c407340bd88ee00840d740ad975e2f4408b409d8032075c181409783d6072a03cc17d039501960dd979901d1009e013808c80bf017c2338465114200140d091d50115017e450805d800a06ba023c7d514b901061868bd4806f03bc0a29580804f002c254401382a203d407580f901f62a8408d400b8032123c24c8037008210fc009800b2f9a011c24c848f00320d74217808906ea0dcc1bc844d03421184167819d143225ac49c80270f4a000c0a893bb01e9009e0d08461059e0d74217819d143225ac49f947b012a1f2c03281df004e2d443bf841109fe1b4402e801503864532013c1a108c210bc013913100be44747f180bd00f2106c85181b507da04244f68a5e80f30b3c23086a7026601e40bc8209083901e623090e702fe067400189ed1c8203b2013c1df00ba1b443bf8b3300f258e4b82814d00fa009c4fb8112804f06e40de81992e760b9c01384d9018e060a03cc41b037a1c24398405d8f96077c21786e900f2106c02e81bd0e625cec00a407983be18b4227870f022501960ef888b111238d475486eb03d2078c7398e8f0c6606f44a180151e71010600581df2f9a011c24c848f0032019403c888b00821bac04485af06e606842308f3280cb1134228801300165f34111808906e61e940d084610006042c07a80eb2dea0542020c7fd00822222009c01300c9022621f808a802722ec009407980f20cfa009c499091e006401b8013059a22e400584652f9a011c353835d085e0dcc0d0844d0396604c184896b108e211449f8127000251ec99a8094802722e401083750269002ebe68021035e0224032800b06e60dd401080470d4e1264247835d085e22e409a810d089a118c3e181cb14260c244b58847127e049c00992d2811322ec0054065887e0084030d7cd0115002e005837300425f340d0843f0057000c045400b86f20dcc1ba80212f9a011c24c848f06ba10bc08b810b01ea041421f844d059602b4015810b032e210c07f80eb06fe208444280f50d4e046c2ee808902a2025c07e87192e8e002c50389c5012a26dc36c861d01da04cc03286a10ed6018204bc7a50f8e216caf08d53013900ae07f888501d60dd407a8373020a0b2c1bc802106ba1b7c36a809501da1f1429c802b02a2025cc348859009620bc4018a10815b192c08d409d83da1cea04bc85d1581022638b93bb12761fe2030c5e510921c64344882d0b42022448f893701f226a417b87af297e1d3a023c86106e600840308047091e00640d781a1087e022c23080718ca601d2030c0970032123c0308071046d0186023801900c201c404e81bd013102760b5810e81330bb40564061827e0064247823901e200641b9804b00c6588c068801f01324c8c00c804b06e60dd40108047091e0d7422696db012e1fcc3ed87dd0a5212cc9a2888b00c1025e02380210ca5018e3e585d10b7101860cb818d0342022c0ce800300c622ec0308a4502a1018e09b8123021609bc3548463231d018645d886714fe0542023c0610932123c00c804715aa1fcc04e804b0286018a023c09706f20dec1b98021008e123c00c804902d607f40d7404986d62c1454e931503e1011e030848f003201240de81d1046e08e40a080f100420dcc025809d0fe64b040238dfa813b17546fd4049889a006456a848f00320dcc1bc8097046e01240a086030f15025e0308499091e00640108375012e06f404e8aa3036a10fc2268cc72db606bc0ce8b830e12337204ec37306f20064bd89335065d025e030822106f60dcc0b481150042) (ReplayFast.packedGroup 6 0x86c00c828b21f643f4b82904702b63f6406e8167029a040411f8b2d220a2b841a5832d26e900ce00c83d107aa0d4401984070341013e843904703f63ec2025d00723a607ec87e40498e6a037a021c12928e604aa020c4752fbd00de35780ec8047000c239802280635f3402e402391161f343d587950fc5008640d88270395007610b80368023222c011400f811a00442554003af9a0074001837500420dec00880190016009c0208031001e2bcc56a80a70b9a388c03581088063010400c800b2f9a007400180310d3e1fcc98b86ea8083004400c80270042002cbe6801d00061ea41b9837906f602f40408177262e1e0c007852b0d3e161c71181bb009100c62ea809e803b5f340108373263600ac001801d0d0e1a7c010931b00621734ad381c300160dd41b9837906f6004400c80410ca6065c02186a70096138cc44822f04aa025a025c165031e058402580ff0216046c076881f10860cdc4db92e9135619a4ba287770242281c1b2837f01d5012e08a861b137228bc025811f015604f2025c9bd00720684231808a8087173410340418b9a1a7c3d4885d0dbe0ecc01a80c90bda148c032403186e6004400c80310d4e06ac0af88612f62052c08140318042002c1ba801900625f3497c804c806300841b980110062063cb5c808b0342060c04a864b0082042a018d7cd0042002c1b9837b00220574018808b0342060c04a808d0082042c0768911080a207c2ef93d7033a61a44e2837f295203f2020c8bb08c60f1c09140318ca61b948fc401d80160072016c17311550076001801106f602a400c800f8baa010c5794003805a003c001800b002222341ba801901d2066ca3f81a7084e5ccc401880b03a60e2c0464003805a008400188a100160dd41bd8011003200c4020804b003a2a7c07486d50ca627948f8856b082e022a00ec0410062002c0088019003a08cc97c959a803b012c018800b06ea0dcc1bd8011013208bc07482550db2034400e813102de0232025c0410062002c1ba8011003202b2020c031005a0644020403186e600c4b67802d0042000c450800b00220064046800f012603a40c089e5128257a402780948063008400188a10016004400c803100b606ba018c02d00620106074800e806300b4010800311420dcc008801901262794329862d0da20102016c0031142002c1ba837b00321f743ed80bd00fa012c2e8852500ea014c3768e230bd6222c2d880310059014e03a800b002200642528021000622841ba809d01d201dc5618099029608ccbef8052813b01d403e804b0ba2002c05e87db0fba004400c84a506ea0dcc1bd888b032202bc2d885070466074c33986cb0de101d603e804b0ba2002c05e87db0fba000c1b9801100322b5403a80e91116104c2838093032208e2049c8b9031501f60058011003212941bd807d1842076c074888b018e0272001c02100060dcc01ed7cd0341000e00580030d4e024c0088413014a0dd400c8861088605ec01e80bd1471029600886a700160dd400c80a5032202b611c91452fbe1f4a052c6a710c20dec0088019043a027604680630809024e00186a710c2002c0108019013a01de074859a8007000c00896b900160dd400c809d012600f405e878309d602940cd818100ee28e2052c5eb00420044b5c837324c61a14316804183ea06ba01ec09d11160dcc1bd8041007a1dc40c88dfc80830274049800b00220234b5c837500321fcc8f8867703ba010201ec09d012617ac445800b002202341bd8019060600f401684050a4a043a01ec37906f6004400c803d036e149405286d5047102962f5888b006300c442e863a812717ac445800b00220234b5c818506ea0064561800f012606242d387710062295c39880ac813b002c008808d2d720dd41bd801901d2076c561807d001e169c2e88ad50dd6052c04c82332fbe5d0a04cc00b06ea006404e400f8032002c1ba8ac315e60264007809da28a03c2001c003013a008400c800b0ca602942cd80e906ea0dec008808d01a6018c20980a702f5034e0058011011a008400c8653014a166c074888b13ee0dd41b986d90302031c4f2856b082e034c01696052e66044c0d38bce81a71b644fb86531c8204b40d740c780160de400c84db060600b2052c00b06f6004400c8861011a1b5c0748af30ba2076a04ed7cd0006008400c800b0b3603a44fb865306ea0dcc1bd8011013a1bb40698075082640c48b181ef015902760058011004200642cd80e906ea064432b8077afbe05ea020c3fd02f5000e005809d014a0dcc010837b0032194c52b8003117a47c407487dd0fb61764294888b0a0e01044fb8a1b0a090106074888b0cbe1f6c3ee8011003247e48ef913f23f647a480781810cea07bc88084b3030e0104485918513160acc03b40a5813a002c1b98021002200640468653031e295c8f891f923be3c8c07487dd0fb606042838113201e045c19880a507aa46a204ec0c700160044046802106f20064329818f14ae47c48fc8f2309b6060404e81d2818f1f2c005802106f2004400c808d0ca6295c45e91f101d2070c3ee84db111603dc0e9802d032221840634115907e211c093410f8c6e0f6431a4109809a295a078ce4903b102f600880190b4e1292054c4050119027e1bd8011003210142524097809a47c202cccd10e0e0162008c097091e)) (q (ReplayFast.packedGroup 6 0x6440038475142e045403886a70db200b4516925f14260182008c8bb000d003600680052512031a006c397001a00c400280070d7622ec06387ab28c23714ad98003024a043404d8a3113464ec4021400d800e211c42288a5114600340028031000e22ec4458881018e032400094611b8a000c0f99857266a0494025810d01a6025401782cf0b9100360038845108e064400280c701920004228804e800f02340028013000e02ac0524007802201dc02280130116192c00680bd0096222c393875b01be123400185db0bba001c03e8545147a03b2008c0450026022c325800d017a151c3e5804b11160a6442d933509f201f42ee8843003a029406f944f249212343538091135202b40088031136a4544bdc84e3048e187c16181470266625200ec85b0532151c3e5888b0f4a578445a915108222004bdc96a304be16acb1d806731b9004e006804b00ea004c03e801d010601dc3e39854803b004c03e8075001a012c022888b19e202943d2808300ee216c45a88012f725a8cb43873b16aa5662009c075001a012c022885d088602f400e80130076008c018802900ee009c3de87190d7201ac3d185c700be14c403d80af1a8a609c4e7896b003d00a63d2829930c252c4b43973680471e9436a814b00a6081414c94b12e6d00760228023006213ac36a814b0322014ca9587930fc20a64c348247003a2af40fc4023808a077c0148023010100a6006804b017a00a4050800308a22b4c9b0403b8c82192c9e1808a805301d4a39899f132a55f405289a313a6269c46686b905d2171c053809f0426158c3b684bb09864e5404594610c9601ec389846104820cea00fc0570e25003602287a90d3e1504002801f28ca1624ac5945f00f600c43538179005201d449e803b0886017c0068e1d0baa011c11f820f090225240404047808a001400f945f005200ec34f800d1c3a175c2ea84050a82589425d800328ca01ec221805f06fe022c305958b0f5224f403a8885033205e435385890062207c445809f1642003c217845100d60b34a31896b12d225b49c9893f1226496c05284d504060c8c16e94b10092020403480772a462d7423094e728f60d7c10694a909ca054c2f18662801b0114002801f28be00a401d800328ca01ec221805f06fe150434f958b0f5224f444281790b1200c4045881f1116028405b81b9035a01ac05782cd28c625ac4b4893912a2355c052800d04c656641d783a92f720fc403b84a1295211cc2fb8069202100360d980b5016e1ea439d800d09ae1014023403b808a007cac5945f000a00a42c480a880531a7cc66973b037206b4066401f8f52007c3e59844803f01540188005008a17ac068807d0be217cc40488010d3e01d401480770a1613a401d801f05ba03540348653204d00ee34f80a9041500a63d487c70eaa0a7c02d803b0051015600280450bd6034403e85f10be62024400808b103e1a7c445819109165e8c0d280750d4e01eca56824b08ea2214c6c805f02220dfc0ea86f9016201dc01487c700a9011603286890006011403a8965009602ac07280a48157000c3d293b0808b019434480050116192c40f802700f6000c2ef80ab0fae14e435589c50b1a04842df805f008a0dfcc2b94a900ed03b6033926281c7119c07140eb8322285cbf7815881c7006423285ba81bb22ec09140db80f622ec09240d98b8e2692005d7cd001500cebe6803281a75f3406d4013af9a004a044d7cd011100aebe6802a81235f3404840c3af9a030a000d7cd00010136be6804c80d35f340344045af9a011204ad7cd01290346be681be819f5f340d840cdaf9a166a064d7cd032d031ebe6818c817f5f344fb40bdaf9a061205cd7cd030502cebe68368815f5f340bd40adaf9a05d2055d7cd02b902a6be686ec814f5f340aa40a5af9a054204fd7cd029d0276be68dea81335f346ef4097af9a37c2049d7cd0dc90236be6811a81175f340854081af9a041203ed7cd020501eebe680fe80ef5f3407e4075af9a03ea035d7cd01e90196be680ec80bf5f34075405991725f348ea8059000a022a02cc8bd00be0c9c02c804b019a5f3400b843703be520450e928728c605e445780051bbd0166be682cd06fe22f421b87a1104e21fc34c94810346288c50e89a3250e0164a3181ff00ca171c298859d2ea2138c00296ae80cb5f34002809480bf017cbe680050319017e22881df08e60dba02ed7cd0339016e93994432d45016650981fb28c5014603d8655092214ac028405794260794a31404b80ae012cbe680f880af5f3402580051239014e0c88a0c809722e4002804a809f61a4001824b08ea21cc0a5846f046602cc07998850505012e45d812a808f06e402c8056807f003c01bd6752849009ea43843f08d602340018027094d0066001845f0d3a117c05c801909362b4ca5c40338062058c01b402f825202fc0864027893e2b4a00ecdfd04690056690823280170234013800b2b020a2c10d811900660054002802e802b009c0b3828b2b020464019821b011a03bc067801d31ba0c9c0e281c9000a023400580310112259401f805f002a079c0bf9116807f46fc90a91d31f32038c70f4033843a6374023402f85165c14018804b0066013c0ad802f00a600fc0fd91bf242a037415a8869256e191c093405383920362019c05307a20f64458803280a7) (q (ReplayFast.packedGroup 5 0x1457987e50fe61e043d280e901be19cc1e5400980061f9c0019675001e001e2e9840480030014006800701ba000401880070012012c008803913922d640094011800200c40038019002900260008031000e1ea4004939901c500260068001001200cc01880110027009c0304011800e00e44e4800312ca05fc20a8007117602543e085391b8a19c403c87f1283500260068007108203740008007089a023c018884100de062c0c988bb070605fc0924001849601041258003000a11d425480370012000c1258475094e5fc4bfa8403000a004c003800d0022057c0ef801b0126182c00e8af30922012c0b681cf003e05e4114974303720864336813b138e45347c290531fd644b44f48001010a080419689450e99007e0a58233228a1dd40ea80b30bde04c200ec00d0496000c20184752fea0014003931b01d21ea4248931313ca036c231803c80371fcc56a849101d10026001824b08ea129c21797f1000a004c003800d0022057c98d985722a2018402e800702e6006c083810d01ce038429c879d0011006e0038463061228643f7896b012a031c069879d14a1004e002800d019d00460068011000e001406e40118006092c00886df018a018c009800308be0842009c003000e1ab44b2804b00722724336817900690046003800312ca012c008801314d60014093401380225fcc0068007023a000c4b2804b0496117c00c88a7000a5fc402e804d018e071c09283090f460b344e3803d00e6032c000400d80360034001987300250036006800500b9006e002800d08860172009c0030dc65fcc2df83fd014611341c28025001e01bc04380d70ae1003600280130062000c00697d9003e006c23980070d7622ec030803d02ae604c2e1807f0039006ebec800700621aec00d802300c200f42e18845022a4cd400040238036000cbfa97d900461f9a00ec0d3108a0072011c00700621aec030803d0046170c02588450f52175427b8000804700a404a401bafb200c4003801b0c12012c04a806d00c1006e001800b8fce000cbfa888b0ba2174c238840500362a24bf68295053a002a00fd7d9000e00c400ac46500c1004e001800d000e064412580052636004c22f84a90806285cbfa80150046056400f804b0d3e1504248805115e5007e00f800700530184429803c8047092c00186d900c60314202401f800e041c2318138802b06441258a17000612a498d800704565fbc00a80eb009602ec04a8003000e1f04298936913424cfc4f3806101924a7469c80d3003b615c0004013849606440018007002611e411597ef0952012c00a80bb17b604540ac81c10a620362009d31b0496) (ReplayFast.packedGroup 4 0x6800b000e0014001800110fe22f445c8095001e009c01580610f9a56cc06387a1086a00249758479089a12a4010805d07e20dfc00980990daa0644064822b00961a642988895149e288c04e85a30021003e013800f0062000445e800d0016001c002800300560184ad98059018e072c21a844d22861c3c01f91f8801f001c00088b9000a025445e800d0016000c43f931b00560184ad992eb08f2031c22684a9004201741f8837f0026026400780b9017e03248a886f9012d004e1bf82cd0f421a344808a4f144602746e58011b0ae025a007c00303222f6a006c007000a000c00086a7117a025406186b10d72032401885eb03220302005c24b001300c400380050002002402c800d00b90026013800500560002003c007049600c401380030f96001400088bd117200ac030800908be6154063801700160262004c005004e000401588bd0012072c006c44d00dd0026002802700c20004015800312ca012c3cf869914b60b34ad980c6800f0004001896500961e7c34c8005001210bc22684510042225450e9287001a000c254800f000e000c3f3400f800617443f3400d88be022402e8a13018d002600087cb000a003c004800d0ba261548f883fd004e01e445b80ae801b003c0038009001e000c25389650f96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34819 : (runProg 6 (evenMask 217) (s34819,get4 s34819 0) p34819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h106 h112 h116 h120
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34819 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2933 121),Z6975,(R u1 Z9 1)⟩,⟨Z722,Z3823,Z7769,Z722⟩,⟨(R u91 Z1424 91),Z5044,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2157,Z5970,Z2157,Z2157⟩⟩,⟨⟨(R u68 Z174 68),(R u57 (R u53 Z3116 53) 57),Z7137,(R u68 Z174 68)⟩,⟨Z913,Z4186,Z913,Z913⟩,⟨(R u91 Z1591 91),Z5266,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2345,(R Z6226 u116 116),Z2345,Z2345⟩⟩,⟨⟨Z387,Z3425,Z7357,Z387⟩,⟨Z1104,Z4518,Z1104,Z1104⟩,⟨Z1805,Z5541,Z1805,Z1805⟩,⟨(R u64 (R u48 Z2466 48) 64),(R Z6486 u116 116),(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨Z618,Z3637,Z7523,Z618⟩,⟨(R u57 Z1244 57),Z4697,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1969,Z5738,Z1969,Z1969⟩,⟨(R u117 Z2739 117),Z6784,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z2950 57),Z7010,(R u65 Z30 65)⟩,⟨Z742,Z3876,Z7805,Z742⟩,⟨Z1473,Z5086,Z1473,Z1473⟩,⟨Z2215,Z6034,Z2215,Z2215⟩⟩,⟨⟨Z228,Z3211,Z7192,Z228⟩,⟨(R u91 Z961 91),Z4282,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1653 96),Z5304,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u78 Z2384 78),Z6306,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z440,Z3488,Z7407,Z440⟩,⟨Z1126,(R Z4554 u106 106),Z1126,Z1126⟩,⟨(R u4 Z1838 4),Z5572,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6550,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z639,Z3683,Z7567,Z639⟩,⟨Z1299,Z4729,Z1299,Z1299⟩,⟨Z2002,(R Z5762 u106 106),Z2002,Z2002⟩,⟨(R u53 Z2762 53),Z6871,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u57 Z3001 57),Z7044,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u48 Z765 48),Z3967,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u96 Z1530 96),(R Z5149 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2242,Z6090,Z2242,Z2242⟩⟩,⟨⟨Z302,Z3319,Z7248,Z302⟩,⟨(R u68 Z1008 68),(R Z4381 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1720,Z5371,Z1720,Z1720⟩,⟨Z2414,Z6361,Z2414,Z2414⟩⟩,⟨⟨Z526,Z3542,Z7449,Z526⟩,⟨Z1160,Z4590,Z1160,Z1160⟩,⟨(R u117 Z1905 117),(R Z5666 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2618,Z6606,Z2618,Z2618⟩⟩,⟨⟨(R u78 Z690 78),Z3733,Z7662,(R u78 Z690 78)⟩,⟨Z1336,Z4946,Z1336,Z1336⟩,⟨Z2028,Z5802,Z2028,Z2028⟩,⟨(R u53 Z2820 53),Z6910,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u64 Z3058 64),Z7091,(R u4 Z158 4)⟩,⟨Z859,Z4128,Z859,Z859⟩,⟨Z1567,Z5205,Z1567,Z1567⟩,⟨Z2296,Z6158,Z2296,Z2296⟩⟩,⟨⟨(R u4 Z345 4),Z3375,(R Z7290 u116 116),(R u4 Z345 4)⟩,⟨(R u117 Z1065 117),(R Z4476 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1764 u106 106),Z5406,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2446,Z6422,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z564 4),Z3586,Z7479,(R u4 Z564 4)⟩,⟨Z1185,Z4641,Z1185,Z1185⟩,⟨Z1945,Z5699,Z1945,Z1945⟩,⟨Z2680,Z6690,Z2680,Z2680⟩⟩,⟨⟨Z706,Z3782,Z7737,Z706⟩,⟨(R u91 Z1386 91),(R Z5012 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 Z2091 57),Z5837,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u120 (R Z2907 u116 116) 120) u128 128),Z6936,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2937 121),Z6992,(R u1 Z16 1)⟩,⟨Z728,Z3837,Z7776,Z728⟩,⟨(R u91 Z1429 91),Z5049,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2162,Z5986,Z2162,Z2162⟩⟩,⟨⟨(R u1 Z181 1),(R u121 (R u117 Z3142 117) 121),Z7149,(R u1 Z181 1)⟩,⟨Z917,Z4243,Z917,Z917⟩,⟨(R u91 Z1597 91),(R Z5275 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u48 Z2349 48),Z6246,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u1 Z396 1),Z3441,Z7367,(R u1 Z396 1)⟩,⟨Z1113,Z4530,Z1113,Z1113⟩,⟨Z1815,(R Z5548 u106 106),Z1815,Z1815⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6510,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R Z623 u14 14),Z3644,Z7528,(R Z623 u14 14)⟩,⟨(R u121 Z1270 121),Z4704,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1974,Z5744,Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6797,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z2954 57),Z7018,(R u65 Z34 65)⟩,⟨Z746,Z3880,(R Z7813 u116 116),Z746⟩,⟨Z1497,Z5110,Z1497,Z1497⟩,⟨Z2220,Z6050,Z2220,Z2220⟩⟩,⟨⟨(R Z250 u14 14),(R u64 Z3221 64),Z7197,(R Z250 u14 14)⟩,⟨(R u4 Z976 4),Z4294,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5311,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u48 Z2402 48),Z6316,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z462 u14 14),Z3498,Z7428,(R Z462 u14 14)⟩,⟨Z1134,(R Z4566 u106 106),Z1134,Z1134⟩,⟨(R u68 Z1857 68),Z5578,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2573,Z6557,Z2573,Z2573⟩⟩,⟨⟨Z651,Z3707,Z7592,Z651⟩,⟨Z1310,Z4905,Z1310,Z1310⟩,⟨Z2007,(R Z5767 u106 106),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6886,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u57 Z3013 57),Z7068,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u78 Z786 78),(R Z4082 u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1536 78),Z5169,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2248 48),Z6114,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨Z322,Z3331,Z7252,Z322⟩,⟨Z1023,Z4390,Z1023,Z1023⟩,⟨Z1729,(R Z5376 u106 106),Z1729,Z1729⟩,⟨Z2418,Z6374,Z2418,Z2418⟩⟩,⟨⟨(R u91 Z535 91),Z3547,Z7455,(R u91 Z535 91)⟩,⟨Z1166,Z4604,Z1166,Z1166⟩,⟨(R u117 Z1913 117),(R Z5671 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2623,(R Z6622 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z694 78),Z3739,Z7691,(R u78 Z694 78)⟩,⟨Z1340,Z4974,Z1340,Z1340⟩,⟨(R u48 Z2035 48),Z5809,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6915 u116 116),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u64 Z3071 64),Z7108,(R u68 Z162 68)⟩,⟨Z873,(R Z4150 u106 106),Z873,Z873⟩,⟨(R (R Z1574 u27 27) u32 32),Z5224,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2316,Z6178,Z2316,Z2316⟩⟩,⟨⟨(R u4 Z352 4),Z3382,Z7299,(R u4 Z352 4)⟩,⟨Z1076,Z4493,Z1076,Z1076⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨(R Z2450 u112 112),Z6438,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z580 68),Z3593,(R Z7486 u116 116),(R u68 Z580 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4646,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z1949,Z5706,Z1949,Z1949⟩,⟨(R Z2692 u56 56),Z6716,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z710,Z3789,Z7743,Z710⟩,⟨(R u91 Z1390 91),(R Z5019 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2102 57),Z5860,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u120 (R Z2911 u116 116) 120) u128 128),Z6941,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2942 121),Z6997,(R u65 Z22 65)⟩,⟨Z733,Z3854,Z7784,Z733⟩,⟨(R u96 Z1438 96),Z5056,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2195,Z5998,Z2195,Z2195⟩⟩,⟨⟨(R u65 Z207 65),(R u64 Z3173 64),Z7177,(R u65 Z207 65)⟩,⟨(R Z942 u27 27),Z4248,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1635 96),Z5284,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2354,Z6262,Z2354,Z2354⟩⟩,⟨⟨(R u65 Z421 65),Z3464,Z7385,(R u65 Z421 65)⟩,⟨Z1117,Z4544,Z1117,Z1117⟩,⟨(R u4 Z1825 4),Z5554,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6533,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u78 Z629 78),Z3651,Z7540,(R u78 Z629 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4721,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1978,Z5751,Z1978,Z1978⟩,⟨(R u117 Z2748 117),Z6823,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 Z2974 121),Z7028,(R u4 (R u1 Z38 1) 4)⟩,⟨Z751,Z3884,Z7827,Z751⟩,⟨Z1505,(R Z5128 u106 106),Z1505,Z1505⟩,⟨Z2224,Z6062,Z2224,Z2224⟩⟩,⟨⟨(R u78 Z263 78),(R Z3260 u128 128),Z7205,(R u78 Z263 78)⟩,⟨(R u4 Z984 4),Z4306,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),Z5337,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2406 48),Z6330,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z490 u106 106),Z3505,Z7435,(R Z490 u106 106)⟩,⟨Z1146,(R Z4581 u106 106),Z1146,Z1146⟩,⟨(R u53 Z1874 53),Z5585,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2584,Z6570,Z2584,Z2584⟩⟩,⟨⟨(R u78 Z682 78),Z3713,Z7627,(R u78 Z682 78)⟩,⟨Z1317,Z4934,Z1317,Z1317⟩,⟨Z2016,(R Z5780 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2786 117),Z6898,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u121 (R u91 Z3029 91) 121),Z7077,(R u4 Z145 4)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4092,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5181,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2278,Z6129,Z2278,Z2278⟩⟩,⟨⟨Z330,Z3351,Z7260,Z330⟩,⟨(R u53 Z1041 53),Z4410,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1738,Z5382,Z1738,Z1738⟩,⟨Z2438,Z6390,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z548 4),Z3566,(R Z7459 u116 116),(R u4 Z548 4)⟩,⟨Z1176,Z4614,Z1176,Z1176⟩,⟨Z1928,Z5681,Z1928,Z1928⟩,⟨Z2658,(R Z6646 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z698 78),Z3759,(R Z7695 u116 116),(R u78 Z698 78)⟩,⟨(R u91 Z1373 91),(R Z4992 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u120 Z2062 120),Z5816,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2844 117),Z6924,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3094,Z7123,(R u68 Z166 68)⟩,⟨Z885,Z4166,Z885,Z885⟩,⟨(R u96 Z1583 96),Z5229,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2321,Z6194,Z2321,Z2321⟩⟩,⟨⟨(R u68 Z366 68),Z3388,Z7304,(R u68 Z366 68)⟩,⟨Z1088,Z4506,Z1088,Z1088⟩,⟨Z1790,Z5527,Z1790,Z1790⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6454,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u68 Z587 68),Z3599,Z7504,(R u68 Z587 68)⟩,⟨(R u96 Z1213 96),Z4676,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1954,(R Z5716 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2727 53),Z6724,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z714,Z3799,Z7754,Z714⟩,⟨Z1394,Z5026,Z1394,Z1394⟩,⟨(R u121 Z2126 121),Z5867,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),Z6946,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2946,Z7004,(R u65 Z26 65)⟩,⟨Z737,Z3866,(R Z7792 u116 116),Z737⟩,⟨Z1469,Z5072,Z1469,Z1469⟩,⟨Z2207,Z6014,Z2207,Z2207⟩⟩,⟨⟨(R u65 Z214 65),(R Z3206 u128 128),Z7183,(R u65 Z214 65)⟩,⟨(R u91 Z952 91),Z4270,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u96 Z1643 96),Z5298,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),(R Z6286 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u65 Z428 65),Z3471,Z7400,(R u65 Z428 65)⟩,⟨Z1122,Z4549,Z1122,Z1122⟩,⟨(R u4 Z1833 4),Z5561,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6542,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z3675,(R Z7544 u116 116),(R u78 Z634 78)⟩,⟨Z1291,Z4725,Z1291,Z1291⟩,⟨Z1995,(R Z5756 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2758 53),Z6853,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 Z2981 121),Z7037,(R u68 (R u65 Z64 65) 68)⟩,⟨Z755,Z3910,Z7843,Z755⟩,⟨(R (R Z1526 u14 14) u32 32),Z5145,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2238,Z6074,Z2238,Z2238⟩⟩,⟨⟨Z277,(R u64 (R u48 Z3267 48) 64),Z7235,Z277⟩,⟨(R u4 Z990 4),Z4311,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1706,Z5361,Z1706,Z1706⟩,⟨(R u48 Z2410 48),(R Z6342 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z517 u27 27),Z3531,(R Z7442 u116 116),(R Z517 u27 27)⟩,⟨Z1153,(R Z4585 u106 106),Z1153,Z1153⟩,⟨(R u53 Z1885 53),Z5661,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2608 u116 116),Z6588,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u78 Z686 78),Z3719,Z7644,(R u78 Z686 78)⟩,⟨Z1328,Z4940,Z1328,Z1328⟩,⟨Z2024,(R Z5787 u106 106),Z2024,Z2024⟩,⟨Z2806,Z6906,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u121 Z3039 121),Z7085,(R u4 Z154 4)⟩,⟨(R u65 Z840 65),Z4116,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,Z5186,Z1544,Z1544⟩,⟨(R Z2292 u106 106),Z6142,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u4 Z335 4),Z3357,Z7267,(R u4 Z335 4)⟩,⟨(R u117 Z1058 117),Z4416,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1760 u106 106),Z5395,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2442,Z6409,Z2442,Z2442⟩⟩,⟨⟨(R u4 Z557 4),Z3581,(R Z7472 u116 116),(R u4 Z557 4)⟩,⟨Z1180,Z4626,Z1180,Z1180⟩,⟨Z1935,Z5686,Z1935,Z1935⟩,⟨Z2665,Z6674,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z702 78),Z3775,Z7720,(R u78 Z702 78)⟩,⟨(R u91 Z1377 91),Z5003,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2078 u112 112),Z5827,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2848 117),Z6929,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3102 u116 116),Z7131,(R u68 Z170 68)⟩,⟨Z899,Z4182,Z899,Z899⟩,⟨(R u96 Z1587 96),Z5255,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2330,Z6210,Z2330,Z2330⟩⟩,⟨⟨(R u68 Z373 68),Z3418,Z7329,(R u68 Z373 68)⟩,⟨Z1099,Z4510,Z1099,Z1099⟩,⟨Z1797,Z5536,Z1797,Z1797⟩,⟨(R u48 Z2461 48),Z6470,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z599,Z3621,Z7516,Z599⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4686,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z1963,Z5724,Z1963,Z1963⟩,⟨(R u53 Z2735 53),Z6761,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z718,Z3805,Z7760,Z718⟩,⟨(R Z1418 u27 27),Z5033,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2147,Z5954,Z2147,Z2147⟩,⟨(R u57 Z2929 57),Z6956,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2934 121),Z6977,(R u1 Z12 1)⟩,⟨Z723,Z3830,Z7771,Z723⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5045,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2158,Z5974,Z2158,Z2158⟩⟩,⟨⟨Z175,(R u57 (R u53 Z3122 53) 57),Z7140,Z175⟩,⟨Z914,Z4188,Z914,Z914⟩,⟨(R u91 Z1592 91),Z5267,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2346,Z6234,Z2346,Z2346⟩⟩,⟨⟨(R u1 Z389 1),Z3427,Z7358,(R u1 Z389 1)⟩,⟨Z1105,Z4520,Z1105,Z1105⟩,⟨Z1808,(R Z5542 u106 106),Z1808,Z1808⟩,⟨(R u48 Z2467 48),Z6493,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z619,Z3639,Z7525,Z619⟩,⟨(R u57 Z1254 57),Z4701,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1971,Z5740,Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z6787,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2951 57),Z7011,(R u65 Z31 65)⟩,⟨Z743,Z3877,Z7809,Z743⟩,⟨Z1487,Z5087,Z1487,Z1487⟩,⟨Z2216,Z6038,Z2216,Z2216⟩⟩,⟨⟨Z238,(R u64 Z3216 64),Z7193,Z238⟩,⟨Z966,Z4289,Z966,Z966⟩,⟨(R (R u96 Z1654 96) u128 128),Z5305,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u78 Z2394 78),Z6309,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z450,Z3489,Z7408,Z450⟩,⟨Z1127,(R Z4556 u106 106),Z1127,Z1127⟩,⟨(R u68 Z1848 68),Z5574,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6552,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z640,Z3684,Z7575,Z640⟩,⟨Z1300,Z4730,Z1300,Z1300⟩,⟨Z2003,(R Z5763 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6878,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u57 Z3002 57),Z7048,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u48 Z767 48),Z4068,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1531,(R Z5154 u106 106),Z1531,Z1531⟩,⟨(R u48 Z2243 48),(R Z6094 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨Z303,Z3321,Z7249,Z303⟩,⟨(R u68 Z1010 68),(R Z4382 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1723,Z5372,Z1723,Z1723⟩,⟨Z2415,Z6362,Z2415,Z2415⟩⟩,⟨⟨(R u91 Z529 91),Z3543,Z7450,(R u91 Z529 91)⟩,⟨Z1161,Z4598,Z1161,Z1161⟩,⟨(R u117 Z1907 117),(R Z5667 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2620,Z6610,Z2620,Z2620⟩⟩,⟨⟨(R u78 Z691 78),Z3735,Z7679,(R u78 Z691 78)⟩,⟨Z1337,Z4949,Z1337,Z1337⟩,⟨Z2029,Z5804,Z2029,Z2029⟩,⟨(R u53 Z2821 53),Z6911,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3061,Z7092,(R u68 Z159 68)⟩,⟨Z864,Z4134,Z864,Z864⟩,⟨Z1568,Z5206,Z1568,Z1568⟩,⟨Z2299,(R Z6162 u116 116),Z2299,Z2299⟩⟩,⟨⟨(R u4 Z346 4),Z3376,Z7296,(R u4 Z346 4)⟩,⟨(R u117 Z1067 117),Z4478,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1765,Z5407,Z1765,Z1765⟩,⟨Z2447,Z6426,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z566 4),Z3587,Z7480,(R u4 Z566 4)⟩,⟨(R Z1203 u32 32),Z4642,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1946,Z5700,Z1946,Z1946⟩,⟨(R Z2689 u56 56),Z6692,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z707,Z3783,Z7738,Z707⟩,⟨(R u91 Z1387 91),(R Z5013 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2093 57),Z5854,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R Z2908 u116 116) 120),Z6937,(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2938 121),Z6994,(R u1 Z18 1)⟩,⟨Z729,Z3839,Z7779,Z729⟩,⟨(R u96 Z1431 96),Z5050,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2189,Z5989,Z2189,Z2189⟩⟩,⟨⟨(R u1 Z186 1),(R u121 (R u117 Z3148 117) 121),(R Z7150 u116 116),(R u1 Z186 1)⟩,⟨(R Z938 u27 27),Z4245,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u91 Z1598 91),(R Z5276 u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u48 Z2350 48),Z6253,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u1 Z398 1),Z3445,Z7372,(R u1 Z398 1)⟩,⟨Z1114,Z4534,Z1114,Z1114⟩,⟨Z1817,(R Z5549 u106 106),Z1817,Z1817⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6514,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u78 Z626 78),Z3645,Z7531,(R u78 Z626 78)⟩,⟨(R u121 Z1271 121),Z4705,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1975,Z5745,Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z6798,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z2955 57),(R Z7020 u116 116),Z35⟩,⟨Z747,Z3881,Z7819,Z747⟩,⟨Z1498,Z5112,Z1498,Z1498⟩,⟨Z2221,Z6054,Z2221,Z2221⟩⟩,⟨⟨Z251,Z3237,Z7198,Z251⟩,⟨(R u4 Z978 4),Z4302,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5312,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2403 48),Z6318,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z466 u14 14),Z3500,Z7429,(R Z466 u14 14)⟩,⟨Z1135,(R Z4569 u106 106),Z1135,Z1135⟩,⟨(R u68 Z1859 68),Z5579,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,Z6558,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z679 78),Z3708,Z7594,(R u78 Z679 78)⟩,⟨Z1311,Z4907,Z1311,Z1311⟩,⟨Z2008,(R Z5776 u106 106),Z2008,Z2008⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6887,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u121 Z3026 121),Z7071,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4086,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1537 96),Z5170,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u48 Z2254 48),Z6118,(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨Z327,Z3337,Z7253,Z327⟩,⟨(R u53 Z1027 53),Z4392,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1734,(R Z5379 u106 106),Z1734,Z1734⟩,⟨Z2419,Z6378,Z2419,Z2419⟩⟩,⟨⟨(R u91 Z538 91),Z3548,Z7456,(R u91 Z538 91)⟩,⟨Z1169,Z4609,Z1169,Z1169⟩,⟨(R u117 Z1914 117),Z5677,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2634,Z6634,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z695 78),Z3741,Z7692,(R u78 Z695 78)⟩,⟨(R u91 Z1368 91),Z4976,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2057,Z5810,Z2057,Z2057⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6917,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3072,Z7118,(R u68 Z163 68)⟩,⟨Z875,Z4154,Z875,Z875⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5225 u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2318,Z6182,Z2318,Z2318⟩⟩,⟨⟨(R u4 Z353 4),Z3384,Z7301,(R u4 Z353 4)⟩,⟨Z1079,Z4496,Z1079,Z1079⟩,⟨Z1787,Z5415,Z1787,Z1787⟩,⟨(R Z2451 u112 112),(R Z6442 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z581 68),Z3594,(R Z7499 u116 116),(R u68 Z581 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z4648,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z1950,Z5707,Z1950,Z1950⟩,⟨(R u53 Z2724 53),Z6717,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z711,Z3793,Z7744,Z711⟩,⟨(R u91 Z1391 91),(R Z5020 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2121 121),Z5861,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z6942,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2943 121),Z6998,(R u65 Z23 65)⟩,⟨Z734,Z3859,Z7787,Z734⟩,⟨(R u96 Z1439 96),(R Z5063 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2196,Z6002,Z2196,Z2196⟩⟩,⟨⟨(R u65 Z208 65),(R u64 Z3174 64),Z7179,(R u65 Z208 65)⟩,⟨(R u91 Z945 91),Z4250,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u96 Z1637 96),Z5289,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2356,Z6266,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z422 65),Z3465,Z7388,(R u65 Z422 65)⟩,⟨Z1118,Z4546,Z1118,Z1118⟩,⟨(R u4 Z1827 4),Z5556,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2476 48),Z6537,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u78 Z631 78),Z3671,Z7541,(R u78 Z631 78)⟩,⟨(R u121 Z1279 121),Z4722,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1982,Z5752,Z1982,Z1982⟩,⟨(R u117 Z2751 117),Z6826,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 Z2976 121),Z7031,(R u4 (R u1 Z39 1) 4)⟩,⟨Z752,Z3885,Z7833,Z752⟩,⟨Z1507,Z5135,Z1507,Z1507⟩,⟨Z2233,Z6066,Z2233,Z2233⟩⟩,⟨⟨(R u78 Z268 78),(R Z3261 u128 128),Z7207,(R u78 Z268 78)⟩,⟨(R u4 Z986 4),Z4308,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1692 65),Z5338,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2407 48),Z6333,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z493,Z3506,Z7436,Z493⟩,⟨Z1147,(R Z4582 u106 106),Z1147,Z1147⟩,⟨(R u53 Z1877 53),Z5586,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2585,Z6580,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z683 78),Z3715,Z7633,(R u78 Z683 78)⟩,⟨Z1319,Z4935,Z1319,Z1319⟩,⟨Z2018,(R Z5781 u106 106),Z2018,Z2018⟩,⟨(R u117 Z2787 117),Z6901,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u121 Z3036 121),Z7078,(R u4 Z149 4)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4098,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1541 96),Z5182,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6130,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨Z332,Z3352,Z7261,Z332⟩,⟨(R u53 Z1043 53),Z4412,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1741,Z5387,Z1741,Z1741⟩,⟨Z2439,(R Z6394 u116 116),Z2439,Z2439⟩⟩,⟨⟨(R u4 Z551 4),Z3568,Z7461,(R u4 Z551 4)⟩,⟨Z1177,Z4616,Z1177,Z1177⟩,⟨Z1929,Z5682,Z1929,Z1929⟩,⟨(R Z2660 u116 116),Z6654,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z699 78),Z3761,Z7702,(R u78 Z699 78)⟩,⟨(R u91 Z1374 91),Z4999,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u120 Z2066 120),Z5823,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u117 Z2845 117),Z6926,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3099 u116 116) u128 128),Z7124,(R u68 Z167 68)⟩,⟨Z887,Z4169,Z887,Z887⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5232,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2322,Z6200,Z2322,Z2322⟩⟩,⟨⟨(R u68 Z367 68),Z3412,(R Z7305 u116 116),(R u68 Z367 68)⟩,⟨Z1090,Z4507,Z1090,Z1090⟩,⟨Z1791,Z5529,Z1791,Z1791⟩,⟨(R u48 Z2458 48),Z6458,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u68 Z589 68),Z3611,Z7509,(R u68 Z589 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4682,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z1957,Z5717,Z1957,Z1957⟩,⟨(R u53 Z2728 53),Z6728,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z715,Z3800,Z7756,Z715⟩,⟨(R (R Z1415 u27 27) u32 32),Z5027,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u121 Z2128 121),Z5868,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),Z6948,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2947 57),Z7005,(R u65 Z27 65)⟩,⟨Z738,Z3868,Z7799,Z738⟩,⟨Z1470,Z5076,Z1470,Z1470⟩,⟨Z2210,Z6018,Z2210,Z2210⟩⟩,⟨⟨(R u65 Z218 65),(R Z3207 u128 128),Z7184,(R u65 Z218 65)⟩,⟨(R u91 Z954 91),(R Z4274 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u96 Z1644 96),Z5300,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2365,Z6294,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z430 65),Z3472,Z7401,(R u65 Z430 65)⟩,⟨Z1123,Z4550,Z1123,Z1123⟩,⟨(R u4 Z1834 4),Z5563,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6545,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z3677,Z7557,(R u78 Z635 78)⟩,⟨Z1293,Z4726,Z1293,Z1293⟩,⟨Z1998,(R Z5758 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2759 53),Z6858,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z2998 u106 106),Z7038,(R u68 (R u65 Z65 65) 68)⟩,⟨Z756,Z3927,(R Z7846 u116 116),Z756⟩,⟨(R u96 Z1527 96),Z5146,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2239,Z6078,Z2239,Z2239⟩⟩,⟨⟨Z281,(R u64 (R u48 Z3270 48) 64),Z7238,Z281⟩,⟨(R u68 Z999 68),Z4312,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,Z5362,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6350,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z518 u27 27),Z3534,Z7444,(R Z518 u27 27)⟩,⟨Z1155,(R Z4586 u106 106),Z1155,Z1155⟩,⟨(R u53 Z1891 53),Z5662,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2609 u116 116),Z6590,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u78 Z687 78),Z3721,Z7648,(R u78 Z687 78)⟩,⟨Z1330,Z4941,Z1330,Z1330⟩,⟨Z2025,(R Z5788 u106 106),Z2025,Z2025⟩,⟨(R u53 Z2817 53),Z6907,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u121 (R u91 Z3040 91) 121),Z7086,(R u4 Z155 4)⟩,⟨(R u65 Z843 65),Z4118,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1545 78),Z5190,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2293 u112 112),Z6146,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3359,Z7283,(R u4 Z339 4)⟩,⟨(R u117 Z1059 117),Z4418,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1761,Z5396,Z1761,Z1761⟩,⟨Z2443,Z6410,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z560 4),Z3582,Z7474,(R u4 Z560 4)⟩,⟨Z1181,Z4629,Z1181,Z1181⟩,⟨Z1937,Z5695,Z1937,Z1937⟩,⟨Z2668,Z6677,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z703 78),Z3776,Z7727,(R u78 Z703 78)⟩,⟨(R u91 Z1379 91),Z5004,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u120 Z2895 120),Z6932,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3103 u116 116) u128 128),Z7132,(R u68 Z171 68)⟩,⟨Z903,Z4183,Z903,Z903⟩,⟨(R u96 Z1588 96),Z5256,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2334,Z6214,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z377 68),Z3420,Z7340,(R u68 Z377 68)⟩,⟨Z1100,Z4511,Z1100,Z1100⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6474,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z612,Z3632,Z7518,Z612⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4688,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z1965,Z5729,Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z6776,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z719,Z3806,(R Z7761 u116 116),Z719⟩,⟨(R (R Z1419 u27 27) u32 32),Z5034,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2149,Z5958,Z2149,Z2149⟩,⟨(R u121 Z2930 121),(R Z6957 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z2935 121),Z6979,(R u1 Z13 1)⟩,⟨Z724,Z3833,Z7772,Z724⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5046,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2159,Z5978,Z2159,Z2159⟩⟩,⟨⟨(R u1 Z176 1),(R u57 (R u53 Z3123 53) 57),Z7141,(R u1 Z176 1)⟩,⟨Z915,(R Z4215 u106 106),Z915,Z915⟩,⟨Z1593,(R Z5271 u106 106),Z1593,Z1593⟩,⟨Z2347,Z6238,Z2347,Z2347⟩⟩,⟨⟨(R u1 Z392 1),Z3428,Z7359,(R u1 Z392 1)⟩,⟨Z1108,Z4522,Z1108,Z1108⟩,⟨Z1813,(R Z5545 u106 106),Z1813,Z1813⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6494,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R Z621 u14 14),Z3641,Z7526,(R Z621 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4702,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1972,Z5741,Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z6789,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2952 57),(R Z7014 u116 116),(R u65 Z32 65)⟩,⟨Z744,Z3878,(R Z7810 u116 116),Z744⟩,⟨Z1495,(R Z5105 u106 106),Z1495,Z1495⟩,⟨Z2217,Z6042,Z2217,Z2217⟩⟩,⟨⟨Z244,(R u64 Z3217 64),Z7194,Z244⟩,⟨Z970,Z4290,Z970,Z970⟩,⟨(R (R u96 Z1655 96) u128 128),Z5306,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6310,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨Z456,Z3493,(R Z7409 u116 116),Z456⟩,⟨Z1128,(R Z4558 u106 106),Z1128,Z1128⟩,⟨(R u68 Z1851 68),Z5575,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6553,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z641,Z3686,(R Z7576 u116 116),Z641⟩,⟨Z1302,Z4731,Z1302,Z1302⟩,⟨Z2004,(R Z5765 u106 106),Z2004,Z2004⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6884,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u57 Z3010 57),Z7053,(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z779 u14 14) u32 32),Z4078,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u78 Z1532 78),(R Z5155 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2245,Z6102,Z2245,Z2245⟩⟩,⟨⟨Z316,Z3323,Z7250,Z316⟩,⟨(R u68 Z1013 68),(R Z4384 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1724,(R Z5373 u106 106),Z1724,Z1724⟩,⟨Z2416,Z6366,Z2416,Z2416⟩⟩,⟨⟨(R u91 Z531 91),Z3545,Z7453,(R u91 Z531 91)⟩,⟨Z1163,Z4600,Z1163,Z1163⟩,⟨(R u117 Z1909 117),(R Z5669 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2621,Z6614,Z2621,Z2621⟩⟩,⟨⟨(R u78 Z692 78),Z3737,Z7688,(R u78 Z692 78)⟩,⟨Z1338,Z4950,Z1338,Z1338⟩,⟨Z2030,Z5805,Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z6913,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u64 Z3069 64),(R Z7093 u116 116),(R u68 Z160 68)⟩,⟨Z869,Z4142,Z869,Z869⟩,⟨Z1569,Z5207,Z1569,Z1569⟩,⟨Z2308,Z6170,Z2308,Z2308⟩⟩,⟨⟨(R u4 Z347 4),Z3378,Z7297,(R u4 Z347 4)⟩,⟨(R u117 Z1069 117),Z4480,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1771,Z5409,Z1771,Z1771⟩,⟨(R Z2448 u112 112),Z6430,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u68 Z574 68),Z3589,Z7483,(R u68 Z574 68)⟩,⟨(R Z1205 u56 56),Z4643,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1947,Z5701,Z1947,Z1947⟩,⟨Z2690,(R Z6694 u116 116),Z2690,Z2690⟩⟩,⟨⟨Z708,Z3784,(R Z7739 u116 116),Z708⟩,⟨(R u91 Z1388 91),(R Z5015 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2095 57),Z5855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6938,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2939 121),Z6995,(R u65 Z20 65)⟩,⟨Z731,Z3840,Z7782,Z731⟩,⟨(R u96 Z1432 96),Z5054,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2190,Z5990,Z2190,Z2190⟩⟩,⟨⟨(R u65 Z202 65),(R u121 (R u117 Z3149 117) 121),Z7160,(R u65 Z202 65)⟩,⟨Z940,Z4246,Z940,Z940⟩,⟨Z1599,Z5282,Z1599,Z1599⟩,⟨(R u48 Z2351 48),Z6258,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u65 Z415 65),Z3446,Z7373,(R u65 Z415 65)⟩,⟨Z1115,Z4536,Z1115,Z1115⟩,⟨Z1818,(R Z5550 u106 106),Z1818,Z1818⟩,⟨(R u48 Z2472 48),Z6518,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u78 Z627 78),Z3647,Z7535,(R u78 Z627 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4706,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1976,Z5746,Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z6803,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z2956 57),Z7023,(R u4 (R u1 Z36 1) 4)⟩,⟨Z748,Z3882,Z7823,Z748⟩,⟨Z1499,Z5113,Z1499,Z1499⟩,⟨Z2222,Z6058,Z2222,Z2222⟩⟩,⟨⟨(R Z254 u14 14),(R Z3258 u128 128),Z7199,(R Z254 u14 14)⟩,⟨(R u4 Z980 4),Z4304,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),(R Z5330 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2404 48),Z6322,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u78 Z472 78),Z3501,Z7430,(R u78 Z472 78)⟩,⟨Z1137,(R Z4578 u106 106),Z1137,Z1137⟩,⟨(R u68 Z1862 68),Z5580,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2581,(R Z6561 u116 116),Z2581,Z2581⟩⟩,⟨⟨(R u78 Z680 78),Z3710,Z7602,(R u78 Z680 78)⟩,⟨Z1312,Z4919,Z1312,Z1312⟩,⟨Z2010,(R Z5777 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z6890,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u121 Z3027 121),Z7072,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z790 96),Z4088,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5171,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2266,Z6122,Z2266,Z2266⟩⟩,⟨⟨Z328,Z3339,Z7254,Z328⟩,⟨(R u53 Z1032 53),Z4398,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1735,(R Z5380 u106 106),Z1735,Z1735⟩,⟨Z2420,Z6382,Z2420,Z2420⟩⟩,⟨⟨Z541,Z3550,Z7457,Z541⟩,⟨Z1172,Z4610,Z1172,Z1172⟩,⟨(R u117 Z1917 117),Z5678,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2635,Z6638,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z696 78),Z3756,Z7693,(R u78 Z696 78)⟩,⟨(R u91 Z1370 91),Z4977,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u120 Z2059 120),Z5814,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6921,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3076,Z7119,(R u68 Z164 68)⟩,⟨Z879,Z4158,Z879,Z879⟩,⟨(R u96 Z1581 96),Z5226,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2319,Z6186,Z2319,Z2319⟩⟩,⟨⟨(R u68 Z361 68),Z3385,Z7302,(R u68 Z361 68)⟩,⟨Z1082,Z4502,Z1082,Z1082⟩,⟨Z1788,Z5416,Z1788,Z1788⟩,⟨(R Z2452 u112 112),Z6450,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z583 68),Z3595,Z7501,(R u68 Z583 68)⟩,⟨(R u96 Z1210 96),Z4673,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1951,(R Z5714 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2725 53),Z6719,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z712,Z3795,Z7745,Z712⟩,⟨(R u91 Z1392 91),Z5021,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2123 121),Z5862,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z6943,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z2944 121),Z7002,(R u65 Z24 65)⟩,⟨Z735,Z3861,Z7788,Z735⟩,⟨Z1447,Z5070,Z1447,Z1447⟩,⟨Z2198,Z6006,Z2198,Z2198⟩⟩,⟨⟨(R u65 Z212 65),Z3183,Z7180,(R u65 Z212 65)⟩,⟨(R u91 Z948 91),Z4252,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 Z1638 96),Z5290,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u48 Z2359 48),Z6278,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u65 Z424 65),Z3469,Z7389,(R u65 Z424 65)⟩,⟨Z1119,Z4547,Z1119,Z1119⟩,⟨(R u4 Z1828 4),Z5557,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2507,Z6538,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z632 78),Z3672,Z7542,(R u78 Z632 78)⟩,⟨(R u121 Z1280 121),Z4723,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1984,(R Z5753 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2752 117),Z6844,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z2977 121),(R Z7032 u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨Z753,Z3886,Z7834,Z753⟩,⟨Z1509,Z5136,Z1509,Z1509⟩,⟨Z2236,Z6068,Z2236,Z2236⟩⟩,⟨⟨(R u78 Z269 78),Z3263,Z7211,(R u78 Z269 78)⟩,⟨(R u4 Z987 4),Z4309,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),Z5339,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2408 48),Z6334,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z514 u27 27),Z3527,Z7439,(R Z514 u27 27)⟩,⟨Z1151,(R Z4583 u106 106),Z1151,Z1151⟩,⟨(R u53 Z1879 53),Z5657,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2606,Z6582,Z2606,Z2606⟩⟩,⟨⟨(R u78 Z684 78),Z3716,Z7634,(R u78 Z684 78)⟩,⟨Z1320,Z4936,Z1320,Z1320⟩,⟨Z2021,(R Z5782 u106 106),Z2021,Z2021⟩,⟨(R u117 Z2788 117),Z6902,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u121 Z3037 121),Z7079,(R u4 Z152 4)⟩,⟨(R u1 Z814 1),Z4112,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5184,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6134,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨Z333,Z3353,Z7262,Z333⟩,⟨(R u117 Z1053 117),Z4413,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1744,Z5389,Z1744,Z1744⟩,⟨Z2440,Z6402,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z554 4),Z3569,Z7464,(R u4 Z554 4)⟩,⟨Z1178,Z4618,Z1178,Z1178⟩,⟨Z1931,Z5684,Z1931,Z1931⟩,⟨(R Z2661 u116 116),Z6658,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z700 78),Z3762,Z7706,(R u78 Z700 78)⟩,⟨(R u91 Z1375 91),Z5000,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u120 Z2068 120),Z5825,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2846 117),Z6927,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3100 u116 116) u128 128),Z7128,(R u68 Z168 68)⟩,⟨Z888,Z4178,Z888,Z888⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5233,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2323,Z6202,Z2323,Z2323⟩⟩,⟨⟨(R u68 Z371 68),Z3413,Z7312,(R u68 Z371 68)⟩,⟨Z1093,Z4508,Z1093,Z1093⟩,⟨Z1792,Z5530,Z1792,Z1792⟩,⟨(R u48 Z2459 48),Z6462,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u68 Z590 68),Z3613,(R Z7510 u116 116),(R u68 Z590 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4684,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z1961,Z5719,Z1961,Z1961⟩,⟨(R u53 Z2729 53),Z6738,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z716,Z3801,(R Z7757 u116 116),Z716⟩,⟨(R (R Z1416 u27 27) u32 32),Z5028,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R Z2131 u106 106),Z5872,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2926 57),Z6951,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u57 Z2948 57),Z7006,(R u65 Z28 65)⟩,⟨Z739,Z3873,Z7803,Z739⟩,⟨Z1471,(R Z5078 u106 106),Z1471,Z1471⟩,⟨Z2212,(R Z6022 u116 116),Z2212,Z2212⟩⟩,⟨⟨(R u65 Z219 65),(R Z3208 u128 128),Z7185,(R u65 Z219 65)⟩,⟨Z956,(R Z4276 u106 106),Z956,Z956⟩,⟨(R u96 Z1646 96),Z5301,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2382,Z6298,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z431 65),Z3477,Z7402,(R u65 Z431 65)⟩,⟨Z1124,Z4551,Z1124,Z1124⟩,⟨(R u4 Z1836 4),Z5564,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6546,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z637,Z3680,(R Z7559 u116 116),Z637⟩,⟨Z1294,Z4727,Z1294,Z1294⟩,⟨Z1999,(R Z5759 u106 106),Z1999,Z1999⟩,⟨(R u53 Z2760 53),Z6859,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨Z88,Z2999,Z7042,Z88⟩,⟨Z757,Z3963,(R Z7849 u116 116),Z757⟩,⟨(R u96 Z1528 96),Z5147,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2240,Z6082,Z2240,Z2240⟩⟩,⟨⟨Z289,(R u64 (R u48 Z3276 48) 64),Z7244,Z289⟩,⟨(R u68 Z1002 68),Z4376,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1717,Z5367,Z1717,Z1717⟩,⟨Z2412,Z6354,Z2412,Z2412⟩⟩,⟨⟨(R Z519 u27 27),Z3538,Z7447,(R Z519 u27 27)⟩,⟨Z1156,(R Z4587 u106 106),Z1156,Z1156⟩,⟨(R u117 Z1900 117),(R Z5663 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2611,(R Z6594 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u78 Z688 78),Z3722,Z7649,(R u78 Z688 78)⟩,⟨Z1331,(R Z4942 u106 106),Z1331,Z1331⟩,⟨Z2026,Z5794,Z2026,Z2026⟩,⟨(R u53 Z2818 53),Z6908,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u121 (R u91 Z3041 91) 121),Z7087,(R u4 Z156 4)⟩,⟨(R u65 Z845 65),Z4120,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1546 78),Z5191,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6150,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3372,Z7287,(R u4 Z340 4)⟩,⟨(R u117 Z1062 117),Z4420,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1762 u106 106),Z5403,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2444,Z6414,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z561 4),Z3583,Z7475,(R u4 Z561 4)⟩,⟨Z1182,Z4638,Z1182,Z1182⟩,⟨Z1939,Z5696,Z1939,Z1939⟩,⟨Z2669,Z6678,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z704 78),Z3778,Z7735,(R u78 Z704 78)⟩,⟨(R u91 Z1381 91),Z5010,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2086 57),Z5835,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2901 120),Z6934,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3104 u116 116) u128 128),Z7133,(R u68 Z172 68)⟩,⟨Z908,Z4184,Z908,Z908⟩,⟨(R u96 Z1589 96),Z5257,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2342,Z6218,Z2342,Z2342⟩⟩,⟨⟨(R u68 Z378 68),Z3422,Z7350,(R u68 Z378 68)⟩,⟨Z1101,Z4512,Z1101,Z1101⟩,⟨Z1802,Z5539,Z1802,Z1802⟩,⟨(R u48 Z2463 48),Z6478,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z614,Z3633,(R Z7520 u116 116),Z614⟩,⟨Z1235,Z4690,Z1235,Z1235⟩,⟨Z1966,Z5730,Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z6779,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z720,Z3808,Z7763,Z720⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5035,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨(R u121 Z2931 121),Z6968,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2936 121),Z6989,(R u1 Z15 1)⟩,⟨Z725,Z3835,Z7773,Z725⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5048,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2161,Z5982,Z2161,Z2161⟩⟩,⟨⟨(R u1 Z180 1),(R u121 (R u117 Z3136 117) 121),Z7142,(R u1 Z180 1)⟩,⟨Z916,Z4242,Z916,Z916⟩,⟨(R u91 Z1596 91),(R Z5274 u106 106),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2348,Z6242,Z2348,Z2348⟩⟩,⟨⟨(R u1 Z395 1),Z3430,Z7365,(R u1 Z395 1)⟩,⟨Z1110,Z4524,Z1110,Z1110⟩,⟨Z1814,(R Z5546 u106 106),Z1814,Z1814⟩,⟨(R u48 Z2469 48),Z6502,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z622 u14 14),Z3642,Z7527,(R Z622 u14 14)⟩,⟨(R u121 Z1268 121),Z4703,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1973,Z5742,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6790,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2953 57),Z7017,(R u65 Z33 65)⟩,⟨Z745,Z3879,Z7812,Z745⟩,⟨Z1496,Z5107,Z1496,Z1496⟩,⟨Z2219,Z6046,Z2219,Z2219⟩⟩,⟨⟨(R Z249 u14 14),(R u64 Z3218 64),Z7196,(R Z249 u14 14)⟩,⟨(R u4 Z973 4),Z4293,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5310,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2401,Z6314,Z2401,Z2401⟩⟩,⟨⟨(R Z461 u14 14),Z3495,Z7425,(R Z461 u14 14)⟩,⟨Z1129,(R Z4560 u106 106),Z1129,Z1129⟩,⟨(R u68 Z1853 68),Z5576,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2560,Z6554,Z2560,Z2560⟩⟩,⟨⟨Z645,Z3688,(R Z7586 u116 116),Z645⟩,⟨Z1305,Z4732,Z1305,Z1305⟩,⟨Z2005,(R Z5766 u106 106),Z2005,Z2005⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6885,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 Z3011 57),Z7065,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u78 Z785 78),Z4080,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1534 78),(R Z5156 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2247 48),Z6110,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨Z321,Z3327,Z7251,Z321⟩,⟨(R Z1018 u116 116),Z4386,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1726,(R Z5374 u106 106),Z1726,Z1726⟩,⟨Z2417,Z6370,Z2417,Z2417⟩⟩,⟨⟨Z532,Z3546,Z7454,Z532⟩,⟨Z1165,Z4602,Z1165,Z1165⟩,⟨(R u117 Z1911 117),(R Z5670 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2622,Z6618,Z2622,Z2622⟩⟩,⟨⟨(R u78 Z693 78),Z3738,Z7690,(R u78 Z693 78)⟩,⟨Z1339,Z4951,Z1339,Z1339⟩,⟨(R u48 Z2032 48),Z5806,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6914,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u64 Z3070 64),Z7107,(R u68 Z161 68)⟩,⟨Z871,Z4146,Z871,Z871⟩,⟨Z1573,Z5223,Z1573,Z1573⟩,⟨Z2310,Z6174,Z2310,Z2310⟩⟩,⟨⟨(R u4 Z351 4),Z3380,Z7298,(R u4 Z351 4)⟩,⟨Z1070,Z4484,Z1070,Z1070⟩,⟨Z1773,Z5410,Z1773,Z1773⟩,⟨(R Z2449 u112 112),Z6434,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u68 Z577 68),Z3591,(R Z7484 u116 116),(R u68 Z577 68)⟩,⟨(R (R Z1206 u32 32) u56 56),Z4644,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z1948,Z5705,Z1948,Z1948⟩,⟨(R Z2691 u56 56),(R Z6702 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z709,Z3787,Z7742,Z709⟩,⟨(R u91 Z1389 91),(R Z5018 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2100 57),Z5856,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u120 (R Z2910 u116 116) 120) u128 128),Z6940,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2941 121),Z6996,(R u65 Z21 65)⟩,⟨Z732,Z3841,Z7783,Z732⟩,⟨(R u96 Z1433 96),Z5055,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2194,Z5994,Z2194,Z2194⟩⟩,⟨⟨(R u65 Z206 65),Z3158,Z7173,(R u65 Z206 65)⟩,⟨(R Z941 u27 27),Z4247,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1634 96),Z5283,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2353,Z6260,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z418 65),Z3462,Z7383,(R u65 Z418 65)⟩,⟨Z1116,Z4542,Z1116,Z1116⟩,⟨(R u4 Z1822 4),Z5551,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 (R u48 Z2473 48) 64),(R Z6526 u116 116),(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u78 Z628 78),Z3649,Z7536,(R u78 Z628 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4708,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z1977,Z5750,Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z6819,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z2973 121),Z7027,(R u4 (R u1 Z37 1) 4)⟩,⟨Z749,Z3883,Z7824,Z749⟩,⟨Z1500,Z5114,Z1500,Z1500⟩,⟨Z2223,Z6061,Z2223,Z2223⟩⟩,⟨⟨(R u78 Z262 78),(R Z3259 u128 128),(R Z7200 u116 116),(R u78 Z262 78)⟩,⟨(R u4 Z982 4),Z4305,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1680,Z5332,Z1680,Z1680⟩,⟨(R u48 Z2405 48),Z6326,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u78 Z478 78),Z3503,Z7434,(R u78 Z478 78)⟩,⟨Z1138,(R Z4580 u106 106),Z1138,Z1138⟩,⟨Z1871,Z5584,Z1871,Z1871⟩,⟨Z2582,(R Z6562 u116 116),Z2582,Z2582⟩⟩,⟨⟨(R u78 Z681 78),Z3712,Z7608,(R u78 Z681 78)⟩,⟨Z1313,Z4920,Z1313,Z1313⟩,⟨Z2012,(R Z5778 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2785 117),Z6892,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u121 Z3028 121),Z7073,(R u4 Z144 4)⟩,⟨(R u96 Z792 96),Z4090,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1539 96),Z5180,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2276,Z6126,Z2276,Z2276⟩⟩,⟨⟨Z329,Z3341,(R Z7255 u116 116),Z329⟩,⟨(R u53 Z1038 53),Z4400,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1736,(R Z5381 u106 106),Z1736,Z1736⟩,⟨Z2421,Z6386,Z2421,Z2421⟩⟩,⟨⟨Z546,Z3563,Z7458,Z546⟩,⟨Z1175,Z4612,Z1175,Z1175⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨Z2639,Z6642,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z697 78),Z3758,Z7694,(R u78 Z697 78)⟩,⟨(R u91 Z1372 91),Z4978,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2060,Z5815,Z2060,Z2060⟩,⟨(R u117 Z2843 117),Z6923,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3088,Z7122,(R u68 Z165 68)⟩,⟨Z882,Z4165,Z882,Z882⟩,⟨(R u96 Z1582 96),Z5227,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2320,Z6193,Z2320,Z2320⟩⟩,⟨⟨(R u68 Z365 68),Z3386,Z7303,(R u68 Z365 68)⟩,⟨Z1087,Z4504,Z1087,Z1087⟩,⟨Z1789,Z5417,Z1789,Z1789⟩,⟨(R u48 Z2456 48),Z6453,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u68 Z586 68),Z3596,Z7502,(R u68 Z586 68)⟩,⟨(R u120 Z1212 120),Z4674,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1952,(R Z5715 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2726 53),Z6721,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z713,Z3797,(R Z7746 u116 116),Z713⟩,⟨(R u91 Z1393 91),Z5023,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2125 121),Z5866,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R Z6944 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2945 121),Z7003,(R u65 Z25 65)⟩,⟨Z736,Z3862,Z7791,Z736⟩,⟨Z1450,Z5071,Z1450,Z1450⟩,⟨Z2206,Z6010,Z2206,Z2206⟩⟩,⟨⟨(R u65 Z213 65),(R Z3205 u128 128),Z7182,(R u65 Z213 65)⟩,⟨Z950,Z4258,Z950,Z950⟩,⟨(R u96 Z1640 96),Z5291,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u48 Z2360 48),Z6282,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u65 Z427 65),Z3470,Z7392,(R u65 Z427 65)⟩,⟨Z1121,Z4548,Z1121,Z1121⟩,⟨(R u4 Z1831 4),Z5558,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6541,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z3674,Z7543,(R u78 Z633 78)⟩,⟨Z1288,Z4724,Z1288,Z1288⟩,⟨Z1986,(R Z5755 u106 106),Z1986,Z1986⟩,⟨Z2753,Z6845,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 Z2979 121),(R Z7034 u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z754,Z3902,Z7837,Z754⟩,⟨Z1518,Z5137,Z1518,Z1518⟩,⟨Z2237,Z6070,Z2237,Z2237⟩⟩,⟨⟨(R u78 Z274 78),(R u64 Z3265 64),Z7212,(R u78 Z274 78)⟩,⟨(R u4 Z989 4),Z4310,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1700 65),Z5360,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2409 48),Z6338,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z515,Z3530,Z7441,Z515⟩,⟨Z1152,(R Z4584 u106 106),Z1152,Z1152⟩,⟨(R u53 Z1881 53),Z5660,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2607 u116 116),Z6586,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u78 Z685 78),Z3718,(R Z7641 u116 116),(R u78 Z685 78)⟩,⟨Z1325,Z4938,Z1325,Z1325⟩,⟨Z2023,(R Z5786 u106 106),Z2023,Z2023⟩,⟨(R u117 Z2789 117),Z6904,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u121 (R u91 Z3038 91) 121),Z7083,(R u4 Z153 4)⟩,⟨Z833,Z4114,Z833,Z833⟩,⟨(R u78 Z1543 78),Z5185,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6138,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨Z334,Z3355,Z7266,Z334⟩,⟨(R u117 Z1056 117),Z4414,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1750,Z5394,Z1750,Z1750⟩,⟨Z2441,Z6406,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z555 4),Z3570,(R Z7466 u116 116),(R u4 Z555 4)⟩,⟨Z1179,Z4620,Z1179,Z1179⟩,⟨Z1933,Z5685,Z1933,Z1933⟩,⟨(R Z2663 u116 116),(R Z6666 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u78 Z701 78),Z3763,(R Z7710 u116 116),(R u78 Z701 78)⟩,⟨(R u91 Z1376 91),Z5001,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u120 Z2072 120),Z5826,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2847 117),Z6928,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3101 u128 128),Z7129,(R u68 Z169 68)⟩,⟨Z892,Z4181,Z892,Z892⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5234,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2325,Z6206,Z2325,Z2325⟩⟩,⟨⟨(R u68 Z372 68),Z3417,Z7317,(R u68 Z372 68)⟩,⟨Z1098,Z4509,Z1098,Z1098⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6466,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u68 Z592 68),Z3620,Z7513,(R u68 Z592 68)⟩,⟨(R u120 Z1224 120),Z4685,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1962,Z5723,Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z6744,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z717,Z3803,Z7759,Z717⟩,⟨(R (R Z1417 u27 27) u32 32),Z5030,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2143,Z5914,Z2143,Z2143⟩,⟨(R u57 Z2928 57),Z6952,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u57 Z2949 57),Z7009,(R u65 Z29 65)⟩,⟨Z740,Z3875,Z7804,Z740⟩,⟨Z1472,Z5080,Z1472,Z1472⟩,⟨Z2213,Z6030,Z2213,Z2213⟩⟩,⟨⟨Z225,Z3209,Z7191,Z225⟩,⟨(R u91 Z958 91),Z4278,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1649 96),Z5302,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u78 Z2383 78),Z6302,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z436,Z3483,Z7403,Z436⟩,⟨Z1125,Z4552,Z1125,Z1125⟩,⟨(R u4 Z1837 4),Z5565,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6549,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z638,Z3682,Z7561,Z638⟩,⟨Z1296,Z4728,Z1296,Z1296⟩,⟨Z2001,(R Z5760 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2761 53),Z6860,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 Z3000 57),Z7043,(R u4 (R u1 Z89 1) 4)⟩,⟨Z758,Z3966,Z758,Z758⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5148 u106 106),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2241,Z6086,Z2241,Z2241⟩⟩,⟨⟨Z301,Z3317,Z7245,Z301⟩,⟨(R u68 Z1004 68),Z4380,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1718,Z5370,Z1718,Z1718⟩,⟨Z2413,Z6358,Z2413,Z2413⟩⟩,⟨⟨(R u91 Z525 91),Z3540,Z7448,(R u91 Z525 91)⟩,⟨Z1158,(R Z4588 u106 106),Z1158,Z1158⟩,⟨(R u117 Z1903 117),(R Z5664 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,Z6602,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z689 78),Z3726,Z7657,(R u78 Z689 78)⟩,⟨Z1335,Z4943,Z1335,Z1335⟩,⟨Z2027,Z5795,Z2027,Z2027⟩,⟨(R u53 Z2819 53),Z6909,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3052,Z7089,(R u4 Z157 4)⟩,⟨(R u65 Z849 65),Z4126,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨Z2295,Z6154,Z2295,Z2295⟩⟩,⟨⟨(R u4 Z341 4),Z3373,(R Z7288 u116 116),(R u4 Z341 4)⟩,⟨(R u117 Z1064 117),Z4472,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1763 u106 106),Z5405,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2445,Z6418,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z563 4),Z3585,Z7476,(R u4 Z563 4)⟩,⟨Z1183,Z4640,Z1183,Z1183⟩,⟨Z1942,Z5697,Z1942,Z1942⟩,⟨Z2670,(R Z6682 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z705,Z3780,Z7736,Z705⟩,⟨(R u91 Z1384 91),Z5011,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2089 57),Z5836,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 (R Z2906 u116 116) 120) u128 128),Z6935,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R u57 (R u53 Z3110 53) 57),Z7134,(R u68 Z173 68)⟩,⟨Z911,Z4185,Z911,Z911⟩,⟨(R u91 Z1590 91),Z5262,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2344,Z6222,Z2344,Z2344⟩⟩,⟨⟨(R u68 Z379 68),Z3424,Z7353,(R u68 Z379 68)⟩,⟨Z1103,(R Z4516 u106 106),Z1103,Z1103⟩,⟨Z1803,Z5540,Z1803,Z1803⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6482,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z615,Z3635,Z7522,Z615⟩,⟨(R u57 Z1242 57),Z4692,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1968,Z5731,Z1968,Z1968⟩,⟨(R u117 Z2738 117),Z6781,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z721,Z3809,(R Z7766 u116 116),Z721⟩,⟨(R u91 Z1423 91),Z5042,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2154,Z5966,Z2154,Z2154⟩,⟨(R u121 Z2932 121),Z6972,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34819 ok34819)
