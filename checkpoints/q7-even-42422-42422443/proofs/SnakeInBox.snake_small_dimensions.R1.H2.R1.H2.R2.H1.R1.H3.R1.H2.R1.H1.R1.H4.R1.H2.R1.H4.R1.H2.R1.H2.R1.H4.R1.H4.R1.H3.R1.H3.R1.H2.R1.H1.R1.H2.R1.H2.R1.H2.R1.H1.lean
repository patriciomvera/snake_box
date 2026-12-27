import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s41240 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067199) (lf 1153025970023153712) (lf 155653)) (node (lf 125905424130211) (lf 1135009369739460666) (lf 125905424130211) (lf 125905424130211)) (node (lf 12685107373) (lf 112162668904506) (lf 12685107373) (lf 12685107373)) (node (lf 193520556703776) (lf 15235252284) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 11476787339) (lf 3309873) (lf 11476787339) (lf 11476787339)) (node (lf 11611234443) (lf 125353386082400) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 15301804132) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 6493929531958414721038) (lf 909421) (lf 909421))) (node (node (lf 1482899) (lf 3375461) (lf 1482899) (lf 1482899)) (node (lf 62125695672337) (lf 1134993975838441502) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027648652) (lf 1135024762164019286) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974385) (lf 91269531746326) (lf 1974385) (lf 1974385))) (node (node (lf 12684845197) (lf 1134993976576671774) (lf 12684845197) (lf 12684845197)) (node (lf 105015777091735) (lf 116560312827956) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 1044959918186889238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 96767761055776) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597579) (lf 3514795) (lf 8560145035292481929272) (lf 1597579)) (node (lf 56628540203047) (lf 1106016) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672815) (lf 8855419042361449857082) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644005) (lf 1044959921408114758) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3473723) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 131950456012912) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286983) (lf 8486457149184428113996) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 87970459942926) (lf 1941707) (lf 1941707))) (node (node (lf 100615985488019) (lf 3375473) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961228892078224) (lf 11543707692) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843418129) (lf 9298194966416557129828) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314385) (lf 7674701301061115166742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 34636696838159) (lf 11677319175) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515577) (lf 954862085102796852) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1022421579755667488) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 1153030366995988512) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1630343) (lf 3244303) (lf 118760007204926) (lf 1630343)) (node (lf 8486322024707295297670) (lf 954875280248963148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196298414) (lf 117661971955796) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9076843046387410583718) (lf 140754334580840) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 102265185058846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 9372081008709192351820) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1153024868229808142) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393367) (lf 3449251) (lf 12416393367) (lf 12416393367)) (node (lf 12550824083) (lf 819750797746552878) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022408384273760268) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 6789122479731647971354) (lf 974899) (lf 974899))) (node (node (lf 12819095703) (lf 12080021511) (lf 12819095703) (lf 12819095703)) (node (lf 101717040758936) (lf 7822257256844736544822) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311441764553) (lf 15235055652) (lf 119311441764553) (lf 119311441764553)) (node (lf 13872496542763149099064) (lf 7969840206738331500580) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1253521) (lf 3522851) (lf 1153040265822011472) (lf 1253521)) (node (lf 11879653541) (lf 117654187327495) (lf 11879653541) (lf 11879653541)) (node (lf 55531042086981) (lf 139652339056726) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 8560009903114404757516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940557) (lf 3178841) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221903) (lf 918821193455861790) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 1026937271326900308) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 7010456384819777716246) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550660251) (lf 3441023) (lf 12550660251) (lf 12550660251)) (node (lf 16443154597) (lf 954858786567913518) (lf 16443154597) (lf 16443154597)) (node (lf 1531287650886656082) (lf 1022431474152505358) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2056403) (lf 8560145018799807512602) (lf 2056403) (lf 2056403))) (node (node (lf 11208532131) (lf 1026920779659116598) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 954863184614424630) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020317460381850) (lf 855785090914435128) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224653501) (lf 104464745218086) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 155659) (lf 141304359002353) (lf 108863462883376) (lf 155659)) (node (lf 99517413531813) (lf 13691314252) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971885) (lf 12483035194) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 1022425979815510078) (lf 811043) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 3473717) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 9060679776) (lf 12550758563) (lf 12550758563)) (node (lf 12027736542807803314182) (lf 15436021862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 892971) (lf 82472901722126) (lf 892971) (lf 892971))) (node (node (lf 1745049) (lf 3506533) (lf 1745049) (lf 1745049)) (node (lf 11216124826914660876304) (lf 100067101294636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1958097) (lf 1026940569861783642) (lf 1958097) (lf 1958097)) (node (lf 13577312605488510795824) (lf 7231916392896497319958) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1548429) (lf 837764097751072812) (lf 1548429) (lf 1548429)) (node (lf 105015642841239) (lf 125356405981236) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 1022408385213284378) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547861) (lf 7674674284960909033504) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 873787397950750854) (lf 3227913) (lf 7969930289725995352120) (lf 873787397950750854)) (node (lf 88859811120685952419553286) (lf 15435874309) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 11732696719070564040734) (lf 9298185936127558189114) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9003074085041039229092) (lf 140752723771472) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9961376916589078724614) (lf 3162431) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915728511141) (lf 139647037456504) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028805) (lf 8412697194487219961932) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 1153011674090078222) (lf 1958059) (lf 1958059))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187619) (lf 8412634126500250615852) (lf 3557187619) (lf 3557187619)) (node (lf 12396716473473078722576) (lf 9372081021903331885156) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9445818464107210014928) (lf 1153025968278323222) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 105014166282391) (lf 963865986829303854) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279119913) (lf 9371909858729212428340) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 1022435873407041568) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 118757993938976) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204805) (lf 3227927) (lf 8560181070686570725444) (lf 204805)) (node (lf 3825541159) (lf 1035940073541779532) (lf 3825541159) (lf 3825541159)) (node (lf 9371806279240076607646) (lf 126458065109076) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 66527500755045) (lf 78074720927756) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957263) (lf 3244369) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994343) (lf 112160789856286) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107521091) (lf 8486466160781729382484) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 1153029266276384782) (lf 7315497005) (lf 7315497005))) (node (node (lf 1777817) (lf 3187075) (lf 1777817) (lf 1777817)) (node (lf 31339638579237) (lf 112161863598126) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698586323) (lf 1022431474018287628) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 6789140494130157486106) (lf 679987) (lf 679987))) (node (node (lf 53328528793625) (lf 918833289090400308) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638710399003) (lf 112162400469046) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374647448) (lf 1022418281623388198) (lf 119311374647448) (lf 119311374647448)) (node (lf 1007675) (lf 8560172045895129923620) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646745) (lf 3162407) (lf 17181638744) (lf 1646745)) (node (lf 15637815465) (lf 1035945571099918422) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115943860034904068) (lf 131956025983066) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751488355205353373736) (lf 7969732107153134878732) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 963857188119035934) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124497688531386380) (lf 9372026969911710318676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 1153006177068728342) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627467) (lf 138547525812229) (lf 12550627467) (lf 12550627467)) (node (lf 31339772796951) (lf 1080959576134516782) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 140752723230734) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 8560226083593100328986) (lf 1728691) (lf 1728691))) (node (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (node (lf 9224218816401005428890) (lf 9298122883533751631926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089179) (lf 972878681226281016) (lf 2089179) (lf 2089179)) (node (lf 1153060609606910140) (lf 127554489745446) (lf 1153060609606910140) (lf 1153060609606910140))))) (node (node (node (node (lf 548899) (lf 141304291885296) (lf 1153040263674527792) (lf 548899)) (node (lf 1026915284316102818) (lf 14362001413) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1564735) (lf 12483231802) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747))) (node (node (lf 9887797121270128132100) (lf 3178809) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538393350181) (lf 125352379449351) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430036163) (lf 138554572243056) (lf 14430036163) (lf 14430036163)) (node (lf 909355) (lf 6789095451536813932558) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (node (lf 132503030849681) (lf 112161729380396) (lf 132503030849681) (lf 132503030849681)) (node (lf 1663119) (lf 9372081016405773746266) (lf 1663119) (lf 1663119)) (node (lf 132507192074417) (lf 7010591492808599076886) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18144022454287) (lf 954857688062918700) (lf 18144022454287) (lf 18144022454287)) (node (lf 135802505322647) (lf 138550545711156) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 1022431474957811738) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 103364830920736) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3178765) (lf 127555697705016) (lf 1105927)) (node (lf 100617059360931) (lf 983047) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911243935) (lf 119860458373196) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 1044959922616074328) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3195205) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812916909) (lf 7527055295275178770462) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 8486529206778466173004) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 7010555459613533536270) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 3424627) (lf 2214797335) (lf 2214797335)) (node (lf 12282405043) (lf 9372026947921477763116) (lf 12282405043) (lf 12282405043)) (node (lf 16174948553) (lf 9372081023002843512934) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464106941382832) (lf 8560226081394077073430) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12819112095) (lf 1026916381612605486) (lf 12819112095) (lf 12819112095)) (node (lf 11511308765289750265880) (lf 9298185932829023305780) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287332425) (lf 140754333990944) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577650871) (lf 17181179936) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 335897) (lf 3195163) (lf 17181474884) (lf 335897)) (node (lf 7046766629) (lf 1144026464598868044) (lf 7046766629) (lf 7046766629)) (node (lf 13624713411) (lf 139652204838996) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243881) (lf 82472767504396) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288604689) (lf 3391829) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 10603986974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980291) (lf 981901273442500692) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 118756785979406) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 11363716797751741530148) (lf 11677728814) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134467) (lf 140754333827084) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 7231916395095520575514) (lf 2007267) (lf 2007267))) (node (node (lf 1297089471455674392) (lf 1080962875676033076) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 94905178124558541550665754) (lf 12214599734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1022435873809694758) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 17181212708) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1006739467) (lf 3391789) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 1144031962157006934) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 15301640288) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388489) (lf 7969786150348663422988) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1466515) (lf 3539291) (lf 1466515) (lf 1466515)) (node (lf 8781505959783715651726) (lf 1144001175227203614) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 8486529212276024311894) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974511) (lf 7674566193072293806102) (lf 1974511) (lf 1974511))) (node (node (lf 102815008776331) (lf 10604306462) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772698647) (lf 102266661453876) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368581) (lf 1022407285433204758) (lf 14564368581) (lf 14564368581)) (node (lf 8121131109) (lf 17181130778) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894275619) (lf 954865384644313146) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860085) (lf 8486529194683838267446) (lf 68723570860085) (lf 68723570860085)) (node (lf 1761439) (lf 12349038648) (lf 1761439) (lf 1761439)) (node (lf 14093884496544902529086) (lf 8560118009296671146032) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1153024871048380472) (lf 1335431)) (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (node (lf 34638576082975) (lf 954865383637680186) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 15235317828) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11611021453) (lf 3326265) (lf 11611021453) (lf 11611021453)) (node (lf 90673421238059478307651620) (lf 1080990363466727526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 139654889193596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 6493974567954688507918) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84022336846697872777953286) (lf 3359083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961229026328744) (lf 11543511084) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1712209) (lf 1080990361923141728) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 8560117995003019984918) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636831121423) (lf 94566053412871) (lf 34636831121423) (lf 34636831121423)) (node (lf 9076653869361651925142) (lf 8486421107193269551156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1022407286104293408) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 7674728328156437577760) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 581639) (lf 3293453) (lf 118759872987196) (lf 581639)) (node (lf 6715398561535624495238) (lf 16912539772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833775) (lf 131955086458956) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608413863) (lf 2097251) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671480971) (lf 3211591) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488486564) (lf 100066161770526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 8855473095452583051340) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 7969822180245194080270) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972959257) (lf 3252619) (lf 5972959257) (lf 5972959257)) (node (lf 12550856883) (lf 100067235512366) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823225868432) (lf 1022399588180606988) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958547) (lf 127553416003606) (lf 958547) (lf 958547))) (node (node (lf 10671579279) (lf 1135002772669693998) (lf 10671579279) (lf 10671579279)) (node (lf 833265998702641304) (lf 1080962874669400116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 66526963769369) (lf 1022420480512458788) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 96768029491236) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1187975) (lf 3244321) (lf 1153040265150922822) (lf 1187975)) (node (lf 11342766245) (lf 1035944471588290644) (lf 11342766245) (lf 11342766245)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 6493974566855176880140) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715087) (lf 3359063) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155303) (lf 10604183582) (lf 105015240155303) (lf 105015240155303)) (node (lf 1794251) (lf 1035944469373648980) (lf 1794251) (lf 1794251)) (node (lf 16980484301) (lf 1153049057485979662) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738707987) (lf 3539325) (lf 50031738707987) (lf 50031738707987)) (node (lf 134702859493557) (lf 11677925422) (lf 134702859493557) (lf 134702859493557)) (node (lf 8043744303020015894674) (lf 1022408384407977998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 1153022670011826202) (lf 2023651) (lf 2023651))) (node (node (lf 10805829777) (lf 837769590141796357) (lf 10805829777) (lf 10805829777)) (node (lf 105016045559963) (lf 12214796342) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 1022418282294476848) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756220) (lf 1153018272770555942) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 10403029131) (lf 3408175) (lf 10403029131) (lf 10403029131)) (node (lf 3959775243) (lf 1080983766396960858) (lf 3959775243) (lf 3959775243)) (node (lf 1026932878649893058) (lf 16912449632) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8855486620552901755048) (lf 1153040261258608652) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 9298194927933650157598) (lf 62125695688749) (lf 62125695688749)) (node (lf 936861435992506508) (lf 1035945570093285462) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 6789140491931134230550) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805797005) (lf 1026907585519583262) (lf 10805797005) (lf 10805797005)) (node (lf 93696104730988573316399126) (lf 8043618184630142189620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 1022431474689376278) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 6789194540624220913696) (lf 8389566549) (lf 8389566549))) (node (node (lf 88255274378863047984037892) (lf 1026922978682372154) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1423205656064114732) (lf 9372026953419035902006) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332287299617) (lf 140754334187576) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067255) (lf 103365904662576) (lf 17249067255) (lf 17249067255)))))) (node (node (node (node (node (lf 548869) (lf 17114783935) (lf 7674728336952530599984) (lf 548869)) (node (lf 99517413499043) (lf 1144016568994218042) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 116560715481146) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401054597152) (lf 1044959920737026108) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 13624270987) (lf 3375413) (lf 13624270987) (lf 13624270987)) (node (lf 11745452195) (lf 126452897726560) (lf 11745452195) (lf 11745452195)) (node (lf 56630687899719) (lf 138553766936676) (lf 56630687899719) (lf 56630687899719)) (node (lf 893027) (lf 6789077437138304417806) (lf 893027) (lf 893027))) (node (node (lf 1745043) (lf 3391845) (lf 1745043) (lf 1745043)) (node (lf 11215841098488869093392) (lf 95669054717996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712331) (lf 1144031961552978006) (lf 1712331) (lf 1712331)) (node (lf 62129454063665) (lf 1153012774138593302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1319053) (lf 1144001175831429150) (lf 1319053) (lf 1319053)) (node (lf 135802505339063) (lf 117659824472116) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557713690646) (lf 140752723296278) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980549861) (lf 8560081971703559094304) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1153025970560024632) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 15301640197) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672799) (lf 981886981401952314) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474179749) (lf 1022435876628267088) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 25840603766799) (lf 3506491) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511147) (lf 1135039056553410672) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047028807) (lf 954875279242330188) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 1153009475066789902) (lf 1941675) (lf 1941675))) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 9371981942711529554020) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314353) (lf 7969849206241004863510) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88521357615255) (lf 11678048302) (lf 88521357615255) (lf 88521357615255)) (node (lf 66524279136309) (lf 9298113875234985246772) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 1022424878290599968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 114359947362336) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 204807) (lf 3260687) (lf 1153040264614051902) (lf 204807)) (node (lf 1384489) (lf 963882479503720524) (lf 1384489) (lf 1384489)) (node (lf 1144019321196298398) (lf 119860995244116) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9076870067985174806694) (lf 5903597691702104670220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140973581) (lf 3375437) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 8412553054010376405022) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 8043744303011894837332) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 7969849201842958352398) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877015) (lf 3473785) (lf 14563877015) (lf 14563877015)) (node (lf 6863008549520194945170) (lf 102266258800686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586627) (lf 1022413881831981068) (lf 6107586627) (lf 6107586627)) (node (lf 1007667) (lf 7010483408616565243930) (lf 1007667) (lf 1007667))) (node (node (lf 12819095695) (lf 12080701492) (lf 12819095695) (lf 12819095695)) (node (lf 101716906541208) (lf 7896044233139708969014) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764505) (lf 1044959919126413348) (lf 119311441764505) (lf 119311441764505)) (node (lf 1024123) (lf 103365099356196) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384593) (lf 3178789) (lf 127557308317776) (lf 1384593)) (node (lf 12416524453) (lf 117656804655190) (lf 12416524453) (lf 12416524453)) (node (lf 97926090784102505085681668) (lf 14630518874) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642281) (lf 1153009474932572172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879587985) (lf 3227993) (lf 11879587985) (lf 11879587985)) (node (lf 96218744414351) (lf 7896161313535881281566) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 8855473099850629562452) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 7969687076654419230742) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698143899) (lf 3473791) (lf 14698143899) (lf 14698143899)) (node (lf 9002857885867424759972) (lf 963865985822670894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486623812) (lf 1022435872199081998) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056371) (lf 1153025968546758682) (lf 2056371) (lf 2056371))) (node (node (lf 11476967587) (lf 1035927978913873974) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150620029098) (lf 8412679167994082541622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794263) (lf 1022421581366280248) (lf 1794263) (lf 1794263)) (node (lf 1153060609606975724) (lf 1153025969352065062) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 548875) (lf 141304291885296) (lf 114361021104176) (lf 548875)) (node (lf 125905692598437) (lf 14227767301) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091061) (lf 125356808634426) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 1022431477373730878) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 12550758539) (lf 138547525812320) (lf 12550758539) (lf 12550758539)) (node (lf 98531217821732469624815622) (lf 138553901154406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 1153003977508569102) (lf 909411) (lf 909411))) (node (node (lf 14295670937) (lf 3359079) (lf 14295670937) (lf 14295670937)) (node (lf 97318524526761) (lf 9371765739143089799212) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712271) (lf 9298185953719744233562) (lf 1712271) (lf 1712271)) (node (lf 13577312605488242360368) (lf 7674638250666331865110) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 103364831690892) (lf 11543085061) (lf 103364831690892) (lf 103364831690892)) (node (lf 100617327796375) (lf 126455917625396) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384967) (lf 1022418280818081818) (lf 14564384967) (lf 14564384967)) (node (lf 16443547829) (lf 101165807632416) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 106501) (lf 3260681) (lf 114361557975096) (lf 106501)) (node (lf 100616656707747) (lf 15435874311) (lf 100616656707747) (lf 100616656707747)) (node (lf 105015911309487) (lf 9372026955618059157562) (lf 105015911309487) (lf 105015911309487)) (node (lf 8707908163813707907236) (lf 14496325720) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9961448974183116652550) (lf 3309887) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318390243469) (lf 6420241643651337650206) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973352521) (lf 8486484170782192386124) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 91268994875406) (lf 1859787) (lf 1859787))) (node (node (lf 7896026202252887867526) (lf 3539313) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959873587) (lf 8855355984270085161004) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 9372026979807314968678) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014896) (lf 8560172038198548529174) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805829783) (lf 981880382318559239) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119897) (lf 8486529193584326639668) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348809) (lf 15235022880) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783927) (lf 8560262115688654241824) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 204817) (lf 3277079) (lf 8560226106682844512324) (lf 204817)) (node (lf 7046766631) (lf 1080976069815566412) (lf 7046766631) (lf 7046766631)) (node (lf 4765294659) (lf 131955623329876) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 1152999579327774732) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731789) (lf 3260753) (lf 2214731789) (lf 2214731789)) (node (lf 26941189316623) (lf 116558836432926) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107521035) (lf 963886876543598676) (lf 6107521035) (lf 6107521035)) (node (lf 16175177957) (lf 1153030365788028942) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416458905) (lf 3219847) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286629) (lf 116559910174766) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916739) (lf 1022435872064864268) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 8560027925209495666714) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53328528793617) (lf 981883683873701940) (lf 53328528793617) (lf 53328528793617)) (node (lf 33539064487963) (lf 116560447045686) (lf 33539064487963) (lf 33539064487963)) (node (lf 977398781112287384) (lf 1022424878693253158) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2072827) (lf 114360215797796) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646761) (lf 3227943) (lf 1153049062452035672) (lf 1646761)) (node (lf 15637881001) (lf 1080981567373705302) (lf 15637881001) (lf 15637881001)) (node (lf 117111747289283) (lf 14630715482) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404901) (lf 90169349013516) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 963857189729648670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124496039062568972) (lf 1135023662652391508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 6493974572352735019030) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698111115) (lf 837756401169678366) (lf 14698111115) (lf 14698111115)) (node (lf 34638441930791) (lf 6863008549512073887796) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368595) (lf 140754333843470) (lf 14564368595) (lf 14564368595)) (node (lf 9224480056518695862450) (lf 1153035864151556122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013887651) (lf 12483354682) (lf 12013887651) (lf 12013887651)) (node (lf 9224227823600260169882) (lf 981884782378696758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794207) (lf 1022435875017654328) (lf 1794207) (lf 1794207)) (node (lf 1139548161054703804) (lf 17181229094) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249059056) (lf 127555160834096) (lf 77978150488493595035746308)) (node (lf 1026919682362613922) (lf 14362001415) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 34638576148527) (lf 138550948364346) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 140750239850558) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270329483268) (lf 3211577) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055082509) (lf 125353386246244) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503777987) (lf 139654083887216) (lf 15503777987) (lf 15503777987)) (node (lf 811083) (lf 7010456380421731205134) (lf 811083) (lf 811083))) (node (node (lf 47830836387863) (lf 3260777) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 116559775957036) (lf 132503030833321) (lf 132503030833321)) (node (lf 1630351) (lf 1035953265466703968) (lf 1630351) (lf 1630351)) (node (lf 141303419363537) (lf 7674674279463350894614) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 34636831121435) (lf 94567060471852) (lf 34636831121435) (lf 34636831121435)) (node (lf 135801968320663) (lf 139650057355316) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1022435873004388378) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 104464342564896) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 122887) (lf 3195149) (lf 17181376568) (lf 122887)) (node (lf 127005338427555) (lf 1106040) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866543) (lf 13690994764) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 140751984681048) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10671497359) (lf 3227973) (lf 10671497359) (lf 10671497359)) (node (lf 103915460010125) (lf 8043564129339985739806) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 8855464088253328293964) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 96766553096206) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410071) (lf 3473779) (lf 3825410071) (lf 3825410071)) (node (lf 12550840499) (lf 1144008871808794668) (lf 12550840499) (lf 12550840499)) (node (lf 16174948497) (lf 9372081028500401651824) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 1153035863883120662) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 105014032031895) (lf 1035923580867362862) (lf 105014032031895) (lf 105014032031895)) (node (lf 11511308765289616048152) (lf 9371972909123995729972) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1022408385884373028) (lf 66526963769429) (lf 66526963769429)) (node (lf 1144050110474928310) (lf 1153049058693939232) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 598041) (lf 3244315) (lf 114362497499206) (lf 598041)) (node (lf 3825606697) (lf 963886877550231636) (lf 3825606697) (lf 3825606697)) (node (lf 14161584323) (lf 119861129461846) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 8559964867118130970636) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 3424597) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510375) (lf 125354929586206) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698520779) (lf 981901275053113428) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 1153040261392826382) (lf 16980484325) (lf 16980484325))) (node (node (lf 32437673615379) (lf 3441021) (lf 32437673615379) (lf 32437673615379)) (node (lf 11363716799950764785700) (lf 125356003328046) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430134419) (lf 1022399588314824718) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1153018271965249562) (lf 2007251) (lf 2007251))) (node (node (lf 1297089471455674384) (lf 98964099989511) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 94905178124558541550600218) (lf 125356540198966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547387064394) (lf 15235072038) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2072701) (lf 6789194543922755797030) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1812045835) (lf 3440941) (lf 1812045835) (lf 1812045835)) (node (lf 3959791659) (lf 119855827910746) (lf 3959791659) (lf 3959791659)) (node (lf 125908377215173) (lf 15435874400) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789388457) (lf 96766418878476) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1728659) (lf 3318163) (lf 1728659) (lf 1728659)) (node (lf 8781505959783715618958) (lf 8486529181489698734110) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 8855464093750886432854) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 87970996813846) (lf 16175194287) (lf 16175194287))) (node (node (lf 120409073901723) (lf 918821194462494750) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 7527109350565335220276) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443449557) (lf 1022408384944848918) (lf 16443449557) (lf 16443449557)) (node (lf 8121131093) (lf 1153049058291286042) (lf 8121131093) (lf 8121131093))) (node (node (lf 55528357437477) (lf 963872583899070522) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860077) (lf 1026920778652483638) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114521759) (lf 1044959920468590648) (lf 17114521759) (lf 17114521759)) (node (lf 1720444884832141374) (lf 1153022671488221232) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 7674701319752812838968) (lf 1597575)) (node (lf 56628003282983) (lf 14630838362) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216705583) (lf 8855401027962940342330) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 1022431477910601798) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758505101) (lf 3359035) (lf 13758505101) (lf 13758505101)) (node (lf 90673421184014633310388236) (lf 126452897874022) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 7896161338824648720460) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 6789122473134578204686) (lf 1958125) (lf 1958125))) (node (node (lf 84023517438318590189256710) (lf 3391851) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 125355869110316) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53331750395977) (lf 1135033558256894048) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347153) (lf 1153022669743390742) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 17044242358287) (lf 1135001673158066220) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076626847213796245654) (lf 918833288083767348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 1022408385615937568) (lf 16577650887) (lf 16577650887)) (node (lf 8523800679) (lf 107762877497376) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1171591) (lf 3326221) (lf 17181409340) (lf 1171591)) (node (lf 8486285992611741450374) (lf 17046683653) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833759) (lf 13691191372) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805189808295) (lf 2097379) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11745222795) (lf 3260743) (lf 11745222795) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 7527091324072197799966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 1035940072535146572) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 1153022669206519822) (lf 7584194637) (lf 7584194637))) (node (node (lf 5973155865) (lf 3375481) (lf 5973155865) (lf 5973155865)) (node (lf 12282388643) (lf 7527091332868290822190) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1022401787203895308) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 17181098006) (lf 958515) (lf 958515))) (node (node (lf 12819095707) (lf 1144009971924451374) (lf 12819095707) (lf 12819095707)) (node (lf 101717040857256) (lf 9372026952319524274228) (lf 101717040857256) (lf 101717040857256)) (node (lf 103971162662587912732344344) (lf 1022425978070679588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164280) (lf 8560081973902582349860) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1253511) (lf 3277089) (lf 127556637229126) (lf 1253511)) (node (lf 11879653543) (lf 1080980467862077524) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 7305631306099873546252) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456911) (lf 3408215) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 138549069316126) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 1144030862041153620) (lf 1663115) (lf 1663115)) (node (lf 16980484269) (lf 5903651740395191353366) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707979) (lf 3359103) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622757) (lf 138550143057966) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 1022413881966198798) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 7674701303260138422298) (lf 2023635) (lf 2023635))) (node (node (lf 88521290481808) (lf 12214255621) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399648923) (lf 138550679928886) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 1022431476434206768) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 101166210285606) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 11476770955) (lf 3457327) (lf 11476770955) (lf 11476770955)) (node (lf 11745468587) (lf 119855828107354) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276696404162) (lf 17046683744) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1049465172316979368) (lf 17181016076) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 3473761) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 1080950780041494558) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707800064226900869260) (lf 9298194958719975735382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089199) (lf 90170020102166) (lf 2089199) (lf 2089199))) (node (node (lf 12684894363) (lf 1035914784774340638) (lf 12684894363) (lf 12684894363)) (node (lf 105015777091763) (lf 8412553066105004310580) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 972859989528608790) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 7010555469509138186272) (lf 8389566517) (lf 8389566517))) (node (node (lf 88255274414891845003001860) (lf 1035930177937129530) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 1135007169977974838) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556769360) (lf 1022431477239513148) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304358953151) (lf 8560136023695180660784) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 90119) (lf 17114718399) (lf 107763951239216) (lf 90119)) (node (lf 125905692565667) (lf 13690830853) (lf 125905692565667) (lf 125905692565667)) (node (lf 16980091067) (lf 117660227125306) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 140750105632828) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3391797) (lf 11476885643) (lf 11476885643)) (node (lf 12550791339) (lf 131950455947360) (lf 12550791339) (lf 12550791339)) (node (lf 56630687883331) (lf 139653278580836) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007725) (lf 7010438366023221690382) (lf 1007725) (lf 1007725))) (node (node (lf 14295670931) (lf 3424613) (lf 14295670931) (lf 14295670931)) (node (lf 11216124826914795126800) (lf 98967589650476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027415695) (lf 1135026961187078234) (lf 14027415695) (lf 14027415695)) (node (lf 13577312605488510992464) (lf 6789194535126662774806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1548449) (lf 783720902222528556) (lf 1548449) (lf 1548449)) (node (lf 101717107859607) (lf 119858847760436) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 140754333909014) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549845) (lf 1153018272367902752) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597587) (lf 3178761) (lf 7969876246530466807864) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 15301640199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216607263) (lf 9298140900131284402234) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307497435301) (lf 15235416144) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 25840603750411) (lf 3522875) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390292621) (lf 1144046255808168048) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 8412679180088710447180) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 6789140487533087719438) (lf 1958115) (lf 1958115))) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 139649520484396) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 9372026978707803340900) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132506789224625) (lf 104463671476246) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88521357615247) (lf 918829990555516974) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279136297) (lf 9371900851529957670964) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 1022425977802244128) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 8560226086891635212320) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 335879) (lf 3326223) (lf 17181425726) (lf 335879)) (node (lf 2751782949) (lf 981896874993221639) (lf 2751782949) (lf 2751782949)) (node (lf 1144019321196232862) (lf 14227865684) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1908841) (lf 6493893502061884063756) (lf 1908841) (lf 1908841))) (node (node (lf 2214731791) (lf 3457357) (lf 2214731791) (lf 2214731791)) (node (lf 26941189349415) (lf 8855274911780210950174) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 963886874932985940) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 104463134605326) (lf 8389501005) (lf 8389501005))) (node (node (lf 1319065) (lf 3506553) (lf 1319065) (lf 1319065)) (node (lf 1482805) (lf 7896044228741662457902) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1022421578413490188) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 87971265249306) (lf 811091) (lf 811091))) (node (node (lf 7010483411371519295630) (lf 918833285130780677) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 119311374647496) (lf 140752723410980) (lf 119311374647496) (lf 119311374647496)) (node (lf 1040507) (lf 104464611000356) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646737) (lf 3195173) (lf 17181573200) (lf 1646737)) (node (lf 15637749925) (lf 1026938369496236039) (lf 15637749925) (lf 15637749925)) (node (lf 97926681079912863791333380) (lf 125358956118106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 6493992581253686394892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027071633) (lf 3277145) (lf 14027071633) (lf 14027071633)) (node (lf 105015105904783) (lf 954849988864278558) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249124497688531386436) (lf 1035944470581657684) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584210991) (lf 84672461881366) (lf 7584210991) (lf 7584210991))) (node (node (lf 12550627475) (lf 3506559) (lf 12550627475) (lf 12550627475)) (node (lf 1499191) (lf 981880384332185646) (lf 1499191) (lf 1499191)) (node (lf 1531287650685304900) (lf 15234875406) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1859795) (lf 8560172040397571784730) (lf 1859795) (lf 1859795))) (node (node (lf 12013838499) (lf 1144014369970962486) (lf 12013838499) (lf 12013838499)) (node (lf 9224227824150620029082) (lf 8486466144289054965814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554583) (lf 1022424879901212728) (lf 17114554583) (lf 17114554583)) (node (lf 9445872513900345131196) (lf 114360350015526) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 286739) (lf 141304291885296) (lf 8560226095687728234544) (lf 286739)) (node (lf 125906229502117) (lf 14227767303) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 126456320278586) (lf 16980091053) (lf 16980091053)) (node (lf 1892579) (lf 972881979761164350) (lf 1892579) (lf 1892579))) (node (node (lf 9887652990688889487364) (lf 3408183) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 1035953267681312868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503794375) (lf 139653412798566) (lf 15503794375) (lf 15503794375)) (node (lf 1007727) (lf 5903651735997144842254) (lf 1007727) (lf 1007727))) (node (node (lf 1745077) (lf 3408231) (lf 1745077) (lf 1745077)) (node (lf 97318524526737) (lf 102266124582956) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040730767) (lf 9298194960918998990938) (lf 16040730767) (lf 16040730767)) (node (lf 13577312604388730732592) (lf 8560081966206000955414) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302559) (lf 11543085063) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577667287) (lf 1022420479841370138) (lf 16577667287) (lf 16577667287)) (node (lf 16443416757) (lf 8560118000500578123808) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 303109) (lf 3293449) (lf 118759604551736) (lf 303109)) (node (lf 100617059377319) (lf 15436144742) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911309471) (lf 116561923440716) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003056068993060733092) (lf 15235481688) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9961448981879765196806) (lf 3350935) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304007577765) (lf 94568603549726) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047094345) (lf 981896877006602316) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 1153012773601722382) (lf 1859755) (lf 1859755))) (node (node (lf 7896026205551489900678) (lf 3359091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840803) (lf 8412679162496524402732) (lf 3959840803) (lf 3959840803)) (node (lf 16174948557) (lf 1135033558257041510) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 7969930271034297679894) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014166282383) (lf 981880385338818606) (lf 105014166282383) (lf 105014166282383)) (node (lf 11511025036863824265240) (lf 8855464075059188760628) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769431) (lf 1044959918857977888) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 1153040262600785952) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335889) (lf 3293463) (lf 1153035866970128452) (lf 335889)) (node (lf 3288670245) (lf 112159246712908) (lf 3288670245) (lf 3288670245)) (node (lf 5033746499) (lf 14228062292) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 6493929530858903093260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 3342673) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994319) (lf 117658348077086) (lf 34637904994319) (lf 34637904994319)) (node (lf 12175256454401242972170) (lf 9298122900026426048596) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16980517101) (lf 114358739402766) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563942553) (lf 3375485) (lf 14563942553) (lf 14563942553)) (node (lf 93091568025198314593337380) (lf 117659421818926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 15234859020) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 6789194537325686030362) (lf 2023669) (lf 2023669))) (node (node (lf 1297054836638023696) (lf 98965106982964) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638576115739) (lf 117659958689846) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311374549144) (lf 1022425978204897318) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 118758262374436) (lf 2089211) (lf 2089211)))) (node (node (node (lf 900812294652559494) (lf 3309863) (lf 17181769832) (lf 900812294652559494)) (node (lf 8560118009301034123428) (lf 1135024762163740679) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840311491) (lf 138553095848026) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404873) (lf 7231916387398939181068) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1237139) (lf 3473755) (lf 1237139) (lf 1237139)) (node (lf 8781505959783715651750) (lf 1026907583170740254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124497688531337228) (lf 1144030862041350228) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194343) (lf 6789122477532624715798) (lf 16175194343) (lf 16175194343))) (node (node (lf 14698373275) (lf 10603446277) (lf 14698373275) (lf 14698373275)) (node (lf 34638441930775) (lf 100067638165556) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916741) (lf 1022401787874983958) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 118757591285786) (lf 2007157) (lf 2007157))) (node (node (lf 8338730055520019054755) (lf 918836583665713159) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1548349) (lf 9298140897932261146678) (lf 1548349) (lf 1548349)) (node (lf 17114554527) (lf 12348842040) (lf 17114554527) (lf 17114554527)) (node (lf 2089087) (lf 1153049059096592422) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138823) (lf 17249042672) (lf 17181311024) (lf 1138823)) (node (lf 1026919682631049378) (lf 14362402902) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 34638576148511) (lf 139650460008506) (lf 34638576148511) (lf 34638576148511)) (node (lf 59930430971941) (lf 140754334236734) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11610988683) (lf 3277113) (lf 11610988683) (lf 11610988683)) (node (lf 33538393350157) (lf 1135032459483644004) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023044291) (lf 16912449656) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 84671925010446) (lf 811051) (lf 811051))) (node (node (lf 47830836371475) (lf 3309929) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030833297) (lf 117659287601196) (lf 132503030833297) (lf 132503030833297)) (node (lf 1958031) (lf 1080989262411497568) (lf 1958031) (lf 1958031)) (node (lf 132507191877809) (lf 7969822184643240591382) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18144022421519) (lf 1026915282100977708) (lf 18144022421519) (lf 18144022421519)) (node (lf 7010591510958326464662) (lf 8043699249423435006004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134471) (lf 15234973722) (lf 14430134471) (lf 14430134471)) (node (lf 8121147495) (lf 8560145022098342395936) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 188423) (lf 3244301) (lf 104466221613116) (lf 188423)) (node (lf 127005875298467) (lf 16912449541) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866527) (lf 125358016593996) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 140752723837016) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11745239183) (lf 3342661) (lf 11745239183) (lf 11745239183)) (node (lf 130303739076749) (lf 783713204634501150) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270279) (lf 1026932873280389196) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1153018271159943182) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 3506547) (lf 5972893719) (lf 5972893719)) (node (lf 12148170915) (lf 98967723868206) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 1144052852273938552) (lf 132505178579145) (lf 132505178579145)) (node (lf 974965) (lf 118757322850326) (lf 974965) (lf 974965))) (node (node (lf 10671579287) (lf 1080959577141149742) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 8855473082258443518004) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287332377) (lf 1022413883442593828) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528305946681) (lf 7231916400593078714404) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 598057) (lf 3178785) (lf 8560226107782356140102) (lf 598057)) (node (lf 7046832169) (lf 116554675683335) (lf 7046832169) (lf 7046832169)) (node (lf 14161600707) (lf 14362083414) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 1153003977374351372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436219409) (lf 3473749) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155307) (lf 126454441230366) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758980235) (lf 9298140914424935563348) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 127552879132686) (lf 15906676941) (lf 15906676941))) (node (node (lf 32437673615371) (lf 3473789) (lf 32437673615371) (lf 32437673615371)) (node (lf 103916265447589) (lf 126455514972206) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 1022405085873045518) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 7010591495007622332442) (lf 2007219) (lf 2007219))) (node (node (lf 1297089471455625232) (lf 1135006071204577332) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 94905178115550791936065562) (lf 126456051843126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547387064346) (lf 1044959919260631078) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1711436586065756268) (lf 96768163708966) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1812062219) (lf 3457325) (lf 1812062219) (lf 1812062219)) (node (lf 3154468899) (lf 1026940570868416602) (lf 3154468899) (lf 3154468899)) (node (lf 125908377247941) (lf 16107044960) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080992019110461640) (lf 7969840193544191967244) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959233624260750) (lf 1026907584512950302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1026938370838528086) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 8560009908611962896406) (lf 17114718439) (lf 17114718439))) (node (node (lf 8043618172539877081226) (lf 963857190736281630) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104730989123407855654) (lf 7822257255745224917044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416773) (lf 1022418280549646358) (lf 16443416773) (lf 16443416773)) (node (lf 8121131061) (lf 8560027928508030550048) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894341157) (lf 981886982408585274) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 1035927977907241014) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089119) (lf 140749837197368) (lf 2089119) (lf 2089119)) (node (lf 1720444884832075838) (lf 7231970450385677025328) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 7969849224932702535736) (lf 1204363)) (node (lf 30239724199971) (lf 786437) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823216705567) (lf 9298122885732774887482) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280612) (lf 1022435875957178438) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758734477) (lf 3391803) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651596) (lf 1135033558256893959) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 954875277631717452) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 7010483402019495477262) (lf 1941731) (lf 1941731))) (node (node (lf 84023517546404981246148614) (lf 3457387) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1080961229026328720) (lf 126455380754476) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 139646433427552) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347121) (lf 103364159832086) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 34636696870935) (lf 810743599498428462) (lf 34636696870935) (lf 34636696870935)) (node (lf 9076653869361651826838) (lf 9371864822732938641460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430036119) (lf 1022413883174158368) (lf 14430036119) (lf 14430036119)) (node (lf 8523800663) (lf 8560172043696106668064) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1237127) (lf 3162383) (lf 114361960628286) (lf 1237127)) (node (lf 8486322021408760414342) (lf 17046683655) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551768223) (lf 138552156323916) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076870068535266394310) (lf 2097403) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11745353871) (lf 3293511) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486540) (lf 8043600158137004769310) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 9372026965513663807564) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 7674692289463813898254) (lf 7584194605) (lf 7584194605))) (node (node (lf 1253527) (lf 3408249) (lf 1253527) (lf 1253527)) (node (lf 12282388627) (lf 8043600166933097791534) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1022405085738827788) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 1153049058022850582) (lf 974947) (lf 974947))) (node (node (lf 105014031999119) (lf 837768495797583924) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717040857240) (lf 9372080995515052818484) (lf 101717040857240) (lf 101717040857240)) (node (lf 103972048106303450790821912) (lf 1022431475628900388) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466033208) (lf 101166076067876) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384583) (lf 3326241) (lf 17181491270) (lf 1384583)) (node (lf 12416524455) (lf 1135023663390621780) (lf 12416524455) (lf 12416524455)) (node (lf 55530505183301) (lf 14362280022) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 7674566187574735667212) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940559) (lf 3424599) (lf 14026940559) (lf 14026940559)) (node (lf 105015240155279) (lf 139648580960286) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698504387) (lf 8486529211176512684116) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 6493947550754970746902) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404224882845061103626) (lf 3383707) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16443187381) (lf 139649654702126) (lf 16443187381) (lf 16443187381)) (node (lf 48933972369477) (lf 1022418280012775438) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 7969849208440028119066) (lf 2023603) (lf 2023603))) (node (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276715) (lf 139650191573046) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569883) (lf 15235153968) (lf 14698569883) (lf 14698569883)) (node (lf 14020088513050675347516) (lf 8560118003799113007142) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13624254603) (lf 3211569) (lf 13624254603) (lf 13624254603)) (node (lf 11611234467) (lf 1135026961925505114) (lf 11611234467) (lf 11611234467)) (node (lf 1026937276964839618) (lf 126459138850916) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1080992019110232232) (lf 5682272792713718054926) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161240211) (lf 3490145) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688721) (lf 9298239963929923944478) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062963875027697804) (lf 1080981566367072342) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718383) (lf 8560027923010472411158) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269901) (lf 1080950781048127518) (lf 1269901) (lf 1269901)) (node (lf 101717107957911) (lf 9297996781644673400884) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713788998) (lf 1022435872735952918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564565) (lf 7231916398394055458848) (lf 7852564565) (lf 7852564565))) (node (node (lf 95119098552483) (lf 1080966174210916410) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685107381) (lf 1144014369366933558) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 972880880249536572) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249067247) (lf 7969849220534656024624) (lf 17249067247) (lf 17249067247)))))) (node (node (node (node (node (lf 548871) (lf 9445881521099734106302) (lf 8560172052492199690288) (lf 548871)) (node (lf 125906229436579) (lf 13690830855) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685058221) (lf 119859250413626) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 140752723607612) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3424565) (lf 13624369291) (lf 13624369291)) (node (lf 11745452171) (lf 8053850119) (lf 11745452171) (lf 11745452171)) (node (lf 12027664485213765386246) (lf 131956831289446) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 893003) (lf 7305586271203111387150) (lf 893003) (lf 893003))) (node (node (lf 1482905) (lf 3457381) (lf 1482905) (lf 1482905)) (node (lf 11216124826914795094032) (lf 7527082324569524437036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712327) (lf 8855464095949909688410) (lf 1712327) (lf 1712327)) (node (lf 13577312605488510992432) (lf 7010555464011580047382) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684894349) (lf 810742499986800684) (lf 12684894349) (lf 12684894349)) (node (lf 135802102669463) (lf 12080382004) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384979) (lf 1022407285701640218) (lf 14564384979) (lf 14564384979)) (node (lf 16980549813) (lf 7010591498306157215776) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597603) (lf 3211529) (lf 1153030368606601272) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 15301927012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11732412989545260630046) (lf 8855464078357723643962) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074085041039229124) (lf 1044959922079203408) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81604190059559036492267526) (lf 3277117) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 138547525812344) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286981) (lf 963882478497087564) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 90169483231246) (lf 1958091) (lf 1958091))) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959857203) (lf 918828888426643500) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226405969936) (lf 1135032458745413732) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419117745) (lf 8560145016600784257046) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88521357582479) (lf 954858787574546478) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279136281) (lf 963869284357554228) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348821) (lf 1022431475360464928) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 1153035864554209312) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598023) (lf 3162391) (lf 1153049060707205182) (lf 598023)) (node (lf 3288670247) (lf 112159246516300) (lf 3288670247) (lf 3288670247)) (node (lf 1144019320927797406) (lf 125358553464916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 62129454243941) (lf 7674485122781442850828) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473615) (lf 3490125) (lf 3288473615) (lf 3288473615)) (node (lf 26941189349391) (lf 837756400163045406) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107537483) (lf 8412679184486756958292) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 1153025967741452302) (lf 8389500973) (lf 8389500973))) (node (node (lf 1515673) (lf 3539321) (lf 1515673) (lf 1515673)) (node (lf 33538930286643) (lf 8486340039101441851438) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430150867) (lf 1022425976460066828) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 1153009475872096282) (lf 811059) (lf 811059))) (node (node (lf 1318945) (lf 918833285130780679) (lf 1318945) (lf 1318945)) (node (lf 34638710399027) (lf 8412553067204515938358) (lf 34638710399027) (lf 34638710399027)) (node (lf 977398781112287384) (lf 1022413883576811558) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1007707) (lf 1153025969217847332) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384601) (lf 3309861) (lf 127557845188696) (lf 1384601)) (node (lf 12416589993) (lf 1026938371845161046) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115941660810297348) (lf 126458467762266) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 7231862344203410636812) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027202705) (lf 3359067) (lf 14027202705) (lf 14027202705)) (node (lf 105015105872015) (lf 954849990474891294) (lf 105015105872015) (lf 105015105872015)) (node (lf 12248998395249496195084) (lf 1080980466855444564) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735143) (lf 8559982887014198624278) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698111123) (lf 3539327) (lf 14698111123) (lf 14698111123)) (node (lf 34638441930803) (lf 9298140893534214635566) (lf 34638441930803) (lf 34638441930803)) (node (lf 1531287650886656068) (lf 1044959917650018318) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 1859763) (lf 114359544709146) (lf 1859763) (lf 1859763))) (node (node (lf 11476983971) (lf 12482723845) (lf 11476983971) (lf 11476983971)) (node (lf 9224227824150619963546) (lf 963870383869182006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698602655) (lf 1022425979412856888) (lf 14698602655) (lf 14698602655)) (node (lf 1153060609606975676) (lf 1153040263003439142) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 548883) (lf 17249059068) (lf 118759067680816) (lf 548883)) (node (lf 810742502202319010) (lf 14228185172) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1135011022429913260) (lf 131953878499386) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 1022435875420307518) (lf 1859779) (lf 1859779))) (node (node (lf 9887797105876965343236) (lf 3424567) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1417261) (lf 1080989263955099748) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 16107110512) (lf 127008023060679) (lf 127008023060679)) (node (lf 909387) (lf 6493947546356924235790) (lf 909387) (lf 909387))) (node (node (lf 116560313385106) (lf 3424615) (lf 116560313385106) (lf 116560313385106)) (node (lf 132503030849709) (lf 8043618180232095678508) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663175) (lf 1135026961187274842) (lf 1663175) (lf 1663175)) (node (lf 141303419363561) (lf 1153018271696814102) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18144022454295) (lf 11543830572) (lf 18144022454295) (lf 18144022454295)) (node (lf 135802505322663) (lf 12080578612) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384919) (lf 1022425977399590938) (lf 14564384919) (lf 14564384919)) (node (lf 1135041811574325428) (lf 1153022670414479392) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 565253) (lf 3326217) (lf 1153040264211398712) (lf 565253)) (node (lf 127005875314855) (lf 16107233392) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866551) (lf 117661435084876) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074083391570215076) (lf 14496522328) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9961448981879698046982) (lf 3547567) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915728511117) (lf 95668115193886) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159881) (lf 1026932871938179148) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 6789194530728616263694) (lf 2056363) (lf 2056363))) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 8855464070661142249516) (lf 3959840787) (lf 3959840787)) (node (lf 14027432081) (lf 1144040757646000230) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107209818288) (lf 114359276273686) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805829775) (lf 95666572099630) (lf 10805829775) (lf 10805829775)) (node (lf 94300641405253634983526424) (lf 1026919679140855860) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332287348761) (lf 140752723378208) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 127554087092256) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 598033) (lf 3326231) (lf 1153040265016705092) (lf 598033)) (node (lf 3825541157) (lf 1135019265344110668) (lf 3825541157) (lf 3825541157)) (node (lf 13356277955) (lf 138552693194836) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 7010438364923710062604) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957261) (lf 3375445) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 119857371365406) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679563) (lf 9371909876321398472788) (lf 1679563) (lf 1679563)) (node (lf 16175177933) (lf 1153035863346249742) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139161) (lf 3391869) (lf 14564139161) (lf 14564139161)) (node (lf 11363716799950966136882) (lf 119858445107246) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698602707) (lf 1044959917515800588) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 7010555466210603302938) (lf 2056437) (lf 2056437))) (node (node (lf 10625756950164884619280) (lf 1035926879402246196) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 94905178124558541550665770) (lf 119858981978166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311240331416) (lf 1022431475763118118) (lf 119311240331416) (lf 119311240331416)) (node (lf 2056411) (lf 127554355527716) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1138699) (lf 3375405) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1135024762902249558) (lf 1400875) (lf 1400875)) (node (lf 125908377182403) (lf 139652607492186) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789404841) (lf 7674638245168773726220) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1269907) (lf 3490139) (lf 1269907) (lf 1269907)) (node (lf 8781442908838841073806) (lf 1035914782559698974) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 1026938369496318038) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 7010483406417541988374) (lf 17114734831) (lf 17114734831))) (node (node (lf 102815008776339) (lf 10603446279) (lf 102815008776339) (lf 102815008776339)) (node (lf 65425170178103) (lf 8412535051706494795828) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704738771141) (lf 1022405086409916438) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389599349) (lf 1153040262198132762) (lf 8389599349) (lf 8389599349))) (node (node (lf 1351717) (lf 918836587625283642) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 1135007169977778230) (lf 33539064504365) (lf 33539064504365)) (node (lf 2089175) (lf 15235219512) (lf 2089175) (lf 2089175)) (node (lf 1720444884832141422) (lf 7010591507102250238000) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1153049059767681072) (lf 1204359)) (node (lf 1026919682631073957) (lf 14630469637) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 69823216705591) (lf 8855392020763685584954) (lf 69823216705591) (lf 69823216705591)) (node (lf 64328477483077) (lf 1022425980218163268) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 13758472331) (lf 3309881) (lf 13758472331) (lf 13758472331)) (node (lf 33538124849165) (lf 1144039658738401380) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503909063) (lf 17046683768) (lf 15503909063) (lf 15503909063)) (node (lf 614443) (lf 1153006176531857422) (lf 614443) (lf 614443))) (node (node (lf 47832447049751) (lf 3342697) (lf 47832447049751) (lf 47832447049751)) (node (lf 797232803100295312) (lf 119858310889516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074081079438) (lf 1135032458745249888) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057856721) (lf 101165136543766) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 34636831121431) (lf 1080958477629521964) (lf 34636831121431) (lf 34636831121431)) (node (lf 9076653869361651925158) (lf 8412634130898297126964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 1044959918455324698) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 1153025968949411872) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 319495) (lf 3260685) (lf 114361826410556) (lf 319495)) (node (lf 127005875364007) (lf 16912449543) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015642808479) (lf 126457528238156) (lf 105015642808479) (lf 105015642808479)) (node (lf 108203214782563847118798886) (lf 15571116136) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 96217938911371) (lf 3162439) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 98966650126366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 9371972922318135263308) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 7010591488410552565774) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825475609) (lf 3539315) (lf 3825475609) (lf 3825475609)) (node (lf 12148170899) (lf 7896017207143898185774) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 1022395190134030348) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 1153040261929697302) (lf 958563) (lf 958563))) (node (node (lf 105014032031887) (lf 95666572296238) (lf 105014032031887) (lf 105014032031887)) (node (lf 101717107974297) (lf 1035926878395613236) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769417) (lf 1022418281489170468) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 7969786163542802956324) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 79791760605869320014184452) (lf 3211553) (lf 1153035867104346182) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 116557293027412) (lf 7046897705) (lf 7046897705)) (node (lf 14161633475) (lf 125358687682646) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 6125039685380314759180) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731956877) (lf 3490133) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510351) (lf 131951999451166) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663171) (lf 1026937269984690260) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 17181032462) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738740763) (lf 3506557) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685090997) (lf 131953073193006) (lf 12685090997) (lf 12685090997)) (node (lf 14698569875) (lf 1022407284896333838) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 7969822186842263846938) (lf 2056439) (lf 2056439))) (node (node (lf 10805829785) (lf 1144013270459334708) (lf 10805829785) (lf 10805829785)) (node (lf 94905178124557991190806554) (lf 131953610063926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1558312547386998810) (lf 140752723427366) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 14020088513050675347516) (lf 8560081975002093977638) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9597722763) (lf 3522861) (lf 9597722763) (lf 9597722763)) (node (lf 3959808043) (lf 1035947770123173978) (lf 3959808043) (lf 3959808043)) (node (lf 954875284611965122) (lf 983136) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1080992019110461608) (lf 8560145011103226118156) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1035914783767707678) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 8855473100950141190230) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958119) (lf 1153009475603660822) (lf 1958119) (lf 1958119))) (node (node (lf 1319067) (lf 981871589245796382) (lf 1319067) (lf 1319067)) (node (lf 93696104730989123407855638) (lf 7896044232040197341236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109380) (lf 1022425977131155478) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389566565) (lf 1153012774809681952) (lf 8389566565) (lf 8389566565))) (node (node (lf 88253503491431971867082756) (lf 102263641866298) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423171021246464044) (lf 1080963974181027894) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 139652608213150) (lf 140752723574840) (lf 139652608213150) (lf 139652608213150)) (node (lf 14093884496544902529086) (lf 7969840213335401267248) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 104465953177656) (lf 1335435)) (node (lf 56628003266595) (lf 786439) (lf 56628003266595) (lf 56628003266595)) (node (lf 34638307647519) (lf 8412697184591615311930) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076771388835266596) (lf 15235334214) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918828891648401546) (lf 3440955) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90673421238057828838834188) (lf 1135033558995271782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416071) (lf 8412670172889455689804) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 7674566188674247294990) (lf 2056429) (lf 2056429))) (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026295952) (lf 131952938975276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53331750395921) (lf 1035953266674679908) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057660081) (lf 7231979443291280621590) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 34636696870927) (lf 837765197262700590) (lf 34636696870927) (lf 34636696870927)) (node (lf 9076653868811560468630) (lf 7896161325630509187124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650839) (lf 1022418281220735008) (lf 16577650839) (lf 16577650839)) (node (lf 8523800631) (lf 8560181050895361425440) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1368199) (lf 3211535) (lf 1153035866567475262) (lf 1368199)) (node (lf 8486322024707362447494) (lf 17046757502) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 860289795624386718) (lf 139651667968076) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870068535266394278) (lf 140753059471464) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6420178585566483398790) (lf 3342663) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 819742001653530654) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 1135019264605880396) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 103363622961166) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780631) (lf 3424633) (lf 10805780631) (lf 10805780631)) (node (lf 12550824099) (lf 819750796135940142) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1022407284762116108) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 6051252716781923729434) (lf 974931) (lf 974931))) (node (node (lf 10671546511) (lf 12080021509) (lf 10671546511) (lf 10671546511)) (node (lf 833265998702641304) (lf 102266795671606) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103972048137830297449857048) (lf 1022435873675477028) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 113643491687329514818043960) (lf 8560118002699601379364) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1646727) (lf 3359011) (lf 118761215164496) (lf 1646727)) (node (lf 15637749927) (lf 1144030862645379156) (lf 15637749927) (lf 15637749927)) (node (lf 55531042054213) (lf 138552827412566) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 87970325725196) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 3490135) (lf 11879456909) (lf 11879456909)) (node (lf 131404458762415) (lf 8486421095098641645598) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698504331) (lf 8855464092651374805076) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 6789095455934860443670) (lf 1957999) (lf 1957999))) (node (node (lf 10671579275) (lf 3408255) (lf 10671579275) (lf 10671579275)) (node (lf 12685058213) (lf 7896161322331974303790) (lf 12685058213) (lf 12685058213)) (node (lf 12544308436063486623812) (lf 1022425976594284558) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 104463939911706) (lf 2056419) (lf 2056419))) (node (node (lf 87650737709102135901454371) (lf 12214919222) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911276699) (lf 918834387595395126) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698504347) (lf 1044959919931719728) (lf 14698504347) (lf 14698504347)) (node (lf 141304224719037) (lf 1153022670817132582) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10403045515) (lf 3260721) (lf 10403045515) (lf 10403045515)) (node (lf 12550774955) (lf 1144034161180262490) (lf 12550774955) (lf 12550774955)) (node (lf 1026937276964864197) (lf 131956697071716) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1080992018976014504) (lf 5903633721598635327502) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1253523) (lf 3514795) (lf 1253523) (lf 1253523)) (node (lf 62125695672361) (lf 9372026940224896368670) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062962225558880396) (lf 9372026971011221946454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958063) (lf 7010510428015306260502) (lf 1958063) (lf 1958063))) (node (node (lf 1548443) (lf 86870479274014) (lf 1548443) (lf 1548443)) (node (lf 105015777091751) (lf 112162266251316) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713788950) (lf 15234940950) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564533) (lf 7674638256163890004000) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517145063587) (lf 102263642062906) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 9372080996614564446262) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769312) (lf 12617277500) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304358887615) (lf 104465416306736) (lf 141304358887615) (lf 141304358887615)))))))
set_option maxRecDepth 524288 in
private def p41240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15548f2c28104fa00a28f1c1612117100484551e186820cfc8a8515f8f9a1bf48af51df8f8e0cac0ab90a10baa477645288af11e146f63e48417221542ee85d88e6a3371e948de51198f96446289dc0e303b524668cd880691bb250446e46998d321c1489d8918a3b71b8c3ce9156a3b3039c03651d7915e2292488c9291221446e3e48417223547563e4832b082a0f3a4adc95b11361fc63e287f10e820f3a8e9c8f70bfd474685f894ca39f1c1c17b82eca39b15042e951cb8f92055c2eb51c981ce14e48e3c06b064147163b386b2a387254447b51c18f361b9c3f751bf8d561d942f051bd822e0de28a3c8fd228d46ee33b91b984ce0f0a8dbc52d0a2d46d626784f6a36712f403651b189a615242f051af8fa241c41f49073067e0d048a951ad880a1f443c290750fce46ae3668812a1671f443f387e90eaa42ca8d4c85b234f20ac02b50718fa21ac4144828b20e14696132867c912f23cc44b51a38a8215fa8d0c6390cf5467e3678728a33b1b8c8c1519b8eba0f8a8ccc6e30fdd247648e8698a32f1b448cac4d922d9464e37982eca3231de45d0481f903e253a899c7c7098e1b148994823904625343eb518f850a1aca8c6d1510d65462e23a84f6a3071f1c47e9183228d46260b085c8a2d715f43f7916b11b9461636e9184a30f09fc2009185813a0af28c1c8e70fde208c39a894d0fa946064ae88e6a28f1f1c2eb85d50d1e451a3fac7c50fe945fe24b906ea2fb1e143f350ad8fa242b28bdc6f121d1442e3cf87f291fb1f0c4ad895f1046207c4a688e922f5208641088fc8767015c88583b2a2f7175c2ea86870e721f528bcc0f5025d45de371879f0fdd447e3e88339223d45d62d3857e8b931f4419c842d07c917162e280690b9145ce2a5854d00510c76134831686330c7403183189dff045c20f82211dfd45c63d8839ea2df1bac3e2879f08421fc28b6c6f10d6545ae4a08960a2d3136c26b8028a2cf1f143ea912522cb1f143cd86e70fe1458e30686f7092e1eb43215139899e44e28b0c809100d457e2198806a2bb10e4403515b84be096431451598c1a184411d5157a0fe1fba48dc82312321a6243cc69905a2246c4a8887891df208447751358fa244d28aac95111d1454e26f84dd0051454626a84d10051453e3f790b9a17223a28a6c76b2297021c22b80fd005145263238636a28f1cfc3f751458c1e184401448c5925223128a1c6d90fd14506383913f929e2544491513da0ee248289dc95d124144e636e90e8a26f131c3e29132a26b10143f5513392be207c474895b104625343ea87390ba544c63e287f0a25f1b54359512d8c161e0c3698628a25702f4142843105e144a630586d721d1449e3d8812507314496887895a921f2504487512384e20be416843bd877a1a62890c69911da24a448e511f885a0f8a88ec09d057d446e19583ce8fdf1f143f751198f0a1f8a88bc5d309d24456473895d1185444e0a783c2a223239c887c95d129921ee494887aa21b03b4087510b912a20ae48f882aa2130cf43b580f90731441e12c81e10425441601f825b05b208e2881c94b10ad440606581cc81e303cc078876aa1ff0ccc1f150fd824e1ec409450fb86620e62837c7af20dd161e2c3858d0ed543e687c8f7904ae3e0a87cc25304aa3e3287bc14700d943d631c84b721b143ce0f08210a1e3096c12c82b8a1db43b47ce84a51f4943be0f3828ca1db12b42548f98a1d7143c87584990a0e113c27b50eb896212cc27b50e98fa209fc35950e78dee133c35950d9807e4362872c03f04ba01b2871c43f0dfa110a870c27b0dba437e26986b2a1bb252c43e50db80ca018c02c90d9847a009c24c50d78b3616543b550d59f661c0c7d350d38c1a1f343d3876a921b1304390867c8e871d1c3a187410d3218dc48d8951121921964a58864a19f096486750d18296076a867c03f03c208f245bc949116d1f763e1889b1146208c410894d11de17542eb87390d0e1f72866c7cb0da61e0c3f250cb8f8a1e7c21187f6a193431c3ee894d1046226c49683cf0d2a1d2a863c6830d121d2c1e790c59262250444f50c380c2171a860c53d0b4e15f285fc95d113542f684f85faa177257447a50b9903e257a85bc0bd05e142d63e2841b0dd609dc3fa909b07a5424e302877f0d86424a859c6a307c542c604581ef057d42be2d385fa8c4f182c31350ad87ca0f9c3aa86a30fd542ae4248939108142a63d8876aa14f07bc17b8298a14b1f3c26985e0a1471f2c36c84d30fd61d4c2f050a182ae0f5a84fd07711e9427630584750c5d425e3bd86c707ea1f5a848c7c5213922763e2909710462534848889d103e257c84ec7f30fea1cd434087d6a1230f4439d9090a137257c84cc9511139425e3e2889b12b60f443a087f2a12b0c9c1e7509383ea187a848c3d30d121f5a847c4bd0cf942363e288e711d2208c40f894d12be1f5434087eea11709fc1f3508582ae09dc84285d4a11316cc843c3a30f7942163a483d6a1070ce422350818f8a1fcc4af881f11d2131c36490810e8a174a840c7c50dd609c43f8907f8d32257c1dec95112350eee1de8067077541f63b786c50fad41ee3e3853f0ba541e63e3815707a541de4ae895aa0eb1e143f550738bc21da41f450718bc215542ab8028a0df183437c82370c8519de0308067064119d633a806b0ced) (ReplayFast.packedGroup 6 0x256e3e8907292a31f24850494b8f8a4a124a4c60724e51fde3e287f692831f34887493f8f9a457249cc7d1247524de3e49094926b181c9144933807e487a496c7c512b524a63e491f2924f1f1c8e6491f8dca448a48ec6dd2239244e3e6916092171f1488543d38f920f4a30dc6050c3518d6303863483f300b40fc41fb805a07ea0fbc02d03ed1196017846488c700bc2314467805e119a048c02b01210236015808c811f00ac04740938056024a08ec0350239046e01a811a823300d408c40a78066029a055c033015502a601980a8815f00cc05740ad806602b2112c0370449089e01b8226844700dc1114469805e11a2114c0370451122601c8488891700e424544878072121a3f9c7c50fe518de303863690e3254443848d192a22342481c951120520be4ae882e905b257441648ff92ba242a46cc95d11b1004e48f8012906f247c41b48cb923e244a43fc91f10fd210e48f88429177247c46548b3923e22ea40dc939103522be49c88b290d724e44354849927221220efc8af03bd222e457888a90ef22bc43b48df91fe237a46bc8ff11ad231e47f88c6922f24a448e49159252249a482c941127d221e4a0888691a7250446948b592822412456c8ad116923ce4568916919b22b446648bf915a22fa460c8f3122922ae47988aa910323cc440486d91e621b2433c8f310cd20664a588189163252c45848519296214240bc949102d22a64a488a890d32524434474b926e1d2a430c9350e95217e499874a905f24b43a544cd918213320efc86103bd20b642f81de80af20bc02b4827905a015a412c82700ad2076412805680272074009481b9036004a40cc8190025229645288af12ce44c28a4c6e10c0e4522474c41d02ae0f443a487c507a61a5c3a086912262257c4a888e90bb10f3e3e483ce87af1f241eb43d18f920f421eac7c907a91f563e187d48fb71f0c3ed507d8f8641f22ebc7c70bad174e3e385d28bab1f1c2ea45d98f8e176230ec6050c39187e302861ea4d71b4493552378f9a48da91ac60d246949863679260a30f1b748c3508b8fa2422a8f1c7d123c547c613d91f0a1fb00f487e517d8f9645f28adc60b22b544ae37f912aa2f300f48bc51438f96450a87fc7d121fd43ce12c90f2a1eb097c87a490d84d6243211cc03f047108ee01f823a847b00fc11e4241807e090224cc0410931201e3e68806847f00fc11f43eb8fa20faa2f0c7cf0bc11f9e3e587e683db18440f644598c1e1162321c60d0c8504a601e8128825700f4095412f807a04ba096c03d025902fe01d80be824f00f409346298c1618a2316c60b0c59190630686408c7f183431f463d8c1a18f21f1c7d107c50f963e883e487cf1f441f343e98fa20fa284bc7c3212d18ae305862a8c5f182c31747eb8f961faa3f4c7cb0fd11f963e587e48fc71f2c3f1526f8f8649ba8d8c7cf236146fe3e791bea2b300fc8ac528987e6055c3ee9078a50f063c2ff5285884a1fda40bc81700254a0e05f80810107020c35950178b5a3cda808d01720221edc7f9528199222d6c17c8b22a4ff126430784550ed549f6356828b05121dac93dc5510aa600a293cc6ad0d5602248a25277872e07041cd5275803a1562939c6e70c6d49c613d80dd01c20bbc86782baa4df1f1c3e48c24a4db1b0c0fa82988fef1ba43cd87f6a4d70c5490c4cfb8f361e7467d52699d8e0b2c7f140b989b602e4044526780ba00641095265807a00fc1cf52639e8a3bcc0cd8ea0a4c31bc4296872ea4331bc490c5247914a22bc92348238f86208a92fd1c124b741dc48052598c0e1ba43d1925aa38709dc20d9258929f470c4a7525d8c8a1caa92dc2210c6d4966375889b8f86226a92bc88306a549563bb86bf0faf1f0c3eb5253911221d64948874a4a309fc15f47d98f861f6284ac2772129493e15186b285a3086417b82d0a49b1bb4395510f885e48da4adc5410ba9226e3eb910f12b5208e411889aa4970d0c3b552498f9209dc20983cea48f259c8b25245869a241e48389291111490e482894110e54906354872e9263250429d8930a18b43143a5523f83ea36e291ec2451ba9487690e8056a4770b5c16e83eaa473015c90e8092a46f1bbc40352358dda18fa473c8e712ba23d42fd5115a22a1392919c339072d48c64948906907b00cc4a4883d015148be3e687d105ba1112916cac12457108c5df52298dce18d2294c85d0a5120a649c882900ad217646681cf115a2172464c8c900ad489e0cc9225955e106c5605223920a25044a95221828201b290fc2d90475238647088479292211a497c951125e1d2a906d20d161a0fc4582520d87e60fd45b850dd839e4834424483390664374184521da412209a471c8e31272075642c81d4a207440c419521b9932106c5ad520ba4163262447c941111d4866299872ea42f1dfc90ac941126324c43a55213869a22164a88884a4232154907c9491079483649c8858a417304c20b8bdaa413252c4195207824a0e6a902c14d01c601b2901c0e500d9480604c82bca3ff116c2af51fd919e15828fdca8100d920ae02b882b11c923264148939119147e60a7806ca3ef320c8fac6c7163547ce13983f307a547c618791ef8de60bc28f6c133027615fa8f5d07b0ef21a1c3ea50758f9641d22edc3d323ba176a8f4c39f072e03d40a08128a3cf46fc2f086b30aae)) (q (ReplayFast.packedGroup 6 0x4fbaa27c061063d5136215944b850a0faaa24c4550ab151168d39444a88f1e4c3f9514d88664532a22c8e50b79510e36d84030fc9510611b839ea87f1b143ed543d81ea04a2a1dc5ff11b223d2a1cc73f286f1a3c2e95435864a0ddaa19c27f08020f8aa18c96512ae1fd43f986810e6a1f52a17c7ab085e201aa16c27720f150ae20e8c0ea8530ce43b554278f264f82a12c78d0ed5503e47888ef23ae2594a07542383de1872a10c6f70f5a125c31e541f8f265042a0ec1f50efe1872a0dc423121550661929214a82f1a5c1eb541582ae4fc2a09c95f21322542a08c4250fe5503e20e87f50fe61a443a083d6a8131094a04540d8c0a4852a05c3f1126d502637587f4a80f1de43ec540587420e6249fc7ab0dfa24faa01c7952429500619d823aa7ff106413b8950a7fb106413b88f123ae25429fdc27b05794fe63c5876aa7ef09ec35953f582ae0f529f9c1f506992cae3628b2aa7e314fc2ea53ef88c2187a9f6c3fd21fd4fae1fe93c0a7d30ccc93e90fea7cf131c8e553e5a172175a9f1d1690d654b0e3c592c2a7c31f5489287f2a7bf49f41f453dd8f16189a9edc6930ba54f6603b8028a7af1b1c3ea53d58b5a1ef29e9c11727a316a42bf53cf8b52157a9e6c6c525794f2e8469146a79304f409353c7841a18a2595c6c716554f163d6863ea78712b446447a38c0e1e8c90a53c186660f929dfc8fd0fe54ef634b85d6a5ab4b5494853bb85160f9a96ad2d50afd4ee60ab83d70d2e472a9dbc77b0fb14ed613983f323a94ece48287bc9e47063c0c98f22a7631a0c3ea53af825e45e407b83e4a75b20bc4a653ab895a034c8d4d1a903994ea603580670b9d4e9e0a885d6a74b08847f153a38902160a9d0c1170f4a45d629e9174a73f1dbc953539d822e468a9cdc6b105794e6608b87a50b4e468a9cbc1170f4a468a9cac32b07a14e4e3ee83d0a723050c096423f84ba08fa9c7c6450c51453637e828512311fee3ff87fb229a43a29c6c14d0b9e4e2e03281daa7131a2c3f753878d2e17629c2d1110bad4e0e0a583c0a70311ac2bb537f892600a29bec0610a714b8e20092e2a6f704fc09353058a7a4c129bcc20d0dae18ba9bbc0610b9d4dd63bc92a7222245729b9c16d235d4dc6269933aa6df05b4852536d8db64dae20687eaa6d31bfc359536787421ef29b2c53d0abd4d8e3ce85a70fe6427c2ff536184fe0f8a9afc3330ed54d763bc85a70fb24d6e4a785fea6b30fa41428446a6af234c2b05355895a095c464c8c90a4d4d4e47789650fe54d463c9876f26714d3e4af881f0fa94d3635f87770fa94d2e20290aca50f20842bf92870ba94d2613f90fea68f0a249a2c28b22e54d0e10182b8a65314fc99453418ef21e742d3933fa66217fa99ec45308ed4cee36e809d09f94ce684685d30d0e1a3c3ea91250fdd4cde19193358f024852994c779256e42342e9895f26514cce1738642a66323dc47a881f20ee4cbe3ea86810fdd4cb62d987730f7224f449d9155265741dc2e993298d1e1fba46ac4610d821df429e855f11aa233c91888d90c3615f4993c645090218f2992c8ef0ba94c8e2d287b8a64344943eb531f83ca083a95cc8d712ad4a8e95c92a309864c760a485cca52b4a544ab531b831e15fa97dc8df10c14b5e3b7879725ae16a483d848111d64bec31e53198ee215042d492eca62f1bd43d384b5098618f298ac6f50f4e190c31e825f0cfd4c4e2a38576a623063c79440b1850e02c4178530f84be08e2986c9570fa94c2e8aa85d2a613118c983c8ad00ad4c162d4857ca6071b4c3c187e2a6031dc430d52ff899e4bf68858516a5f7241432287b89f433eb47d0857b1ded4be640f88daa5ef1f1420e832722624bd6497895ea5e70a1417a52f187420d8a977c8ef10c14ac636992b0a5db118494252eb80fe02fa974c81f12794b9e0a785cea5cb1dc432487baa5c709fc1f452e18b4e474e95b91d2a5bf241447552dd87fa0fa296dc76f0b664adc49e87bca5b30bc4179828304794b5e2a085a920f615f496ac8dd11d54b4e4408826a5a34a6c4b052cf850a0f8a966d2bd0bad4b2e20e88a511d14a8e36a92a2a5933ecc7d687b71f1d4b1e413830791020c1a962c649243f1b0490f5285a50a4572961c20d06c54b064af92bfa2aa457295ed1110fad4aee36387d6a573152423a8576a56f455440f9094a56b11842d3853d0efa157a959c84710394ac63c18626a55f133c8c5c6d523154ab60ab8f6ea557186c954c55f11ae2422953c6c50fa94a9636a8789254711d431352a18ede4a7e3629291253b44443ea529b864e485294cc5b30bf54a5e2c585cca52b20842fd52938db21f8a948c541251f131c2e9528d9d46065c745528b84c2085a944c2690cf14a162af928391a623aa939c0f5024d49c63639166a4771dcc2d987b8a473131c2eb5229904e2204184521f88c2186a8f9c6db063147ae2d687b8a3d309dc1eb51cd84d219f282cc8dd0af9028e05191cc9fcf3f9c3199058a3cf113c24c51df91de174a8edc6490f71473640b881ca2c316a43dc515d898e41ea89bc02b2471448e3e791e68bb71f242ed511d8f8a476a88bc7c7222d421620c9084a1931f0c864510f84e64a22885c03b250543ae1869270a18f10548ef50a1a4ca47a284ac7c323d51a1634290c692331f3448c50738d7244da4aec04121d5) (q (ReplayFast.packedGroup 6 0x56422dec0f70ab6010c023813f02863a8c76995930b7d168607b855b00723b2c02180470af2164c2de8ed286c3043407bc0371d5a00e476580f714aa0e1475d910d0f16168476991a1096e12c476c83611d9146863c580371d5a00e47658a871d92436c76c8361a1b20d8475450db84be468286cc7b70c322a42543c44f08f5295601c8ecb0b3a28c6076813d025503de01c8ecb01ee16860a18593096a172a07bc0371d5a03dc12e825f1d76168476940f79ad235ac01c8ecb006e3ab452a8ea301ee28c475d80371d5a0e1409f83c081ef04fc0d4838d025a049c07b859894630e8452a8ea3027e00dc75680391d9635ac6b48a31150e167409590db0c762112543c13f07260e2c8848599035604a2518ca551d4604fc01e806d1da600e476584b70b4328c476c45998b3216843b54a559da600dc75680391d9635ac6b48a550b3216843b5838b03d22a1c11e825f04ba3b6475d8a318f6e28c2543c039092e3b2a52aced32b262952530c06900ce126486c84550726530a52aced314c229542d48a86ab2700e476585f90a0e3b3aac8c0391d961674095558fa1fa530c093510d827a4432ac6c9c1131a07d4512558b83c2083aac4c7852525561e12d82690c81526e2a0949aab0b084c88382650c7d560e19f828907c54c3e321930f0c79560631782650c4d55fe36a846d0c5d55f636e82beaa131dc4a84557b81be039c27d509f8b661e4c84f85feaaf3036497555778e3e1c543595575a7662582ab9c79f226155c6a7c893aaadf008c109556d8b66474aa12c547284955ae49d87bcaad31e74ab3c54126714f369e692908e674c843f747318e661a6c3985565874640baab1c13f025155863b485dd2abf41c41f5555da2221762aadc7970b5a55663ea9557a5d21ee2aaac3250f4a20baa9bd5370e0923fe47f894caaa7255448a8704aaa31e743f7554f903e1f5aaa6c5dd235d075641481d4aa971b5c15e55498cae1ee2aa3c34b0c39439e30690e6a8531f44a145545a0ee470284ec7892139550e40487e4aa83541c30e553f84c20c5a43ec0cd06060234904887caa7b541c3dc553ba2621a441e75539910e0d3aa9bc905124954d619c83e2aa67139428c8728aa6307d442f92310c3954be48b885eaa5b51e4898552ba46223b2463c4eb118e2422a94c265042d549e25e847eaa4b0c94417552391de255c3ed552191f217eaa8fc7cd0f565476198876aaa371b8c35d95198a3a1c12a8bc273079d545632282f70e0d544e32292a4aa23078411c53458ed2539c9a283e8a5e3258c4b09231120a18743dd81ef25e153eea7d8962aa1f083436b82b89207240c49154a1a9422582a86c6570c3a542ea8387baaa13195c30d5507920624f2a11d231284554160a6950381ca076aa80d077226141ce37190730fdd53fe16082bd04060a0401454fd8c8e186aa7dc9150e0d53e683b87eea9ef1deca7ac3f10fad427e84f87eea9e705b48d854f182da53be2a790a4a78f1b5c9e353e98fa24fa289ed13d0e0953b63bc87d4a9d7066ca5d484581f203dc3b5400f899e1bfca6a4009801e00240548487117e2112a74c2830466217637c82ec8a031a6c35384fa89f3140435084f88a4b034c42e8524a9cf0cfc14483e8a9cb0814471c6d70c510efe0a0825d070a0efa434c84710d20464111818d058602fa02ac6a30d6213f2028c05500a2013447185baa9c70d6c08754e18d9619eaa6fc78b0c5d213e45f884ea9bb118c456883aa9b7019c2e6547b80d651eaa6cc0e70a7141ae03085cc9fcf3f9c835544f80ce513aa6bc119001a088aa6ac6dd27ed534e0a685cca9a3191c67c483d80ea20f2a57c6b9295d533e035831ea99b1ebc37c82370c7d532e35086b10571532636d84f58f0e1faa277c4ef09ea1aca1cec03f027a03b4036822d024d0e561ce875d072915be2b4856f0ed5531e26784fca94b035ca5254c581f61daa1c3c62104250df61c3837d0ed5530e1c5876aa98321a443154bb80e252eaa5fd209107d52f603880aaa97702a441f9209011d52e63b3875907351fc63e494b7122e22844b187f0a96f1cf43a394b5a26252ce84d83cea963098410954afa2821f52a33d16928cd52b60ca8131291603ac4208849023552ae8d38057109622fc08e800f090d52a63e887cb294f48345c88b2307de304aa52c077013d528e267933aa94324143dd549f91be2512a4ecb2107e6304266ac5410a7a3352a4dc7970b5a15f2a4cc7710f261eec4a1893b246241dc30d94978d0244c2a4ad0c5126d524e417893aa1930cac8645491a446186aa47c741079d52360a383570785522e03a80a8a9131bac13b889aa90f12ac71354859c3a37443198e30a907036c16e922f221523061c0812c8cd3209c4608668a9033e0480785f9201551fe97487d8a8fb479c27b547b80d20f028f3c4b123cd51e64828960a8ef0aac108547585ba036c18b4b2d8d7e1b1c59654738fea427c30051c58fa20a1437f91c507d1510e13f946d288551c63e88339215151be13f83e6a8db1d541f4544d86725132a35c53d0ac151a609f812ca8cf1bdc35954658dd644c274ec19b1d39518e35183e88f470c943d1546186720e62a1dc5a7287645d2a2fc28527d9517612891a6a8b710cc142915f0eba0faaa2cc76f0fb1515e29e93d2a8ab1de495d5453867210bc1f254518d82) (ReplayFast.packedGroup 6 0x16fab2cc02f115e20a40038462acaf4c5433a55c183225702043c69b0d520ae2042c087010a1acab2ac7892c2d594e0728538aca31c948e6564f866a00a2b26c2690cfd592e0138210ac931bc426786cf0d65591e36284c709c9480e09f9202ac8b1ea491b535f8fa24d7ab21d2e321d259060b48165228958fe170963d81b6442a89fd13f0e1142ae3669118a0d7575407590aa85e7019483542eb85e61aa4175563b885a4faab1cc6070dc2246a1dfc6d3077d58dea1986db2c6b1d543f55633a1fe1e1cb18c6a30fd558be4b387f4ac5b08140f6562b86724b3ab14c60f0c1611eab13c6b729f9589609f95c5287a1782b11c6b929ed58863b78732ac3f1bb431e50fda1fa57143b5561d8b3a04a2b0dc1410702049ab0cd2092bed585e3658628a98b03f4a62561580e2585284ec6d5213908a61678228ac2b030c04756138206173ab08c2a70d65088e0ee8222907b073c41e8854ac1f12d403655df8262577a114c633045158362c785c48583130c2e742b7856e1a8c160560b8286164c2e6484f823a213c24550aba1560462b04c14f0781581e2258486ac0b12f423d5603896e1262b00c4c30b9957fe26185caab2f565c0e653f986624fe2afec44f096211daafdc1af03b5171e25d85c6abf3033c271808eabef01cc04750dd8262063c86e811aabeb09ac03655f38a921782af8c14d01b2076aaf7c14d03b552ee06194baabdb01c406180a8abd7211409455e98292579288fc38907221daa1c1c27f223d0dee1c1837b0ed5260e4c1806cabcf09ac1e155e5897e1732af1c01700d9578600a806cabbf00d40c791a8abbb114423c55db84d619ea03ec6f70c7d01ee03d807d0d6557663118478abaf0b3c053558b84b2562a882c38d220957560cd948a836f06dc97555d385620c62a64c4bf0a7122e624e844b090e118c45888b888131024a6455d188a611f2170c2d705c21acaa1ec1b52879573e2bd811aab9b009c249823aab97050c2c78128ab93209c44b83ac844f21b411355c7826203ac0c790dd023157162cb80f90251430e03290c2a9a705349c5d38b29a507ee12281dd03f5570e13582630c51000e45991a70006121a1aec35d0785570603a80a6ab7f1e1c3c18212ab7b15ec6c055bb98e2191c63954ad818a52b2ad5c6ad2b5556e601e803f297156de9168c1517ba105456e522da45a105c20e8ab8ab6b00f407a914502be049aad9c41d156d56c60628d60ab570afcad582bca6d71b6c3a8936a99bb193466e55a58eb21d9c0d681a7073d2ebe3268c7c975b12fc2e74bab8c1618345d58baf0c9a2eb291ed5a5247a370aad7c7230ce9035e06b8077017d56b60658073011956ae305861129615346305860d19fa534467a55a9835e0bd25dccbb9176d569e0a383c0ab4b09441258db2ab47032c0698d48998f331c66555a181b6567e16e831eab3b0d6c1944dc79b8e377c1238dd49b8f09541258dc69d8312d4760559b80c601841e14cf980d201ac1e14cf78e063772650c60b0c1a33c467c865719ed327e670864719c923866518ca10c92327a2ddc11b11c216eaaccc64719112ee63238bb8976b19245da5103819601cc0c7808d2206073aacbc855108e0462acac60b0c1a09ac33d806907850ca63058611065134666f787b71c59345668a8d130cae346268ac6490c9a3452ac9d0bf1105368e30c8da2ab2304c408d4cc9807200d46bb4cc78c1618346648649198d530e3ac87650a0e168a6fbce3f1c6a1edc6fb53c7898619ea969c80110254aae6d591a19c4a17e471650db8c1618441328212a1b31b0423092aa9d9715042ea4ec18c1a183c2c584989d5348240464de586e235ba548c4b908f5295602b88ad08d1274e25c80e109e614e24ccc41b248e24da465c1a7073120ae6db86191bc9199e96983028c77441c176432984c6084a13ac30f0e55077e13a821f03e20ca40ef45bd81de01e48a245a1881a0efe3c187ea876305ac0b3802887271b8c3c9913086c31e2c9e340f7896e436a011c03500463a2a023c82b0b75011634d86a305e1008e6b48d6b006e3ab401c8ecb004618ec1c988450c720d8407b8999008a3b4c8d0838b045e15bc313862d0dae562a022c9990c260d8401b8ead077e3aec6b48d6b00723b2c011863b0726211431c8ed90c62010c02380450f6e199c47988cb113223942d085bd02560d941d8499986c200dc75683bf1d7635a46b580391d96008c31d8393108a18e476c80f7220e3aa486c8ed314aa1edc4e98a91069607d476089990ada10043b5838b03d20d0a86cc0371d5a35a46b580391d96008c31d8393108a03dc8d0838b0ad61daa1c9c0391d9600dc75680230c723b641b080f70f120efc8838ebb2b263aa2011c36101ee00dc75680391d9600f46b58d6900460e4c1c583851d7643642c985991da61e2488395911d52530c76c50d99d7600dc75680391d9643643c491071d52564476c9593a98615cc769559184be564286cc0391d96479c75d80371d5a35ac93f806b096a12dc7698a551d93441cac58a618dae189a52aced91d923aa431690d8804700dc75680391d9635ac6b48a55047a008c0f495930b322984095559380723b2c01b8ead14aa08f401191a11da6433c754836101ee1e241df8ebb29863b64ac8c4b70cf5530e3c490d90aea3b228d0c1430b2604aa52ac06701da)))) (q (q (ReplayFast.packedGroup 6 0x1e863d0952ead830cecb60524b804a009c925576f850e0a0c014576d8a7e1592bb5c4372881004e009884aaed3157c46b8860aecf153c3b55765880e1e2c9bc8361041a4b0cae184bd056e026487b5763804e11b4b6d5761867a00a28b0c77322c15bfe3b996fea79f14f49e756b58ee65ad2bafc6ff09b21acabaec4612a115d6e11b8396aeb31ebc11b839aadab5334b6a906eaeaf1b6427a575588b615928b0c79722c1437606990dcab8f034cae3575380d2019c33f575188b6146427b47418d7a07d432b950d0c3a1d04922574faa12240e4818704ae9b14fc3b984612a12242446b8564ae97227c2ec97498d264852ba3cdf12ad55d163d09214ae8708641d08396ad6b181c3ca96e0a2430cd4b5a473d8a7e1b9413b87c90d765c3c890873d0e8e5cf2ba0c6f50f4e18fab9fc5a90ac15cf63e488eb11e248548eb869507ad5cee3b99538ae630a04b985121898e4482b5ac27d2d695ce6229972eadc75b8c0ba573781de05d2b9ac6f50c7d5cce10c863eae5b537cb968628ae634de41b093f908a65cb29e8c79727a15cbe9bc83612e5b12f423b572b804a05d2b94d4c502e9437e36790dea8331e64a0c57278f5a48d2b92c06700c20c5ab91c0df013d4486890970eae4305f415f571f84ce0c5ab8ec0f52c354d261fd9348ae37063c788571980c601841e057178c9a1c1ab8ac4332e270a141f357118cae34b2a25c43328955c3e29f970eaa1b1adca86570f898e1762b86c82f12015c2e083812688a3114423e570984ce0f02b83c77d0d6e195c29f8461098e186ca9585d8ac6358c41f44f1d8dca1c1a75fcebf1f22065478e5705840e00a2b15c42b2c555c0e2288476a6b34d641f2570188625b22b7fc7970b521ef2b7ec6452df707bc31456f98292043ab7bc041092a00a2b7ac25d04755bce481941ca5fb1aa435686b125f9217611b885ca8831ebca204df19be237b441756f18a7e1762b77c4570ab15bb633e8628add7562c84756e9adb601ac25e96e8a2b7456c11d56e9841e18a2b73c16107cd5b9635e829c9bd337a4b70893cadc700842ac56e18f8e14fc497508f8c52423c31756df81b60c82b6ec1612dad5b6e3179581041d5b660b0944cadaf0ce421683eaa9f70a1421883eaa61755442a0930b12bd508e32b87710d6e53ec1c982f712c6508c15c56d584d612dc33f56d38da21cba168c6ed0e5a0b4491a534384fa4d0ab68d231122a18741488706ad9f050409456cd846e1ebca6683970c8a0e843dd56cb8df20bb4a8a863ead930a1487f56c781da04a2b62c32b02ae15048629394ad871bcc18786d10e560ae432281ef2d795b06141823103d95afe3c9879f17c15af635f87770c395aee11a81ecad73134c04e96b78dba13fa9c2c4c7270a4d32b3cd5a706c5115601384552cf15ad610181ecad67111c22096b182c25abe19992e2ad5b532c15b817d0bc15aae368827f05715aa6135867ea9f71b8c35b83930cae53eab53c27124d95a963249258a39f1be4a6682370c8a473ab51d3212aff2534348957ead4309fca9a569f84f61b4435945db82ae1fd43f986910d1e1cfc2ed569d8fae4494a0d569ba12e4494a04557d8efe195cb44517b8da213648bd54b18dba55f4a5882bca59b131c96656998d861dfc32b96892a0e5072b4bc3f504e20be484b926d2d2b21dc4ac5321a64244c2b49c6b90ef61e4c1c9865712c625844af9231120a207c30e87bb06961f5ab48d4f723a2502aa8bc32707de545a66ec65719b95a261d187990f7515d619c8574a8cf1834a334001806a00029efc7d127bd5a0e3e29682a69f1ae49a753d38f4a4f4a93ec7d124f949fe020927ea22f131c88b50858f924212452c79f11490a062038280acbb12bcb2e53658ef24d92835c19b20d5437607590dc8453092c11456218f265882a75c0c329d500260648008a96f1a2ca5b54578f4a515a951c78925454a1629f9284a5db1df4976568786565a22b3cc6f52d0d55ce3719572ac6f1b34b3c45bf895e16fa901c03d2405573e2069636a7f3182c9fc52e5826a573a1aec14706b9440e098910283bf18140ef482d8f2a4b92304c6091059168636a85a0acd7037cb3556518982594227ac40b09e958ce1ff9632870f09941c355d9897a5762a84c6b72a115a3e36985a0ab571a74ad554e3828e538aa21c403288552f606194bca8ef0984a3b48c182822302595c6b9165525263cd8948926b1e6c49a493384b624ca489c6ef122525063d58940aa230964a8840238066008a543c4b1150d4de63c59378ad1b1b6483a568b8dfe02f417a48a5882e229488d568984e6105c1e756878f4e4c3ab42c66b10255a0e303907f22c95a062179534a69f4d3cab9564f866e593a8f0d15123c205941f4567f90124332b3ec15125c559ee18793faacf3103440487e8acef10343f45675a3ae25643ec557fa17e0f3a140c78b041a2474abf828104fa04040145673abfa18f2b38d0b9226159be3408689296959b63d78642a3f3099c8fc566b84c20aac190566984c2083ab33c92f111a0dd2a55c4bf0b9515d621592e3062d15b636c87ea823b15b42ba876a800701ac03282ab28ee007c04f4001a956000c000884b0239599601a81351051598e10793dd04215986378831e85d30a1c1748082acbf1bfc28b565d84ae04ec414565b8da21cb22dfc13b0f6e) (q (ReplayFast.packedGroup 6 0x2ba4c278c7b0f260d1420883650ee64fe43f9896112be234c46e8905103e5bfc8b092a730b94fe60c68ae92f2a613c63d87932abe257c40f8773254e31ec20887cf181231542228c332e62153c3d88b1927f2101cbf2827b0dba31c4a118c74aabf104489891650dd6557c62a585d84ae1e5c2d4853d0ee615f48f684a3075a22444498563116e22c422584890c921192c2dc6eb2c4161663658626b0af08c41cb584fb09e614cbca5855901e41a2c29c5eb15a1525ea4b87d4b0a3156c2e2880f30a63152c27d84f2f2a614419c816d30824faca268b19170e5a6c5a85851b0a2613c574855b0b8a30244078c55083a614e2d49042929319244a458518bc65e52c27cae918f5501629e88dd120a4f44a0296feb09b1924a0e53ab84ae4eaab51c41d07e20c9cb3796a329ed5ff620d9464af2b2ba463197fd18f5557e5a8917f18e52ba663c8ae92f2a1eac217833924ca05b4aaf57958bde2ba421783390f561dcc6318c550a7e4adc2d4879711b624f42bf87bd280b0444a025765864e09dc1ea53278f2e16a429e88dd120a15f499391609bfb1dcc29e85a90f2e37f490a4ae98bd22ba2b98c3f328a92ba63d587cd0ee6156c5749765082210ec21c8c09144231e46318ad116a2055cb3a8b872e6231c4be6934caceb0fc4b3a5765aeca17bcbca584b8df6201abcac7ab0ee6302463c8c63170e315429f92b707e20c9c2d4879711b624f43ec857d0f72254c24086452f2a5f14639542d82ae1f74a1657cda2224fc2bb2cae90bde5d943d586fb102a201abb2c7ab06624994368923718f2318c62a97652f9a31c44a9934cb09342fc9fa56ed841e5ba4b76584788325a42c22c25b06352ba66048b1918f2318c574827307e651545c3894d064e42fc9fa984295d3302458c8c7918c60fcca2a8953129a460485f8ae916a250b4c21c5f515a150b620c942c95d31eac21c93f12f9a055c574584182da4b8abb0c33b2ec160fe9b586db0f9e09ecbaf583d92c2242ac1dc27b2d8560e6a93847f09721cb2c1bc7830c5160d63d4876ab0671b3440487e2b06307bc1a64929a3a224a2c16d82d0eaa46aac15c16d215a20043f387530eaa60aac17c16d0666179c9ac582db0561d4c8d5582b82da0fa4c14c6b10bc15b1e2308773116a234c90f87b70acd04f609e96c6b04f125c3d686f7261d60963739682a5834b043f94f7b9ef63c1c0ca8eb0ace71bb4b3948798c0e1ba41108878a3571f9c8d587eaa29f453c8ae54df8dae537ac11c66b284159ce33596730c4d608605e82ea918f1b0423086cd0f961bcc18793f704f61314a6582bd03de022c46393eeb03f055ca0785d4aa671b0423084c70dde1b348ae88ed2462231490f86452a656076477915cb03705cca7d5819a42a605e8aa93daa96f1f14a5b5815880a4622b65c7c921325b2abb7d1bf2ede1782c09d077072560463d79234b01f05b4a26580d84b208eaa80d5011299602e21b90fab0131f3c37990e0b00f500c4b091c0b00b227cc0254b7a96e1d2c90a91d7300b2584a9d56b5a2ca5ad44af54b78d2a52dac01c53721c9600605b8088afff0ff4b155675acea24da8c7c6f3231d58ee0b0963aaffb1e4c994569f8de65a7abfdc25b062d5fe6202816d21455fde3e686fd231d5fd60b693eaa99f0194a6757f39da6065479b57ef8db25fbabf8c78725255fbe20287e8afdb05b483857eb8f56201abf4c09b062d5b2eb65892eafcf19ac39657e5880e5f52bf1c4d3214a46fcbb7c5550aae5dbc35957e18d9e14b4a634ae98bea17bc57457cd920a23742d487972f995f7e8ee93f0afbb0ccc1fe97c6afb73b1479281951f255f6629697d7899e13eabeac30f230b09ec8c257cda3465bfc08897cca94714b4a5157d3880e0ccc13f9643123a080c8f057d1897211fabe7c1ef0f064e3abe6c3a121f55ef61ff97bcaf971014b1557c9880a09fcb4057c788664b3aa92c7992a495f1637a863caf871e5ca499160a7ef1b6c9b593f6af8312ec23f40138026046abdfc7832f731b4c31757b78b661dccbae86572f6e48c439f89430f715cb630597b8ae0b5c14b9657bd88665b22bddc4352f3d5ee69af83330aa24f7cb968169040e49eabdbc77308c24aa4bae50bba1764572bdac43523c55ece32294208f831dcc46989050f821ef4322873f23fe189a976c53f25d94b9e67c92e6af63155c852573f8a7a5cfabd7c53d27a15eb60b6828525b95eae10c9234af5319aca6654038c0e500a853d0a70c515e9e2d49791a2c25d56bc8855ea40f1ec490354df841a5d54a6f57a58de6111ab6bc759067210b4b6b817124ca05bc8a257a38f6249f2bd0c161088d5d961b087232ec95e7e0b093eaaf3b44449a6579b886e473abccc6f70c795e5e20392c2af2b1de43e197938a7a5d12b65c6950e8e0f3a119c2332d9514962558524a5bb0ccc96e57918c8a116c313578f850a5e3621883e68abb1ee42ae9508af171914a665789807e010432157878d620aeab8bc6e12e2d5e163269160a1931e64864485190a20572bc1c4c709d15e060b696aeaeff10049b9577d83c20e6abbdc1e1047518de370864d0f2a18dabbcc3fd26e55dde21793488c571b5c31557758a42032c384868f09d15dce017802b09d95cee192973aa42348440e75771805e15925a3c64d0f2a1eea5a2cb4528422d1aba2c6072e89) (ReplayFast.packedGroup 6 0x1cf45e88c0930ee31ec20b832b25f646f49688c75253631c43699880a5a33024c3b8c7b0e7a2f4420b92fb0d9a620250fca1f25a1620697d873d17a213d45c383bb0746407ac3bd877181161fe1108636b0ef17d439e8bd10f321dcc568987d18c617bc3e4855b0b8a61dc62a587d882a614e19587c90a7e61460ab973d0bb2431634b8693218a254297dcc7925f631ec39e8bd10f324ca4631985318f21cf45e8879925f631ec9948c6330a2203c2119489170e0eecc3dc3a32045614663c92fb18f6203c39e8bd10f321dcc604832b082e384cc2885e318c614fcc3cc7c3125e48544af8953292d4bee97d8c630bde315429e8c790e7a2f4495b88db27a6610a97dd2fb181217bc62a85ed15a214f439e8bd127a6236449d873d17a25224b7f83a3170d4bee39e8bd118f21f0c2ad85ef0b8a315497d9842b0ef1cf45e892fb0bda2b4297dc32b0b5214f43cc8773082a4f4c70692faae7b105419581572e7918d63268634b0eb1e4c8cc50b9a1725542c39c78707fe4fa2c38c6e32aa160663e387ef12c260644af586f88220e4ac36c3272f871dcc29e97c2b0d7183433a8e3eb0d3490c93657998f5e5e62bd3c53d2f4d5e4641788cf12765e42c33c129072961960fa941d30c7241c1a95861950e13dac2fc32704e607d41ea9593ab260d4ac16c41d2a2d59f637687af264d52d62d4853d0ee6234c4829790a80b20244a052cb864e1e4c574c41b0dd609dca5a47a18ee614f42d4882f23f91cf6574873d0f261e84965870128090d2632b86b70f261dcc4b18961253648c4482861d06921eeaa02c7ed1026302485197ef080a58ac6198b51229f1bac8a752cba59614fc3d0873d0f262ba463a8c09080a0ce4b15981516a22b44a08895f22aa0efc63894050d0e1b0c2ec967d1631501639e87c50f261dcc29f8ae90f423024c0a8ad1080a58ac5a8941112c2257c8aa915d18660efc6388605242a1b343f5874d09ea2e1c48289632462501463986ed264e3154a518b192f665072a02c649105a0d2430e52cb8f421cf43f68ae92147318c60484053059217e45d88948f431e8442f4d1399de5e1468947a18e7a1e84371870115d21e4c3f68773280a204c9818c71309e102c2068b8716320c9c965929b0a7a428c898584f8e021fb4409930318e21b8c3c991ab0f0e2e1c193929b0fdd1e863d08c74a147107462a85e715a11e8657486cd09ea2e1c19387730e7a1e4c3d08c710c0a1f148518c3308c2178c62a853d0b525da2851c6cd09ea2e1c19390a307da1034c2782731631428e36684f5170e0c9c851815102c62b4420e87f312be42641eb951704ee2c64c1f8b508f431b3451087c50f965a3c1df8b1907da102c1398b87064e613c61986c930be106c20e8b5115a21bccbd481630bce31ccbb78c550c0e1b9c262853d0f41617ea5b853d0bc63152c27ca2130be106c20e8b5115a2058cc27585f879e475c4b387f2964f1af435d8b26b00f485447585d2a507158494185d2a537195c30287930f8a1dcc4b18961246224142ae9214943f0fb4a5b485f98c614fc39e87930fda1f145748773143e1c04371940510264a6c5c3832710be103458c92cb2a634c0c63852cb8f261f1430286572a61217ea028773219a31c43028657125e217c49e92310f7618741a5903aa5375d5c8a78c32943f318c5748c750a7e287c50e873d0f261f143b9929b15a24b2c1f6840d08162c645c3832730be31c4a5b841b16a25ea4c038c72b0bf0c9c13987930f8a181436181f510be1d2c91888751116475ca0e926d053e0d341e7865f0cba03341d5841b258d4b2e29f87930fda1f14574877323560efc3a6878718e22e1c3028327125e236c49e895f0be231542d491612aa215f48e086450dbe120431e8c72a5371f1420e92d107da102c47492cb170e227c345929aa5a31fb43e291ab077e1e1c6388b870c0a4b443f956f38dca195cb798706afcb42fc480473d98f617d439e54058d7a1aec35b8b1918661684638473d95d22b44a02841108725f945a885ef18aa61843cb853d0ee6055cba58327170e5d5c2058c330e7a4c6463a967f18e15d2e0ab87c927fe5cf4ba554178f0e102c3f2540595a21eac574891318ea617c5a886e5282e302419c9433080a2c6417c86bd0bde3154a0289250e0e195c1df8c70a82f2d444898c7515a21dcc2ad85ef0b8a31542d4879730c214f420c8157282e1cf41938c332eae2e1ac2fc7ab15d2244c63a86fd0bde3154c2f98618bd2318ac2fc7970a7a2ba4be58c090f921f2c0ab985f170e0c9cc30889f11d6176434b84c527ea4fdc1f78b18b0c314f43b993272e8a31caa0bc7c91c1a5cf490a85d9113e505ac2fcae90ee65d5c1988c332e1e23ac48288ed12225b3463986372e862d1ac2ec66b0e55613e37987cf0d9e5f8a494c3f312525152bf2c42f18115e563d5984a95d32ba463c56a38dae441a82cd05912c1557e3249160a7f3034c12b91a895d32ba4bca984f08224fe419c842b18f62d443c986eb2262257c40f9489170e425cc208b18a9132884bbc53f9b09e2ba49fc877318f61e4caaf841118122b445c3843707e20c9c5a8966f2911557e3c9877318125a8c5c354238d520af29fcd84f2f2a2ba43b98c7b0f264fe42088c0915a2058c21b8b510dd644c44af881f254e5cc46198b19080e02740d8818aa7f3))) (q (ReplayFast.packedGroup 6 0xfb4436d68723ae259c8de486787460d3a112c86d10ce089441681f8a57f1d142ec511b970a2e2429f940ca1c70cac20b966f0fae446cc4b50c984f60bba156c7ad0df218fa150c2a1055a1aca247c66d0f5a1bb4247863c9ffb181423097689bd3025c0af818a943f025c26a84fc918309fcaa5473d8e7a0cdc5e8455d8ee65e9a19bc337143e15744608c71080a4332460cde918c60cdc50f855d118231542d492ed2fde30ca460c5ef143e0cdc2028de918c631ec4608a1e9bd3287c7fe8336995f0e8ca1a4a1f9bd231ec50f83ed18f21dcc8648c63195e1f62864cde90bd231ea6f4cc790f3237a49948c629bd337a4208890b143e0fb419b8961291262345c350b3b0a24afc46d502584fe0c5a657cde9066e10d4568895311ba409250fcc79143e31ec6578c63066e37a421a8ad1256e236c812d8511bfb17bc62a4caf866e28849b94a1f98f20cdc510879926524dcc631455d866e287c202855c943f287c4008de8943f15743a18c6318f6230629f87c70f3237a420887730fe64b044b08c332eae15b45c38783283218146384743866e3ff42aecde9087f2004407443d8f165c1219bc43d07da409419b8c09065637a42088773081a102c58c8b870746545c44f8887069a07d4a98443da04a0cdc8668c710c0a302419587c90f321dcc8a18c33087a318c29f921511d6457221ed025066e433463891431866287c3cc85e50fd2315436685a9195e31d219bcc090f3237a42088773087a2b4421f843d066e0fb46f48ad1143e3024195879908221dcc2f28c550a7a5b2c46d9456887b409463c8a1f18120cac3e48a210f3237a42088773087a2d4413b85e918c614fc86483f107e62e1c58c855d18e20a041b08c330d8a131c3a18c750dca38e4a9747438dde1b44335874318e5157663c853f18120cac3e487990ee6621219bcc090f3237a4208877315a20cdc21fd85318c50cde6f4873d21c610fc568902518f2287c3e68c0906561e643b9855b0bca171462a853d0b52045c6fe8b19216631d435c8e351e6e5cec87088c1025e2e1c2ae83372f2d42ce13d90b318e2182c365975e9bfb0cac3e483f3276a37f444f50b386561f243029215105e227c48093b530762c62812cde91002287e6048de90e7a31ec22184412166287c1f6985d08162e1a50fd0b318f6287cc2787e90d9a31d250fd0b31026287c63183bf0de61b3463887cb14421cf42ad81632fc613d42f3976f18662e1c1dd85c518aa114423083a30b524092859cc7b06561e646f484110ee631e440790b3163209ecb618c710c161b5cc448c6331331f3cbaf5897acde4c82c44c53f19dd5b0e195841121662c6435f96c307da4954990911b929a1a4485f911aad87104413d9635269a31d44aa92312d85497637f93f690f30cac1eb47438dd2088430388792a5e0bdc92e8742b0f31f441f487672c9161463cc85a927392bbe3268aeeb07b05b48d7983d0316005402c96af013d60f60b691af2ccf005cc44550186561f1cc28519b8da21caa411c3f310464ed2689c6ed2ccd33bec3c86830d1654043ea4caf8ee611848514aed92c238cc90a4641a8ae2374c1e455d8f3215746f484110ee62bb46578cef254e14f42d4811712a6223c46e8905233616048b08d130432120432287a70c815cee1d183f129ee5cec4a9455d8d721f0c3b987d5310a25544a99231120a1572ba7c6572e9d5cce37a87a72e655ec609791792f616256443834cb1271bb49935891865642cac47d6f70c855cfe3b9973eb11b0e8cb9d588b8d721f52c44c05b021d06d60da93aeb10f07d4a8658858c0a4eb49a6449189221162c41c03d00760712c40c5cf0b4561de3d697aab0e705b4c1483e6af2316a43b99790b0bb0e8c20b832b0f265cecc0252d1882e0cac2f0815125a21fcac15c74d12255cd613988a4ae0f088444f888f06e94f6e36687832ce5074e4a9894d242a46049ed41d183a2012c0e956e7908a04ba119c2830465599e365985cac6b1b8c9a753d184f6543a97dd38707ad4a6e8de981912c21a2c90a455d8ee6195c2ae50b384e60fccb9891d1079d428e32b953d2a1137a697d929b1bd23ff62e883c521461014c154de99bd24a6c97d8405216537a6631853f0f8e1cf45e887990ee6156c6f48c7b2c6a3ff42e28c550b523834485896111ba241490a93d106d25bfab1acc631bd231ec94d92fb0e7a2f44211842115a22d448a7c285080a5b9a7fecc631bd231ec94d92fb0e7a2f443cc8ffd1bd2204c63d853f0f8e4a6c97d873d17a21e6451087732d6a31cc3d69873170e0eec1d18de12cce5b8410c893d246a1914b444ffd880a0c8c19292cf170e2d44bab914f186537a694d92fb0e7a156c40496350b8a31542d48de917a21014b838ffc9bd331542d4855b0b8a1cf45e887990ee60c8c1998b8707760e8c6f496feae0f5f1c1f28b5102c2107c5684ffd97a23ff419998769ffb31d4be3943316a22c6418c82f91ff958d663a97350be62b4494d873d17a2107c5a8828518ea4bec202963507ce1b4c36c815118e25c1c6195635880a107c5a896352f8d5cd639e8bd125f628843d4929b30e62e1c19283a3077614fc3e387990ee63784b709667127a0864b448b470c8a5cd46395877970e0eec1d1901c943f14fc39e8bd118f61e643b984170656287a962c77325894b4684d83d6a537) (q (ReplayFast.packedGroup 6 0x485449e89530f7a4a9c9eb83a324912ef60098bbd0c0a181c69498231a612ef63cc87730a7e16cc009832b0f925b84417893d211248ec69886491a521b2c5de5249947e321461f8b9305022c92552c01318de32dc552511b882a5402844c79912765ecc91d4cef86564922552caa5002632641f6853f0ee61e6419587c921121f62552caa5197b203481d4bbd8a7e1dcc009879906561f24b70882f127a233c3dc87bd0abe19141d1845b27ba2ef2552c53f0ee6004c3cc832b0f922a946fa90890faa4a9c35c8cbc954b33bc29f877300261e6419587c91bea0fc41f98aa50d721f54844c953242a203471c4aa5954a2eec1408b309beb004c64c4cef8f920cac3cc80130ee614fc64c9885190932de65b8337002631bc2d9877300260cac29f8cee9be320bc49e88cf1bc35d5491d4d25990a3ff461f4cef8d9a1e641b284f519de2e4a691c3a32e8d32de0098c6f066e32dc661c813260532de29f85b30ee6004c3cc832b0f920d9465b8cc319df0e8c3de893b077637c265bc77309ea5d5c35a8cef2476250c49e89152dc218143458d252a3232da677c53f0b6619146778d250c9a50846914cef8ee6195c7fe8cbc99872eec5d989318c0a524ca9848c7990a195c649486784ee0f3a1ebc78523550de6187965a802746f41bc876d07ae004a1bcc37900261e1c1ebc8670fda46aa1bcc41712be42641bc832b0f32219c4b089632462004c49888c7120a1fb419b975f0b661ef41d18b05170a09cc1eb91ab02a21d4c576c4d90bc124c63c287c920ea1b4c3668aed12622c7ca8b8b8c95db2c6ca8b8b88918f2c4ca8b8b8086f3004c20483788e8733442d68cc286f3004c36d886706f21db43f5437986f217441b283bb15da2584482888f12be105c3f6879906561f241e288c70e86446cb5a96e107465a243028de106ea5bfc3228c5718fa110410c82ac8e87241444784170f320cac3e48b81188e1d0c1d196890c0a20b41ba8645242a312410c85412e4e3102463c01310ce0efa1bccaed12c224143cc837918862e141d187bd0b66318a3a1cb81188e55f462543798f32004c36d88670fd61d4c1bc874d077e2bb4c2787e915da004c4b0890512c6219c20b87ed0f320cac4098cef118e42243a148c796fe2e24463973b166933be482888f0f322e0462383a32d1220b41ba86452f563122576c0130db6219c83a401392be207c20b879906560f14009876f281a5da4576920d021a2c4cc4492a7162e33bc5884aed95da004c3b7832b0f32105cc4e92d12e5e62246fa8c46ae5f4b444af881f2e5e4d34632572f8ede1e6467792d112be207cb56934d18695ab63b7895f103e4a9a968c76f12be207c4b08905082e1e6419583610c8a1eec1d092d12d5a5e9cc448a0f050230b2968c8670f324b42b56ca1b254e0a0461852d1841a041c961876906c24de425e86d72d5a09a4968972f09a6601448e52d18036137403692d1013209bc15f589d95da004ca0683f10ede257c40f84170f320cac5c09889254e2e145bf8cef89a633bac3dc54118ad37d635f93e095db04340098aed281a0fc44af881f269a2e22576d40d07e21dbc4b08905082e1e6436b810d13865e9c5bf909d08ea0274991820509fe13548b940139bea004c57652fb889e11e2843d09922aa4bea6fac10d1be929863c48a609beb004c4b0890517221dd48438c788a8b0c3c396401380266274baf8c4e802704343f6880f313a15e420b8365077661ec5c883650fda0f14221818d12be42644b08905111e221c20b879906561f241d187752a2e37d490a81bb0a8615147ac815b00256276c4e989f18d962862d68ccca10f1e6462f90871721627ec4f8aed8fda203c62f8aed189d627e20b87ed078a17acc4f55a9836256a2c4fc80f06ca110c086987a84eb1b443798274b0f70d941dd987b172162762f18c6cb1371bc428b5797817a0712b7dc51d0d761c22426c6e30e090de634b9796844b1e24b7d988c80271e641bc83a32d120ddc1ba87bd026a046c125884d06a200b40098224b11b221c1a857e78dda5f9a1d2c7990f720e943de4cef882e0cac67743a58f6e17fc2fd80d3095a0e92677ccef0a764b4434493e0b0bb4cc42fd5497927a24ec40f9077292d614e23a96b8a6471e2495284750c8a4c8c2bb56c3920a5b0ac28c6f127c5613e04e84d326e25ae425c847b004e114ca58980584de4b422ddc1350b750de601b803506f154561b095152a1d5cee30286c12e755f8e3ba834caf4f1b149f05797898a4b42bb4c3f3281924c64828930aebf1e643b9929aae771f243758277122d5c163c387e6ad971dc419583a303ea545c1f79895113d24c630287711262552ab61c5b32d8e1ef210ec7752d11004e3cc837506ee1ef410e813500250e961d383a523515a1e3e482730d7a245a94dc32b0f9214fc94d50878b5a421aaa5d5092a62116caa4c5a50aed54c63b89548a4bb1f2c92e54898a3a17ea576c73d0b661dcc3cc832b0f9215e429e85c515da46f29dac7710d821872433c3ed10ce50349da953129122e42a98c3ed082e0cac3cc9805110e0e8c3ba834e844b077411248e98b5a17ea2edc8e92136176aa97c27b0de60c3c1765489880e2c8aa1ac6b105dd50363cc876f21c5219e20593b510ce1dd4a06486787da105c1958799300a221c43393b5081650362068b04a76b) (ReplayFast.packedGroup 6 0x2d74bd58413066e004c628876f06561e64be28b9319de5a4444f86bf0d0a1b144828c850a764c8c61f434f844a004c19583370f32314464c8b5d0f0a5da42098cc32c4646acb708b9307da24dc88d9707113e3234443866b225a07bcbf1422580260f141b2834f0fa65eac1dd96e12f8a0894207880f2031089600997ab17260d3cbe296e1066e31443b7953906561f243cc86d121d63184a8787890d065f3c2a08c6f30a630fc83e8953120a0894322821c8d07181c3418c8d0fae19ac4a997e70c51543e00990eb18c25eac1a797c52dc21dbc3cc8c8524aa254c48287bd25b316b463d50ebaa720c3c3688013069e28fc19b8c510fa61bcc1b292d9190a203c397872b1a2619cc33890eb021201b296cc0132f562e4c1a797c52dc249544a98905043a20b432294211919222613d830f080e543a1a7d5390de61c04161801306560cdc3cc836518a232643c297690d9a588c63d91ab164a1f8cb708b9307da09cc3ba8889069e321463085ad0f7a5cc449e889f110a545c8ea834d08222b740f7912d0ce619ac39180bd25b160c62638916ac47102c3669074aa73004c1958cc30ede5eacb7097c51726324cb11953912a55d562f58c6ead9704346284cc380265eacbaa96cb1932330c6425805a25a562c31f57cf8eea1d2c497888b127a5f3abf3c88730615b2e00996e10f321dc4b65950d164a07d45c957d988160efabaad75500265da464c57cf869a5bf43dd57c587e22e4abd5c10d2ea9176e20e85daaf4f1b0cc2657918c1661aa8c7c7d1231d4fbe3be93eea1c31f3c87057638daa5d8a86fc7cf21bd002624f8008aeeb1b2cbf354518efa5142bb8c779254d5c9e36797d8a7ef1f2c9fb56d78d5a5b5a90fc77d243d5aee19d96baa83b1b0ca0e5689880a05b41f487552d12256a3fdc7d10ff54bc63b892f09beb1dd49ab4a3b898219fc0318538869f004c6fa8c9900260d941a7975522fa102cb708947877640ca1a7d7550f0a0b0c00987990656204c36691ab09ea0fb4b7097712f22251c3dd893d172622141a749478d9209cc00986cd09ea5b843c291ab07da1c04bb4879906561914bba8a3d14762e4c642983703de562cc46834d2e4e21cc4458c8d05320a7c4a386530caa033496385b90f795e4613980132dc21c04161879906565dd4444ca3d147622245c95775802631eabb8c0132ed22c92b65c0131925561635d851d118a2454bc182950e194916031867ea4271b0ca0e81f5248937d690996cb1bea5624baa5213a426004cac28c3eaed31034b42c6db20e9222636181f5069a2224445923110ea251ca0e926d053e1ef432f865d019a16e496355858026326440997552d0a1f2cbab80132ee25d543c287ad0c1a151c3b5836507765b8437c958516495a16b4292a4ab0b2e4c64281f51f7a0794ac25755866e004c6285213ad960cdc00997551932204c19b80130f320cacbab96e12ee25da4bba8c511726151c909577580265b845c98c852ebe2c92bb8c40d2fa95da60098c8ca427427499181ef242624f2bafc6c30c925074a83882caeab32641f6968d18a15cc64438905069a5f3c3df570786565c1c67757058f5a4f6ab70c3a317255b2e0098c3eacef1b6cb3b53d38f4e5f1288dc013190a5b2c592469591d623c490a91d70d2a0f52411c6c710452ef6208891295fb1b3427a4aa599325d5c61f4337866e14f429f8aa518a617a457e47a183ce09021d2c2d92ff50cde6918aa50ab6171471583370ee61e846918bbd0f321f241959885154a4854497882f11f2254c46d893d119e4a9c9eb977122364f4cb9783a4a75b0344bba511b98ae28545c18c2f05022c523d0cd23154a156c3d085c51c551e8639e8aa50f42317c51b8a351a461dcc3cc832b0f92485449788f911b624f488d93d318da17ac56d47a19a462bf43d08aa50ab62024692c5c520d11e866918aa50ab634942e2879906561f2471587a0a493102cb824d259a462a943b9855b0f320cac3e48c5b18be24c462b87830da60cdc2e28e2b1be1348e2d9873c95fb004c5528afd0a7a318257ecd23154a1dcc009879906561f246308c3f0b52349457e96e119312bf657e86cb00262a9463085a90ee62ef495393ad1725446e3cc911b0749348ebaf8013154a2bf4baa832b1a461b3c27087730f321f2464c9885177a32145c992490f165cc4a5a8952aebf004c5528c60aeab16a46304d238ee61e641b2975718c20eec5c985a91a455d1e8aa89269be316cc3b9892f1be15cbe01c80350b014eb64a9878b29692bf600987c906561e643b98c93154a31842d4853d12623214b708c99101a2bf471c93acadc3004c5528c610a7a1e6419587c906ca1e0c369979109ea0eec5c983a31bd95406a80934ca58b192496296b5aa0e48eaa80c6492a014dde0329376ad131a843f552d18dc219349684aa58bc62a92abec8f70bf554dea3f88eaaa331b843825501a5d248eaa49c09d056d2a962f78aa4a8ff1b4c3c185b30ee6234c4828de0a81b116c32292b095fb1f543ec92a727ae1ae41f88a2f18fe2e3458f828118712be657c864d15f94f765a482f916214b46a9b923aa1132e34694cb3505f22c1265bc3a316692ef63cc83a307e251fc3de4aa5802632dc5528c6f0ee614fc19b85b3177a34a434187d51a634d5c4a94d298ee61e6429f87c9065662142d980132dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc35c8665075a23cc44c5095885658ac1acc35914493b0e25b82650cfd33ce3b6874d25ae4c9c34389530fa92cb6596873c994b1ae4a764b2db15a62d42d998a30eda2cb44a691811d852cb63c598a30ca662b42d993750a7e1bd43b6874d29da425434388eb25ae234c2af845b0bde1ae46798b2d194a0274b934ec38a7e34c484a4b29ae1e4444bb84a258eaa1d34bad46558e321aca329c73d0caa1e2c6428ec30f16628c63e86e90f2a16cc1a2876d1652302c19b841b2262525c5128a230ca62592594c78b31463b0c63e879526521ba43b698bd12be207cbb893d718ca1d543a98b28b17b44c463298bb88225fd2c5cc02f0acd2ca6c20936f165162c6be694ec8cab62c439e4653904248ec3de86550ca662de2ff85fb026e034cae458b1b16262d63c598b38bd23192c58c5b331461db429f8d310a7e4254c57d35711d53b0e761873caa5f54bc368830f045a1cac39784c10cf56026367918ea3a72b4c20e8c0a9d871e2c5a98ec323a66024c56c78b190960263b698a30b6662a43ca878b0ea26022c55d125280d602699486e70fde257c40f977127ae47de58d8c7f18ca602461a4ec39d86474e3c58c7ca1c30cdc6064ec38f162d4c37e98a30f161e1c3b687511d8624f440f92b72ee21f546328c3521c247da761c78b14462894c55843906ca1e543f685b331461e341a2876d0eaa1d3491d87bd0ca619541d083990222474c09b83ad1122225445491a70396031456984290be606fc2e28ec2a3a7474ca1d8c650bca315ac55c78b16a62f4c19b97dd181562a63ca86b90c9a556247fc6b90c6e23fc3ea58a7ae4a44eac52c0d9017d59c6b38892cb1471e2c3c38c82a9432a1c28b4ce38f265284c3a4cdf98d6195c6324cdd99be339c3248ce2993f337464f589f9896311c32b8c4cb13b19343238d26b12b07d4c434349869261d2c46d8753113147485e5887a2ba54aca28586b83323b5a99fc7790b661e4c99f5853896a1262c27c6d92d1a61360c484feb05f11acb5c58018a121acaaa4d5490bf55fb6963825304aa1eea94ec6c50e7e1cd494e928ea86344cca1887f311de1cfc94757e7929e1802900c6d124015ca60429728afc7038c19057cf8b5a41a2bd5c8fd228e4efc3fa88ef0e6a1a0498657a1852a39eabc6c07f02e95db612b81d4abeb1304afa575d8c8a5072ba6c7890c515cfe36584cf08ea330ab98c28331315c1e1928781125d5b863fa92b712bd5b2e29f8560ad23175c2089352acc3145c05e85f6aa731cb439886cd101d439e37b874d0e9e18fc87382d384b6079c1698238978750845e1550fa2c251e4aa854d7909221aca6b54af80e2029a9f7c0db2cc258f29b4c40120f94bbe06f8320a5b30a14c0052c382c253ea92cc25b05e9471629f855ea33f133c661c52d09ed2a963e392910a824bba1a8c3511932089460a8799080a0efc6428771154a314483a8cc32ed21b345928c932a1a07d40868b92954b089460a8a3f06a232648758c6f0a7e10148cf8151077e32143b886050f8e47145528b93283223ac2ea51c5844a305451f8351193243ac637853f080a467c0a883bf190a1dc430287c72e1e5d344758c9328321b3427a8b92a33f089460a835119321014a738799077e32143b8919f25ba0fa4b708b930eaa1fac36686db1926621c592519f86a232641128c15080a0efc64283650d4609fc27a8b25042a0eecb708b93223707d47de50ebafda5a2283ec28502c25e3280cc6dd04fe100448e809d08ea08148f084fe99870434b704627a12e0fd40fa989512a51576a1997a125c50d463b78225182a1e641b2855d187e4a9c4aa8953129a48c448888d3120a46041a88c930c4e0ff4199901907420434628975d190a4b0c592973f18c2330cc178b5d18de0a14b87815125b94066649876f0f761ef45a38645191a508463085a92d95189e3b787992dc21eec3de8b470c8a323496c90a686a31dbc2ae8c3f254e254c48288870f86089460a879906ca406432286272dc22e4c3de832525b23184a108c8d105a500c64286cb06a2178c63743518a7e31443c4862903de0d42313c76f254e254c482895524621b1483e83a10f7a189c96c8c608c4f1dbc9538953120a1b144aa923120fa0e8487583fd0c8a1bc446287d3284260bc6468c6f105a3214365862708b6591c28c880f0e5143ae322878b0f1a3214628864921d541f6322890511a60434628907d0f16321432496c721d73234b7f90a7a842318283ec10d18a20ccc1fe836303de4fbcb9f8c8518c21b2c313982f08b65db463750198ede157461f92a712a624143cc821d17260434628923b18f515763e9880f044a30543b784cf20fa254c48288d3203219142ae89378a5a1bc48cf455d8c8a324c46389370c9a1b546288c8d284231842ae96ff0f165b8283ec7d527ae4d3435c8b25190a324c3789128a03328fc1128c1506ca25544a992311222241410e8b9307fa4064592907d0d461b5496e8c852d7a05f481d82971cf541f61128c15043a2e4c1fe84cf0fa228fc83e82850dfe4714b2086b2a0fb08745c98225182a1f441b28b5d24b232348738289304e31848b096caa0331b74be993490dfe5aca677c28526d1330e3b786e530fe0be464697b3295d24de32292a5118d1a16b5e922326991a0e1af909c869f1b2c689866b214d08960098225069e) (q (ReplayFast.packedGroup 6 0x2b1e4af881f26992a7656789ab8bc62b32416d1c1105a25824a4c16d30524b72487cc07212a2d3a416c905121e250432987550e9a2524ba1882c8acf25042b3873d135529b6899941a9357159c3c68c4491e724dcbf092612946037c18e46658b5a160a2b3c8f3158e159c5b289410f26194c3c6876d0d7e4d349f0894d08221094211907723822d2c1acc78d0eaa4b3c5e583591891159e56383fd0ace25042d988f30f26194c1a2876d0eaa1d4c53686bf2f3a4ca49f0933112a6104421288d3120a61cc96798b924761ef44d5866494db2b1c1fe89410b6623cc3c986530f0e1e343b6875514da138497696c311f225842ff87f32812071c208983d259e2d9a536c787187a1e1c56383fd0fda159c4a085b30ca61904536878d0ea21d3c367880f17b641a4b1585c526ee162c378852d25fd29b63c38c908c831e4cc3a94792a61159e47989410eda1e4c2d9941b12c224143de83a70ca648ec32f86490cba257c40f979d2a62259441088d30f0e17ec2ff98b901a6159c54e8057119a5b1c29345678f0e25043b685b30f26194ca0d8961120a54c44af881f2f3a48ec3228965104217ec2ff80d311a61ef41d3865f0cba108c32098b914da2324230856694db50845364ac791e625043298787158e506c009895f103e2d14bce8c12968b1e344a08ac70026300a563c8f30ca62b1c4af881f269a2d1211ac23526fd2d165a28b658f1a1e1c6274b4591e62b1c4b2882112be207c4b086532f3a250432989050f2648ec32f865d0eda16cc3de88d30f0e0d14c5c8a37316d2b1e4a087930f0e1e343a691c10fde1fcca0486810dbe10746018c13158e254ca764ac7981a2414993923b0c8a2f0ca668b4491e723cc4a086530f0e1e343b6879315822b6c56586bf26524f84c5d8ace91e7194c3c3878d11e6257c40f8adb0d7e53b456548f39282004c3c991c10fde1fcc34086eb082225043c3878d0eda1d5456a8adb15962abc55c88f329d925065b292d70ca6523c4a09255129a460435f878d0eda443c563969d17c2443c6084be1af5a0a141fe92dd2c5605445f093f117d52b1e96b948f0ca6250492a894d20ee47048718b6505862b1cc60945f157e1044485510fa1c64b5c329948f128249544a690bf20ee341c20e8ad8a1c74b5ca47876d184655a42f88c5c984717ac6354b6592822d9496b8653291e49544a6907731792d9696b8653291e250492a894d20ee1afc3b690e316ca308cab485f116c5438e8e18b5898471bac3fa8411221e05846084b658bd62d946114941a5ae523c32986bf317e438ca76894d20ee25045ac8c1115f71bacbad4941b17e304496b86530d7e438ca76895524620fb44a08afb0f0e0fcc407983b164162fe3c68c4d07da4b5c32986bf291e53b44a69077317e58ec83e8b5922de2f62c5fd2d70ca61afca4794ed129a41dcc5e962b15b2506c5ec587da24a1fd2bcec6bf29d951ae2d3946aa91f250464b539984e610741e94b6587fa58ec83e8beb22de2d92683c7f50fe61a44a474941928233f62f48c6a928317d456c85ef25ae1db48718cfd1a0e250420893d7129a46049f88151221f4fac6084cfd8a7e4b5c67e86529a0f438c5908c1115f6194c3a8874f04fe31dc62e96490b4e4bb461d4cfd82ae5e742ea4941a5ae443c3c68c4d18224b5c3b6894127ae25348c093f102a220049f5494195f6250429f876d18ee31745ec85a72732236c673c8d10ac133963d2987c999701a40ed4bf78a7a2fda659c53f08c215925fbc5a70abd2bee3c68afb18992bde3238af68a430bf4290870895f71e1c57d8c9496d3169c6804219843201f257dc653191e1adca768d07191e1b8c4a690770fde1e7462e8d07191e1b8c4a690770fde1e7c3fa8afb0bce2f6456c84111a0e47043c5940916b232cc6444afb98d6341c3c692d71996339cc51932919fa1e7c3cd92b717ee321c4af917f16d250242f88afa999762fc68392d70ca61e343b6956919964d344a6907723324704b5f8ce522fe2d84a0485f115cd63065638af7212a2ad2c5fd2d71a0e4adc4af93290f361e7cc518bd918ba32248bf85f1317b2d64c5ad40915b162b6a108c88a22b1adc23084c722ba147488a529b8f3e4a6ac51c79d26515d6e20d87f4a61f1b8c3fa4d0798ee341c32992d70d7e325c3c3878d0e9a1bec40a8c4d0bde17a440394ed18ba31ac4a9894d0b4e23748c0939727e22f640ab842f1821341e6838ad8a5af1e1c64a51f7a89e44ea871c78d1899341e2fa8c9699675b545124b2f89264c3a329c78b0ca63202596c79f21c529968c090bf2109194e3c686530f16311a479d2e92d99226637990de8ca7628c59687930ca61ae4a76894d20ee4662329c8990f162d4cc518b2d0ca61db49eb97710f161e4c994875123ed194e596879331464ca43c5865318c9199612b85b30bf612b4c5b46538eda2cb43c998a30e7a16cc4a989050f7a48ec12b88d33172255c41086530f1631fc37686310e9a4cfc2fd9327026e034c256866511e6015c2f18a6491332cb43c998a30e7a4ca42d986530f161db43a686eb1132525c898923b12c6257c4b2864510f6207c410977129da4f5c34486b50d7217ec28c82d119662cbc9b88d0691332cb4375873d0b66628c3c986530c620d143b68421267e1fbc998896112be17ec482881f24761ef4a768257095a) (ReplayFast.packedGroup 6 0x2d9432e85a90a7a1e5c88787870eda1cf456d80070f7224f449d894522aa2364943400796ca014c4a0800710be194c32e931911221d343c386ef0a5a1b3c3c6878b0c8a19243968c8b27a618fc87394cd10022a1c29686cf000e1bbc3968ac7054a4d24bfd485f92822d9432e878d0b5215e4692445f8902526a029d1eb12822d9432e85a90a7a1e5c887865300a62b3c22f8bcf022e32ac2bf445f88be18c4329894116ca19742d4805306b2217c35f80070f2e1e343c58d0d198a24f2686c4cf0dea1db43a8874d0f7254c43228c6927a618fca6686cf0a5a2a1c11782a509f61cb489c97e88b031e5c3de87b906d21602655c6bf198a236a22fc94116ca197432987870eda0d1439e8cab08be3432655c94116ca1cf4329878717da31b222fc53d0f2e16a43e186bf2f3a62144aa895312ae48c446988dd120a208422f98b92e5e15fc8b096ff0cbe0da4c5b485f800e217c655537f8cae192464353659d763c6c0ca8f8ea6af4d5c5eb4c1d983a30129abc337181d307619b8bcc97d330745f4532d98260cdc5ed4c1d866e307297fc701102919764a08b6525fe1cf222fc45f0cba186a97fc00725fe17a4995c5ef18a54bfe5b280071282194c3c3876d25fe4d344a985b30a7e4d5a97fc5ef18bd443e2fa800696cb001c2fa878d15962d9432992ff269a25348c0910f000e1e3460181570baa15048cf5305880e524a97fc0070f1a4b5e2f48c42a573055c9fa87490ba947ae2f48006a38715040ab85d8a21f001c2f4878d18861e1c3c68c4f000e5eec4a086530f1a0d143b68a0b141a2b2c622910f233f17bc620510fa69a255c4108953120a237435f87972ab616b432e865f273a62dc3de50e390023ec2432c79723d5001e3c6800710ca3142853c3f316494256368967a99e714fc673cce71279330e0e481cb2b912fb63ca950097c3487c91889430b6648ec39f90d896cf078c1464b458d7e52449a648a98732225ebac844490cb250469188970ca61afca7688650eda254c469890511521ee2522c6cf233d07de61f81f7243d0a9636787510e9e14b4b2497270e5a079c03d82a50519219644b8645000e1e345228c5110ca429a563c4cf2af5291632989410c92001c64649ed8f2e4c12463c4d90d9e330a45dc0db05b65fea44bc0070f0e3262432c0071282194c3c5874d269a254c48291613126231a42fc5f51592250442f873d10c9217e3c68c2d0eda22444a085b30ca65e744a988d33172255c410894d23021bd442f874d264e17fc2fd81cb0392225c45d865d0cae197c4648a45282a27b245dc5b32f3a254c4698905247622a639f8560912f178c61748918f0e30f242fc787187a001c61f85ef10be219437a894119e630ba42fc8651282194c4488435085e225c6178ac91792045c29e87970b524d344aa895324622374482885f0b031604322848127a5225e2f28c3091235fd461848658f1a30b242fd21f22c230ba413c41b08422efa2b3c41d07e64c82231c423179d109e612801317d90d66230977125724d920fbd2232ee1014e3c38c6c809341dc8b7400790be25045a286530d7e0d643c9878d0eda1d440038013269a4f844a6842120ee61d46018c4b1696133cc04400792822d143298007158e61d2003cb450ca6001c9a640438d9e133c05e852d30c2597a003c9410f262d144a690770fde1bac34887f312ae20844a9890512aa21d4918885f06b213842b3818d0ca61e341a2876d008615e400385eb16cd001e00393d48087217c2b3878d1059004614f80cd0531001e008800700a6010c02485b9316d004632f824f2d79001e35f83ad1122224c44a88971152219445888bb084e2f843dc96bd0c3616dc0168463000e004441381f707e63346668860101a2032c14e4cd181aa033c14e4be18cba1edc2fd85ff01a6149a42fc941168a194c35f835909c21e4c1a2876d17c23344c3a873d1a4653b499f8953266217ec48280d30f7a1ee409b865d0cbe0eb442f852699a3194c5a286bf12be331640f94ec97c32f844a08b450f26194c35f835909c21db439e8d2329da4cfc320895327c24cc42fd88d311ba241406998b924761ef432e865f074e0db4bd78a1311912f864a08b450f264ca43b686530d7e0d64270873d1a4653b499f864112a64cc42fd88d3120a034cc5c923b0f7a197432f83a71192178c50c4bc3a3024caa5a2c78712820d643c68c4f168a317c29e86530b5219046488be118da1e4c3f6880f18f224dc322932c968b17c42b3490f81ee0e6a1acc9410ca61e1c3c68359187a313c5f08cc486b32f844a085670f1a0d646168c43254220b62f88c4086b30d644a086530d7e2f0c3c9876d0eaa2d149948bcf1862319c603977127c2254c208841b120a5b345a7435992822f0c3c98653078a0d645a29329179e30c46339771121e253437594f886b325045e185670f261e345e58c2d188610b4899882d06b21fbc3758b4a978725043c680131786300c84a8cd11786159c329878d0eaa30b46219385226605448b794fb169542564a08cd10ca62f0c00985670f1a1d546018a0f303605cc84a894d20ee45bc5a55095a4aa0fb48d74cd196ca2f0e4a086530f0e2f0c5f08c3d198b31b469192ec97c317ac2b34bc39282159c329876d0bd61e4c99486bf00264f842088421180e517c5a74b6799a2559c6624b45a382))) (q (ReplayFast.packedGroup 6 0x440c2d287b9128648c4a0e8be10c39440e0de936b317a182c3088e311a4631448818dc32c460852881d36b164a182c64281f517c30a44c668b9286af5d5c0868c3f17c231420fbc1f70c1a182c64298d71c6d07de30581bd0c1a1a743a895af0fc506f664c860b0c1a06f41ab826b31b21aac3b2869d0ea219ecc1d923f098615dc27b81f686af440c0de957b31b20d5c1948dc30c1632145c981f5164a28fcc395103837a55ec1ab8189220555eec6c86ad0ece380cabd959502fa0fa4b20cc992b735f1460a5595b1b206f41948dc31c061ab434e9594aaf7636470181bd0d5a1a741ad8c991b8655ecacacd4f057e0a5c592557b947e1ab43b386110c1e16f41f48c1507e62c940808095005148fe305860d04d612f433d5103837a6364356869d0652565488182bf05764836133948ca207103c64c920d1c05381e6a78d812206365a6dcc21106aa0af20ded8e1037a36e470384070312639459250e184be08ea703cb930c163214c708e07037a36e4adc90e1247e103c59296d72c8207d456e8d991ae2063c6c3523f8d5a1a740c482baa1c32e4c64c87c30c1632143bb860d191a63840de8db907da56e4356869d0c22183c91f82bb013a100404a8c3f182a46fc014832718de048c8708c612af6254a91fcb931932182c64298d9164a4416a0e88b512a6425a6dcc7670c161d441b18c85247e32620ded8e12b721ab43b3860b0d3a1d44a5c81bd06c6321464c8b9301da45148828db903ea2c9404a82bea20b2e4c35286ab0ece1a74be283f5182a590c59241bd837a1004882527789864e72882c7670eb262f40de98e1055e63441cb830f24ee11120ded4b92b721d643b39105081e05fc080818924f262dc45d81bd072d636e12d9158a20b4414a5c95b931b21ab43b398db07d6639c18b947501be63be0769278b1cf09a471b58dbab725902882c17f2899381e0c298bd31ce636c306861104b608ec18794b9220a6384c6c86ad0ece1d441b195351932483470187231c0d636e3b398e70eb20e5ca5c813f31b563b69068c98b1d7018c03381dab1d30194031939cb1cf203cc7341f798a207dc64258e7b17a1d6435287670d3a1cbc07298e931ce0e6c0d4c13f035163a63ac8767072e639e352860b0d3a1834397872b0982097c33d58e59bba37041498d4cb1c7093c1298db4b1c307bcc6c860b190a1a1464c58df84a6034418458dd9b9218cc6f3523f8d5a1a7415c8b93247e2c92279c4f308f1164e306860f0b261262c6dc0e30351372e6d986191b9563162b898c4a47f0fd491f58d98c16321430698d7991a192464b58d5ac820fa2a5cc7590ece18343088399126652e20dec1bd0889368e6d18d98b1a7060c0bb9278a9671d6435687670d3a0aecc68830f06260e6c22294b3024206f493c58d18d5a1a7415d830f06264562c67cdc30526353a276c6ab0d3a13b28dfc6110c1e46fac66c40b1c0533de67b8e36b197182c3068674835306a40ed58c984be4562c63c60b0c1a01940318678b17b324c40998bca37f0ec48df58c5897658a2c5fd8bf1909630e5ae82f91649232e3ac876703b606b446558c182fe040c0c49278b17f195c3238d2eb17b182c3068c85191a191cbc854b38eb21d9c306861104760e5ca598444b177036c18f98b78eb21d9c16e82db072d62161308210b0e71a9435587670d3a590a936c3270efe09cc0fa926d24a60d32c30cdc10c323862c1ec32506e9336e66d8c76b037182cc0d583b89824e72c1bc6a30d521caa9f4c00727d1336e39e8cdab0531cf4622581b8a8e1e24a3857fb8e7a31dabfacb4f05f22c5abf4cfb120d217e483257ad8a8e1e14a38556b8f261dcc6918bc32ad55e7669187bca1535d8485457678a824d42abed57d2eb7455440f928f0e724a9a8dbc6f1008200ec26791b6a3b71e548ed57598dea1e9cbc457438de21a842818728a58b1e5496256cd8f620cec3b556c78bc6316ab61c2e122155a0e20e9411213647a29e4c0ed2791583e020960e9683133c279844f889e145a55fc0df01ce015255acabf0846108455a4abf9682109455f567b8db61faab37c16d21153ff63be8ffcab4f2584443832707de1dfcabfc1f506a555ee2a09744aacf0fcc139841b2a8b1bac44d553b8dce09cc3649682a29f10c48a7550182c251b636d840304fe51b43f554f9aa8a2532a59c39703660e6a9ddc0bf25d64eeaa49c66b306d52462598498a91f1e7489854158e761f5a9eac53d0f3a52da99ac53f266913b604b84fe89cf13b434384e6a73b1834305867aa71f1b14bc15353881646aa024c04912994a1e918941c9137226c943873b29654a1e8988735113547ae20b9572a21f1ae43eb50e792ca228c195879f2a75438636087770fad3b0e3c4860b0f561f34351827b050e45cca8f876b2db611bcbb04d31800e544411c825d06c5349613282109a3b0cfc14483ea9a1b0d8c679c25d2b4d33168af831899571f849c7870696cb1e6c3994ac78f3a1cca4a0d3530bad22463e7976690bf1c04409478dacde625cabf87d68f1741bc11b851305d51e1e6918d1d0b4e340a32ec16125b9194e1a88bdc8c7f43cc152c6431d8618fa029d0e117a9001e3b68653128219745b2853d0b52001c698934c800f25043298787000e014c32b8c9080a7014c4a08b650cba1db42d4879719e61ee2003c0531282) (q (ReplayFast.packedGroup 6 0x35b22ddc19124225702224c0d32b610afe66c864919ad08ee70c803b04da01ac28980ab0d56182c34e860f316e0afc23e84fd2676062469c9103221a08ec224910d0eb21d9c1cd81c31002110a2bac1c3017d11268d085bb0aea11222ddcd971c4e360469e90dc8aeb1d643b3839b0d3a1d443f591a10c1a15d45ec8d891a7616ec6068bb71a5a0fc470045bb9ae6386c66590dc8aeb1d643b3839b0eca168c3068bb50aea32c45d58be50f6e63722bac60d066e34ec60687b7290911263ac87650b46521c2248cc7189a33dc65844499a7a16ea11dc7590ece1834308823a857f62dc70c803b04da01ac28980ab0eb21d9c30686110c1e04340818029057e112411dc23b047a0b9c1cc444980ee1844035860b0426468422485751c0e633c6ef45758d4a1a7439687590ece0e6c3b285a30c1615d465c94d1194219245f145758eb21d942d185750eb21d9c1cd8cf70386200405d844688931d643b3839b00d646844658d3d197233dca3a82dd0386200497184489a7b38c4ade8e2099ef183469d8ccb19ee0e8c5c54d3b9b9263346f14cf78c1a3224665d4851ae615ec1b68e0899731d643b3839b17b232c65da8bab0f6e379c2bd8d749757388cae38d7c91971d643b285a318a915d65d594d119420e8cc6e42bfb16e02ac01d860f0c223864081802900ee01bc136806b0c160434109855b00ca06fc9e4813d0af2232c40082bf28ea62ec2ba94b2857f468415f4bb98c162ee4c6b8c349197184430582130eb202ac8d086a50ece1a74306839731ea08ec39682c3119632c468c8cf7191d32c66a48ddb1b7a0954c684bb98c16183465c8cbb0cae32c2465ce311bbe353c6e1805131a10afe352869d0e5a31dcc7d8e3684db182c34e860f2c5211e450f8103228902ae70c8ccb1b56352c055826d028a060c34e86ab0c16183c15f84fd1a7611f4035810d07850afe01d8183316e051406c86ad0c22183c25c962903b6040c5dc426d9a7a184401d80d9028a06140c182bf0c1634e410a860d0c1e363cb14806d020609b401481db119602dc1204d8f9a7a06143a8869d0fd61a9425c872d102934f60c287510d3a1fac6bb8d3d1a7535de39388149a7b061401d80d9028a060c15f869d0d56182c308860f00d612e418b84fd08fa040c05d8028857f1aac356860b0d3a183c15e82bf2b560984086806d08fa12e427e4d398ece182c3088751021a0d8cb14806b04212ee605c8028976b364c6cb87b71b1516ee7188e111b2e16ec6c04bab8c1a2eac5da8bb8815736ac0558d391c3116ee075819d0b7534e669c84b92c5234f4c694d4b9c3236ac6a584bd1a75352e6658d478c161834c7b4d458ab611f2665c0ab199636ba6a0c26b21ed332e70c8d41199635a25dcc60d17722eaa665c1af01b2332c69dc6ab0c161a743078d3a9a83142c6b44d3d8076359269dc479030613f2057c6b72e9d02ae0558dab1c32182c30780af097213cc23c84e11a76351ca5d818d01ca34f46bb813f03b534f6a7581771b1d34ee25c962909e602840bb8041020649e2057ce19014234e2055ce19321602bc0554d3983066422057c0af0d56120435280a10a2d02be057860b0c1e12e423c84e129760634420c0e5028a076a057c4f3015e350c0bb80c709e634ec6a08d390336575442088491a7935060508d4a815f05dc27980af0586636c6a082cf1a8a06c40d4c145227502be27980a11a7606a403a80af1082212469e8d391a9700f4c7741a981ca067c0cd8d45035234e269ec0eb25ca63146a5486b8d4a1aac28b42298c16183443540ab8c1618343078da7097213cc23c8d3d09c200ac03880c3011e52ec41a8831031a483c05582c3045263246cd82cb1b3a21ae3929288845336b411498c51b5108a6251886b006659746cf959d1b320944b328d6f01da4f24b0d8365070a36841148d9ab21f38b42bd8d7eb21b0fcc3eb590b8d56120435280a10a32145ac84c6ab0c161a7430784fd08fa11e402f98d38206634ac83c84925c913ce305860f097213ca5a2c777168957b603895ed297e02322c9c4b50b2564163ac8765320700f402085a2b20303ac08d58ff80ba017c9ce53d980764f62c7ec72729b163ee305860d1a2963e60769144b1ef1c8433a58b7807662daa48c60d0c1e5242c7ac25b05b645625dac657176963ce03980cd011963c649e87b8b1cf0b740db58e18d561a7415798e0834f00f407698d3034e44eaa6bc0ad29ae21020d6c1ad2275638627b94a49c0737cc6e1834b1c05636606280d11ab5635e3248647191d635601d803f05e96346149887cb19b0dcc6ba58bd8c1a184412d823c9bcb37946cf58b78c22183c03f80ef005161ce039887ca727055c9c957e5814e5b5e9078855039935ce6b98d810c6635da6c4cd891ada0dc46c54de59bca366aad7d8c31925386ead78e1aab2b56546d25487a90e12bc2568e22a90f521c71856438946128471855af9c4e18cc6e755959b3618cc6d64e17b18244326ddce170c3236ea0dec1bd247d55ee3f5880ea47f194c64b51038d5a1d9cc6a4d2583760fa25f0d41d2fca545a1abc4c304d24e720fbc60b0c2262120dec1bd26d6182c3088c970c1a3214c6b81f717c234945928357172607d46e04357837a31ec3058c85192e1dc430698d706ad2f863068c8d0f2a182c6428771037a4dac59286c31bbe) (ReplayFast.packedGroup 6 0x1dc30694b9317a06b41c281dd1afa36046ba8d7303ed0e161c28d9e83bb52e4c5e82290ea2530ca48869d03ba0e346fb8d77030a1faa1c6c60b0c1a2fcc5fa8be709e634f21c2c60d1b5236b4aca81f78f6e2fd20eec1f726d652e4c5e8229298652443068d771bee2fd45f394850af6142c6af41ada97262f411494c3292237940a281ad03ba07dc9b58d771b060dc46eb41dd8c1618340ee8d7d1b0235cc224867883bb0e140ee41ada97262f46ae81ad1a750e16050845b0c160dc46e68dd51b9615ec3db8cf483bb37ac1b88dd083a3353406180cf00ee03046d38d61028a57ea0d7c14b2bf504666a680c3019e04646b080771b4e05340668ddb035e44ea08cc1191a9a0334061850b1ab504666a680c30182046476084bf03ba0e3413381d1007e43da0e8c22903a20e121c6c1dd045252e4c5e838d070b359c6af86331ab1077611484bf0aea07741c683848893028422d86191b9620ac1b88d70871b0534afd4385a9720284305860d1aa6359c6ac8d5d06e2278c5f88619240a09846ab41dd829a076c13383850e4e07721c2c6a50d5a07e6ad4831e83bb35a40e8c14d03b6099cad293828233353406180770a16355207fc6ab0d3a13fa03bc0770196031469b850b2b4501de2df8449007601dc2de80ab01a616fc6bc847d0142184430594771b7a077430c8e2704d2112401d8077228a03046c8818f0232211c42a81d101fe01b426191a08233034c2df847d089200ec03b914501d263d46e7804b018204641b9838c83bb034c308847d0c1651dc2df8dbd089263d46e781dd007601dc8a280e90142116cc708dfb0d5a1d9c1c28e0b07c607e4431883d015635e241ec04b009a03041b9886883f3077402680c10c161d440fd81f9051e0fd41f7809f0ada30a21c2c47d0b7e112403b80c1070919e63db8d1e8b7f03142858d648aeb00fcc5e91f9297113ce050845b1b7618cc6e54229898208a223ec0d131b2034c2858dda8613090c12a825704a20c246ec43af832a52ea050ce19318a02821c6ce0b070b0b742ba43298c1618446e3947724790c26356860b0d3a18446da8db9065109b606d98e6815b586441240ab807a63e2053c77f30c9028670c80a1097a029c27988e52739029e050860f1c32182c25e84790d561a7427e82291bba353405580a11c3212f434e860b0c1e11e435584fd045211f4b02810d21b6040c27081090c2202b4053803d005201bc04788391102436cc65826d0e420a4c6e2426db1961c0418440b18e0219d2053ce19014212f4305860f08f25814084810d21b61a7435584fd015a3534055822908fa138430694c30476479c0538d7d1b7e0a4c04988392412220442b80b11bd6637c88083030e0206540c781970586631c6b18d93036e383a058c60d121a38d2056c2290c16183412198e3049a091c33c8db7300636ca053c0a705263702053ccc9226e128470f40a19c3202b425c96290206029c05085bf1c3200f4279850b24f1028670c80ad097258a4081860f0c22029c01e802900de182c23c84e10212043427980ab038e028470b92792b5637a4ada821501620e14283826c870b232c06280331a9a585441a88311052483c09c8bb72e3a0e147078dd10332575a058c03d0d4a090c91e889500da0e3407380b0814f386405684b92c52040c084810d0c16183c23c84f30d5a18441d780a1014e085493398c12961029e055860d1c32530c8f3826d047633242798d4d1c3213cc46580ab018a182c30784b908f21384352860d0c2201c4b0a8835106220a49078243247a225401f823d058600a403680a701ce02c40ca98e306fe35d21d7ce19015a12e4b14810302120eba2dfd8b71ac90ebe70c84f30c1a530c8f3826d1a9a359405580cb0056183470c84b92986479c664860b0c1e11e427084f30c2200ec06e802900da01bc12183ae88fb03440658d42875f08ec4129209011e3532136d6431c3a12bc710423b827204c46be41cf8af6011a056c0ab1c324684a4388e508fa0ebc22480ad039e358c6ab85bf1755073e0558e19075e1a9435581cf027204c46be803d04d9073e0558e1911ca11f41d78449290e468435286ab107a073c91e803f04d9073e70c88e508fa073c01980ab234207520e7c02d119605f46c340ad81560ebc224823b1c32239423e94872342359c7188dc3006604e4016883d1b2e2ed40e7885510b2483c4148895058602b25dac18d032a06646c0971d1c212eae09c802d175509b65da826c875f02ac8d083af18ed2f96c878e1e875f02ac11d8e19007609b48d083af30512f8ebfd8c44875f043467c423b9c32239423e80ab23420ebc11d8df718ed2396035805d04d911f6355860b0c22183c10882132676043423e43af815611245db9487234238641d78d671aba355c12b802d03aa16fe01c80311abe12c413643af815611245db948723423864355860b0d3a183c019883d075e37bc5f18d931b2e361c12b802d0696469c6c688e5031216fc27e8d4497c7521c0558bb7089246846f783af006605fc0be8e0311965db25dbc139026e37aa1d7c0ab0892521c8d08e190d4a1aac305869d0c1e20f41d7817d09fa11e45dac4b10a2d2eae12881d4919700b40158d3e907b02ac0c8883c912b090c8ac923c875f00cc6cb8d8b176a361c12b802d234e225442d83af039e0d940c681952792)))) (q (q (ReplayFast.packedGroup 6 0x27e2224c041007600042fb84d91b8613f451f85170dbe597c2b6937107da5fe40c084450bc211244f5898f2e6a277a000c9710002178c50d400180021cfc2f18a3f002e00544bc81750906016c01e805f098e173c24289f113fe1e4c69192c11eda067479a4979807601046e189e11b8a44d239fc001147e00ec0208dc30e7e25e44f0c05b00b200ec01e81db101e275679d8ed7032a3ec24c4cf3b03363b5a4bdc1911d1125e620290748e7f120c26389eb090b055ca0791ca890727bc089c157303e503c9de873e814b1eb4bc44001814a133c8c580410076145c37b86a50dbe370c27b845b2cbe46dc2f18a3f000225e44be897b12fe497ca8440018af2000408989b7136261d492d95088227017c02e867b2812258c9188113151a542454d4113a812257c84c915512c62454488923100761e6c2418a751526421408944838d6e191c8a4870704370b2c76a41138c9a5424c3f906d13f22784bd6880a8003017c02e867b008200fc01d803d136a321c5478c8f084a192482d8ed520c63fa479c9499093e0324110821b02660002052c0410076133c28b86f70dbe1aa46e1965f09ee46dc2f18a3f0f8a006c02f847b022629e44be89b5190e296c29f84250c0e1e6c3fb96e112c2257c8aa909927e242140a880a513f9044e089896323821fd44bd84251365044e4b884f70036017c23d811314ee26cc52c853f084a607cb7089fb153e0c6e20283be822721d427b801b00be11ec27e831b0226286a18dc9a7084a027410fc9a7122a21ec02c804100ba0c6c4c886bd05f2247c80481158c661c1a089d1c112be45544b0879b0c0e1f14994853f27e2607c2e981510d2e02944cf808b267602945008989077e0be41f696e4814b4b740528405147102961df83e9266e2752051c041007e00c401d803d1e5e3f948298ecd0226045410f821b0906121405280a29b8b016c020803d00be1d343a987853101370e34d86a10a2d36fe551934d151d36f63a687530b4536ee01d803d1e5e3b340ca86009b73134c8c590a502da27c26dbc4d3231536d609c81370f7936ce02d805903b536be8ae952b243d36b6652912530e1369e1128ad89b4b24dc93082690a5a1b3c37884cf2fc213dc06f845b014244e48c783169b471f44267852d0d9e1bc43068497231e368c28b4aeb87121daa573c5150a221aca572d59b03b52b8e5718d2318ee169c5754ae395ca2b8c2d68ae686fb0504ae2837d024e04b42cf88449b471454b1e4da1a212463239fc41d0e7e1d24a0987f290870cc44214d9f8cde4932459c29531e5210e3d89424815b00ac056411b831e046a2ddc0c50b75121e42188b30152002c2434d9d84c60d6cab794e29b37129401780d3026e20926ccc02b018620722e3c5710292171a6cbc571029212ec2e74d93872a50041cc4d91817a1bfc21892f29b1f1dbc3bc8cd29b1b1dbc3bd91909b1712fcc7e4d89894a12b48244d878f2e16b4a984d83920a223c3cc83a3043a0dd432297329b030b341658fe09afb3acc75582c91d8935e628e9291230223d44744d7587de0c9c0fa877f12a6221c1a94d73864a0e8c69d4d71800e0fec1b14d6d805a51726b4c287017602226b3c8a323ae23bc4ac85d90d0e1f6a6b1c6db056e0af40f182129ac306140bf81c492670e64499839a9abf00f49104d5d8ef24af4b784a918042135450f8a9109fd356e01784e3094a4c226acced9208e0b3c7f64d578d6213ea6aac2f92d4d354e3bd988a9a9f100415b4d4b833206847754d4984423fb26a2c7ab085e48ca6a1c5ad205d34fe29e88949a7b0ce41cf4d3b8efe4fca69cc6cd0dde1caa69bc32715d134b61f88cd899ef253483b930e99b3106c66c4cf18a3a4192671c7930f79336613b954491370fcc44d4cd78ef21b1495e915c99974664664d125311532e63718423269d32c685f9077083a341a426c963122a2132650c5192fad30a6371870697e70a14215885c97e3425c911909297cf1b8c35c8732976f131c985434d87460c941a64bb5a83a541c10e4baba5224b7c43249e3850a513419c917f046e1ebcb4590a0921b1b0437186570a3a44f4c3a48e58e7e4662465c51d2aa522f626784fe912b181490b48918b5a1e5c3de48698d721f6a431d1cb0d2e4ae242cc6c52599213e2f785cc908f3d0c74e8eee907b1e54326923a90571dbcaad46798efa43622dfd41d07de61a22bac27b0641159e69198a889e71ec40038331112112c6230909288fb107419383f1312d112601f803d0ed21d6c1cf438d807e00ec35886a705e90e1606d9844844f12c497d416f82de0d04a7d41f985b60c7a0fbcb5d03bb10745a141d18d8e159a0d7c18f0262565a0d6d10d0ad615cc3b54119a8423032027c645250d013632b86e30d7e1e4c8cc89632c42338c9189546801b003403b81831b55012e308860f27b100366a680cd1bba074408c94c32922353406180770182028422d860b0c1a08a40d6800d06ca62f40ee8d6f1b5236b4aca8da50af633c4ace8da2801b3534061800d31ea3592006c1ad03a208a408c94c32922353406180770096013c02680c1014206bc0ee8da91b3656546d2844b0af6122c42788bd001a089a0eec14b21a20774b8495a51ad1077686882670d4a1ab439381f8835f06b46a680c300ee03046b781af1aa506b60e882290232530ca488d4d0186) (q (ReplayFast.packedGroup 6 0x24f44a2915511a2208494785d30abe17ec5a484c508b614646b44de38bde2d326f0c0d30f7a1ee46da93549bbf1a3c34598069bb7209c59c8417168537662f785f50251375eafc84e329b9374661c82f91691373e9928db69b9b60746db4dcb9b6e1fcc3fa88ef2871371e19883629b8b091ca6b4dbf836244ea090c6f72cda124c05e843705ea0a1c141976100520484bb54dbb84c20d8a6dcc79f1b6e23bc3e2853f0ba61a3c34991312e0e257a6dbc965288e459464487f50dd61fcc3ce890b16b22f648bf8c5c90a304ecae4483f90a220fa6b8c4c72aba4a9a6b4c6d909ed356e2d98de09a730964bbd4cef80f6027a117c22f0cde6042659c3fb2d5e09fc36b820d2e412b963b895410f7d015604d805495470be478e4aa18f8e60c2273c02b005e139a275c6c509d5187e016802f0d7e187a54fc6e72aa12a1635f8a8524a92a5697190e915270d048b44a8fa86a597a275c02b005e131c27544e78a3a139a544c35324a60a7a542d223005a00bc30fc7770c3d2a0660083f116fd29e6075819d02b9073e09a81ce93f31bac4fc4a759ce6402c271900494d70a549144a678dde5e92531c21d0dbe24ea52dc7cd306929663b18341067e09fcc284a5785e65322529c6050efe0c9449747618eca1d6c3b087532dcd293ec3e910e9497078415594772cc61b2cb354a43897e4762520d28d0342066477b49858efa2612500c6bb275927fe3e3933493fb052c57241af81d606ba0d3c145034d27ee371950e93f31e74b3846278ef6189a053c6c3014d256e357895a93ef1f4467741dd884a07722dfc2730b7d27c61f7926c93df1b1cc8649e3882e439a4f0c6112d9927463b993ce82e305c496c49cd8efa32ca47fc76f11fd247e1f7891e93731274b0349b3866635c24d8c4db1ad10e1616d8384848b10ac4f14223848a088a4d3c8091a7112462a884909337030ca574997800e4d7a4cac0072a3d0d8e00383628f1f001c3c741a5834a55e21c3c007070d264e3e496c49323001c9784985901254ca4bcc4192e9525a63ca92d083a71f1c0e9495b8d464bf23a0c7750e811d0e691874292971dfc90949498ee2428a48fc77f30bd1fde3bd96748e7f1b2cb3946df8eea549227ec7752831120e3b8950c8893001c078429b89c6596441a808f000a002c6ad421fab8a563a0e8cadb15820fcc5564115903e426419394f70d120f3a024c049254d03e61cf839701f25b3a051d28712c5021e8498c7e800300ec0208dc3147e00042fb84d90a2e597c35486f10dee25c40438a85136a29ac64384250fee25844af88d3120a426440f80a315460454b4484f5081a27f44e89517132d045683a83bf14b62a84aaf8a8e8147028c3b78c8e81471f4c6df92a7149613dc8c5845b17ee296a043ca3f0002010401d85f712e2136428b86f70dbe1aa4b2f8dc300b6016402e805f0146045453189af15061e744a5896312be48c448a881f043e2a2c35c87d707da07448fd86470c3a30a4b6881ef05ee021c4c941d18d7225244fb81d1308e264ca8a89cc843f298c4a5896324621e7414d8a812fb20efc4e683ed1a6e087a14dc6472c4e116c27b8a47243e295caf9817f20e90456020803b000217dc26c8dc3053613dc22d84fd147e145c35486df12e2028c24191c112c648c44af881f0e7e4dc408a8db723620604b46899b152a1af4a7e4115808200ec00085f709b2370c14d84f7147e597c28b86a90dbe25c405184832382258c918895f103e1cfc4b088dd122a21ec3cd801b00be11ec2248a6f137229744cd842521821af417c8115123d11263c18448853700ec0208dc3147e00042fb84d90a2e1aa436f89710146120c8e089632462257c40f873f12ca20843cd860712b60a6c5218a4f14825a2427a853d13de4bdc4e4495b807601046e18a3f000217dc26c965f0a2e1aa436f89710146120c8e089632462257c40f873f213257cc0a8816d13d6107451c907509ea0fb41e890b5064e267239fcca50d724a9c3eb83ed14121ae43cd84f708b653f439f9371132207444f8894982da256a39fcdb723624dc40b6899503a227e2241c041007600042fb84d90a2e1bdc51640a3947e0004020803b0bee25c426c85170dee1aa4b2f8dc30eda1cd439d80a3150626cc8cc895f12ca207c4108483153e1fac1f68ae92d123032241cca50eee0a6c52c8a8d1b6e2922051ca3f0002010401d85f709b2145c354965f1b86028c4d7848315161dbc54444838e761cd43b687eb07da2ba410fd68913ed028e39a8a3f000225c48cc89651042028c10f829b1485087e39a8a3f2332257c40f876d000217dc2248a6f194a1ddc5298db714cd028e020803b147e00042fb897109b2145c354965f1b86087c39a919912ca20844af881f0e76028c652877b053626944e48a410a9257cc4a481512d0627ba14dc51d1b75028e39a919912be42643b680a313725a2427a936d133e2674c16898481471cd439d876d01461facb4483ed15d227aa051ca4f12d21474051421f8e6a010401d8a3f2332258c48a88750eda00042fb897109b2145c37886df2cbe370c27e808b08924dc410f89b913361af413882f905361c1c0f786450c8e18a454a421fa6e21cd48cc895f103e258c6528777090657cc4d38425043d120e39d873502a217740b68483231636e4b4189a689071cec39a89b12d06) (ReplayFast.packedGroup 6 0x2b4c5568ab715b65a5c55741fd856a0a9c0fe93e29b3307a401448478cfa19d413297b8906b034c75e4829908e371474681a11db5091e12a824d04a6091c7df407180e2065488097e510ae0be47544469a1f211a40998f8a88d3156c01a870105363e8ca6480dd1d4201c401588291b3220d417c808c815b02847368f090ed600d4056913702fe0a3c7fa81e5052e3ed2002ce7d006a00147268f0b1e1a11a47844e7da00e39f2056ce6d015a3d4272cce591efa3bac8768e9f1efd3d2e12390309e57079410a86110ed53bf677e95df1e953b267e48f2b201a3d92123c2431d92091a803c4a5095a401a818c24f04ae3eea52ac291163528767bc87031f19075650e81d4803f007c0ba461988720e52016c02d0c3212a452a4d999b32483ca5e500d805a577a801cfbd04a240c27bac24f04ae3dd27cdcf8b1f3604cc7794f9b8a32390c8768e5f05363e6a787c03f04b601b2783ceb7032e3a0a76ec10d170d29065208f4f03423b72520c19f03363c1a457cf85031e3c3a32dca411d8e3e5c0ca8f2888d3138cafc829b106a196c45784689ebb1bec2fa97289dc73b8c0cb8f5c9e6712946eb4d9b832a06646cd8f109d3f04cc14d46638cc6196c3288d1e9cff00ec86e4e7da01a12a48014e6f9b8a39fc0cc81971cf9391e72380cb01a639ba723ce59019e3dfa4c9c9931d32030c72c4e439c8e3a7c06780c91c853a7e72e80c31d3d391e06580d3018a391a767cf471d46066c77b4e459d9e065479949938196031472247a595b2195c569470d8f4a264a385c70d0d021c2a936cddb247d37466e88b10a4cf0be45ac525f93460be44c7525b8df25e2275dcf1b1eb2066c75d4f6b9ed63e9c0c78f32a4a70efc40a4083850e020c177524d8cfa5d64036523d832e46a2831d0630bf2419a90ec1b92f193e9606880d51f493a1e09c84af243900ce0198e86a467031c0668e42839f00d40e752219e7a065476c40a9adae02a290fca2d0c9a28ca149c29316353fce58c82f916a13f7625f8fd781c214e20d9c1b322f13f4e25a960a9e4300bc9844f1f8f9a1f3c2fb45899cf641447b880730896375a0d6c1ad000e1622123cf1f1e4209541238fdc9e433c7c7e9824b1fe13c7e124825704a63f5a727cfdf048e3fca6cdc0331c9e3c7c7938f2100e2095cafc92091b352ea6277809e8ec3165c3b04b77896618f259bcb771752106c59b521786725e8a829c5ad272d2aee29f956a9563414c55d84211561414e21284231675373e29f8dce9e871eb42d14ee1a7ca2eaa749c3a30442414a1d3c3a706ee04d43de4e8588de00a273fcee11e8606547494dc59b8a067c0c9819d1cfd37164238191031e3a12575c2cb1b8916262c48aeaa42706143f3504fa0ca39ec27190509cf339e4271904e923709dc48d52119bbe6062316c46f0c593af60628ebca40b36d48d451fb88b200a28fcc3f304e61b1ca0a83cea0f3055c8c090bf270e41e2242c4c70909476635d8915118a1394a068704a343001c30687af2a3946460a580e52be9463613d860b0dae1aca8a3d1470a7e4adca03895f129a1fd48c09436a28f14fc9a88423083a109499498a3280e1e6c4a69181228e05445ac8bd9289a30348bf8c04913709cc44d51598d8e559a452c27307e622928a4c4b929b144f60f1820ea26b1d543b485768c47188cb2595d8a24b2114ab15103899e61326adc53f0ee6356a6b4d51104be35a2873c5a7311261c286cc6ff2cc1007e00f90d8847b07a411e4e958222498c0c781951d29437606d806ca1b700f401f8394a1b300741a150bb91ea17fa85bd09b261d42d60ab97df27e9429601f825f00d907960f2821490f309cc43c4bb38efa1e045d94951865609cc4a849079a76241c84950a39ea63dac3818f729ceb0a4c73a50858dc62eda82dc6a30d366352733c02f005a00ac73350538f3e0dd2824c6c9154119a630c84a90cd1402617285050d654016003833307fe58c27f6c6870e72174a596c77b07e22cb27f2c41d02ae5eaa474c8650e0623a279cc54f14b53cbea348f289e3b058caf94eef82a257ca76ac6ff216d253e300894f0fb53aae3b5857708b6028274ec647283939ce3b9979c9c6b1dc445a89050c3a1eec0f783a106c538c685d92989c4f0e8c3cc87bc9c471aec28e870c92371b9448d4a638cae298a70dc461255251421dec6bd0f8e09c437282f90e12248c8aa92bf077938663f387e90eaa518a70bc06926f938462998311016a383e6e1872e9c171aec28e95189c131b14a9192909c0f3324c384e03af122a6a6fdc327112937de3359858824308dc0904deb84fa58b26f4c1c12791379e1338263056d379636686ef10121ca26b4cdc706c60cd411c4bab8f261fba486c3e929ce1d9c1a09850822b0fc408a404d96a2195c35b8771121a2d6c6b48b5d0f26190402691990b6616b459a896312c22d2c5a68007246224142a3954a921b2d443808de5169e24344098bab0b5a378a6f2c5e30bd22d345ae85ad0c812eae3808b511bca205432b86b70ee2184c2f78b4d0f2e2eac43289491692250c49d845b0db2133c48a88d909ee526c28c852b09021c1498a86e116a9379632b86b7121a2d6c6b4c82b1bc52436309890d1692195c3b8958916962d44691864116ba17bc6b49161169924365a987710cae2d445d58b4d121a17bc5ae4d698a7e))) (q (ReplayFast.packedGroup 6 0x2b865708ed69f2b17dc7c4c4d92be5240e481861c9f070b8c8774a1d8d361a8c17648e3ab164c7c1cb420b8416238a186ca1d1f110c2e186830b00d93d96b46967b29493bc60b0816d0bed3a360988e7c9b335444120833506c5191e61a8647186d3626020807d0926366252bc0e52991264e06e92ea80e302fc80a80711f61246626191cc8977402488540bf9f06264a038c0711e7500b6016817d017e05247ca85cb295612ea05fc5c50e02295c01680ef02923bc42b9856b0bea17a41798d89123201fc90e8fc9017d24662f485f50df603bc3e68e8d1b86145c7b286b102ea05fc48c88031f7d3f260bf914c9f7f1f34402876b07be5ca27ddd13d0d653ed611395dd0a2d12ee25d84f89f4f48847d94625a27a18943594fa5818a032c7254f9d8bba5b8a7cdc4550ab13e6607d810d003d39167228fa695ef114c2ac402d805a17122f2c1e704710a9e267965e805b57a47788af72b1217d40868f99013657bc09e8701013a1794957802d115e0a9c2078f9a854f2bdc2fa92af1f3202747789589021a516c1534f9b83a240ea7cccaf71f2b57a47c2c57109f13e0e06892329eff04c409b8f1a9eeb0dcc1b890229e8f3ca4781836b1e352bde57b85c495df2bbc63b4e9596320fd45c34af795ee17d409e81490b9a4c5cb0085710e02295c7788e9500d60bcc77887011dfa1794acf8a6113122bca74acef71d292b86a5d8e7a92f315044bc498993123dc2457cf752146063c7b588af0e063cf256fcae10c9a2b7a77bcf791e8e3bdc0ce8f968b13162482e4f7d9d3e3e5477a819d1e8d2bce579906c9ef33de47b181971dd13de60c993109ea7017c02d85cc9e631444b614071826239ec0388ed69dfb419480a870320d93b3e7678efd1d2e06547744efd8322063c7454e959b024192457c8af1ea53606564851d15a125ee77e8e9512f6498a6becd811afa3cc47ff4f75a1aa3e127b4c51305b6190a7b2c07f1d1a0212793cef303423a8274fce9f1ec2063c7934f5191b64c6a6abcb7117022db419b8b8e95d704cc575407980f2027a26ac6a31aad022626a80889e971a7435584f687170e2c17a4f31859e3f52795d32d189d014e0298c489e271e5c3ca8c5895d70dc45754f0d85b20c7a0d5c1ab22753c2e25d97029dfb3a547724ef1800a1712775c2b1249d01ae03594da9dcf09a473f4ec99de63e4c0ce8f449d3f064c0cb8ee69b0336046be4e8d9d8221aa742c4cf2d6d0ece09b83b29cef096c11e4e6d8d424e6a733c69b284539963ba892f31e139763bd8b8e9b8b37145904e5984d25b7a729c1e30429393635b87712a8254c2723c04d16a5390e20e922a9b8b2c241128b0c9b37499c5904201a56208047424d21abc657840ba48e38f12238a59fc3f516212cee8b48516800b17bc0028af7829a17d49c5484f885e5182423cb3b0a3a2cfa33fcbc90a3a2f42331cb6d07ea2c2215ac2b52c21196635097868ad315a473684788c9f1ae435b8c828c5f3eec7fd834b1fe111a6014917308b1001600281430206376214dd89d2e22348206acc3d0a3a31e2002c0050f9a043438087f90ffa15c42b9856b0292362440a97692b163cac32180d4849f0aa418c41e98986469206ad2b10986211a056d7690da65b6a002c10d109e0012019caf701a900163808005006602b4b468814806700143fe87f9100239343e687010ae615ac2b881490206062c6c4862f08d200b4127881520ea1a7435086a30ed61164019803b037201fc014833f03d2091c17682f325d500ce40093d30c9e1fe40c5829b0065093e2f7824e8c9f193c32c9055093a412a127c70105e6173403586628067399c1278033026204dc78b40338cfe00cc8d48d9b1d1119fe01a91a91b36065c7624663902a5da4190462f9c9a15ac2b88005031605246c481031002156c3808fa308d200b49e98e9f0bd217bc2e6805f1f3601fc90e85112b0647ea234c0050e02494a14dc7cd0bd20034721876b298a00ec03f8513243a0cfc28891fa806700e401940ad8bde295a002c701102a1e143f085710c5e00b400285ef2bd100b6261867f2cae019c6c440059c9a20043fc8701102a1f842b884f90cc61e143178e672ed204342348af70bde15ac0a4817f1b1217349e9849b015a00145d78e46800b00b457b8e670f9a04342ad800505352ebe6e28baf1901391e7b495df1e610a6e7648efd0536563473b923d1ca5198e38088152ed217bc2f2c6771dd5091e2f985e502e902b63808675048e198c72c8ff0805b391c7464005821a156c3818a75000a02b4016829b1cc939661238f4a9c8f04c409b8f050e063c6257bc0d11c8d035672380d5019a3972234c55b21da2bdc72c87031f32397477880cd08d13c26010972a9dd70bcc8e385cc9db72abc17c8aac9cb343e47238e591ef12bde8768f831f3a398477a8fa508d12bd65a68b491af22d62579caf715ea19345794d89896a4a5a68fc4cf0a2d196624f8d888c9f1964330864f1a3d3af60cb8f12849f400c12782571f9d3aa61b683731fb539be2fa80d6905339bc4144af78cae2bda74fc7010cea3dd43318f8c9d1b04c409b8f129cfb01d40544e6d8c1e492a427ccf9029e213a726c701102a5da42b88e4d294a1b6428591b49c9b1c0440a81892d1a3f74380881520ea1a843fe8e4d096a145a726c5ef2639371632b9598854f) (q (ReplayFast.packedGroup 6 0x314c40797cf18d507367f2880f1f6241a409c85f920ca141c285905d1dae128406280a9039a002c03a885510b623f445b8487153e12227dfc10d170938167028f0d98ee1cf40868c449c0b203c7d98e050bee3ecc63b8c5518c6302463d8c791ebe3c345c38541064e1dbc090830b18e53ece63c8c0907e22e1a71fc7131c7d3e66368916c9f0b1a84353872e92731bc4296893924c13df67738c8e9ebf2f441128c089e7b323c5eb83a317193c365a88b8718f64b2c6044da79572369c5604f0ba47e301c5e7801318d53c06050845b013a03fa77ec41d1d593ba64078e3a9dcf4d5c6254ee5824a3b6621b83949d932584762c8872afd3ab6a8b8e97a136511a748c53f2421331640a8cc49c830ce472083989d171bbcb694e898a163b3a73fc14f237139060a783bb2b3633e48728d3c9c7f1c6c3594ba981c22ea20cfc19f03423b92714cedf1d2206547a04e21898612fc3964d119a223b226dccdb9032e06547624db99e4a06647444d119a22065c0c78f5e9a233b940c98f24884f343c2138d109b63130c25f87309b03414445c905c97470284254849d1c412bce20c87f695e31e4c3ba941b074655d2577cc0f044a2f5a56fc22d07292a4e3d8980a93371dd43b98ba2927358fc28b4919a3ae58ba45dc53f250518a621883188a47148c6034589898e54ea2b7c313062a01b22b4d517162d148e60092ed1815129620e8c1287b71f6c7f687d887b3470461b43afa9f2501a185c7c50f364bd48e042cd88b62912158cb4f08364592157d1c118cd0ab65e188f4849f10746e641bd8a7e4ce43cf8bd6829b10846dc40718d7e2c6a004c0090d3a01c4380814d26d63a5c7809118829b0024355869d029a028422d84f70bde182c3068701102238a45789790829b17bc1f680710012217c38084bf29b208a428c860b0c1a1d4417b85ef252606f43718e3f1c820a6a004c0090f960ebc03887010af21014205840d0632093c2ad85c10f0a3c048dd93032b12593415782dd11763f2415685e3017a05342c7858d0b16161c1ca8f990ad2413c3238e8b1efa3602157c009049e3c043c287e3075e3f6a127c00900e21c042068e9683f35854a5f899a801301c438082cd0bde20442c6858b001217042e1810d055e00ec06d85150a2239fc0fc8f0f04c2093c16b80bb0616103c3e882b102ca0f6c0f6856f08d10ac601d89391a3a0d042b88468855f00242e185c10b160b342f78701102201c41d7817f021a0abcb2f86b1071a0c2c2078d1d15260faa157c55b0e020c6415785710a45002603880090be20b3438085ef1022163428a85110b16036c0fc824f05b6163c15884011dd61d8c70a839f2b6d0ac603887011d2d093e380944f049e533c18c8ee7056218a477540098b16163c2f78701102201c42f8814d075e15e4756965f054e0022166c0710be205341d782f70e020fb42d285790b1e16342c585ef10223b6416e8db12cbe0a9c00485c10b86043448c82cd00020f62166c7011d9e2bcc56f858915de147416640099e163b5c8328f3b1f62414482e80c9032a1294243800910965642578d5bb0a3a191a1ecc3d915e13b6618c8401088905360a6913a9d5b01c4380944f299e173a74bc67726ee471c2e74db185be0b643214bad8d724504434474f8d7246721d7c70100e212fca6c84cf075e2eb42f7874f10264a4a6c2c2d505be1aca5d6c67724ba513a1d7c5f12a0a1c0403883af0bde20442c7851907da142c32d82f70b4a0b3456d41f98f5a458cac381f895e73cf47d98ed91ee50ebe2c7870100e212fca6c84e125fe2bcc0338677029a513cad082af001e36146d88d51075e35aa579c70100e212fca6c80e71e1a458c2c785f12a0a2eb448c92a51d2e3e9c5794e9785ba48bc28695d32c79390635c913f10d11d3e3c285ce8c531d3c7208629175d2bc6207830b08890b3635c87db12aa255c48a88210e1217ec3718af0859349a416482cd1d593a2e82688b920ad3a069ad87da96032c0464ecc9d033a067c7454c9d9d2e06847744b019d8e3ca40cd8f62948329047404af998ee1cf464e499995822adc56e8ad513322aba2c4caf91601046e075811a8a47419482e849f0b1101c62c781851f0a01c477e81891f7e17c40bf855b0ae2413c5648f6b0b1630cc29185889f0b01c47c28efd9dfa05241604efd80e23bf27c2c1891f093bf67df8efc80e317c4a8281891f7e142c0384fa7975e3e9a76cd4ad1db1400e8228f3b03423b5a7b2d76107313b0e285882894b31d9c52c4a4f8dc6293a548c097152103e63b480f8836b0a0c76141b3836606d26ccc7851ec908fe11f8d98835704fc0d54f0d84b63c324a8c41512a13fee071953e9c231bcc7084aa38d7a2a8a08dc13102353e0e0408f829feb1eac427462d8f1218b27f8c6cd2925188e13286228923135c2484da1a1b636822c0c7490b013f761fe972c8ff70f7c3fd4cab8f0632aa7bdc6f32a5d24c63b889308acf1dcc2b3447d8ef611f27bbc7cf2edd3c0e3d6988e9d7b1b74be94eb18d624782747cebd20353a067588e81033a3a3a74ccf771e0606547564d4b9ef6352c74081971d313f5620e8fd49fb7162c6e141f783ee077420c8c149fab42dc1e84fc9ab123f227e7c0d101a6402a7e4c40d29493efe38085ef10253c0638080051025196636e865909fd0dae1b6836b1e01) (ReplayFast.packedGroup 6 0xe525cdc0072a392d9e8318fae852f2d9c73882971f6d2d9e14a82911cd12d8e76881991f512d863198e5a96bf038403c4a5394a616cc2d38b6294a72d842d68b5e93f31bcc7bb49d38f2616ccc2e45638b661dcc2b140718d8e01c247ec6b300f62d9a2f2c25d0bc92356820903d0bf23e4a42ac76f284d0bbe35182ee8e271e4cab887ba878f2e6c3248b98815331c462284611865026e04d87510d3a1fac774409b81362f8c054809b078e1c4c1df90752d1a5a1435a86cd18aa318c63d8c71163230cc63a879d0f8e150430284c70dc64474aa8827112be2d44b15810d17a2294c5c3471397c60efc83a968d2d0a1ad436687128bb31b8c85c85d88e2731546318c0918f631c458c8c3318ea131c302827322390f1e9b9809b01520f1c5f145298c0a1f24193970d21250f1e1df90752d0a1a842a485e102a204346048c71170e247c58c41cd8a164524177409b813602a41e381cd0db20b5442a86d90fd61d541df81612696539c1f48eb10d52070c29694a114890736054809b078e148c42a83bf11fa02a404d83c710aa148c1df8161200a51b40e68c8518de11f661f8b2518a262545c941cda8da062ca528e192696104480283bf0f961f143ce87f312c2257c46e91550bbe073416a869b0d421a8c23e851707d2120419190c10e264a4462141cda94a1f2c36685290de2073448686b10a2e12042be90c10a82310a42ad0750d461b34350869b2d1a0efc0b083e9031644d46cc822713a6145a291c173235d0f1e1e385f688fb385c23e818b02ca043a23ecba91fae007423e43c7a6e6026e054809b0bd60f1a1e5c7c91bf50f1e1df83c7180e301460a8c0b0f8e15043ce83cb1806169c3be852320721b643f5800718222dc474883472ad50f2e83a968d0d9a30048428c0e878f0efc1eb88550db21fac16a876d000e0f1c0e88b9320720fbca518b24878f1f241e38c531706310462e83270f263a421e3c1cd00861e743e48cef0a8223543028ced1d2240e419383cb078e27e459a4ced8f922e045a5832719d923563e48b8911aa311a677c79d0f9231945c28c43169e1814193853d19db4bd4bfe4855877e21546308c8518de30fc62885a725d9215642a80072355215667683bf10aa314c62b8b15185e2e0cc4a8c4090ab0efc8d5876d10a933b61df967b08121db442a88fd98a6315c6178c4118ba16cc97648558f3a073447e8855252238ac4778aa51b6e0f1c81c48558f9231945c28c43064e215247ec7c9186230b45bf88d5864e3a4244cc1cd188216cc62e48558a7a3ff2389cc2d1a7e30d204dc09b0bed177e5c2929116fd0b5640987e881370b5404d80a92356204c3a9800722865fa45768e1702ce043a23ec069021d0b5604d80a9102645f204dc09b0bed07463c38ccf0b5a169c676409b815246ac36680070eda41d41df809b182a31845c98c51247e325c64287c9064e14f43cb8605125e5f0c46d86450c92430464684812f31026e05491ab0ea62bb40a886cd000e41d40e881cd01363ea20e8cc05159a31745c1841d0f260c9c7569683162a60fc5a6409b815246ac3a98aed015246ac3aa874d0d9a41d41df87cb05aa134c378852d2fc22914b24809b150e145c4ad82e505c642840e842d581521b3483a81cd0f3a46ac3aa87530e9a0efc3e585df0de21acc16a8ad315b22b2c56492c511aa2b5216ac2d5082207dc0cc922d1da20b8c85042d58bbe1e743f9904112c2111416a82e511ba0a0cc1c8ed1076211640ca93a2839b16b42d38c4c815302a49b980a90bd61c4c0e68c55181231ec63c8c7515a21e74371847d107f3c345c3483596260fcc6014713815217ac0e6881120d25fa4283850b20ba04f44ea8f3b0af62b320e6c0a926e60732334c2831131121e84c881f23f107360e684871e1a3eca0e6c0a926e6073229bd0391f2217e481b41cd890e073440797e883a356dc82085f92079073605481cd101e17ac28581d1027a275229ac5370a6a01b2294c7131f9107360549373039914961288668839b0734054880f0da21f3c26c86f124d65a7c89192eb088a3b5c7d8904503ee489c56e41cd8bd602a2060c7cf232d02a60e680c110223ec481d80a90a4a31546318c7b11fa31e2292c8110a4a31546318c7b18f231d4619913330e11496834813909c217dc0c691390a12149483240a99f6241a409c85f920ca17dc285818d1dae031477880a900ea3dc2060c1cd10aa030441f903919de1bc42fb818d20763e4409c87010fa23bc40c58fc9294a40dc41a852899df38142fb483f818221540e6883f18aa318c63d8c7918662c648998bb70f3a0fd437587f3170e2d4420896c8907f073406086d114b24d8420887d104fe24340a88c5518c631ec63c879d277d14a62558528818321540e687d1078a17dc778818d1c0a1bc40c585c9294a28c40608fb11e8a3a847798fc9107d0306a5280c120d23dc476b8139018a39f2060d4a51f923a340608fcf0e3a33ba746cfdb1eda3b447468f349fb704e42fc8f671cfa3b3241fcfa3019201d4a4580eb107d3f2638d80e119dd38163e8827f0da2296448681bb26c123f658c98a307ea3b74622485b970a0fd458b4855839a203c6d24489a52223bc6db41cd9c0a073462f880f2f9e32520e6ce05039a30146038c152ece3042243c80f207507360e68c61101e5f3c64b41cd839a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9548868dc1068a56741d94d479c6e02a60548d471c752f96c8298ff008200fc01e860d1c6e374c70f8be52479359627a910c91c3182c30688e099bb226414b4c9f84d65232356c60b0c1a327c305860d19b90aee356860b0d3a0aecc728b1a859737746e982cb1ac90926124825704963722124cdf30492375252ac6ad0d3a0ae4050845b0c1638046ee8e371b82618452a43b3814200bc6d583b31bdd212e1af821481534aac3af8767015108ee6b7823b001a38b46d58d951b8238dc6bf8e1f1ada063c42592e48153028422d8f4b0c1602a26d4c0a108b61a7430882632cc535be70e80a0847708ec6b745458d4a1a742a24d6f9b5204d46b74a8f8dfe2a3a47ec05f00b214e215ac2b511f90aae155953e857f31dc39e82bea49f171404d524b8d9a550a922ca27146619245165241a1f6371c1ca87af301948f63198a6884bf097c1cd52338f622e6c2cb90faa45b1bbc9084fa595b2348c5654f4795b22b342d68ad09e833e14c4d4f1fa07e17e482147119ebe31da32ac7110ca9393e7a3836d1f4908e678f8f4083cf1a8c0f38238871f1114221838f2191094e1298e4ea4571b2cb6d5195956e2b641d18ab89e8346542fb4edf9dbe06740cb8f409dbf3bb40c98ede9d071bc435985030e5d38a67148e831d36066c7764e838322063c7415009a0120e62913d82b306548863db906c9fc7140c71f4f759fc63dd479452118e6253843974e1d893a129c70e520f801200b28fdc7b1073544be4c480c69e8744f4897821695ff125c7a142e585ca2b9a562cc8f17ae2bfc0098ac4a3eb1e4ca9687bca003323c1a88bf89fb3366c91f4fa586e63f7a7b2d1e116fd3ad63d88f649a4b34941f14ea388422d2a6cfcc9517220e8c5ed42cf9f4a3a8c73142c9859240047ec82cf1d691f9636687e48473367c11c50e18d4649026cfcd9f0481031e79d8feb206640540638ed68aef168c11385769d5318e4870436b9d520dac78b4fe998ee47d45c34d9b8f261e7c5ec45018f261e7c2804d938f62364a65bcd9b191d086e10d8fe897eb2ce465b8b588a031e6c5fa446d88da14028e3d36b238d47e6132820ea3eb0e8c5e851f398220e8c5df51e198760e8c5e451c784fe1b6c7338e6d0d653eeea9482650daa3eea8d7c1f50d860a7a86ac05d00b60f0c86d44038806435285dcbc32175389e2d68e26a34b1dfc764519d8b5227b4a4f87be90572194415893d0d0e5d1a8cbc6bf18c9246620d891910cd428e8518c98a31b360c62c51738eea389a8b6c7c50dd609c48ab514d8f261dbc6655149920a37828a0cdf512c144febfa8c68856711d484e82b31d09447605e91f092071adc48145d98a82176287ccc3930ea30ea877c5410a7e3102876cb81189a0e8c5e550b9a1722d22872c2f9169543761cf839919f2439286ad25d2b0645a285ccc3f08422f22374c6070dd22a8224cc027093142de5c28bcf074631aa11ac7af2f3208d403e50a396b610845ed50a18ede622a84dc6c5162142160908c0c983b310460e8c5ca0c72f3c621833718d5391e7238b56a0bb0be45a64e479c8e2d62726c6052099340632b8e4c8617181c18547f184ee106c3f84be99a022fa46665057985a0cdc5e4448d8cda123282ac76f0f7130663bc876f183104863d78120912720644494121a4b60482828c417179d3cae7958c94a09b1f241938781292901263b78048a0971e4ca324e65864e399281bc78930b1360e1928d82a0371b5480d50318ef62162812c54b2701406e23a87892db540364b0895f302e27fa804d6f5073d401e32b941c8d2b0c9c3ba87c90d291d9e3ac8766926b1e24237845930b21204322893489671bb43d7866d2cb612ccb0f50058c8a07bcb0b4ff7a4aa47d43eb448d891a5e627f6c76f2aae51627edc285204901160228fce9faf1bcc18796d29f9f3fcc63a4fc9880651ba7e0d7fd213637ea7dbd1d712b221a2575ce3d1c76003a063c0c715d53ebe6048c7b08362d427d4c6a10d4e1ca23f2c7850fc93e76ba1989a9a2b345463b4f93a1b63d927c8d4830d9a47ca129c24904a63f62751cfa501863a8a64dd5610bc12da664d85b316d13aae70b950281fb03f47ce4ceb975e31fc9bf8c8e994f098c1ca4c9bb14233aa3b3c7510ece1d947554ba784c6083a5d0cca3193616cc6534b9f973e16cc2d38ba6973f2e7c2d68ba094d7317c60283f1170520d641a8c4e9167379c15b835b078518ee8c6827b0c7522061298a6a860b03344598295107222041824f45819a094c4194f358ce619c40364f2d89724cf2793c5050e3e1c54b1f4833852a20cc4594f2381ca4342044c28701113bce0fb8ddb15b91fa636687e89de312f48524ee9a0765e8480a4ee38a2a58fa5b1cb6320813a8620e8c009d1b36142224b6185aa2042277c0150032027414684ee94531a8c354872c805700ac5b08a28994716b42d38ca29cfb3c8c7714e75956e2b6c1f88ac09323258448289632462195c4c887692a9539c632b89909b7336e479397da9cd31de4b1a4cd38ede5a72278c4f130011d0e3a18cd29cc30efc2048d62852f0a5c7e08e751fed15ee8348f3b0af64172069c0d3035d1d8e3ab87630731396eac5913d2d15395e113977523cd2d8672b8b611cc138163ad85769bf7106c8f44d3f8dfe4632426c84d261d33be032924499db065c7964ba9846e) (q (ReplayFast.packedGroup 6 0x361245fc0032bd512ee00184ba9173000c77548b780063cc2312c0030c4907f600181fc915b000c7ae41ad800606b2041c0030105226e00191249103000c79c486b80062a5210fc003043d0df6001837c9087000c421484b80062b9a422c00313ed20ee0018da09067000cc0442a180060a8240ec00314b513ce00184f28ff7000c85447f180065eb23bec00327dd1dae00197288ecf000cc284765800644e23afc003231d021600180848eb3000cbfb400f8006003a3a8c00331311d0e00190de8e6b000cb4f4727800645ea174c00305d10476001811c8e1b000cb2446b38006265a03dc00300f50b8600182e08d5b000ca62437b80060dea355c00321f91a9600195768b33000c2cc469d80065092346c0031089192e001958e8c8f000ca1444498006112231ac00329a918ce00189948c2f000ca38461180061fea307c003221503c600180f08c1b000c884460b8006435a2c3c0030b0d16f600190e88b27000c359458180061daa2a2c6e330ea432c5fd4529883e2f72293c6e31759149649d8de089db403486544e38e6a622a261c6a30d521ca21bcc6f306f112a65a78421179d129e211957289430664788449d827a20a2245cc9517b608946094465884a2d621d9c6d104fe02a21d3c42316790d7e55e842115650d5e3bd877717110ca63bd8777172d0c263ca86e10c690b4e303864d1cc90b2ea668c0c857f095433342bb88462f6a128d05d1629092e3c987ba8493108c59c423b883a300a114d0db1d69084e37587f084031bac48c41e78efe14a20e7c5b3311902b602e80ac81570c9405541a785a6079a061c0c32bd904ce0928a9282371b4452c40f98eb603e2082c76f133503fe899929d233103ee39d858081d3001c7ee40cf8f320e9a066c0a1303102b6100912c8157108474940a98fa22432050c68d1bbd01de25081ce80df105438640578eba3622025c6f71ed100c63c180ac803f03ec00f402f8d8e226a006c77d1c35000e001804b1ea615e4c7f8041174600f4006803f00620284017845b0c1618346bf8dd31c3e38dc125844b0c662a342459861116e567440e81331bdd012e5f280038006028422d86ab0d3a012c0378e37095201dc3808e3b030a05dc0c18d9509fe353402b80731b16389427180cf2bf220ec466852680ef01bc71b80030142116c355869d030613fc6a68a571772138c712406f8006182c306867506ae130c3808ddd2bb637bc0c28177030638046ca8f451a99012e00180a108b6012c0c180fe809746fc716875f0ece000c050869d0ea2012c71b818502ee060c3f58d951a9a38ec40a870100ae35dc0d38e25001a35fc2718035026a238469180a880af35347008ddd0612015a025ce2d00060284305860d0cea1c040c28177030636546a6807300de389427180cf2bf220ec466804a80df3804306860b0cea1c04114983b1bba090c02bc0cd1065012e05084a70a4d000e001860b0c1a491400198ff1c6d00de0a496128007015c050802f08b636ac03b80030ab605240558e37095200dc2708f4b01fe12fcaf480e10b7a15e40368d950486012c6bf803502624acc08d404b8af202842c988b91c3d00de02b8003029202ac30586110c1e012c0378037020604340c4802914aa025410a406f9b1638ea01bcd4d0096028402b8003029202ac71b84a91b5601dc017860b0c223774184806f2b3a37bc09b80e900c60964a648dd30e0200dc9148881051e212c70040e98c161a74308860f04260844082835f29fd01be050845b30c20aea025c0a100ae000c0a480ab1c6e12a42ad86110c1e3894081802900de3b0470f844b1bae3534025886a815736ac03b80a108b6182c30683570cea63a426192770e02576c852824304ca37bc09b80e9148a02aa074c0a1093a3b0470f40ab9ba600dc6ee80a1005e48a4963828f31ca529416540039b5601dc02b80a108b617149bb93a90af249dc0a4806d2c1e12fc70f8e250072112cb068d7f026202ac7a58002815700e40508e37095200bc22d84e31372353445b881d04aa09441948ddd14963702001c0a11c6e12a46d5807708b61a94305869d0c222ee439680ab2cc6000c14785451a9a5674c6d8249226d02ae05084a9005e116cc308dc108ca094498340a98142182c05484611a4e4dd468440a9814212a4017860b0c1a191c65d8cb50c96232202bc0a108b6015c07f860d0ebe1d9c3058d47057e4aac05486110a0e387c01c85bd1e0213b48a280ab01d2040410a823a80af18343af87670c16351c15f92ab015202843ac87650d3a38b428385250c2e4dac02b85a71a46118467a8d650b45015e050860d0ebe1d9c30582bf255636ac71685071c3e112c01c813900ee38ec254802f08b6184435687271bba095402b88ad08ce618410a8da9068a34641d946178c1638b405086171a4611846939375237e342230bc0a10c1a1d7c3b3860b1a8e0afc9558dab1c5a141c70f844b007204e403b8e3b095200bc35687271bba095402b88bf115a119c30b8579288a192424546179a8e0284306875f0ece182c15f92ab1b5638b42838e1f089612a401c8077027200bc71d86ad0e4e377412a8057115a119c30b8b69198e4a7c8df87428a4b18343af87670c160afc9558dab1c5a141c70f8039027201dc71d80a1095200bc3ac8765177223843238ba10e4e348c2d18ddd0a4a) (ReplayFast.packedGroup 6 0x37a41f685e30bde1f9c2a387cb071200f42cf93c90d1a047c355864b2ed213d40c489e10646458cbf08db304de15c41eec3dd18de305461f8999a7ea47749f343dd9332176c1ee8c0093332e1463585a3980e3bf458b43dd8f8a176c2638c0d161a181c37383dd238115c656e8ad515922ab456787c50973181c37391c1098e0f76364907e87130e246f481cd0bde1f9c6d3878503125f8408186cd09ea5da42a38aff26261f2c3d889e10b02640c2bb8db3148611bc4d883dd22b60e54ae1948c871337a43c281cd030a4c4c2f787e70a8e1f2c0c481032fc20e243d889e10b02640c2bb85a31b6611bc28983dd10510e262218d10839b37a46c087e10db61b4c36c86a30d361e142b885ef0fce178c3e5840b030a0fb40848103039a1ec42cf84431dee369a0e6d3130a8e16042bb832307120df432591630cea073496484b923925fa45688d15208e064c7b944b98cea404417695af227e33ac4cc85db1b85073663b97e9097253640e68e3f996e40526c0c5ef0f0a360271dc0811095370e5868b71014e302a2b8c5ef0f0a15c46c0c8130fc515c62f78de90b16170471d80090b1e15e436c86db0fc215c47448ad68ae3156c6e194a50ae2413c6c04e3b8f0a57c440995890fc6594c6e14de98bde0f5a1c4c577071237a271bcad7082a303a3f3d1ad0f0a101485688010fcd15de2a385769c5b3d54788819b1d6d0f761ee81eb088a26c401440a18f0214fc3cf8325014127de16e89f69c0b318c60485db18f536ce3e586cd0ecd08ce9bd94690f521a3204bc7b1239e08dc83786f904660a1c24a8f032ec2048ca204089812e0222521c789005211bc91545d9898e176207ac0f526f516662cc9170923b1d347024715a5024052353c7012fc518e602c805f0a7200020d8c1b11b6506b61c481ac826315ac2c040c5826203141b2906a893312dc7548639093118ee15b8e671cda18ea254c4a918dd03b607695ca8a0b035c2828735294911b60738a430626532218fc1c71c8a17e4bf942df8eca1a9c200846d2b064cec8c382df080209fc48e826101ce1c5418f446d919238b423648c986820594971446d813a100413f94b11d6244a48c386dd0fa211b484592e311920ce471b86ef1c7511b604e840104fe52c47589129230e1f44007816502d238dc014871508d938ee2008eb1013a09fca589129230e15741a08e370e2a4cea71bd44f021d38b613f8401013a4064a584e25a5422e3a70fc5df17053876366875e952f1b34404941692f725ec6dc83e11a41297e5288a5f14fe36bc54b4a79944e286c5078daf14110aae06f82aa8f6b0f2453c437786ee1ed42bf4e1b822e2e82700c1511d9d2de61958277218e1ce40ab8a6523d2253445187d511de1a1c8e54b75822e405a5b9cb7b16f22dd44c28b729beb1b1c95d9695053104be346812e903b151c3c2881c9be74b8c841908a96c32d84b3b4ddd87de34da276c43910b9028605084ec95f319ac91a958b2c2d26466178df3132230ec2d48ddd15f230e26eec6cd0b521dcc29e84f516fe37d45648ddd18023a84193944706162584b3e8c369bbb282487597cb18622cf46ee4df58d9a13d45bf87730f3a1f14c0a8c01064e3a446f74df3932230bc3ce87ed187630b43c29769162246ac1f6840b080a2dfc60087751dfa0c9c69b8ac9169237cc0908c369be70c2c2a08def8bd630c257cc7ed0e02190440993031869264661d8c2f0f3a2f2450487ed044a30048758c31132230b43b9879d0f8a2be455d8e9106ce0da46db88df22e926463f68c3b044a300420287852ed241d41df8b110d6a1b3461a8c3921f22644b4c8b7e9bbf169c0694235af32010411a4ddd8f3a1fcc4b088d30a8215826ebd447312625826eace5b2b160984c104dd38f2639c41c94dc9883a0fc46588115129a257c8484dc18a7e42ea6d5c18b01ae4f244bd4da98a8e16026d0c273064e0fbc85a4d958f26511c6c5d47924753626376866b30090b4e3ca82d28d33181432b869881a723bc41088df1d9617fc2fd80d3234536162a09078975b0cd45d64d7f8f3a55442a0905880fb1ebc03e4cab83de32aa6bbd0972446401a59cd1b102ce60bc8f249b996722d2a1c5c9b9071535be3b795589adb301c60292a11801359660383f3162d3576363909a99d3429c60a4c2b8c8a41525ddcce918562e6c5dd4d4d9b6248b26a3d40916990e5e3aa83969a4f22fc1cd4d1987e22e12684c0072cf1014e0298c8899eb1b442de4cc7ae4a6214b848362996b19ec39443a79d462f2a1afc35f084a0e9a654c6c50d7e32a2657d051180d2fee7eb87350a0a47c25f2c11b0ab92ee68318c0696732d0c59c833716b12eb610183629747106c5a74ba18f3232ba5cdc1570ef20c9c1f887d71aba253434b9848967b10945a44ae79bea254a55ec6e32dc10466322864d02312ace600905718752a566728bd895271e0c3d7873e8e8f09dc9ff874715412a3608b8bda9243604c49042e592ca4592001c00305c9296e001923294b3000c7f146558006195252bc0031e8508e6001823894ab000c7414a4b80063eea4fbc0031f2113be00184ee9373000c88f499b80063a324cbc0031dc526560018f2689e3000c278493980065cc2334c0030cd124660018938921b000c71f40c180060302470c0031f3123360018b9a856b000c15a48c98006))) (q (ReplayFast.packedGroup 6 0x28248998a1a868729ec526913323821fcc3c88e02844700ec020989b09b23e7432291b721564c0c53c41fb83f65304111400180020d0c2c445e7867249922c4c7d3101d0d0e2f4834288f3010401d8d1e868700043e988150bde46dc1a18a1488ef31dc52392a114e50d464bf8973254225da1a1ca330ede286c94f8a08800328cc0008a38839b29fc4fa841b1359029601f803b0de60bd204fc5b3013e1e4c3f98961120a277c8b989c2813f0d444f24001813e1b3427a80008063001c1bd8dc68003027cb3391b7101200041eb840507da017408680192ed2083c36687cb007600f405280312e9a3fc4322870f1ac2017402d83c30822365c1a185790bce07344e789d7139226f44c38589139507360e6893b20ee511c51f43438822005c00c8479023a0c8c1a1843708ee267223cc411002a00643d98437051a164c2628b6708ef28fc4f58ead131d02961eb840507da00043c2810d0f96016c020803f003600ec01e805f08f206146b084770dda190c05285cd123911de000847714e92d9e4e789d7139226f4a9d898694eb017c02e867b144249145b3447780b6005c00c805f0b9a161c4f58323068610dc51f82011345027e02c803f002a006c01d805d00be28bc74288132eb2200423b97691cda0c8404f847905d6497c53a8a0888ef016c02c805d00be493400d8477256217a4bac8ceb14f1362ec3a87931b153a262638ee09d0b204c36c87cb00b200fc00a801900760174bac88010ffa3a1474497692d1a0c842cf82eb051a133c2c94e898036017c23d91b4839b010401f8015003600f410e8a1513be36f48fd876903993a1627a801900ba1e0cb4796ec933b275c4de820113393a0e20289ea9cdb1b4c3c1801900ba5da408696ec9ccb010401f8e5b8dda59b2722c03b007a20a421f8ece9c4b20044144e13a52a1f6a6fdc3192b5e40526f4c66b2e81370e40490aa9b03006c0108025004e0a346d940e181c2027a6b8cbd917922f2cbdb8bd29a7f05849a54d158c0e1e548264d11ae724de25d8c0d312ad2cee95b88f7127a37848574b39a69a31fa458c4cf11612396267810d0c962392514c7750ee204345d849b1800e593c2c04997813a3a12472d2a514964272458c6dd0b2521e613983f31f6e0f3a42bc0d310c121365c18bcd074631723f1c06b2c111a363c0979283bb0f2c4b0408d83ba1a34a5387cf0fc632445c88a39011a178c00785eb08ce29ac5ad8e75189e106437287810a7a17a473a9641102211143ce8e1325ed02362f181dd0fc617a40468e1714720fb42f595e51d56178c04d47e383ba1a34a5387cf17220c9c2f58e750fc6054426c873516b610648f491d712ce1a3420c85e90bc6590453587e78dd6523a3f1d4a70da21bc43f3408d8bd2529c0ee868d26e21f3cb2084d90fc603540468c908fcf077451c84d92246529a3f1c1dd2c821a34a5387cf09b21f8c046c6d1011a1bc439a832716b628e42f18a6b0f3a3f040a891228fc70774b2085eb1cea129426c94a70f9e204481f844504f61d4435a8c9110225904a538e75094a40fc4268443088a191469f94cd05350ee60a583b88d1b304c0eec1dd0bd256e20eec08d07e21deca5381dd1502178ca518a6b1c0e303a0eec4d9011a0fc43bd94a70f9e1b143468c0f0e6a178c2f58a6b1cea1e740ee93e08d1b02343bd8e070bc629aa278c6d1061e43240f082b8811b529c5c88b7100162e143e784f109b21cd459a808d2f8a106c37587f512be426440f94a315024a9c39d8d8d1dde37ea278c4f1172236345b8808d2f8a2e340058b850bc6381c5c144f1971a2dc45c8808d2f8a1b8c0058b851386529c2f595b30fea257c40f846715024e7c5c7446789b21f3cb5c9371167213c2046c00b0bd22e12005c46716e239d45c8808d00163f945c185ef1725119e046800b08cd02365c88b711b1a0234be28fe52ad239d4233c5f1170502365c08b911b1a3ecc0468b8d3116254c46985ef28d62e0a046cb810a7e2e446c68b71294e2e3c69185f51cea055c9f88d7111d62dfc469809d23fe5c9a005cfb316e22e44a53808d17121ddc9a6929f129a2dfc8c086dd013a3b2ca6381570a32002c73a408da94e2e443258e251501002e2e887e30b5e169c5c0868d11ee180404685ab0eee002c5c4408daad217d45c9400b970215042e8828f0c26192c54085df0d8a445c47691010196231442b9647241222c4046800b08cd192e04e864a8d1b455440f85df269a027434647e3aafa17ec5bf88f7013a207c95b934d17021a365c4864b88ea3a122cfc405102915c645089631a0d0e46476896311ca174a0d6c391035a04f21eec15727ce477443c438987da0f5a0f5cc8117120e8c5e941cd8f62640c3fd411f9e3e3e5a01bc7e70f0a1f2c2f78de907da073408f85870b16102c01b81ea85c701ec4d841eb86461e1436685470f96369c4b88ad9156e2b74560976913c20cf43c987751a6e2ab43b38aaf050e41bc5218ad515a63b248e04037839a37a43e58785023e161c20585c30b82162c2c785e307da17bc3f3854707120f740c2840b0d9a1f2c414884b0a22265c71d81eb1452579c01b9769051900de0f5882905c60e5401b834287bb5414761438986461b343f186f10f96110c222800313c20cf483783890a0614b452c925d04de0f721c4c0011675047e3c281cd0d9a) (q (ReplayFast.packedGroup 6 0xacc3418a4a80371bbc2c94017855a17ea00ac77913a5000600a803b002e00043668e8320e9000601d80170002016402f85391d065a3200ac0150826006a00bc03b002a088c00d89df141e005c2088417269627aa00bc03b0036005451083510fda027c51940158076088c00d87ed00b6005c00a803f06a2043a01fc0371f29005601d83510029006685e87ee802b00ecc0a8223007e620c21b8041007660541119883086e00ec36687cb0002016c00b80150032140c2848593051a5da408740418f96000402c80150032017c29c86d9099e14242c984ef051a10340c5403f8362435201dc03b147100f63c9878c80770004111801b0fda203c2f3803b1dae017402d81cd0786010401f803d12e228cc4e187930ede0d844ef8b2d07463d6478d8fdf204e01d41b980eb292e05748b9990710a50d864e1805d00b60f0c01f803d21aa3b64208842d13461fdc4f541cd8036088c3f68001071a11dc407857508f2179c0e689eb12e228cc21b87930ede268ca32915912be263c40f939f31164d345048a2f144e39941b0820d2ca24c120e6c01b08ee0cc401f803d154e073427991fb0f6229f41d085dd1576640c2a38a5c839b0004111801b0fda11dc4078aa7151611e402d95e5039a29bc2c48f6e8bcf016c01d803d031a540c76745dd80b6017c2e6c10d0b9d162601d8ed7007a16b40d88fad018b031479b44798aea006c01d87ed08ee203c19882230002016c01e926516021e443d895e5208611e40e6457580361fb423b880f0662088c01d803d0822327451c92650f221ec423cc2230036000428c803b007a28844b88a33142a07143b785ad038e4cc42fe44138826277a23bc38d0036277c4f58413802628ca1c6c2230036010401f833325c64b749f586a90d620a14208838d2be628e44c789a3141e1b1c3bc94ed22ce253451690772cda45bc4ef438d84464b749f58411050a006c51c89a314361bacb70810d141d0d4600092492eae13d438d88fc8447054400d822302c605844f58a1b071a23bc4b28350871b24b42f88a1486a301048e08dcb237a28b420d89df20de268a111c97100b601640c681db031a006c3f680010a32010401d803d044605b42ee8db908861044222906f144228b48b28965104217ec2d28351142a1ec4c8143518b5a28ca111c18d00b6016402e805f1a42017402c818d007a016c01d805f12f61f4400d87ed0002142428189d50b26243431c86d91021006e00d8a3e814b104c5bc401b8036029402d8059002e005401d803d0bd220042fa817503b6088a00dc0a506a2005c00d85e90ff217bc359810d0ab10d461a8880914720d4400087cd071a09fc52c438d80b60d44404805908ee17a42fa81db12e2391450d8151138628241c6903088ef46dc1a8438d87ea263a1a8c0590002017c29c805b002e167c40a968d021d088e4148970814b029451f41cd951629bc2d68aa6814b17bc0e685f5014a25d20e6c0010af2016caf28041007a15ea052c03b0002016c01e950313a900060e68a3f00020294517822306a24c0c51c4351839a28fc0528a2f08ee0e341a88a1a88ef1de43bd8a0f021a270a1a8c1cd147e02945178e070bc62852111ca21144e0d4451c877704460e3450d937119e228221c6c03f2ad2332c50a879b22c628b21a8ca271442088c20697692286283c50497b71465088e02c8041007e00ec02e8321202a2a3c92f41cd814a0004111805b00b206340ed81cd002e005401d803d0bd205d476741cd8aea0d442c4838d0b120734bac8a830df617a42f78a7708f229a45248d79153507362ba8477039a00fc9d245898aea0d4423b81cd2eb200fc54c93a5136915d623b9759086a10cc2ba8a99136a08844be805b00b200fc01d803d03b63a622bac4331346017423b9759007e017c33e921f1a9228b223bc9df0f5610bc2f341cd945e0734208975900ba017c33e803f0076487c6ac41cd882207341a889b5071b1bec2f485ef08f226b44d489af134a35e44db4351871a416c3ac41cd839a268c4f58419044717d44b841cd88221f3402c803f00760174175838d20b61bf42ba8592814b000411185cd0e1e1ecc27081cd2c8a02942f485f5002e00540ba847706a225d223bc03b007a2c02052d2370eba0174bac805f0dde4844a1980a4839b016c02c8041007600f402e805f0de2626c707838d039a11dc2c49003130516262c4897088ef016402e91e3062d073601d804131360e3426c81cd08ee280c4cf86eb084a25ac2f88bb713e511de01d804131360e3402d805900ba017c23b891d13062aa42f892a114e1247620d89a28f6746dc504470f8446000482245cd8002016c00b8a3921561b34a0b810e8b1310944d14477883a10644dd40a580b201747ed80a5062d0d0e13886e88447088c000805b008200ec01e805f0de246dcc4d8e0f098a13641a185890bde17d46df85cd142a0d447d0831f08ed16268db805b00b200ec01e805d00be2aa45288a7f0ede4a846df92a714e225342f89181130638042eb434380760104c4d84d91f3a19148db805d00be28e4855930314be5d6433d4223800200ec20880410de2626c70784c509b2088c1a18aa7288e1e4c4af915514fa104402d803b007a36fc493894114de05442f88ecf13010d0e20891b700760104c4d84d90de20d0c01d8041313613648db8411288e) (ReplayFast.packedGroup 6 0x1b6c04e85a10bea531c4cb852b08f63c24420818a821f477c6db40f78e0225ca00cc2f72309000e001976917c5000e2ba86f1000603dc00c97690f96165c4bb910c813307dc9128adc803303dc04c80190aea1b6c087872d029e04fc89d414f9bca5da420685fc821f03dc00c85752ed21034298810f2c6e17f2087d8eb240503de2ba840d0fd2026400180190aea103436d87cb101203dc1899539021e03740fe8445029e471a0fec22d2191053e18988c903fa5aaa087c40d1302019c031810f26d9050e12c8ca6821f1d343aa90dc81ef15d400c8003013203dc0a1936d0e9a1d540a7810f06ba0e620a7c8092ed21034be58df319ea05e42fe850f1b79043e0878809081a1b6c3e5844504f60c3c15c95390a0a13c44d141438aea00640018809081a425420686db081259ecb47874d0eaa0d741cc839b088a441c928410f90121034bab809d0ada5f5416f874d0eaa11141cc8de706b903debb480f708124b9a07bc6db2ed205242e78e21061e4ea42e2848f0f6220242068d93088a232419c839b126607846e3810e8133000c00c85752ed2103436d897b10121c8c04c85c527520b040a187b1029e08a407b8e60845309f419d977d057103de04a809d2ed217143d893a9039a08a407b875526d903debb4840d0db61f2c2c0839b0f060e1c07b983929961162114c1cd0f621f2c2688535045200a41cd8783119203dc9e3906f0889026620480989153111492040998aea25ec3918809000600644c789ad0132243cbb4840d2d1e17f4c7581791ac50266bb4840d1352243c2fe98eb1cc263ac206809903b65a3cb3d80690e9a1d54454867a921f1ec4206967b2d1e1d544878dbc935b33e4acd805c93535f2c6f949a5ab36267e1358d5e931f5da488644038bee1674c4d4003931e1fb400c8575081a1b6c3e5899f0de609ec9fb89a51192100c04f800309e12696206830f0de64fdca65827b0db6110c8c990f103c2268eadf936c933f15d4a518019131e1fb422395cf0032263c3f684472ed210347798da7156625f44dc940926da102481a89630f060eec6ab9231203e07ac1a5945092f725ec2ba498f8aea58dc91f4981876a08246e3497f864e37c24bbc7b11199147e0b0827f015100662ba963712ee5d546118793031a5da44bf86eb0fde25844b28905104217ac6218a171432260469187732476528c12b8c31003217fc28f851b240925fe4bf89830bd62d3a4bbc57512ee25fcc0a96370db6260ca51898f192e30fcc0e89450ee6348c8ae92ed250a23ac642845b11a61e0c6ad8df70f2a32324c7c53f131e37348ae88eb11de25944ce8b590f26348ca3f92ed16a52676375841b175630424c7cc01169230ec5038a050dd62bec3c98d230ee6427c4b09149003125de4bf98152c6e5da46018c5113062d2c20d8db711de263c4bb94a31859263ebb485a1185a4a3c4c3c5f121dd260e13d830f086e02f48f749778586106c4bb497faa0225fa4c0cc431ce631aa4bfd63712fe17ac785497faed258dc4be923f12fe3734a518ab292ff104488e8dda92fb2f2c6018225189925ee20687e892ef131c6e68c4718062d2c626973b12c6511a4bac991187d15d62ba85f512e515d64b985e90aea31a24b9c40d0db62d82249c49306e51ffe2f78c5a8aeb25cc2ba8c0f191e1dcc691853f15ae055cc5793f08aeb323c20686db12ea05447e494e72886204c3ff857492eb25ccb3b881308125f2416f8bd70f323cf461c8e7325be5c3a4b9d769189525c609f95028977045c78d40dd81ba12ea4b5c809127d24b6c0f8749083a4ee248ec4c70a3a4762486c3f304e637d247ec1252ed5182e870860b306d239e37986d119ea0c3c9a1809e90d714c402f482b90ca51e48e047fb885a478a3d9c319202906fe0df860e8f1b1aa435180dd0c1d1d9e83b98748eb30cac1e7470f8ede20aa000c0011361119e0008466812f000404b446d800211b2341c00114850b7e00082de8c7300046d9461180022f921d9c0010765182e00091908bfb000492744038002100a2f3c0011e6917760008c9a8a4700042914589800227e204dc001013515be000856e88d3000423441fd800207f2054c001015115d6000886a8237000408d41b5800206d229ac0010ff5142600090ea89df00043b344d180025d8221ec001087911e6000915288ef00047bb44538002485a074c00101d1104e000977e87630004bbc428180020a021c6c00126e50dce00083b086c30004a7f435180024d1a156c00126890a36000954c851300048d942238002519a103c00127bd0736000927a8363000430841a7800249f20aec001229503ae0009070813f00048b4407580024542036c00121ed00a6000802880bf0004036405980021b3c3e6800700b220043fc86b32ac2017c9f593ed0d5a4d1c296855908a646d202fc00107fa4fa202dce7b03f23b5a02cc3fd00020cccbe3926100b2591437787a9000e4f7c3e68ebd2e4a182ca17805b2e12190c6b493d280bb00046a0405b80021f3437786cf07c2164c268808506665f1ca178ebd00021b3cb92970906c603bc1308029062e14d4103806519690166377942f2f761b3c3e684cf123220cc1fe87cd0e1a0a240d38937096e1bbc3b292610d9e01643d3895c80b30ccc00387cd24fe37a46634041a5221474473403b899e1bec3e692a5213a)))) (q (q (ReplayFast.packedGroup 6 0xc56e8c151726368459241f18c260e9c0488043037e314456e9641182a055c9f888ef12ae495464c41bf8a5a133c36787d10ebe1c340dc805580aa256a0dcc52d0d9e06e2021c613074e010c04841b9950e46d2021c1b9101e010c47941b98a5a1bc426786cf0f96000c3868043148a015466d8a87313606fc2f881b9038617140e8934b208236047c1926d08f633e41ca415980062c92048c1f102b202441d38c15101a0b7c6fd41f9a00e22d44928aa283e305645c98c930d6e000c3098e47192e56bcb798b2482b305640f897cb247d07c60488c1483bf53343d796d5175245fc0909753144a18340944159812230543e883a7001e2e4c3098c51176614fc30287c719b605645988d33191e425c5f689531a5613f41228bf882b3202c29f86130f8e0564122867520da195c2d041598c0a056469a8a6317fd05663028ca512aa254c4a6923102b213f4aaa87a3166634bc68197b322090566585900717f902465c98c9301220f14628861317660e9c270815931da2c946d081df10e621d445a8955200e515469a41df83be42fca8b853f0c0a0c9c3e3882f04e607d435b91af1aaa00442a68839115610a41b786271931077e0fa832724ad05660ac8091164a16fc32b8c9682b331441d386b7064e02443098bb309c2056485f8b252b5e07d41f7827305f23684a8b8add082202f46ea8ea703f22a220acc90110de1b6459283ef04e6424c8d7845b011622f2061c8111bf502460018c991726324c62886bf064e0fc43098bb30fae2534302895313fe1e444ac83a7018642fc1f88a85064e1afc04e8003051e138430287c7147a2d7413b9765123605640ad88150122132c0f881df0d0a182464686450431024641880911cf5030e1d3847d15ba0274001828f1022003c05e8d51018635aa23ec003078a314423e86b717262e6c64c447d9a661afc5dd43a798a211f426d8c3f0a7e0e9c91f833925c605442b2970e8b9305441d945a1b1ae34ba26dc4db18291596230877f11d6234c2b244cb8992132c40b44db88fa136c1d3877f0b4218542e4894d0b9e000ca7a8cc08b9f172446789cd18a117266288c3f230245722d0cc3f310e31422a6c08f00e6247a26dcc511b5e30fa1d3cba5074e4bb45ce43a7974a348c5c7408788b6021a1bac54d06821602055c0ab080a172469f8435247d02ae20280470fda0f5a023c0ab008e001c1ff86cd0fd5011e0238c4a85a305440a740ab808e312c2d08c51080a02acb158e1d050a1b3462196bf098a02a426b84db02a2059401496912b0502ae5a585a118a202acc0a840500061b3462186eb170231345898acb175609c421287eb12c61d343c1923110f6311c30286c32f4e50745508c490c8a30b429682d0815716848768c4518a22e046268fd916962f2c1d387750dd6519419291f50e26258444c8645111e02ac1ba9877189116860238c43080a312c4049405249659fc8a1876d185a2e046268bcb188e1e641928605154a467a023c003008e0c6c62345978dc6131c48e839089e35d5c6164047808e3112255c70106324054026d0e51625011e02386130e022c4c62884ab24622454626989f09e22a8cbde804c8957250c3098701189a627c3b88865233d011e25580468aeb133c42244f1962650745c044ab8dc61fb43808c4d10262eac32b8963122a546cbf78c2c808f1adc62687930ee2195c0238c29124a22d430e84ab170207d458944ab87fe0ccc71a4047989a1e4c35b8a0b141a2c4c17f82f9060201340238b8107fe0cccb648e7130dd011e32b87710f261b8c0fa941d090634044818901027612ac83b9871008d0dfe1bf8dc087cf0a2c0b483e6881b103460984f10aea20246074575982217a46048c071af20642287c5a7180513c62fa840d09e2304a282c6cd13ee037439744f18bd2492449f9303000630440c884f1215645f41f68c0b16e2143c2828b0e8a1f2efc2a087c70c0a1b7c4418d73161913c698184e10a1e15d43f483ed16e6300c2d484f107460c942cb8c1f21662b0a2cbd31908c2241c58745759842305c98c8c268a1f15e40168c030b5241a2282d0b70e823082278cbc517824bb45e3440d8fa617a46088c13081a4a840c8440d832215e42708d6d184906462f78c04803f00dc00f881c823f06340a881c703223de40c98ec72722142c08f44098ef61dbc0868b8e8737001c9a9438780d61f8c319911286ff2f0c292801686cf1dcc3cf87c51d220d9c55d435d8a3a25a2189c541061508ae2f18c60840b08146f596bb0456423a160cad9083a3042116c6f7165d0256010801d012a0d820fecc432522333a001c6db09ea000a07bc37f1b8d000e00180f72cee2004ae7414fa7e2175c2638c2c827f5cdc0c540f7827e000e07b8002827f000cbb48be32d1e053c6018c0b182207f4bdb85d1027e30020a7d769029e4b5c0feccfd03fa17a409f8c3083fb5a3cbb48be300065edcc59414fad1e5da45f180030ba2053c0fe822d027e30ea116d115190107f60a7976917c6000c0fe82298a3a38c20fec14f0ba21f24b478003027e17bc61a8b7f185e181432b986c829f1744b479769029e04fc616414f80065da462386b7081a3134380989f0f922f8c36d851d098e35e462081fd029e391a0fec4c704f617cc56593e711da48c446293b5216213a20a7c6e504ee1a6209fd769081a) (q (ReplayFast.packedGroup 6 0x2b5c56e85e31c0e2b3219bc2e910262b6456b8add0bc64c0c7a3884085d3016c2a482e915b61b3483a830b89b205fc2f042e995ba20e44d540fb8f364ce202dc0fb00b6025e2f78acc80b703ec02d8ac9012e2b6c56c939f129a460494888ac81f7025c56d8ad915962b744068793159a4ca42f18ace812f2b4404b8add115a2b6404b8add01f6016c565853f05d259fc377880907da102c2028ab715820cdc55c896b15265fac5578ad508223452174cad900b62b24565822915ad025e565805b15920ba456b809721ce2a72174c7ed1596016c56480fb15b21dcc0c08acf0a120e6c5608da70bc62adc1938a93159a2b540e9c53d061506063c9853f2a6e4a3a07dc0fb156e2b2c02d8ac915a22b4c27a86cd15ae5edc56c40fb95a22b4c0018aad00b62b2456584b103ea2424c4388d7159e4ad44d5409780b62b245658597222a2b4a02dc05b012e142456880fb15ba2b6c5658779012e178c56682e90f3a1df45fb845b118d03ee2f48097812e2b2c567853f15a213844b7896d15b23e943b985ef15ba4d443c990bb002e2f0c56d88cf1276157c6f0923b08b6191495887a4812f2b2c567853f15a2016c56685a7012e2b5c56c85c50ee61e5c2fb86fb030250bc55c97ef15b632942b392b703a62b5446d893d01f506060df88150db215d418c8edb201d025e5688acf159a2b2c02d8ad90ee6133c3788cf5155a17dc02c8ab7012e202456d87d327ad025e02c86f1099e1b3c3e88919126e50bc2408645232a159202dcad109c22b2c4b7896d1582016c04b8181159a169c23d8adb0ef22b643cb85e9159e2cec970447b959a14f456b86ef10122b643cb8337157225acbf58aaf0822450cbf8930307da2adc7268ad2830317bc04bc05b15962b7404b818115b6178c567853f26a22b620c0cadd0bc62b5c3678ac1159e13d455b8ad90f020c9c3c985a0812f2b2c5688acd0b4e2b743ce805b15ae1b3c2fb84d3012e2b6c3bc93310efa2fdcba885fa812f2b743ce805b15ae1b3c5608acb09a6369c04b89612ffa47045578ad50b1219a4249906e812f2b64482967d22c22b543248ad30f0652d202dcac115a22b2c380885715ba1b8c02d8acd0f3a36b4c388adb12c21b6446e90c109020b541f6879d0a7a1f2400184f5155a2adcb9a8ddd0f020c9c55c8aaf2e8a41bc56a405b90ae2b745608acb08f62adc3c0832700b62b3c29f929b0616025c55c8ad515b6000c55683ef040245fc557405b9596215c23d8add0e022b0456884e111562b6c4088e750d7240ec66c94ef02f6060400497e90a16016a455cac11596215c23d8ab7064e2b7438086d905aa53bc1f6815100062ab413983d523ae259cc3a8ad888f711ec56784f31b4d11ee56e80972eae2b6a04bc6e315821de435c847b2dc24ca494d891508220b8c3cd8ab9012e2b5242bcacb0bde22ac5688acd005a2b0436c84f5156e1e041938857115b17a456748578b4e38ac29e87c915b21e5c19b885691572b445668adb11071de4652895311a651aa43dc17b07d521063208ad2907315e47a38ad115b21dbc3cb896f12da4cc42ff85fb102e241443287bd1b6a4eaa40bc95312c24cba406cad90af2156c2d485c530a91df646788d320ee254c99742e995ba2b6c7038ad685bb48bca3a95a105ba1b443be4083850e020c17482f090170cecc2b446588ca325a177c69b05dd18ee2128c92857b09ec15e869f0c751fa60b0818a8ae75c04216951082635be42b981308fc73cec7d889d5032e09b4822401b8f9a006a1bdc37b088d01de7d58f9f00ee3bd23eec221186d0c1e6428c6f18a24bb461f429f84e6004414c808f060e20e2047c011011e0a7a3e9c953120a255c3cb85ad22e6034a3d1d1cb23ba4fd23c6c27307e6055c3ee886307aa23bc39d895713dd1db60ab94590ebf1f744a6918110c51c8e6e5895f213236dc477892c8e2b1e742a08bc3129a1f6c340868726151bde2d3879d218235fc46d868f2e8d0f0e8e08965104217fc2fd879b229a0bf63b7896112be241440f939f1bc10ae617d82fd234d0ace26792a5213a0acc52586f709c5098e1e191b904c60ae236dc8ed11e2475c3a346d586321c52310d58b263e188469346af881e529c81d46999ca206542858e488d0b490c8d7467d959e2f3c08b8c528c4f549cbe887308b9f1bc4307451f8802147a2c8c25118b50f7620a83dc8acb1e5c2e745158a2a1592150c59105410d363ba834c885310dc21446258ee2476a171c7ed013102562038094810b0214171422d804e08b2119c7cd04651856357878c86eb1f441ba46098f9a22b22e7c7732339152e2a58934828f051c45945a18f8e3a422b2c0db116d1436312821686e3393c7ba40f581ea14321b5c36b06e114361f2834126f50e5e3a68396896b40cc910906881bb143406e43719fc20dac7928371203d05d63568174854312d415098528a9b1304297805e89c71b543c484752b024a94b9f91b5098219f223cc7011c2d0a863d685ca851309a414441a3854211e4b7740f5834603d226dcc7b084a10742118b51181251345e84495821a30b223ec6b3119a110a23dc95512c6138c8cc44298df208dc83788fd05ea125405b84d0874f1b542ba436f9caa392c0ca8e62843314f457341f18dce41fc8e041bf8df61d92048c41d005d010e30983a70122010c0df8c5103e2) (ReplayFast.packedGroup 6 0x2eaa133c4c704e618143c987c522ad096604591ae847f3b2ca5a88ea8437195c3b88ce72475084622d81e683ff3d847ad87031e9d07862a6918a82bb1bfc0424149ad620b7a077cd85129903862d6988c81bf1e9c3e6843920de08dca6696d50c320e5cba9860d2c39031e5ae809ba88e2d62018d099022a545c5ad80031605009e04d810d004e36c419980070fa205242c385ca804f0ccc04d87d1000e161c06380ef0062009c06f856b051a156206fc09b06661f44003801b0b0e031c018802704ce037c69290ff05ba05242c080e1021a0a84c4d40e182923ea408695fe806303bc04f83330036099c06f8d2521fe0b743e880070b0e171c0a4865530b200c4b07989a8063099c18883152186331c108856b0061037e19987d1000e161c7ed810d2185031e199826707d23f6c06f818a8137006cbf48f0c80bb5fa45f1401b81c2017400d81e105561974bcf82d90136182c0634141951a317a070c1e100360e342fb405d8e3612fc00dc01b0ff2006c3d5875b0666016402e80ef01c2200c28390ff2b061ac414582d9306e00a408684592fa2188c1e140e190064d2202ec01b0666200c1f2401b8666001c3e8858100360ab40bb87d1000e0ccc2c0801b00b20ab41a890ff2d0210d4377815d2f8e200428186a5202a141c5af899305ee017438b8a5480bb0bdc19b93c90dde1cacb0f86cb047e038475f829516362c0c5908b1d0c92086a00dc7d1000e0ccc2c0828d2f760ccc00d86a30e360fa4b40805c81c31a6472f405d83c24f2419997c713260aac0bb906913aa2b8a00dc1e1000e1f440ff801b028222fa00dc1ff03c2001c02c87d1066616047918f2d2f8e1bbc155850b0a6614c428183b5003633d414582d90bca038402e8721100261646dc8d7d15c62aac6ce829680bb1bbc02e872a83ff1f4400383330b02492c0f0836301e65bbc00d82d92f8e185409e8ff52a2207fc1f2843f225d07fe1f081771b72025a0f0c5ef03c107b6199836319e607b20aec333000e33d40ae82031a1a44820f0c53309e20f040ff850303c107fe199826b07d2041c3e8897708a621ac0ff825888a71f444bb833307d243fc07b81ed83da09660b481cc83c31f4413586a5066643fc53384470b26142c177825903c234221e0c65d04d709ac0038453050a111c9e081772782041c135800708a649cc14286150d460cdc3f5880f0cb509ae135979e85b30ccc07382671fb509ae13580c7000e1a8cabd426b800e114c35486a3020e5c241e0826b0e5613d440741e1ac560ccc1f490ff000e1f4416c81e1219e344c3d682110d5a239a278c71b097f001cabd44b1851600a2155c149097e173212cc25d04b20d8a133c2671b75031e0e18161066610d4218842d0aba0d8c06382ab1ff6062a063c1c106660d8c2b9818d018d0ed61da83b700bd10a621488fd20de0a0c143833d2ded125e6268c03092e12c462744b98502311a258c76f2ad220b224bc00316261e4c24b8b4b0836377484084f11701125e0018b1304e61e4c24b8b810eea0c9c4c380cc892f000c58987c72eae048461684b91891123e7ec923f12fa17ac785932909161c0429f848f18222efc4f489e70ee6348c1b38bc31b82005c6e68524891f123c5ec929b082e1e046e68d572eae30ea247c53f1786233c3b98d230ac10f0e3398d0886270cdc63b8be30786123c2f58c6318121b34855962320ea20245c383ed18f63d7c3ba83270f262ba45a885f118aa0c4c0908c72891f123c2848c62891f31dc39e85d108f7058405543c3866e31dc2fa83c30bd6318a1e1cc7b18f21dbcab4839d8be2315219bc58908f62b5c19b8acf00b60e74366962320ea2adc2028ad90eea2b043c98327019a1504566817f006d0e762c487ed101e2b6c2c48337159e0f0c23d8ad700b62b643b787932ece4d4440b8acd0a7624142588ac9226647045d58ad50dd6458c2478aff092e2abc708839c8963043499184b1148a4984479893708e209a48bf867a8b3f542c980458995ba025e23d8ad700b6025c6e18ada896346544a34097812e2b4419b8acf09622b621e1cad115b20cdc2cf8adb159e162456e85a512de25b43b787932ece0f0c40b8acd15aa241461594208b3f11ec56b805b0b3e5a341f686cd0006588c2028aad156e2b04139847b15ae016c296973f2fc246d4569808b08b61a14849459f866e2b3c2c48add08f62b5c3e3805b1592131c56c87930006588c1eb8aad156e101436487751582369c6ee832704e62abc06687450a822b348bf81f115a9162623d8ad700b6370c19b8acf15b62b642f78acd096312c4322870e89630cdc567805b0e1e4a8456492a515a64d34324895315aa237422f93d288f711ec3808337159e016c2588589159a00b456e86e32aa2257c8aa92911592204cac4458988f6016c2588ad10b4a002456c968d159262342f78adc89632b6c23d8ad9229a2b74249c5ef005911ee56c847b066e2b3c258894d09262b442c48ab70bde1f4c5664589821a016a2b3c45b168915962a38617279112c68508ada88f711ec56844938ece2b7223dcad900062ab435e805b0f0a0cdc567847b1592131c6bc851d159a4c4c22d84e5118646049d3803688f71c040018aad00b6043455b87cb2b125a342cf83ed15820c9c23d8ad30f4a029a23dc2b300b50cde2f482e995b20cdc56d876f05d2))) (q (ReplayFast.packedGroup 6 0x21c07c802d0e0207dc83483c3185e147482f8eab0a1620045b143c3810e41a438081f701f220041e1851d20be3aac2858b6287871e5c7178e2b07461dd46188541067a034c81c834710c10cf62a087c700062c443cb877507da1014600830b864e09cc0ab833c84a31524185423184a2403a10ac3270785021e07c82311b86021a0cac1951dda3a6c0d08f86810f08c40fb80f90eea000c58f848318d21f1c0438c5b0f2e150410a8c0f064e055c13983ef067b0f5434a84f5113d0856202831b2d1a41d463f8c390d461814b408aa5064a2f5a043c003163e0d1440e8087181e1fc418d833f07763cf463f82152235021e40e83230a8e31a40018b1f0f0a0d143e583c502ae09cc1f783d51142228c91888ef27ce30e400f89e1067a01d480d8087309d1416235984e846303e411885050a9f17a4634450581f20d1440486ef0906310c0fc8783219a4a4c1f68405180e2ee43e4832712d65fac5498b4f0822319c433889f0d1a4caa241c5e901f108c607c82310bde2262118c23101f21bbc40481f70f96489c2829069271a58344ea4231800607dc07c834518962c7c6d08c0f0462120c8868ff489070d1407c81f71896000c58f8da1181e08c479e902d0bde1712118c4052b360eec4fe92e72f9610bc9dd8b6283ef025c07c41dd8bd242da07cc0f9235a14240ee834518de0c6c02140f98006077456e870303ba2c9460a83ef064e09cc62890b518de077462880f903ba2c9460a83ef064e09cc0a883d5113e07dc60a8b250ca60d143d7822b123e3212115c78326062be440941f7864e1f24646868d045503e60ee8c1503ee2bb404c841118a2348c60a87c90ca614ec2ab854f0aaa03e411b8231191a00a416982870c72324a0fbcc511a462bb43a9853b0eb6153c63085c50f2e0c9c3ba8b252a2e227c3e49403191a0d141e59215190a38347198af925a507763ba8793066e1c5c1d1847b000607741f681f7064e3bf420e85db162e511ca5b895f0a7642641e8815115d907de19b871708f6000c0fb83a3090607722d1cc0510ca4a4432292a512e9120e0bf803e83ef0cdc38b847b00062c3435283a3177e1e4c33d826b2476168c0fb86d30f06191c4b094b50693178c60241f78c8a2efc2f18c0b180a19241a48c0d181e53343d781f683bb1e4c1eb867b04d6168c8d583bf0e9a178c0ee8bbf180a2c3460584830c920d243228c0d181e53340fbc1f71bad07763c98efd083a2c5458d94470a7a077238bc337000611ec38b893b20ee511c20e86a516191c5e23d8003066e1e4c739867b0e0700fc0bf83d68d4b1e4c4a1893b246241dca0d9411288e47045df8b43181a191ca66975d23a519ee6018efd1625191ea2391c10b8e107404c8c0d2f5250aa23dc34508f6142420283bf03f111ee2e8826b074b46b4023426b8eea348c135868f117507e633d8c6518d60e946038c6303f231bc3c9847b0d4a314c2d6864118d21bb432286490c2a191c6338b4f0e921ebcb0f86eb090245aa376c7752a7a5072323cc630b5a190463487930f8a192430a8c67169e1bb43d786eb0fde25849938895008e14ec3c286468d4b1e4c63187f1008e120c32286492842319a241d6b5283911ee63581f918de319430283a5180e42dc5e7975f18ce11ec24186451769120ea108c5288f70c943c98c630f8a1dd42d68af122e60cdc49e892f0a7a11ea0fccc6503ea0a3c63583a5180e07e485b8bcf064a1e642418c690d4a192407387a718cd1a9640481f50d86252c57283ed1a461f9462141f9851e319463594050f561c0c63480e703f22d3a1d2c67b051e31ac63286a50e2e42dc3d5870301ce16fc5f08bbd227d039e6328c6b0c8a337c3248c6918ce269c4898de5246a039c1d2471798ca0fbc19389f112960bdc3228cdf134e31a2381cc6312d61854634941d2462250c6c3932a8d4b31ac1f78327078a3c2c63786a5014e185632286490c2919ee0018b1687831f1c1e0425fabb6097c33d44bd897a595a358c0031629010e0218c848d5b1b8c49087048d4b1e4c1f7832715d22d3a34cc319227e4052342c7ad0d6618fc0f6415f82be022605b808880c30184acd98668b330cc409091a120de08dc2cc80f88ce7048458e46698be22c5230cc5f11809185e2028c108c2b533463345e590ea0a3c1f68b59196e35542f28c808c17048462c45e58d7a0fb443a891519560a622e6d1b10b9705fcb4645c7a61e61d41604589848a31222c0c5eb18d115ce2f583368ad72414443821d2dfa0d322acc31b17a51536605822517a514ce6088bd90a53091464445258bc64a8a041d76301061484268837d2b865104b75839e8a43202c306883b050e00a2281c19d07a913d63cb85412e92470a278c7970eea0c9c4bc433b84c2238a138c27104ee2c3213ec003164209c41398b59229e3042102c27d0676081225fc7d90fb61ce439d86891ace0f52250c6750f4e0a92072c4c101ca017a22cc59120290cd62068b4284bb0cd4890820306c6097468443c3a30215048e18693105d0f0619584150a8243148e185412e790e5e3728520861b178c60342ad861a0ab4747870305b340840cb8f18855b3c140cb8fee85573b7c7aa971b1f0d0a8689f92811c1216420cacf07032a128214bc4250a5109261248b5c851b348c3b987930a7e2f0c8fe428b80121712135c53f2282) (q (ReplayFast.packedGroup 6 0x31ec1a287cb099e0114409852d0e1a291422d804b03ce181c031cc85191a1ebc6c4404b8a821e5c2d683270f8e1dd4430874b105e237c8eb893b2346526ca8b8111090210443de989b07423e0c1ca4045ab124c0c02140378bd60012015cc05044a2f32002c08717c62b44002802b07da00dc01f850902a231ec6048327083a3a5c1e84037800a021c5f191ad00560fb400280871c0a2b42015c005010e0f5c5f14005810e2f8c6e18c75010e2f8c0018ad10e7a0d143e5800502520114202810302fe062401b813d00963bdc07c88290ffa1f8428585151c76212c28980331f0659b41ca806119f2327c0368243015a56ec74f802b00ed012e5f18dc300062b444008803100a4c0c76789f70a16144c80a88af1f9e4ccc33a4045810e2f8c5688345010204a48be880120ea370c00181090206012c031813d008a46ec0328fe9032901960438be31b860efc0018ad1068a0014040812920ea45f4400804b0212040c031813d008a1a8c34d831905ea096c1908065239246ec3fc83991f6a44d2022c0451a95018e5f1917d0ff241d4351869b077e00146e180030f0a0d143e5881d0a8e037c2bb81e5044e12f41be93c9043e190c1c595bb1fe60c64317404b810e2f8c0818ad1000a0204094917d100206743fc83bf0f0a01fc02585770aca091a025c08717c62b441a2812922fa20043fc83bf1b86000c09e806323760c641c28e5900960e54add8fe905b23e32031c13d010e2f8c5688345025245f4400819d00fe142c0be8103021241d43508063143a02d428985e9027e5f2cac183bb1fd211a477882ac816b021c5f18ad1025245f4400819d016a018e5f183bf1b86000c1a28ff325d6144c03280632b3633bc98a82172b7618ba0cec0370316366424e41299b86000c3c28ad131d65f8c0848177030a484c0ed803720ea200406c813d008a2902040c087068a2f8cb4680052b1204a43fc87fd100206143e586d9099e164c5f187850b9a5a34202876b204a000c56880f9027a20a40408f8309a20e7a07ccad107763fa49e482aa810f03e42f780868253172c01b4005a41e00148be40dfa26a2072043c1dd010e07dc07c877501be22640948c4100062c542f48c531b423014202819d0f7a250c9189007077e315a0cec003005a1c043cc8f13179a091418c8230825307dc06f8797113207743ba87bd1276251449e9099090623643cb88990eea0d140948c4303f2000c8ba8b17025e0c6c603412f864e0fbc13985032a2d04a646c9397042a377c0238c0281bf06743cb81dd010e1dd42d687bd1276037cb4683ed01f204a43d581f7068a000c2e68405025e07e410a8b0d0e82302a10ac7c7042904be001968d0db21e143e5812e833b037cb4683ed0db203e409487ab0f0a077404383450f96000c58a874118ae04be9528c9f0785037e09481dd010e03e438081f70eea04bc61780030a3a2c540ce8c570cae07d4baf890318b21b9406f8b4c833b000c58a8c2f077e0c6c1f68251180a314c1938273133104be3c281dd010e03e4016870103ee1dd41a287cb0b5a1e5c3de8943128a48c4410812f0c0606740e38cf92b3614e4830880106fa33b446a419da05e200480e90290a16066475c412f8a3a000c58885e9200e30c461a833d077d04a63c281dd010e03e401681f70eea0d143e583bb033a04a42d687970f7a40bc4a287f910022084097901d1e2a065c08b867f0c0504a63808c2f179a000c28e8b150bd230bc3c28c5307ba40cc8158c050ff220047558375025106761a283bb0f0a077404380f9005a07dc36c968d27920fb40ce8bcd000617342028b1518a630143a0895118ae15ac44f419dad1a562436c87850f9616b478a87f90ffa200480e819d0b9a10143b58f5683bb021c07c81f70eea0d141d18003077a2134584879705a607742e6968d216e0fb420287c70a820c2c5df41dd868a21348f08d7903b90b4e1a283bd109a16b41d1808717960b4c33f8d710da61e0c27ad4b52a410b4e1a283bd109a14f40fb87970b5a000c1d18b09010e03e401684f5216e1424bd88bbf0f920c9c16983ef04e624c45ea8bd30dea1e9c9939805113e19141e783d52f8606746bd44f58f2e16b400183a31612034c6d0890923e6401c2ac43bd810e03e401683bd0db213d488c8521913241a227ac3bd0006021c07c802d0aae2264290856d080a13d2290c3450f061f7c81c834b1f9a20048868143042d13d604380f9005a0ef42ab88991c5e38ac36c848300060e840fb834509ea5d8c2908c531886301c3cb853d12fd148636c87ab005a1c043e587fd100218242908f6d0632055c807860f961a0be45a144f58aae22641de86d9090603e43d583a1010e00b438081f70f962a4427a906710022ebc30682348aaf0ef407c83a1010e07dc3c28109005a40942b686d90f561f2c45f88010f963e4c0c2817f1c7620a227ac7ab0f965d4c6778675117e076c37a80df0ed6183c71243c3a54a11d484e9581021218821dec483077a1e1444c83c2877b120c00183a1010e1c040fb80f9078616b43db8c2f18a62c5428e84f5077a4c0c8328a3b20d913d628e87ab0f96071c44d86011fea23ec47b8c052b0a455484c8862877b30bc62984c70a3a000c58a87ab0e021f2c400860d02523e8c81e819303320ef47b38ecd15ea5f2c90e41298a16385c0948db88787) (ReplayFast.packedGroup 6 0x1ff44008003164209cc1f78045006e2d6437285e5114217d4a8b8419066d00de3c186d30f56000c1a287cb006e46ec33b860d10165ba4b6d9669225a4734144906f046e04845d4859d00c100de00180051642323c35e87830da61eac1a287cb006e32243708707124621c414c81ef211e019cae18adf009718346ec40458bea001464787cb068a000c369878305ee32dc01b8c890f5631dc19b80831876382c491915527ce33f201bc7ab20de13b4a748121036a5b6c04195fc806300145ec802b00062c843e58c81006219145f085bf0822489c33a81df196d00c60018005164232041f78327014e000c0028b21190207d40158bd90f5600c4a8b8411244e33ac37a94cd0c7e32dc18c8fb8806307d43bf83ef064e564a015c003000a0d140188c89005600dc5ec87af045632040028bd9066e322464b80031642011419383ef083a08045f0978b16b101160028c89192e000c5908c110a6614245ac85f7316a50840278962806f00ac19b8005192e000c59084231216257c84c982d182214248d68c6b01423132015c0050062322464b802b18220c9c0018b2107de325c0018b21040200dc5ac4031800a325c0018b21068a1f2c30386e7008a09f40158c11009631341eb91c112c6569c64085eb18d60acc018404b800a01146118781000a325c3cd80450056304419385a0805700141e2850902c231ac01580aa808b001464b800316420cdc0228509080a46b418d8c6b189a320405081f517b2621cbe58c3b08ca1b646e782d502a261e40dc852d00a9011619b8c110582491cc164037824221b45ec4031a09230ea015c0051822185c0b098152f1e2f640a68b58800b00442fa80048023000c0228793006e00143ba834500da00ac008803100962c34603826b180601dc03a8c0b024230348e0896112be24148aa87b90f7a168c32283a1225a562c772407580ea1bb203bc5ad0c3101d632286490595012e001804b006e2c5c193800501361504334404b808a00ac036800500ea012c1358496809701d41938045002200ac01b80050eea310c0908c670096074c6294075806200140158011086e000c02280370eea0d1403a81f90242319c03b85f118a501de41586451baa44b203ac785064e011401880050056004421b8003068a01dc04d853b0e8a150406680ad1baa040cb6097bf186a01d4c2740ad816a02b2066c2730f8a131c36485f1024207c462c40b58f0a1f2c23a846b18ae057c29a40ad8be2264204dc0450f261dd406640818f8a41dc9c4882e80ef0fbc19387930f8a1dd430281f500ee20bc92b407783ea0fbc13983270eea14ec2a18ec510e6227c47c91af07aa01cc03b9863212501de2ad845b1e665522018c06d0006011401b8005031a2f8c58c8c6318120c4c4098c752b124c0c3718b271866099c638401180da000c022879300222c646048ddd16a10046008806d008a1e4c03b8031133a2d0a03bd465013500c61938011008a00ac0018037068a00143ba8ba308362c0c8e083ef16aa1ebc1158b530062236c49e80770c8a219403fc5f1169901dea10979908be2d32018c1f50eea22141a9401180da000c4af909900222c646048faf2a2d00460368045006e00c400880639746301a008c031008a257c8aa8961120a000c3c9877504d60044193841b16062d2c13983ef00c62d34948854110ca26441e58645254a2d4a031c003160625844828963005601143c98775068a1ec42a391a516a608ac9918b551692181c3739048802301144b0890512c600ac03680030f261dd41a287cb161a2d0c60186eb04e21e141eb83ed00221ec4031854706464694605822b2646303460086c90dd100460368c0307ae0fb40018b0d13d201144af915512c224144b1887524621e4c3ba8c050b4616b46bf929110ca302c3de84a3002100c6022895f213245544b0890512c621d4918806d00061e4c01b877500fe09ac03b803113d22c345a18c051806168c37582710b5a35fc948886507ae302c3de84a307da00460fa86c30cbe424c1d5801108963c82018d099000600c203fc569180d01de022895f2132000c3c9826b00ee00c6a8b803116260e2469b4077808a09ac4b08905005601b400187930eea1f2c5868b4318061e141eb80630a8e0fb419191a518164c8c8408c00805701b47af80770b5a012c015407780da011401b8f0b04d625f41eb83ed000637143c980050eea0d1403b8411104e376c03f83a9074647cc19382730102258c4b0895f120a42643dc83d50c8a056c0568875246209cc0018345000a37548968bd30c0a07d480386c315420a7a056c7c50d1648542a080878be22132040c06d00fe47cc19383a3008a000c6e280371e1601dc6ed84110f2600143ba834530ea2eac8e08aef0d162f546ea85f11fe22f345e98aa50a82264416681e680ff011403680031b8a00dc78580771bb61044135897d07ae0fb43c987c5000a1dd41a287bd127a24ec442907730ea2eac8e08aef0d16375403f8327044a34ec5e98ff117a901fe0028bbf181a1b7c6b985f11fe261ea03bc7930eea511c756896123e64eca036c47b0089019669191c480c71ec46d44045808a3184025c5f100090116002923f302a3054193803718de31ec0018775068a1e5c0228c3f154a35e4302860700c6324a022c03718de15043cb8005247e605460a8003164a))))) (q (q (q (ReplayFast.packedGroup 6 0x40c09481ef310e320463f835d18f9050e3648c5d18b20d7462d40df81565fec06680df247d04a600383ff06661acc0d381ed040d040e2ad80b4800300042a9843c81f302acbfd80cd01be03e491f855b152e01141148ee6808b2f640228c1081f3156c91f833307fe001c00180110dea492cbe390d301f21a8c36983e902021a147cd40f9800e0ccc86983ff2f8e1e9c00880f9040e04047cd40f9ac660ffc19997c7000e434c22a924b0dea000c008816502d20f847cd843d0d09037e2ad80830fda373406f80f9020656dc146848f191d040e208945f2f3e0a3455a40f98a7e4a3c4778965222a45dc5e940df8a7e4a3c47789650ab6165c0c091c1191e3174b828c88819b007cbfd80a101562e3c6e68d2306ce4bb40c08b6e814302ac066801f014200fc404898526062e22066d7fb0156147400f8e31171d02d636980e88157020c61780ab0bde30fa056c3310f62000c099920706c634e49ed90f281570a3461d40418b4e0102047c6451c4500363b885ad0a7a4ad47fe800d11ae0c8c0f7894526ce0d8a042c0110749020e0428f0d01050216042808f01561b6400f8b810a7a169c2bc8b8f0b8a1e5c71580ad171a41a426792d3102641042fa805b016a116c27b84ff0a162d8c768897102f2067a05ac7730f2e004400f8b850f8e14f42d389d11292233c5c4882f0f060c6c11f83cd16e102b600f8b81171e1dcc0088b8509c226fc4e08701015a0dfc5c940ad803e2024bf78d57127e23ca055c011003e023c5c280851702169c5bf85df25da23ac5c486d30f0652d45c7408f95fa023a023c011008e31444be8c03092e121402d408f810a023c2a09757000e15e444c80ab016a4a4405688eb23021b4ca5a88f52912323a05ad757187230ec3cb97d9043630d2056d2ed190235e463f40ab989a312c6bc8c2c811f5d5c0038011188630c457e8c69002214742d38c6b2f6e319436984f4810b007c0088fbf0f0a007c042810d007e370c5c6808f0db215b45c780ab00762e22055c5ad0f2e252422d9102811f007c6e18b8d16fe35e45c740858f3a1e1400f857900061f2c0428db711de4a444c8856d2eae0acc1f68405160a26fc5c48b710fe61b0c139886d0bb615c44af8b6d066e21d484c83cf07a60cbc196815b011e084cc128b3502422e2a047c54111be00d4477929110421324265881901a6334441885af0b5657dc0478825049a0a72042c01f010a043459a841b084a10845b88337302a2db2042c7ed0f0a15e40428975252223ac47788dd26a61e744b291990fda007c05086cd20ea46b45c783ed153e2dc4a4d89e3171612048378b6c810b1bfc3e586d9099e02142c982830a0a040c01440398d920d0a01ac039006a1612053c6fb1161028600f8b8c813710d49b04083803e2e1a03bc801207901be14b824880cf38dc5eb403f803e2e4a008c5e9003e17ac284839b17262dc4ad980111702019c01f4011803e0e6c5c985eb0a122dc4ad985e317062e1c00184d90ab614f400885e10ea601bc1f691aa80eb136437f847680db0c6465b8813202900462f5850900da0042037cb8f173e0ba46ab8b05137e2e045c98b711706270465883650ee636543c9944727aa233c49d87bd12c2257c197832d04ae237484c89ed23da4e642b183ad02aa112c449406d803e0ba45c9841d16e10046033801f07362e3c2f18011173e059c0b581510bd6142400182e91aae2c145c08b9316e23654a23864512c2257c11a890521322e2c9cc862507da0efc5c44067803e0f5c1f681510bd60e6c2848003171e0ba45828b9316e23a5c9cc4011873631dc0088b8680c3347425883ea80af32bc6374055800e4d240d896ae809f055c532894d31161ce439d93fd0ba900de6188461188500c66348509181d00ae02b863c803f000c0028b21005600c401b83ef04e6007c64087833066323c35e804f03de015414c886f217e47540254055868a000c027958b000a00ac00f8c810f0660cc64793030ffa1fe440086d3006e00c417b8cb705d60bb40f191f90bd231ac2fa83c50f960cdc3b5850b02ae10540ff404f80060014590802b003e320401b803119fa013c84e8c3b008b0f74025401f806e00ac001800516420114635801f009f31346d0804b8bea0cda00fc02b0bea00140228c6b0efe18140018b21006e0fbc1e2803106ca00ac1a28337003e01bc62e40458efe000c0028b21006e09cc1f78031064a00ac2f6833723aa3b1444f40378056000c0028b211822185c18d8c8103ea00dc0228fc3052a39ac0be934b10023862022c2f7000a0d140f295292f8e269c65b4037800a304418d802b00060d1401b958b2a524a2cba089a719d6404a01bc0050c2e30442848c6b00062c8418d8c8103ea0d140188365077600ac7dc8fbd006e313488698871df630ec1b697ef10023f1201bcc771b865a346478c3b239214747e540318056000c0028b21068a2f640188c110c2e0c6cbe594052d02320465b83191ca607d47dc4031800a2f6401587ab00062c841a287cb0f920fbc13980310f064c0c1df983310021ff401b8645300a4ac48968c892b16011417b8cb705da0a0c89e8ba700ce012c0a14045800a00ac3c19833191e1b840f783bf241e000c59086bd26061ff463b83450f960a6443788772c7224ac2fa84c50e12143428c826131d6520201bc005191e) (q (ReplayFast.packedGroup 6 0xaac16487ab161217d43d587a90eba0b2c16683ed2f8e1fe4401904307ca4ebc79b819703423eb40d28ed2859b1eac3d387a90f221d3416683fd17b206e45ea8b6d212e25544a99231120a5e9c82a8bd30c8a19345eb961730b2433c8f387f91fcd0b363fc903a85971eac55c42c98b5a2f62035c7f90bea06cc3d4802d0f562f5c9c8806b0f4e534c4018ab91dee196c28587e31a990aee04a8004804f0ff401341b38f561ea451887ab03660ff41dd87f910061e9c1b882bb048205fc68e42bb8eba05fca2541b38ff2200c3d587a70f521d6c3ae97c726c2560c1f281b304820dc41c383bb2e320434b8f816127760b245299068856b16b405542b38f423bfa158c5e901690aae3d587a70f521e443ae874d05562f3462c8c5d0ede0ab458a82b1169a5f1c1f692bb12a6221c48283fd109a2e0cbaf8b470f760d3462b900518b50ac615587a9055a2c5462e876f0f4e31643d58bcd0e9a0b0c06f82b107da4aec4aa895312225a9462b86cb0ad60ff45c142b18f520ab415582c301be2c543ae87f920760ac41fa86a317060fa40bb802685631bbc58a903b07ea2e0c00d80272f76629c39742ad8eba100440193608443088447f42ab8f5200da06fc09501bd0a8635186a10d3e533432a885c853f1f5c92a877b16f5048e6f684fc804b42145a1401d804a00740918f9285370ce41f2429983da40ea14aca8103a50a3633181b884fb1decab44271871a0232135c1f90f65099e380809480030004150414180020502130c0011979030e00080c284bf0004514425180025902046c0010119002e000800a849f00046cf424d80020aea124c0010949091e000854484870004213423f80022fa211bc001243508c600090a2845700047954229800229aa10fc00116d1086e00094a6820b000408242178002331210ac0010535084e000864e81ab000406a420d800210fa0ffc00119a907e6000928083ef000467d41f1800249ba0f6c001101d079e000881083cb000468b41e38002320a0efc001146907760008b2283a7000461e41c5800228da0dcc00117b506d60008b5a8363000465f41a9800234120d3c00116f9068e0008d0e833f00045f7419d8002322a0cac0011a3506060008d3482bf0004609415b800232620acc00119210536000840e828700045c8413f8002342a094c001189d040e0008ccc81e700043c740f1980a143c60440e781d634742ee83eb09ba137c06ec34100510256000881480f71b4403d80950d5208e204ac001080e01ec3688095003616f44078f850352009a04ac001080e01ec101820d0da20cc4407809506b604f44548f7b061e09d47eb80dd0982097a06ec75701ba0e3a04ac00100f6203c36887af012a0edc073856f0cda2ddc39440e78002025440784b324d60ed204ac7af066204f444b90fa80f701ec3d587cd000e041c45f835b21f501ee000810700f6540c89d843f1d1501ee08687cd000e18cc37797770872101c3d5820300f603c436881a3012a0d842aa813e80f71bbc3e686d100f60ad422b80f3005103360008c78816b000463640ab80023252050cca525f24e82042c76f0f2e16b45d8988a81071e5c2d680d280db00049054053800220d2023c00119d23262022c0010d5d00fe000848a806f000462f40318002204436a401f98c22f3420b8c04802328c40e24005863238fa001c7930a8216b485d4001800217bc00140018002020c358400380220014000800316420a3400f40118002000c0088b16803f0004001801f162600c4582400582b200060028001010600dc62085ef18a100de00f8005010604345c185ef007d001600080830fda007c01b804507ae102c5c18b710be20012022c01f00222e046219757008e30b201bc7ed010900c620583d6800b011419b801f2b661c8a000c0012eae014c04180012ff600c436c80372eae00145c980050bde2e0a01bc7731a4614fc3c98bc3002e233c28c806508b646d2018c0012eae0112000d7fb0002020c01880450816156c00180110f96314c6188c6b180e2ee469187730f6225dc29d806d18ca00dc33c855f01ce18544678c6f169e2e8c83b904a80db1f2c4bb85530aa214ec2ad86d3219a10f42f786d30022156c63587cb18de204c3c9970528fe319c4b0815d056100c604180012ff6011420580070022314c63591ab002230c41e2855b152e1ea401880b52f6e3192022c011003e2e12000c0a100020114055855b01062f8cbe5801f019a2e4c57e806c819b50142f78c5d0452316a050c001008a02ac6e687ed0ab66054be5805b051a1192000c0010142007c1468b8e8143000405040ad8f2a39ca000c0cd000230541468c1080030334041800118c20a3462e4001808a5fec06680ab015a000407cc5f1066d000612787cb12ee15443d8855b15fa324c88a8c850da6057400040ad8d92156c26380ad0132016c6e691cb16ba23b4478834323ae32343a394210dca19146498daf30463212056c4c70816001c29f855b0022174c47588ef12ca01b436680ad074203e464b8d230f820c1a07cc28d15f62d62036c003102601b41468dfa819b0334bfd40df86321162066c0ab010617bc62e80050452316c54b8b8280a7007c5c7404581561b242ad97fb019a03e406f8103008a014c2ad8a9706ba3df2081c0cd01be2a5c07c97fb01561b2404181430f52) (ReplayFast.packedGroup 6 0x2e6b6c80b8803b1ec400e40a78f9a029a0d0c4250fcd05660c68daa81df1b3c48c406780d6085a02dc05b1896019c60780ef06c20ff41c540ef80ce0cf40ac8c93171a303c3bd82c901de254c0f3840103422c7a0f0c095070506865eb832502b21dec1b081a1187207847628c7e834305640d0833d19260d8470487fe83cf0d841c540ef86c21f640ac4067867a03bc5c68067192503be1b081e703420c9c07786890d0e1e8a077c1590342079c1b094f7129a460485f886280cf0d84033838b080e1f3442187ab03ce06840ac80950812612c49f827d082203bc06f438b812a40ea033c1a103ce0f141b0818d02b22f5c033832b27250d860d0805b02b20d841e283f11896043400543618716303c1648c750ffe0d8446d81e717ae06848298c8e86c3016c62581a102b2207cbad83608717324c19ec05b1896079c19e81a102b23f94607433d8342056419e895f2266207c1b0cc3903c22ce219ec33d03ce50248e0838e867b0cf45eb81e702b20d84a0d81e112be207c59c436183ce06840ac941b226630e2175c7c3212e55544a641e781f20cdc2fa81e685d30fc417542658ede15043cb870f0b5a526c448972f0bfe17ec251813727f1079e62d81a102b2079c9508c8e83cf056402d81e70eee312c1748c3883cf06840ac9569192506862a781a10b020d84132836503ce2b141ca8117071304f479d41a186c20cf4634858105a631a42c0833d0a920d84132836500d61acc1c5816d071a04f404a8389080206821cacc8f06c2099460d801319fd0e2e2c0833685a705b47ca411f86ca045c1698f291f2e45e408f8f6284cb31a42f5833d17ae17a4132435b867261040b6944d1bf50ba60f08c7e84cb324c174854902b2099461c91b102a24dbc2338c0f28560d6c44e426599260564362838b191e1dbc42a82650c760e3e643824516ad0e2e0ac942b10aa323a19ec05b189509f60ac87d71fee078459541bd8f86207c16a892e82e762aca0d412b8f2e348c46d88f722ea17fc0cb904080b7156c19e805b0bd631a42fa81590ef204ac649956918b504ae29f85f5025605643bc8c93253603ec5eb92b7190e257c2148afb16ad04ae19e855b02560fb402d8c0f02e6148c634417382b20e641c78c9282570e640b98151067a05643bc855b03ce1f6481d894d072a303c095805b03ce0e6c0ac877908021a6413e81bc8257513483b838b200253ec19f816f086251343e891c1190e1be48958d910be2027c12d88b90cee5f8c0959796872b0cf42ad85eb00b505ce1ca838b0732079c60781731ee10e6e20080c2873317d41c5439582b21de41ca8c6887170cf41c54395af9a1f6213ec5f1059258ec0f3827c867b056419e8c0f073231a49ba8157072a1e341cd8c3886c3178c634433d873e2d5c1b08c5b02b21de42f78c930bc631a429f80fb2672321c3cf833c873f0e646348159256e257ca048c9306c21ffa1ccd6c706c30d8463a85a702b2324c1cc8c6926ea4adc61c88db272e2f5c1648c0f02ae0e543c6839bb1622e3458f86bf050231fa1ccc3610bd2324a1b0cc750b4e14f40ac87790fda4d043ce95692662205c8578c6911ba14642bf819727c21b1c3628b1f26e20d821cac15717360fc419386890d0e0f548ee96f0871f14fc9a88c8e8717156c02d43898866039a1c3c16d0bb909960ac94f90fa90786267909d254a099408481e0870b51346f9826a870701ac8af437f8a824b521bec7930f3a31721bac26d0a163daa0d6cf1b1f1e4d940c7826d1eb104e66fc81391efe40bc0d693c886e35274055436d93d228640ab83368317035c0c540db834a036c870436980e21f5205cd07d02c253ec2188d1d0eba1bcc142816f0fa213bc8958d910e3239dc015818901710d9e1ed8c4286c732346288bed19090d8661c81d31b5a30fa1aec129006e439c0664237846e057a1adc3f3163d02fe04a9014806700cc28580be86a71ebc31e421f843e2f8a1a8c7930f8a14f4bd796ff06d224ba1a6c35127d90d0e58e8b8b07ea067219ec24517ad0cbe3fa96e1226630b2190c6c51d010c76478895907b50c6e04a80df0b5a0012101c10d0089073613f87d112ee114c10181cc862b0c54900407780ee419218bccf719490c2e39c988a860f002c5c24021804249d2176cb4d289a2f32175c7d328b10b663b8864910550b5639b93b085a715e408b8f2e858f49549748624858b232c9534115822a257c1f88d0723a2424213ec0c304d61a6418c90150b2209f4844414f8576053c2098c6a829f053c5c7870101560aec04a82f7230e30ec6a989550ef60b4c5ac86e50d72100417b8e3915420b141638feb1dae035c6a788c1220d0b4e200838323c65ed45ec84112c6a48fa0a7c0ab05765abc0a88cb305ee461c086978118d60b4c888814e85a74d34c45877919c10aee38082ba859b1e2457c42cba2aa207c1ed42c9812a06ca159cfb130d64112156ce9501990aae7ff81991d6506ce21797948343068406f41a5a1c20c7426141a187762f5c79e84ba81c7038ca198319062e09a4261887b07c501ae035984310061e9c0358c730f562f4463b81a10ede1d743a69433163206941f683fd25763fa45c389532ebe24146388b470ad61b2c63a41a58f4e01ac63987ab17a2063415587a90eba5f1c1f193af05662d420d0c0cd00d706cc3d582ad00d6))) (q (ReplayFast.packedGroup 6 0xd6e380835a870b1c041c240318e0200c205cc0b900b502fe38080be859b0b3402d40058e02001222ad65500b50a86150805a804f009c02d4315862a016a135c70104d501ee03d805a86f30de402d44539cb6016a225c7010d31006e00d805a86270c4c02d42618e02098221fc62700b510f62e7805a8853130c02d44038806016a10bc21700b50816380820481871c0406144279306016a210c7011bf5016602c805a88373d0402d44198d06016a20bcbfb00b5103e308805a87670ecc02d440ba06e016a11cc23900b5101652a805a87ff123402d43fbac3e016a1f7c54b00b50fae2f3805a87d3626c02d43e5932a016a1f1ce5700b503be077805a8183030402d43dd91c2016a1edd19b00b50f5e380862887ab15bc02d41e98e0207a21e9c7012b410f46522805a879b1c0497740a98152016a1e5ce1100b508be117805a8787368c02d43bf9b4a016a1dec83300b50edec1b805a84eb09d402d43b5a12a016a1d6c8f300b50eae49b805a87535cfc02d43a59112016a1a7c34f00b50e8e277805a873f1cfc02d439bafc2016a1ccd7d500b50e5ea51805a872b1d0c02d438f8e6a016a1c5c72700b50dd6386805a86c349ac02d434ba432016a1a1d26100b50cfe8f8805a867b19ac02d431f8ce2016a18dc66f00b50c66336805a86230c4402d430f8e4a016a17ac72100b50bce38f805a85cb1c7402d42db8de2016a165c6ef00b50b26368805a85571b3c02d42a58d96016a116c70106310886380867683f30c3c02d41e18a62016a0dfc52d00b506de397805a83671cb402d41ad8e52016a0acc73100b5036e3b78e5c8093608c0d686cb0de205641f680db0fa217bc91f81b31eca0124142884502ba02a426b815100ee48e496788ef08220b92024d23f049e2fd4024861101b901265c7804916d906ce0d6824f0eca15d414680dd09c62fd42108b051b1a49c20acc5ef247e05640d98f6482b3056491f41b3b046093c27190ed228e17c48ca4159b0461b2c0ac41ad97162f541d18c8882b31404127943f265244cc4a990ed23821e245c58bd50ad6322208dc24f1eca0fb406d80df02b2069491f8fd9286241cc899841100b64704c11834302364d820d2c5ef01bd056606f80db07da07ac0ac8955129a46040d9923902a206940d694e72e2a2c145fa8039304e2e2a0d9c159129a41dc127877701b60fb491f8fd928624f2c3f7841102a21bacb898bf4834b05644a690772302255491880df01b60fb4127834b01ba5af432281ad247e06948e0942107462f520d6c0010b9248e20d2d23f238262b20acd34d049d04ee28d845d09c9049e2f780e3849e21340718715024d038e426824f232a3fa416588db01c62e3c8298b6c81c715043e1877b276e25348c089270d261f4caaa8bd881bf036c127884d01be2e3c5b6876f01c63d9409d91951fd2414c46d881f05be4f5c582413b849e037c5c7876f2ad2049e2fa923e81c74a7c12740df81b6093c3bd80dd05be4a7c7b240dd849e0fd459083a30519036e127800b07e247ca04acda52946011203fd41b179100b62fa802d03da01fc04b8161012a3dc419c842d0ff65b742f890e1034a036c071959b05e63b5c7d8903320d25fa409d85ba812f5ac432e802703b2069204acbf5128d01fe03f8411036a00b45ac80c70ede257c40f939f1692052458192bb212e0fb400d8b3480ff06d4bcf8b5d166a1dec2f58b4f2ad201fa016c02d2f3e00045ae805b036a2cd40b0802d21162c0c84b894d20ee61c403f402d8002016c20881b5018e257c40f802d1aa62cd2016c1b50d720434a768b4a800300040f083192f6a07842f4802d012a2d2419b8b4f036a025c2178001299e513c18c805b23ee53645a8851d2eb655f446488f70b4a049c300880106ea0c7a03bc33f01b900062f481e10bea0cdc00080df012e1044464802d0bea0b2404a805b21c63aac9bd880100ee3cec42381171bc5037e01680950002100416481c702b22d3c0da8b4902a24e145a9817d11810006016809500b600045a880df201614745a440df805a025400080950bea3aac7c090151002142c155804a800344fc6e881f916064dd45a5810d21120fd42f78000812b078404a81bf00b60c641358005017e1dbc7e7988b12a6255c482882111d217bc06f412d8a1614bc2958f0f05e9026e16d90f52cbd025e37d806b012a201a042c1652b0605a4014806b045900b604a802c80cf06e46528bca805b019c04b805b0bde00b4161806b0bd217d437d8765309650bc20883bb010a4054a278dbf299e04b4a6c97e915a23fa40d64085877600b4161814f066e0214066824f1a8600da042c76f311602144a98c5517a22e1c4478e1a810b1dbcc458953129a4604042809b1c3d02165e68085179d026e482876f0442389c8c64067812e016c2f7802d05860aec033901505f23f3c84481b306360eecab28b08812f016c04b806b0d6617bc01682c30bea612c21787610576037c0338337202a0be47e78b751611025e19985ef00b60b0cbbb83fb19665abc9a4825d013645e469880970df60a94a3d97192d5243440db97411f4d0a9602d977700d60ccc1fd825d1a6232cc4d982a509422ebc836402b8eba00aa032c77300c9081636b820481df133c0774307811a0c1a0e6c3fb039909f635d839684bf001c2cc42178da2147a0f3c76f04bd) (q (ReplayFast.packedGroup 6 0x131c4a040c7827e1e4c08280cf0802053c953894d20ee0554063840e82ab04149538953120a255446286c50fa20e3c1da962b098a022c04387bb0c8a0de428c84e8829f104c16f8c2d05be04fc3c99329186104fe09f815a8297033c164840104fe40cc0a58262815309fc20082c9015104fe06d81f70826325c63792a7129a4604329833925c604e60a892388237275419b40d58f320c948b981bd1279033e00080d5019e046cc2040cf8002035463782df019e036c00080d50272054461f92a7129a460491c413980020354971811b867248fa06ac0cf01b61ae437180d50272046c20891e32cde422c19b81510846460c5f5411b823604e6000840104fe0ce4b6e962b1be661040a8874f18d5046eb1a8bd881ab033c06d811b01aa4da419b84012c561044b3784632116054437180cf0d72460a06ac0cf0802035409c841123c65a84b3780ff06bd04e606a80cf2d5a0e4a06ac0cf01b60b7c06a811b99920e4a06ac4010822478cb508ab0819f033c000815a819f0b7c0e9840105be104c0a786bb019e5fec62281a9098e046c208813901aa1ab209cc8c904fe1f4432286570c9a07940ca86d70f125394111411b83521e4c20091e32d42422c19b819f02a2108c4a040cf88020b7c209814f019e50cc8f196a121160f9c19b815100ee091c0e7896312be24548aa951b2472191432b813f188611bc53040cf8dc6100416f81fb0826053c3c984112262258c48a96fb118a1aec28e86ad0cc2000442f826104fe139c09c80cf2dba046c05a81511d11033e371879322622584482888f0cc21dd41e2828f07f2229c000855d036a07140dc8323019e0ae209cc4110dc6100414782c32c564da419b8087077651cc0e58139038a0afa0a7c0010302068c0d88c770dc6131c35d851d26160e4462e88c5122a5e0ca8d96fb0116191417b814f1182399c0aa82bd042a0b9c9e241fb82862e3c00081fb2142253483b8393172507ee00084010822478cb5083371726108c5b641f785be30fa063c33928661044200962b0fda031c13f96dd28120cda0f7c1b5283e02aa0f4c45b132d079e3258b8905be079c13383072075079e35b8b8f0cae192c0f3809d07da07dc980861d08b607bc27c86590a320bdc3858923103e07a20fbc3ed0d6e22d44a981e98fae050a0d3c76f0eea069a00dc3fd003505569fd82b72d460bba0a9c75f10d102c67d88f3b032e4112026c26b127e07740ad86e3009a050c022944d02a209140b6819d016a1e6c3f7896312be48c48aa8e9d03c602c401b981b27e204a2058c5d9074e074a026c26b009a0cdcb6c81f6809b09ac49f815b0dc601340ce82450406093a026c26b127e056c02680b128be0922058c26b127e056c3cd8631068a077435e81df038a0b0c1b2916512c625844888915120a02ac32697170d5a18dc184904705fe0c0424f80b10c2607ec7e381e9208621443dd90230ee60d5409496c904050136135893f02b610448b289631222013418480aa809b0774135893f02b607140ef84110856057c101812906b202d4279916512be426430386e312c65a1c139844d009a4e641e7815502a60cb440d835d0999013613584f3006e10ac49f815b082245944b08905040604a4026916101550d660ab8dce849f24fc0ad815f083a04a437c824f070a1f3c05a853f06b10e163d7815b02be10740c6812908fa14ec1ac84f3006e523c4b0932701550d660af815b303e02d2127ce1504bd07de19b8203025209ac49f815b0dc617c4090803703ee06743f78961120a5e14055404d8c9a0dc2017c337009600bc026824f070a099c1ac438584ce10b4016822d0d721044210901505f22c24ab9895f103e53b408684aa86b308b43079014852f0be4586424f809a00bc0258411066e10c421b885f040630545df8e69180507ae6018dad180901360178337009a10c40af402f878a012c42f8337005e00c421b8203078a08aa026c26704d500be2088337009607ac12786e3005e0134584957312be207c0868ca516250136086824f082210dc18b804c849f1044c618437021a2c94628989117b907ae02581eb164a0cdc02581eb0822099c210843710f20cac5ee41eb8dc61044017804b066e043435c841110be40541168437161255cc4af881f29da2c4a056c3a1015906960b687cf01d60dd20b9c1bf2369049e0008058823f1d242b0411b84ce0e12040c0811275038e155857481bf05dc01340dd84360434029409598de301c5968bce810f01242f490b7034a049a024d23f049e036c04380491fb2332a043d23f010e46547f481ed01ba093c06d884d2ad242dc2a48aed05a605440468e430886227408f91f316d501260f685e3216e025491f8087232a07b412780db1eca4a9ca18929d12a610442118e4300de4ce45b687d10092046c20b874903d63b145844087a47e17ac85b824f01b655a404340dd82e642dc06e80df01c503762f780dc82e717a406ec29708ae17ac22b90ed232a2e3c91f824f17b22cb42118c1102e60c5c1c580dc84e30fb413842979fb2115c3e7923f21da093c06d84d90e7a348c0f685eb232a453416d8817002a241428c923b0c8a10a41d581ad07ba3d9435a82a5008a4f840f5816d0bc6108c14b835905d9115e91f90ed049e42dc02dcfd926510126024805a812b025402d4097812e016a000c7010001) (ReplayFast.packedGroup 6 0x74c05b8c350eee32e419b4115903e04fa05fc1d3016e30d43bb86b90dc6004cb15824507da2d9461b40b783a6004c08a8411016e0cdc2118b3d28be2dfc5e4877b2c5609141f68c370f362f9a05bc013022a10440e986e323c65e7c07a80b7185a1de4887894d20ee17c4aa88c2e816f074c08a841100265e7c8f180f5017e059c0b282f7016e191429340b782c234748f1979f2cd253ec142974d0c5a1a6c350807702e202dc92c83cc817f5b649ee822d017d059e08a87ed217105963f6885f0026405489593dc81cf0584073841308620f5c9ee9014828f074c07a8a4e822b4c3c4af881f022a30b409fc10d03a61ae4009802901ea057208ac1d30ef2004c55e8a4f07da0e34618401383a6300461d876f0026107419b8015083a0cdc0e995691bdd00562f88c2e8027045400a813f185e004c3f6810d185a07b40e9877909e60cc40038e3d12ee161c29d90691a4632b407d8cba802b00540868115827e30bc0e98c01022a178c2f88165172900560e98c01022a04fc6178c2d17c60c5c0a389c7138a2e3c3c99447002a4cfc2d982fc828f074c616831700261ec400384f3073e051c61d416582260cda0a3c79310aa4ca4654413f8f3a074c3f9896112ca234c46e8821027e30b43bc853d006a2f8c6518dad215e4d8cc5c82fd187504fe00981d3180204543ce87f312be121c6198961120a258c488810d160e2e3c06d88652ad219145ca84d91f12059c0b58235078e2e645cb864d07de1e24a72837280272f246008013187504f619b865b037e100a098c1ed066e06fc1ba84cf08060f8476740858022086c8c4808481eb2dfc59f81d281af0eec04fc087206502161dd808703da40ca008c01102ee086ca73971528a600442fa98eb041e629c04383bb038e0ab404281dd2792027c06b95f1026217bc66e409f866e03d4148809e81eb0cdc09f8ea503363be2042c21b0022514cb8a83bb010e17d419b828d033e107c04281c7055a17a406d885b027a2e3cab68b81026203d42f79468827b0cdca299715010a071c1fa8b212ada2c4c09880f5022208cc5d08789111a207c1b4413181b204240ed40f5841a3aea042c33707ce03d4c528e2c8023086c0429189086a41f40b080110fd1021610d808528a65c541dd808727920cdc0c58e28810b0cdc10d8131010a58ac1dd808727923e2c80f81971e2d021610d81312b0617bc09e83bb010a45e4120836b051904f62f7816902ca560c03580010596201c19c9681027a3fd4804959b028e08d20cfcb35036a0fd45814131843610bc04383bb08660f7c0b282ad00d652a41068337279204c4bf4899326c900c6000885f005200c4061914d000906563e686fd0c69063e0f681ac830300dc1d78c5882fb63ac353415d81b61f5a0aac3371f623dc40c78388829f0d34319414b871e144419f40bb8176057414382e505e1051e17a82850f56256c25b84991a8a267c69e41278bde1eac37d87cd099e049c0df837505560ef41e8839b08e2035c1f4895d045e051c0d984991a8a269469e4147957e3f6a09fcf4913fa3cfa09cc1570a821e5c19583c1022e1054843888d11b60dda09bd8471709033e0558c6b0bea0cdc35c8001019e055c0a998b10191033e0008c10819301740868c4c818f1b8430381570d76131c28e923911da231448a8aa12d0e5e0cb7d870504ee09e4328887c8153036c3ec409f9e9a3c140cd8eae81270c6c18c805e80bb0fc4183405b88a257442f0405591d6254ca038366802317cc73780108067036c3ea402980a25abc200827f00520004b4082c902ee097402a802680530144b57817d04fe100402890ff11925ac4019961b068a0a3c1e2805d04ce40ec1fb88a7106e016c01483372d5e051c1368177012500ce0288345051e0f14200805d04ce40ec1fb88a7106e21fc02d80292d620cdcb57827f21fe23244d9817702fa082404f82c32c565c2c04983d305ce094c80a80330605024e167809306dd027e02896af080205a402d817704fe43fcb5981cd0bf90176028827f080223243e882c900ba2eb41d1405d8802014413f805b2d5e05a4bc096b121fe001c46487d100ba5acc1bd81cd2dde0f7202ec40100a223243e8962b071e097404f405b821a0142014c0512d5e05a4659827f080243fc464805b2d6605dc12e802901520ed413384e10bfa1244be897c100b902a6028817d2d5d016e02896af02d2073420085fd00a205dcb57405180a209fc20096810776021c06782c9119240cc3e8820d2b060e8a028c1ed015204e4063805b0ab6033c209827f08020c5416482df0fa204fc21e8023029617dc76b8579029e055483280c902120f540ed849b0b823ec4bf49069026e01440ea4155861e41b43db90690b8611b20a7c2c904fe1f44202414b8802053cac18139019e02a409f84470fa209fc2008315059210f419b903302960e044ea414f8fa209fc06782c911920e8a09fc40102fa0ed2054c0cf015104e60678216820b02e401640c78156033c20982df0802036c61d8c6b254e25341d991810271016e20982df018e02ac02d833925c6054461d8c4d165231aa02dc13f0826031c0558c4d00b631aa063c2df018e074c063813f0f26033c20081052c5602e419b824d029e4b04094414f882602d2082c0cf081e031c09f87930826100413f83392a6a4b8c2088151016a)))) (q (q (ReplayFast.packedGroup 6 0x124009810d01e703fc62140e1981a5084602404d8ab62f8c00a86b9002653b44ab882100921474026885f002633c428e86b929da255c410894d20ee4dd43008c6f0be2142c987986b066d01369ba90af18a5012602680490bd2314400a8c7b0bc601f64418c6080cf0954c39404d8092004c0268c450bc631040708c4c809b178c00980152ee2255c410894d20ee255448a88c50dc661c43f791c118aa2844509879f18b21474a8d96fb0bf618045e6864504aa16d42d88a01299a351c8d440498bc6012462a804d0bd2217a026c01319e2136423c95f30bd650f4a81850b0235012608682710026005435c80490bd23e2442f8c7b19e21474709850708f21694a1e857a80931e747c4816d002a1b8c08682710d723e242f58151066e1ccc39d877b1faa2dc200ac0490bd201243f68001002a099c033822b009a01f40f18281028624fc0da815f015602d42fa85ef066e13c401b407d8092019c30980f30bd201243f68001002a099c033822b009a1b743d5812902be1f3405580b50bea1bec2f78d230b8a0cdc3b592ac80cf01243f68001002a099c055810d0406050c325877503c6084c32b80670372021c3cc81e90b3d019e05580490002099c086814302be24fc0da85ef006e019c19b84f10561019e2fa804984ce02ac0ad8067021a050c3ba80cd30ea258c9188915022a0134024951b0026192c0f18213027d0126024857901561914326807c822b02ac0ad804930ea2584482857900ce04340a187750372021c10e8b470c8a01f60a3819c8093033401b80ab00ce04340a1877502b61e4c13385ad30e219044b0895f03c624148aa878911220454432804900261914326804d040a025c0ce8f8904160dcc03e94cd2b9a5e62033c15b015604a40668153006e019c3228d8a82a704a405580cd02b61e4cc3a8961120a48ec41e864528420672033c15b0af2054c033835d0025054e09489fb0155019e0ad8be3015619340ce865703c604a42d4853d0af21dcc3c987c504ce61c42e2896112be259471988dd120a485440f83511bbe0c8c03380b5009a53341409841036a050c0468d3702bd051ea108036827f04340a1861b283a116c4cb81dc822b04340a187750c821ee406fd51303c5033e06783ed01be039a067c10d01ce079c6a9894d20ee192c01880cf04c2031cc38930f045217c417140cf821a039c0f38d530062174406782670fa640ec2f7822881bf1b7404e84e1022a531c0c685f510be037a08ac869129a41dc4aa891501ce0a3c08680310d72174419b808f16861b94a0480f50026027432586dd298e14643828c0b0cae033c06340f58dca255c410894d2302255448a88c50d72174428e84eb24724e3c13e96fb2afa1804382836d2b5a0bec74340e7821a00c40a6821b045a09842fa8337011e2d0c14b8ff881bf142c57040c784a2321492a894d2302305485f8863066e2e4c64b82e9017f17c4630408f82ae1d7c25f4041a382067200ac15b0bd200542fa83370bde004c35d8041087206d405a809702be1b9436d4041802617bc00a85f5019a02d419b8037012e057c02088ed11e2031c094891523ae06740868143064e4ffc0da878b299a0bdc0474097806e4a4405a40158bd202d42f780370372012c0af81390155004e0e98013002a012a009c013187d01fe3b782e90b5a04e4387949b112217fc2fd849f00a3095c6614015802a300404b8c3102ae01fc02e815300a1025e00985e9187d01fe0098c3f000e043404b876900fe2f242f48013187e0144133893f16920054600804f1861029635c98b080ff30b40288013187e0d9403f8c31110230bc0508c32812f04340098c3f0c660054559407f97921de40098c3f002a3004672809680a3004c61f8015180217a4618878d162201445a480a5285a29945e48295129a18cc9a68c35021a3442028cc3b002630fc2f48c31002a30043e6878d16220e3c26291cb11de255c0fc876d269a0fb414a93d1186900560098015187e01fcbee8b7f1866014461d80bf0fa6025e2f78c2e802b30cc00a807f802630fc2f48c30802b2d2400a802916210056363807f002a107c5e4407f8d8e005403f93d70ede30ea03fc94d2302254c46e888f002630fc0358bc918761e648298c2f005a3d945bf983d1b061f72016c7d1000e0ff4199869d05a2081a00ac01306ca30fc2f78c3b185e1dbc041930c8027074c0168337012e004c5888d5d16925024b4d895f16fe207ca7684948027004c1428097002a5ffc12280e7129a41dc1ec40158fda07b404b80150026074c05b80f501be253483b802d00fe0cda06fcd5d02b902de06f92dc812f00a4009402d802a1fb400980b9016e10b4207802d12be207c00a801301721fb40f680e70037006c04b40e783a602fe06d80be805b004c05b842d0822005405c802d209645bc5ef40bf83a603d495d8b10816f074c009816121164fac07a8015017200b43758b7f1aba17c43bd8ac7185d00560098015017e1fb442f80e6802b074c3718015082230c408a930e802b004c05f816103a602dc0b286b90dc6422c9f580f50e661e7400a40bf866e04fc0b381d3016e059435c80bf179209c4b4e40bf83a602dc0b28013067202fcc208b3d028d059e00983b1027d05963bc8495065104fe19b81d30dc630c409f8bc9017e2d2459e9409022b0cbc08a895e827f) (q (ReplayFast.packedGroup 6 0x65458b40318062005400285e918861de43e68009009217d40078337162e208c05f4031800a17a4018804384ce112a018c04b001200142f48b4f04ee005435c9847170a0014024828118ca181436e809d169e1b9400a8c430ef21ae43e18c63194a25544a9891711a61314018851909f6116c5fb932a806300546528955122a01240028281169e1b9435c8cdf0e0900260028c070bd20024018801503d63052018c005061900260028c070692005435c8005180e0124292810d04e20a7c4a6907730e217a460a4005809a00246048067002a036c133804905be010c37180310d7202542f8833700fa606c04d96210e6600143cd85288137099c02482df002a0fb4b15822d0576067c80a84251a520be4b498b1a812b019c00a80db00920b7c02186e300121ae46cd82ad0e6501f603380151b1a012416f80430dc61ae403e91472dc21d3c65c83ed0822054414d828c80fb36345c08b1307ea5a6c399969d16961e6c2c48bca80cf04340048be2808700040048c7a806300042e885f700020024024801502922c6463d8c550dc6628caa88c4512be043440f9097170d00260248009066e010c0a4816100625134044912b1b221bfc14292c302de10c4267822104b608f4015812d0be2026a021c009066e013400a807d0bea3054ab4861880130134004868f0dc6010c04a8c15129a460449381908087002437086e3000200c46468245247d002600a8009008600c4000885f00ce063402487d1001e0a1435c8fb131d605f405292dd0772027a052c15102f205ec8c18ee91649019ea26962b02f63ec2021c0090092025426789571042180428c933b012a253483b818d009a010c2e38c1480870134004809512ae208430085190bfe0634021810d00cd010e37d87cd161a01242678b710436053402198eb14ae17bc078918b1f8607d460540438092133c02180678bde03c2004c015009a01240e380670a3217e4004809500fa133c4a9894d11a641dc0528c1500865b2c60140a7813a13540534043821a4cec10d814d092614da004c18d002a174402487d1000200c4021885f074e003c07385f7129a41dc0528c51164a04345c9906907ea002413040a58e9e064c6e54067831a00542e880490d72019c0008031074e17dc02180e712aa2454382864528422eba021c01500620a140008049074e156c05292b702a2064c4af92dd1b96010a033c0670992072c0e48015009a1ae404a895512ae245441087050e1217ec32284af04aa033c94c8c10819f01344f489e7002a01242708c031e42043406792a516e20b0c6058bf10ccd01f600a877900f9025602680950029019e0e581c9002a03cc03385fb11ee455440f830b0ba503ce024801500620e9c0798ca501cd03ce00085d1031a005402485f700620e9c35c8955129a24548c090770e0a175c32281932842372cc5f40e7802a4d34c458c47021a0d5a033c015009a019c04acca5311601f62048c0280cf01344f489e7002a1ae44aa894d122a46043828709124e41ec2578255180a0464a22404f8092079c582404d809a17d41e28015009e019c07380950be201f2073c5f510be080c00a805318a21c544164067809a17d442f83c5009e080c0338c44809f01342fa885f0092005435c804f18f6019c622810d03ce38f4696800f16a1019e02685f518f60054c51839c809f01342fa885f078a019c0278095002a32944ab882112a6234c3bc80490dba02742fa85f118c22fdc857845b1941025600a8ca5129a41dc3bc804d31464a6c57d8dcb0e9e0f242f88181179a04845a6404f8bea012400a804f0be23104ab4877709723632033c049002a2bac067404f80920054628810d0c96031a026c049099e005419b8157009a04343a780a5009e1e346288b4b032a2c4a026c015078a017400a808f066d012600a8013009a000404a810d0092019c073805d0bea2e1c19b81572061039e033804d00023022033c013002a012404a810d009a0004033840d066a2dc40738d53051e17d407a4067802a004c0248095021a0134000805d10d225348c093e7009501260248c63009a17d419b8015009202547df877b021a00046038d1900262bcc5a78067017f2f3c133893e80cf4a9c4a690bf12aa2454462851d0d7210544118759272a1a4434b96fb058a019c2744095809a012404a8c43002a318c65280130a3a255c41090af265502560268013002a2f8c2f7851d113255f2026c0490026005402680bf01e6043405f809501f21b8c0248013002a1ae407f8fbf0ef6046a07fc0ff0029046e5638c52812b02fc04a80490026005407f885a81f303e400a80bf0dc602540268049002603fc6218fbf162e425c048894d180e41dc2539871179e314cc0d8c6b1aee319205fc095009a0124009801518de3144592810d17260fd484b894d230242fc05f81152522318464b923f1aee606c64240bf817e0054592810d1726425c4a691812521025602680490026005435c8029012a31bc6288c15021a01745c9877b0fae25348c0811b2522318208dc095009231bc0268c510052043400a8c1500ba2e4c3bd86b90fae25348c090bf0be2045660a8863066d02560148049002a1ae408a811b170a301c04a8d2d169e09ec09f8dc9066d04fe00a86b929ee253483b8955122a34b45a786e32f360aba08dc01501fe004a08ac015009a) (ReplayFast.packedGroup 6 0x50a015c0010bd200841b28337001a1f34086802902960174024400d801a2f8c01880350af200ac01480210b8a17d419b804d02be02ac094815702564554765404d801a0ac201ac00d008500c62fa802b001a077401885ef000200341b2812901561dcc6918be30bd202d40ef81c5006e1e5c04189450f7a0e847fa811106fe50ec8d18de111ba23e494c4031866e2f8c00685e9016a04a40af81571b424fc40a188eb11e24554469890523ae02ac01885c5006e0084095403181561dcc691815f0bd202d401881b5023e4ffa018c0ab0f9a10e412f8a5b015a0672015c5f5001a06e400685e9016a003409483370056003400080ab0f3200c402c8087006a237ca2b80438bde00da01ac9451ce500c6000800d0156348c29f87c700d6004c8ae90b325da23ac01b81e3054a03a41dd80870246050a015c22b001b2f8c2f785f5113200ac006802900020cdc0188c4d1806282c5068c410ede014409c82e9253e101c021801307322d2a018c337005643bc44c80010b8a003401487790062307401a8a95182100d63bc956d0f2e4dd495b88db11ee24f49cb80350bf6276c6f04031866e00a400085e90f9a00840a59375256e00c4009812b037e029c6028b4d08b629944678064805700042e2800d005217a43e68c431b1e301c6298c6b177214f42fa8021066e052c0958b4f11a2207c5799459269a0c1ca6f8c64801b0034026806b0bde17d419b85e90056310c6298c6b00aa237448293a12f5e5bfc5e781110742213a015c04d000217bc006802b0026016406d82ab21de22642f480550152234c027855f08b605ca027cc4d18821f4c5c0402b99ae31349508c40801b01342f7800107da004402c8013009e001c00085e90f86310c6298c6b0f2e4e7c006895300563192027c001009a01ac00880590d6614ec009928f11de255c9cf9375189901362f785c50bea0cdc2f487cd009e1eac0108899009a00446b2837100a6041c00386332ada22fc07e8e7c809b0cdc0268c4318a631ac0339406809f17bc2fa83370bd2013c5dc804d80aa023c46e8c051822300ca2b804c809f17bc00085e90bea0cdc60e8d6506e2014c87787970e1e55b49ba92b725b6072c0e488db11ee24f412b9457006a42bc02789d9278500461f6801080cf207c095402f8eea1ef200ac4f9002900ae15294b4804310ec19b8365087210bc2f48411005e00c401580210092017405a8b850fee2d3a02ec051006e050c27881b480a301743b6404983e2057c6038b71180a069c3e985410f2e020c05482d5128a21841a387bc804300042f4842f087610e41b28031005600bc3d582cb0f9a001c4668049021a0082021c79714ca23d449d85fb0bfe1ef443284ad00a1008629d8337082200840268175008602d458b8c53188635943cb8929090e3d449ae404f8f1a26344c5807f162901360af8c07161a30146018c1927ae1e5c6ef895680932334003800105920434203807b0ed6371c07b84490742512457b845326f23c4c024804302be4b6c6014049816a319c6328bed1885010e2e2833702ae3db2018c337015631ac5ac8c1118ba1e342a08b21011e299402e88cf129a04349a68c4d19021de4a6f402f866e00c40558c6b182231dc44c802f011d00c619b802b0b5a22646028c53006e1db4017c10d00b900ae19b8c0917c6318c5a88c5509e23b7200ccbd9179a16b45e84015a09e004a007c85b0169002624480b4800b14fc0874001802a01240048001001e0064017800509a653cc1c683871b1a0fb42088431149e030a002c009001e006401781610002001402480150d7231bc58b86e300622f3c3cf885b170a1dec84b932112aa12a49188089258605bc3aa80772ec6319474e941d18ce191437c802a805f0634017979e80630024002800f00325b64021401984ce006419b80090002012400a803109a653cca78838d070e36341f68411149e3144630804d17ba028463d404d80320024000804900620054a798d8d071a0fb426983870822293c1ad403180320cdc007800900020014024801518de2c5c5c2844b212e25544a6923120ee129c5e7824518ce3a741d38c6480330cdc0048001000a0ec4637801500322f3c08684631cd2310a00cc00500120ec41fe800f2c56010a007c029001300642f580150012003c0338031051e013419b807d009e101c81d914d019101f600a80091b92003a027c04f1701019e00c85eb002a003c0048337083a0c5a018c015001e013400c8203008a00c42798067162636b458a4067803200540268045006213cc101800907e640ec5f1828b0a4100c600a800f009a080c371800900622c4c4528bca806300c44af881f194a0052018c015001e1b8c00c800923d62c240488572801f00c491f8031009a012400c8c9700ce4dc4b5c851908b6003c5ae86e5015e3214292828118a202346918299051641a2007c0490032019c3e7800e80cf00c40268019008e080c022829918a213cc145878720d10136018885e803300c40028c6f0dc6002400a86b918d600641f89620803300146358015003225548504019800a00c47858b85066231bc63580150dc6002435c891500323594b104019800a31ac02480150d720a042038c6519be374c6148019174500c600285e90f9a002402480150d7200c47df94f7099e17d437d88e5066e3194c238d75169e))) (q (ReplayFast.packedGroup 6 0x6d2038c0431b6e23bc03893eb01463d8a038c00102a205e491c8070807f041c00081db227603641a5841b009a1a7c2cd8595012900c60408031004202040a183b1007e13cc05581290b6617140634081808600841a2808d051e02ac02285e302da00dc7c485ad025214f404085eb03720cdcc07914103dd02360ee800105920d140218413011a057c1938201036a09ec3a840818f261dd4192808122e5028e0ab815e80e30e6c009405980b201c41ab87d5129a41dc8e08c7d1716441458e405983c607740a180a30081006e00080b70666009c1fe828502ee006c02c40cf800217ac26781bf07a20eb41d5846b0242580c03240cd80020a9416d81e1063e02e2064c0010349031e02a9068818717440ff853f020502fe267947d054d01ae00083ac8017029c94e806b253e38243bd800a80d701ac6028049045234dc5a6406380c6027a006c00d022902ee00680c6817300340c740af801a04f2056c00d026102a600682d2814f003411b40a5801a0d8a050c00d0531027e0068c6e808f0034023401f801a007a04cc00d013101b6006806c80af003402b409b801a1532037c00d00dd0256006847c812300340fe408f801a094201fc00d007d02260068242810b003411c407f801a08c203ec00d133501ee00681d080ef0034785406b801a2cda033c00d0ca5019600690d880bb00341124059801a4d6202ac00d03d9014e006844080a30034222404f801a325a026c00d0bed012e0068c14809300346304043801a056a01ec00d172500ee0068b24807300346424035801a3142019c029010900ae3da813510a62124c804021801a00040158313031a17dc0068be30056318c63d8001019a00cc63b94472266004c4af881f12c224143c9876f0042151c9918c7124aa0fb41cc810d055900ce0068c7b000200cc604841d062500ce00684110056318c0668021000200a405c945f055a0cdc5c384db02a2038c81880128057003463d8043066e00ac20e84db02da3022015c0cd1e1a2e1c3bd802104e200acc078c09064e003463d80cd007a31da015c00d1e1a09c4021833718f603340008bd10056104c0d28d5d19a631da015c00d0e21008641f800d16a231ec0218337005631540d0895f103e426421280cd0042502c6048413212e2c62015c5e3004300340f68001019a0c4c6318c7b16a2502489983ad002500460c3839a801b00ac63b8035009200e43cb85790056003400085e900222f440668b8718c600843b78541253e004c093839707520f446048b19042231c2008c02b0bd2318c0248337007200ac09c8c0900661dbc01c8541006a00ac0148b1900224f340098b8705d6003401586051bfe00ec63840498056010e000818d062500e60158dfc806700ac066402fafce4e7a015c02b001a000416585e90f9a00bc019801300720b0c02180290bde10cc1c197dd00222c546298c5d0176036c5c1831d10b2222c0a8944b05da34741a08d730832315a021c0390bea0cdc0198013005e00ac2f4840d0bde314c62e93e722224e7a01cc02f0066004c00085e9005600342f785f518a631745a683370ede4e7c4aa8953129a4604532928f180a14ec3a4802900d61acc58a8b83002200e462c8ec5059a315a019c02f0056003400085e90bea0ea41cb83d1066e116c2f78c5318ae2c545f8878d17060164602402f808600ae01580010092304401980130bd231ac05585f5072e00ba024c00d0066004c01580010bd231ac05587cd005201645908b8f00220c7443b83a906ea0e6c640826f04b100ce01585e918d64a44477895701561b14006810d006500be590878d066d00ae015802f0096004c024800c809700d4017802b0b5a1e5c2bc800d00020b2c2f480b518ca2e14007876f0d8a4e7c15287891fda254c32289050ad6102c22a8891179e11cc1d087ab0042384c28c81b3067604241ea4049800217a41d48c64806b0434006402f8ee200ac2d687970bd202d435f803500264e7c6b789530c8a192446e890518ce22449e983a1090200ba01ac02b0bd202d435f87710b5a1e5c01a864520aa24f440f87d70096003a01ac02b0bd216b40248c67006a4f4a025c00100b217a40254049800217a405a804d058d00d6015800d0bd202d435f87710b5a1e5c01a9055009224f201ac02b000217a405a86bf0ee216b43cb80350f7a24f440f87d7009b003c02c804b872e359201ac00d005617a405a86bf0ee200d446d8049903e1f5c086800f816a003c68c8029180d00d61d084810b5a1e5c017c57d0b0614ec0258111005617a405a86bf0b5a15e40c681170cfa18543198ff5169e04dc024402b8b5a1e5c015802f269a25544a9895724622374482882101a6187c9cb8264805f0034015870f0c8a1dbc94f8013254a15042d687970002288c0178bd301aa2e2402c8c0b02720cac0de88db11ee24f4132402f801a00ac38786450ede4a7c00992a50b5a1e5c000836501a6255c1cb8368805717d401583370b5a1e5c2bc800d000206e40a0939702720dfc46d88d902be004c442893b005201640ee80110286021c6b9877501be1efa015c579001a00042f487cd0f5600ac04b8013055606fc8da8a1f08d6134408e402b8af216b401580210f2e23ac47888dd120a475c8d18111005e00d40af402f801a053c7fa8143074200ba01ac1dd066e00340978031821a) (q (ReplayFast.packedGroup 6 0x39ec7d880cb000e3cec0bf81af1ee1001e0108003001206241f69459129a46044a988d3000a1dbc000839b002638f41988007020e043408086ab0bd6049404f809100f65b2a004c067000b0014004800b003a000c3c9876f0042003cbb39329102e24140088017002650c489991c10031005e00083ab037e191482a85a52fd10046000801100260e5c06e4011802e50c2007c0050012002c00e800f0bd601da007c00b0bd6000400880050012002c00e800307da301c0078d650792041c1b0898100be215406691968023000400280090016007400185eb0036004400982ab06860eac0df801f001e35940838361013a0a24beb401f8f261dbc9e5401b8bd6006a00ec00107da009c019401b8f261dbc9e58076803300040058003000a0fb48c480190026006c1f9806b073219ca00dc001181a04841d64019801600141f691890f26000c3b792a7129a41dc3f786eb00220f24012401180021e4c001876f254e253483b87ef0dd64234005800507da462491c85eb169e109c6b2400b8012000c010800b00261b1442a8411066e0acc058850b01da5fa2005c0010012008415581bf236a365cbf440098012060c73d40098002000c010808b0736004c0bb8f7100e605143b792a712ae20844a690770d8a071c00287930bfe21543f785ad0dd60c1480a81ab22763cec0c6802a800b000405087930006008400286810d8a1fbc0098961075606fc482864520aa169400897e8800b02840c28001000a000c010876f0fae253483b94470822254c48296210dce616c004864510ca002c5aa8b4d067a0eb42f18b5300262d3c2f88b4510b20cdc171845b02a201bc19c8491003a0182005c0010ede1f5c4a989050c8a21944a69077288e1044b1086e730b6002c19b8105017a0cfc0228031002f17c400f400b80021e4c3b787d712a62414322923b129a41dca238955118a5884373985b1962334c005801305560d0c0b9857503f20c441448045021608ea005c64520aa1694bf480010c8a41542dc85b70ede1464187802f2ee640540e597ed002e27a2004c005000600843b787d7129a41dca23841112a62374b1086e730b61e4c00483370162044400580190b4a12d200cc00100061dbc01087d7129a41dc65883ab0026511c2088953120a588437382db19c60c8470981930a32216405c8019010e006c721401980020a84606980f18cd002e00082db16aa01bca108353169a120433240098002000c01083ab00261dbc3eb894d20ee511c2088953120a2554462985b0f26002417b8159076e146476a802f1c265dcc4d080d11b6a16dcbf640098002000cc2d81050756004c3b787d7129a41dca2396210dce002c0048c0d284253342f580571c12007a004c0010006008400580bd00460284c2d876f0fae253483b9447000a00240828045000e0d141d5801312ae20844a9890512aa21d446296210dce1a3c348879300ba00c458489db17aa3344486834f2842026c00f8019027607cc44883211b6a5722018c133024217ac62c956918cd002e000802100060284c2d876f0fae253483b9447000a00240828045000e0eac009841112aa21d4b1086e70d22376c198912716062d545a6829d069e1ebc1fd85ad011643ec7e982271cf2384a004c0010756004c16d802904ea0f6c20382a305c603042f8800b00c5001601080030ede1f5c4a989050742338c2dc85b7000a19143c98891129a41dca238955118a5884373985b0142002401883650776006c070403180020eac009876f241a40540ac8519005e5dcc06897ed13d2268400bc9dd17e628aa004c3c519620cdc2f88b4d0c16007a002c76f04961c4c49e86812a9d000e0108005000617c40044003806202d40008021000a02ac2d9812900861e4c018804d066e000c71c811302be00a41df81dd00261b24263916d036a035cc0d824503c60164324819c80130ad401b40058006050c01880b500120cdc021804d20d2162c2c6858f01562bc40dc803f00261214263801702be078c720981b08220014094403f80020b6c1a183ab037e133c0778e7f04d2145c16e8762802f181402180ab0f2602d424284c70d82057c0148e4103ba10ac8b681b4801301c400080310af200240098343075606fc2678269002e00fc24080410252033c1df806c808300c405a80430dee008201fc00105b6019428b80a700fe02cc7ed96dc802f000401885790012004c26781bf00861e7405a8db70a82237c2be848100ca0eb2004c0310086002401880b50002010c94888ef12ca2edc02086eb036a0414090806c8007000401880430006009c01f8081002e01b405380bd0242014c0098037016a2edc373819c80a7000415581bf017d005e040803f0006005c02985c5043e410c7d681bb038607047b780c51da5014e00b8031008602041be87f312be455401f80cf012e004a00bc10d000200840188003007e009c044804301020df43f9895f22aa258446e85c5047e087c06192910afa410c00b80130902070c0298519054d02062f8803f8002000c0138043066e00fc089815e807f00c405a4003800600fc08380012a0644ec0ac40038062008405a8043038e17c401b8003015500fe0008043004200fc0ec81d707d6024c0f1819d01560b64038c5f1006d00fe01898eb00e200fc08380e480e30cdc01880b500e2010c124842528be) (ReplayFast.packedGroup 5 0x55000e001400085eb00150006000800d000a001c2f180030012004c3628021071617ac0b6838d01d605541f68085038e629c0c382a5129e10fc28c8014801b001400384d91f123c740b6800b8132014482240058002001c26c87cf071e00140b68203000e178c01085c51132031a002c00709b2178c2f58337000a142c0aa96251311001600385eb0bc600140aa8183002900160008007001200147c48075054a016a002c001000e13643e7838f001205b40b1800b0622001400682a50406008423f97c100d2076cbf4400d8002136416d87cf12720b842278372800b0004005800702c605b426c87cf071e146417983e500fa001c0b1833702da000c00480130d8a008400283711dae41140cc894e8017000400384d90f9e0e3c0058519000e05b42f180030012004c3628021000a080c1b888991c25002e00080070012178c26c87cf071e05ac005845b00060b6c0ac81b70c8a188c15290151cf62d141498fd0801700045af80792e460f8c1e5400980020b6c155839506860f441cd83ad05ae0a0c5a0837300e9001e0008007000a000c635804f0012004c8999431253a470420887ef19121bac5ac800b18ba55a438a877701b60fb464096c9074a0dc2005c04f0be245fc19b8a6d17b1002600083ab075219141e885671901001e0008005000631ac0278c4d31464dd43bc92b70a7e3174009895f01f60d0c6e58c890be20f0c1604005800e0014001876f004200242f580c90bc60ec40548013009200f403d803504324a9a004c005000e00a401d800906ca000c3b78021013e4f5c4ab800b01060122005c005000e00a401d80030ede4f5c4a6918112a6027c00485f10f62002c009802d251e457401e8749006a0fd4c0d8ec50071002e000800700521f441558343099e0ef428a98a7015a02ba003c001000a0b6c0018021000e0114005834307b61914007876f00264a9c4a9890510ca253485f9181011e012400685e3013d003e00080030ede0b6c0108007008a002c1ed86450686004c9538953120a00142f5809f001e4a7491d81090069003e00080030042001c022800b05b600142f5809f07b60d841f580ba801700040028007011e028400180450546030404f800b066e1db4025400b80020014003808f0006008402280a10546030404f945912aa2314154800b0a3206fc18780132c8e116c31580ba801700040028007011e000c010804528b2254c48282c905b61dbc05c864510ca17c402440078002002400280030042001c0508107008e0d844c0805f019a0ffc08680a4800f061400483650312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41240 : (runProg 6 (evenMask 217) (s41240,get4 s41240 0) p41240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h78 h96 h103 h110 h111 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s41240 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u111 Z3247 111),(R Z7659 u64 64),(R u1 Z5 1)⟩,⟨Z894,Z4416,Z894,Z894⟩,⟨(R u78 Z1534 78),(R (R Z5509 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6554 u46 46) u110 110),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3550,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1059 117),(R Z4652 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1765,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6905,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z3775,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨Z1198,(R Z5054 u124 124),Z1198,Z1198⟩,⟨(R Z1976 u110 110),(R Z5814 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2859,(R (R Z7223 u46 46) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z686 78),Z4116,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1373,(R (R Z5342 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2213,Z6226,Z2213,Z2213⟩,⟨(R u57 Z2956 57),(R (R Z7430 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z7703,(R u65 Z30 65)⟩,⟨Z935,(R (R (R Z4444 u32 32) u96 96) u112 112),Z935,Z935⟩,⟨Z1571,Z5562,Z1571,Z1571⟩,⟨Z2601,Z6646,Z2601,Z2601⟩⟩,⟨⟨Z281,Z3594,Z281,Z281⟩,⟨Z1103,(R Z4712 u124 124),Z1103,Z1103⟩,⟨(R u4 Z1827 4),Z5667,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R (R Z6942 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z531,Z3826,Z531,Z531⟩,⟨(R Z1234 u96 96),(R (R (R Z5124 u32 32) u96 96) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2046,Z5855,Z2046,Z2046⟩,⟨Z2902,Z7259,Z2902,Z2902⟩⟩,⟨⟨Z722,(R (R Z4203 u32 32) u96 96),Z722,Z722⟩,⟨Z1394,(R Z5379 u124 124),Z1394,Z1394⟩,⟨Z2235,Z6314,Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R Z7473 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3385,(R (R Z7787 u46 46) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z969,Z4476,Z969,Z969⟩,⟨(R Z1601 u96 96),(R (R Z5608 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2663,(R Z6712 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨Z1128,(R (R Z4966 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u68 Z1863 68),Z5707,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z7000 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3861,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1280 121),(R Z5219 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5978,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z7296,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z4263 u32 32) u96 96),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5421,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2270,(R (R Z6386 u46 46) u110 110),Z2270,Z2270⟩,⟨(R Z3078 u64 64),Z7526,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3486,(R Z7836 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),(R Z4595 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1729,(R (R Z5624 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2683,Z6791,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z373 68),Z3725,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1165,(R Z4999 u124 124),Z1165,Z1165⟩,⟨Z1924,(R Z5776 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z7179,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3883,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u74 Z1334 74),(R Z5274 u124 124),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R (R Z2159 u10 10) u46 46),Z6078,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u121 Z2940 121),Z7368,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4348,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1487,(R Z5470 u124 124),Z1487,Z1487⟩,⟨(R Z2346 u110 110),Z6497,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3199,(R (R Z7601 u46 46) u110 110),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3292,(R (R Z7669 u46 46) u110 110),(R u1 Z12 1)⟩,⟨Z901,(R (R Z4424 u32 32) u96 96),Z901,Z901⟩,⟨Z1544,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6574,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z225,Z3568,Z225,Z225⟩,⟨(R u117 Z1067 117),(R (R Z4664 u112 112) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1788 u39 39),(R (R (R Z5644 u32 32) u96 96) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2725 53),(R (R Z6913 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 (R u74 Z479 74) 78),Z3782,(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,⟨(R Z1208 u32 32),(R (R Z5089 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 (R u103 Z2011 103) 111),(R Z5825 u124 124),(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,⟨(R Z2883 u64 64),Z7230,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z4136,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1379,(R (R Z5346 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2219,Z6242,Z2219,Z2219⟩,⟨(R u121 Z2980 121),Z7438,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3353,Z7718,(R (R u65 Z34 65) u66 66)⟩,⟨Z942,(R (R Z4449 u32 32) u96 96),Z942,Z942⟩,⟨(R Z1578 u32 32),Z5575,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2608,(R Z6670 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R Z303 u39 39),Z3606,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1113,(R Z4728 u124 124),Z1113,Z1113⟩,⟨(R u4 Z1834 4),Z5681,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z6958 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z541,Z3830,Z541,Z541⟩,⟨(R u57 Z1244 57),Z5132,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2055 u39 39),Z5862,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2906,(R Z7264 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z737,Z4220,Z737,Z737⟩,⟨Z1409,Z5389,Z1409,Z1409⟩,⟨Z2245,Z6330,Z2245,Z2245⟩,⟨(R u121 Z3037 121),(R (R Z7479 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3425,Z7801,(R u4 Z149 4)⟩,⟨(R u4 Z978 4),Z4496,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1605,(R (R Z5612 u32 32) u96 96),Z1605,Z1605⟩,⟨Z2668,(R (R Z6727 u46 46) u110 110),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z341 4),Z3691,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1134,(R (R Z4979 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u53 Z1888 53),Z5756,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R Z7015 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z3866,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1290,(R (R Z5235 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u121 Z2115 121),Z6006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2928 57),Z7309,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z765,Z4268,Z765,Z765⟩,⟨Z1450,(R (R Z5431 u32 32) u96 96),Z1450,Z1450⟩,⟨(R (R Z2291 u112 112) u124 124),Z6406,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7544,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3498,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),Z4604,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1738,(R (R Z5628 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2692,Z6801,Z2692,Z2692⟩⟩,⟨⟨Z387,Z3735,Z387,Z387⟩,⟨Z1174,(R Z5022 u112 112),Z1174,Z1174⟩,⟨(R Z1948 u46 46),Z5785,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2819 53),(R Z7187 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3966,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1344,(R Z5307 u124 124),Z1344,Z1344⟩,⟨Z2164,(R Z6098 u64 64),Z2164,Z2164⟩,⟨(R u121 Z2944 121),Z7386,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4371 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1498,Z5479,Z1498,Z1498⟩,⟨(R u111 (R u103 Z2441 103) 111),Z6513,(R u111 (R u103 Z2441 103) 111),(R u111 (R u103 Z2441 103) 111)⟩,⟨(R Z3208 u110 110),(R (R Z7628 u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3314 u96 96) u112 112),(R Z7681 u64 64),(R u1 Z17 1)⟩,⟨(R Z913 u66 66),(R (R Z4433 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1553,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z253 u14 14),Z3581,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1087,(R Z4683 u124 124),Z1087,Z1087⟩,⟨(R u103 Z1802 103),(R (R Z5648 u32 32) u96 96),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2729 53),Z6921,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,⟨Z1218,(R (R Z5115 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u111 (R u103 Z2018 103) 111),Z5837,(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨Z2892,Z7239,Z2892,Z2892⟩⟩,⟨⟨Z707,Z4152,Z707,Z707⟩,⟨Z1386,(R (R Z5350 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨Z2999,(R (R Z7449 u46 46) u110 110),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3372,(R (R Z7728 u46 46) u110 110),Z88⟩,⟨Z954,(R (R (R Z4459 u32 32) u96 96) u124 124),Z954,Z954⟩,⟨Z1593,(R (R Z5590 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2613,Z6682,Z2613,Z2613⟩⟩,⟨⟨Z310,Z3633,Z310,Z310⟩,⟨Z1117,Z4925,Z1117,Z1117⟩,⟨(R u68 Z1848 68),Z5693,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6973,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3837,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1265 121),Z5189,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u103 Z2062 103),Z5868,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2910,Z7281,Z2910,Z2910⟩⟩,⟨⟨(R u111 Z741 111),Z4232,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R Z1419 u32 32),Z5406,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2253,(R Z6348 u64 64),Z2253,Z2253⟩,⟨(R u121 Z3041 121),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3443,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u4 Z155 4)⟩,⟨(R u4 Z986 4),Z4512,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1692 65),(R (R Z5616 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2673,(R (R Z6760 u46 46) u110 110),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z351 4),Z3708,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1151,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1151,Z1151⟩,⟨(R u117 Z1903 117),(R Z5761 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),(R (R Z7027 u46 46) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,⟨(R Z1312 u10 10),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R u121 Z2123 121),(R Z6028 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z7335,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4300,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1470,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1470,Z1470⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3528,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1027 53),Z4620,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1749,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1749,Z1749⟩,⟨Z2704,Z6824,Z2704,Z2704⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3741,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1179,(R Z5041 u112 112),Z1179,Z1179⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7196,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z639,(R (R Z4072 u32 32) u96 96),Z639,Z639⟩,⟨Z1349,(R (R Z5327 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u74 Z2177 74),Z6178,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2948 57),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z873,Z4384,Z873,Z873⟩,⟨Z1507,Z5494,Z1507,Z1507⟩,⟨(R u111 (R u103 Z2445 103) 111),(R (R Z6519 u46 46) u110 110),(R u111 (R u103 Z2445 103) 111),(R u111 (R u103 Z2445 103) 111)⟩,⟨(R Z3233 u64 64),Z7641,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R Z7696 u64 64),(R u65 Z26 65)⟩,⟨Z917,(R (R Z4439 u32 32) u96 96),Z917,Z917⟩,⟨Z1567,(R Z5548 u124 124),Z1567,Z1567⟩,⟨Z2576,(R (R Z6614 u46 46) u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u78 Z268 78),Z3587,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1098,Z4696,Z1098,Z1098⟩,⟨Z1815,(R (R Z5652 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6934,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z514,Z3801,Z514,Z514⟩,⟨(R Z1230 u96 96),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2030,(R Z5843 u112 112),Z2030,Z2030⟩,⟨Z2898,Z7246,Z2898,Z2898⟩⟩,⟨⟨Z713,(R Z4179 u124 124),Z713,Z713⟩,⟨Z1390,Z5358,Z1390,Z1390⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,⟨(R u57 Z3003 57),Z7462,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3378,(R (R Z7759 u46 46) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z964,(R (R Z4464 u32 32) u96 96),Z964,Z964⟩,⟨Z1597,(R (R Z5594 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2649,(R (R (R Z6697 u46 46) u64 64) u110 110),Z2649,Z2649⟩⟩,⟨⟨(R u103 Z322 103),Z3644,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1124,(R (R Z4953 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u68 Z1857 68),Z5698,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),Z6987,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3854,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1274 121),(R (R Z5209 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2082 u112 112),Z5962,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2917 57),(R (R Z7288 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u111 Z746 111),Z4248,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R Z1441 u96 96),(R Z5412 u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2261,Z6362,Z2261,Z2261⟩,⟨(R Z3073 u64 64),(R (R Z7508 u46 46) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3471,(R Z7826 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),Z4572,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1706,(R (R Z5620 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2678,Z6781,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z365 68),Z3716,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1160,(R (R (R Z4988 u32 32) u96 96) u124 124),Z1160,Z1160⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5769 u112 112),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2787 117),(R Z7036 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨Z1327,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1327,Z1327⟩,⟨Z2131,Z6050,Z2131,Z2131⟩,⟨(R u121 Z2936 121),(R Z7352 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z786 78),Z4313,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1476,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1476,Z1476⟩,⟨(R Z2320 u46 46),Z6450,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7577 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3538,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1043 53),Z4636,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1761 u66 66),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2715,(R Z6877 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z428 65),Z3760,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,Z5049,Z1186,Z1186⟩,⟨(R Z1972 u110 110),(R Z5808 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2845 117),Z7204,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4100,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1367,Z5332,Z1367,Z1367⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z7423,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z887,Z4400,Z887,Z887⟩,⟨(R (R Z1524 u14 14) u32 32),Z5505,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2472,(R Z6532 u64 64),Z2472,Z2472⟩,⟨(R u111 Z3243 111),(R (R Z7648 u46 46) u110 110),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u111 Z3256 111),Z7661,(R u1 Z7 1)⟩,⟨Z895,Z4420,Z895,Z895⟩,⟨Z1535,(R (R Z5511 u32 32) u96 96),Z1535,Z1535⟩,⟨(R (R Z2479 u47 47) u64 64),Z6562,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3563,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),(R Z4656 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1773,(R (R Z5641 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u53 Z2722 53),Z6906,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 (R u74 Z473 74) 78),Z3776,(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,⟨(R Z1203 u32 32),(R (R Z5060 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 (R u103 Z2005 103) 111),(R Z5815 u124 124),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨Z2878,(R Z7226 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4120,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1374,(R (R Z5343 u32 32) u96 96),Z1374,Z1374⟩,⟨(R Z2214 u47 47),(R Z6230 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2977 121),Z7432,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R Z7704 u64 64),(R u65 Z31 65)⟩,⟨Z938,(R (R Z4445 u32 32) u96 96),Z938,Z938⟩,⟨Z1572,(R Z5563 u124 124),Z1572,Z1572⟩,⟨Z2602,Z6654,Z2602,Z2602⟩⟩,⟨⟨Z289,Z3595,Z289,Z289⟩,⟨Z1104,Z4716,Z1104,Z1104⟩,⟨(R u4 Z1828 4),(R Z5669 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R Z6945 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z535,Z3827,Z535,Z535⟩,⟨Z1235,(R (R Z5125 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2047,Z5856,Z2047,Z2047⟩,⟨Z2903,Z7260,Z2903,Z2903⟩⟩,⟨⟨Z732,(R (R Z4204 u32 32) u96 96),Z732,Z732⟩,⟨Z1398,Z5380,Z1398,Z1398⟩,⟨Z2239,Z6318,Z2239,Z2239⟩,⟨(R u57 Z3014 57),(R (R Z7475 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3386,(R Z7790 u64 64),(R u4 Z145 4)⟩,⟨Z970,Z4480,Z970,Z970⟩,⟨(R Z1602 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2665,Z6716,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z335 4),Z3671,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,Z4973,Z1129,Z1129⟩,⟨(R u68 Z1864 68),Z5753,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z7004,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3862,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1282,(R (R Z5222 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u57 Z2100 57),Z5982,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2925 57),Z7298,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4264 u32 32) u96 96),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5422,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2272,Z6394,Z2272,Z2272⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7527 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3488,(R (R Z7838 u46 46) u110 110),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),(R Z4596 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1734,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1734,Z1734⟩,⟨Z2684,(R Z6792 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z377 68),Z3727,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1167,Z5012,Z1167,Z1167⟩,⟨Z1937,Z5779,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z7183,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3884,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1336,(R Z5282 u124 124),Z1336,Z1336⟩,⟨(R Z2160 u10 10),Z6082,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z2941 121),(R Z7369 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4352,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1495,Z5475,Z1495,Z1495⟩,⟨(R u111 (R u103 Z2438 103) 111),Z6498,(R u111 (R u103 Z2438 103) 111),(R u111 (R u103 Z2438 103) 111)⟩,⟨(R Z3205 u110 110),(R Z7604 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3311 u112 112) u124 124),(R (R Z7674 u46 46) u110 110),(R u1 Z14 1)⟩,⟨Z903,(R (R Z4429 u32 32) u96 96),Z903,Z903⟩,⟨(R u78 Z1545 78),(R (R Z5515 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6578,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3570,Z228,Z228⟩,⟨(R u117 Z1069 117),(R Z4668 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1789,(R (R Z5645 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2726 53),(R Z6916 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u74 Z482 74),Z3784,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1209,Z5101,Z1209,Z1209⟩,⟨(R u111 (R u103 Z2012 103) 111),Z5826,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R Z2884 u64 64),Z7232,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4137 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1381,(R (R Z5347 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u111 Z2220 111),Z6250,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2981 121),(R (R Z7440 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3355,(R (R Z7719 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z945,(R (R Z4451 u32 32) u96 96),Z945,Z945⟩,⟨Z1590,Z5583,Z1590,Z1590⟩,⟨Z2609,(R (R Z6673 u46 46) u110 110),Z2609,Z2609⟩⟩,⟨⟨(R Z304 u39 39),Z3611,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1114,Z4904,Z1114,Z1114⟩,⟨(R u4 Z1836 4),Z5682,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R (R Z6967 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z543,Z3832,Z543,Z543⟩,⟨(R u57 Z1248 57),Z5134,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2057 103),Z5865,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2907,Z7270,Z2907,Z2907⟩⟩,⟨⟨(R u111 Z738 111),Z4223,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1410,Z5403,Z1410,Z1410⟩,⟨Z2247,(R (R Z6334 u46 46) u110 110),Z2247,Z2247⟩,⟨(R u121 Z3038 121),Z7481,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,Z7806,(R u4 Z152 4)⟩,⟨(R u4 Z980 4),Z4500,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),(R (R Z5613 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z6730 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z345 4),Z3692,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1135,(R (R Z4981 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u53 Z1891 53),(R Z5758 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2780 117),(R Z7021 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3868,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1299,(R (R Z5237 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 Z2117 121),Z6010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2929 57),Z7318,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z767,Z4284,Z767,Z767⟩,⟨Z1453,(R (R Z5433 u32 32) u96 96),Z1453,Z1453⟩,⟨(R Z2292 u124 124),Z6418,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7553 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3501,(R Z7848 u64 64),(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),Z4608,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1743,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1743,Z1743⟩,⟨Z2693,(R (R Z6802 u46 46) u110 110),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z398 1),Z3737,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1176,(R Z5026 u124 124),Z1176,Z1176⟩,⟨(R Z1949 u46 46),(R Z5786 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),Z7190,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4068,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1346,Z5313,Z1346,Z1346⟩,⟨(R u74 Z2166 74),(R Z6100 u64 64),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2945 121),(R Z7387 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4372 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1499,(R Z5485 u124 124),Z1499,Z1499⟩,⟨(R u111 (R u103 Z2442 103) 111),Z6514,(R u111 (R u103 Z2442 103) 111),(R u111 (R u103 Z2442 103) 111)⟩,⟨(R Z3209 u110 110),(R (R (R Z7629 u46 46) u64 64) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7683 u46 46) u110 110),(R u1 Z18 1)⟩,⟨(R Z914 u66 66),(R (R Z4435 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1564,(R (R Z5519 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2560,(R Z6597 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R Z254 u14 14),Z3582,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1088,(R Z4684 u124 124),Z1088,Z1088⟩,⟨(R u103 Z1803 103),(R (R Z5649 u32 32) u96 96),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2731 53),Z6923,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z500,Z3797,Z500,Z500⟩,⟨Z1221,(R (R Z5117 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u111 (R u103 Z2021 103) 111),(R Z5838 u112 112),(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨Z2893,Z7242,Z2893,Z2893⟩⟩,⟨⟨Z708,(R Z4164 u112 112),Z708,Z708⟩,⟨Z1387,(R (R Z5351 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2224,Z6274,Z2224,Z2224⟩,⟨(R u57 Z3000 57),(R (R Z7457 u46 46) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3373,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z956,(R (R (R Z4460 u32 32) u96 96) u124 124),Z956,Z956⟩,⟨Z1594,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1594,Z1594⟩,⟨Z2623,(R Z6685 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u103 Z316 103),Z3635,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1119,Z4929,Z1119,Z1119⟩,⟨(R u68 Z1851 68),Z5694,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),(R (R Z6978 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3839,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1268 121),(R Z5191 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2066 103),Z5871,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2911,(R Z7282 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z743,Z4236,Z743,Z743⟩,⟨(R Z1420 u32 32),Z5407,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,Z6350,Z2254,Z2254⟩,⟨(R Z3050 u124 124),(R Z7488 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3445,(R (R Z7819 u46 46) u110 110),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),Z4556,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z6762,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z352 4),Z3710,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1156,(R (R Z4985 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u117 Z1905 117),(R Z5765 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),(R Z7030 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z611,Z3876,Z611,Z611⟩,⟨(R Z1313 u10 10),(R (R Z5241 u32 32) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u121 Z2125 121),Z6034,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R Z7342 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4303 u124 124),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1471,(R (R Z5437 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6434 u46 46) u110 110),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3158,Z7567,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3530,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R Z4624 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1752,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1752,Z1752⟩,⟨Z2705,(R (R Z6825 u46 46) u110 110),Z2705,Z2705⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3756,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1180,Z5042,Z1180,Z1180⟩,⟨Z1963,Z5803,Z1963,Z1963⟩,⟨(R u117 Z2836 117),(R (R Z7198 u46 46) u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z641,Z4076,Z641,Z641⟩,⟨Z1358,Z5328,Z1358,Z1358⟩,⟨(R u74 Z2178 74),Z6182,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u57 Z2949 57),(R Z7397 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z877,Z4388,Z877,Z877⟩,⟨Z1509,(R Z5496 u124 124),Z1509,Z1509⟩,⟨(R u111 Z2446 111),Z6526,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7642 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,Z7699,(R u65 Z27 65)⟩,⟨Z924,(R (R Z4440 u32 32) u96 96),Z924,Z924⟩,⟨Z1568,Z5555,Z1568,Z1568⟩,⟨Z2581,Z6630,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z269 78),Z3589,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1099,(R Z4700 u124 124),Z1099,Z1099⟩,⟨Z1818,Z5663,Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6935,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z515,Z3803,Z515,Z515⟩,⟨Z1231,(R (R Z5121 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2041,(R Z5845 u112 112),Z2041,Z2041⟩,⟨Z2899,(R Z7247 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z716,Z4184,Z716,Z716⟩,⟨Z1391,(R Z5360 u124 124),Z1391,Z1391⟩,⟨(R u111 Z2232 111),Z6298,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3010 57),(R (R Z7464 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3380,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z966,(R (R Z4465 u32 32) u96 96),Z966,Z966⟩,⟨Z1598,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1598,Z1598⟩,⟨Z2659,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2659,Z2659⟩⟩,⟨⟨(R u103 Z323 103),Z3647,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1125,Z4954,Z1125,Z1125⟩,⟨(R u68 Z1859 68),(R Z5699 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R Z6991 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3858,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1276 121),Z5210,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u111 Z747 111),Z4252,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5414,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2264,Z6374,Z2264,Z2264⟩,⟨(R Z3074 u64 64),Z7510,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3472,(R (R Z7828 u46 46) u110 110),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),Z4576,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,(R (R Z5621 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2679,Z6786,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z366 68),Z3718,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1161,(R (R Z4989 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5773 u112 112),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2788 117),Z7173,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,⟨(R u74 Z1328 74),(R (R Z5245 u32 32) u96 96),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2136,Z6054,Z2136,Z2136⟩,⟨(R u121 Z2937 121),Z7364,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4317 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1479,(R (R Z5441 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2321 u47 47),Z6470,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7584 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3540,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1053 117),(R Z4640 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1762 u66 66),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2716 u124 124),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3761,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1189,(R Z5051 u124 124),Z1189,Z1189⟩,⟨Z1973,Z5809,Z1973,Z1973⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7211 u46 46) u110 110),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4104,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1368,Z5334,Z1368,Z1368⟩,⟨Z2198,Z6213,Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z7425,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z888,Z4404,Z888,Z888⟩,⟨Z1531,(R Z5506 u124 124),Z1531,Z1531⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6546,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3244,Z7650,Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u111 Z3257 111),(R (R Z7663 u46 46) u110 110),(R u1 Z8 1)⟩,⟨Z897,(R (R Z4421 u32 32) u96 96),Z897,Z897⟩,⟨(R u78 Z1536 78),(R (R Z5512 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6565 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3564,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),(R Z4660 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1779,(R (R Z5642 u32 32) u96 96),Z1779,Z1779⟩,⟨(R u53 Z2723 53),Z6908,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u74 Z476 74),Z3778,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1206 u32 32),(R (R Z5075 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2007 103),(R Z5821 u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2880 u64 64),Z7227,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z4124,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1375,(R (R Z5344 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2215 u47 47),(R Z6232 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2978 121),(R Z7433 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z7707,(R u65 Z32 65)⟩,⟨Z940,(R (R Z4447 u32 32) u96 96),Z940,Z940⟩,⟨Z1573,Z5564,Z1573,Z1573⟩,⟨Z2605,(R (R Z6658 u46 46) u110 110),Z2605,Z2605⟩⟩,⟨⟨Z295,Z3596,Z295,Z295⟩,⟨Z1105,Z4720,Z1105,Z1105⟩,⟨(R u4 Z1831 4),Z5674,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6948,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z538,Z3828,Z538,Z538⟩,⟨(R u57 Z1239 57),(R (R Z5126 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2052 u39 39),Z5859,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2904,(R (R Z7261 u46 46) u110 110),Z2904,Z2904⟩⟩,⟨⟨Z733,Z4208,Z733,Z733⟩,⟨Z1403,Z5381,Z1403,Z1403⟩,⟨Z2242,Z6322,Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z7477,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3390,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u4 Z146 4)⟩,⟨(R u4 Z973 4),Z4483,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1603 u96 96),(R (R (R Z5610 u32 32) u96 96) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2666,Z6719,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z339 4),Z3675,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1130,Z4975,Z1130,Z1130⟩,⟨Z1871,(R Z5754 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R (R Z7005 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z3863,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1288,Z5226,Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z5994,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),(R (R Z7303 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z752,Z4265,Z752,Z752⟩,⟨Z1447,Z5423,Z1447,Z1447⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6398 u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7535 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3489,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),Z4599,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1735,(R (R Z5626 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2689,Z6794,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z378 68),Z3729,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1169,(R Z5014 u112 112),Z1169,Z1169⟩,⟨(R Z1945 u46 46),(R Z5780 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z7184 u46 46) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3885,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1341,(R Z5289 u124 124),Z1341,Z1341⟩,⟨(R (R Z2161 u10 10) u46 46),(R (R Z6086 u46 46) u110 110),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u121 Z2942 121),Z7375,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4368,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1496,Z5476,Z1496,Z1496⟩,⟨(R u111 Z2439 111),Z6502,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3206,(R (R Z7619 u46 46) u110 110),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3312 u96 96) u124 124),Z7676,(R u1 Z15 1)⟩,⟨Z908,(R (R Z4431 u32 32) u96 96),Z908,Z908⟩,⟨(R u78 Z1546 78),(R (R Z5516 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6581,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3574,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1070,Z4676,Z1070,Z1070⟩,⟨(R u103 Z1797 103),(R (R Z5646 u32 32) u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2727 53),Z6917,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 (R u74 Z485 74) 78),Z3786,(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,⟨Z1211,(R (R Z5102 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u103 Z2013 103),Z5830,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2885 u64 64),Z7236,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4139 u32 32) u96 96),Z705,Z705⟩,⟨Z1384,(R (R Z5348 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u111 Z2221 111),Z6254,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2982 121),Z7442,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3357,(R (R Z7723 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z948,(R (R Z4452 u32 32) u96 96),Z948,Z948⟩,⟨Z1591,(R (R Z5588 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2610,(R (R Z6674 u46 46) u110 110),Z2610,Z2610⟩⟩,⟨⟨(R Z306 u39 39),Z3613,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1115,(R (R Z4908 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u4 Z1837 4),(R Z5684 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z6970 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z544,Z3833,Z544,Z544⟩,⟨(R u57 Z1253 57),Z5159,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2059 103),(R Z5866 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2908,Z7278,Z2908,Z2908⟩⟩,⟨⟨Z739,Z4224,Z739,Z739⟩,⟨(R Z1415 u32 32),Z5404,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2248,Z6342,Z2248,Z2248⟩,⟨(R u121 Z3039 121),(R Z7482 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,(R Z7807 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z4504 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1672 1),(R (R (R Z5614 u32 32) u96 96) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,Z6752,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z346 4),Z3696,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1137,(R (R Z4982 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z1893 u39 39),Z5759,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u117 Z2781 117),(R (R Z7023 u46 46) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3873,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1310,(R (R Z5238 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u121 Z2119 121),(R (R Z6014 u46 46) u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2930 121),Z7332,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4288 u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1459,(R (R Z5434 u32 32) u96 96),Z1459,Z1459⟩,⟨(R (R Z2293 u112 112) u124 124),Z6422,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7557 u46 46) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3505,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1018,Z4615,Z1018,Z1018⟩,⟨Z1744,(R (R Z5630 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2698,Z6821,Z2698,Z2698⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3738,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1177,(R Z5036 u112 112),Z1177,Z1177⟩,⟨(R Z1950 u46 46),(R Z5787 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2833 117),Z7191,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4069 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1347,(R (R Z5314 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u74 Z2171 74),Z6170,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2946,(R (R Z7388 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z859,Z4375,Z859,Z859⟩,⟨Z1500,Z5486,Z1500,Z1500⟩,⟨(R u111 Z2443 111),(R (R Z6517 u46 46) u110 110),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3211,(R Z7632 u64 64),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u65 Z24 65)⟩,⟨(R Z915 u66 66),(R (R Z4436 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1565,(R (R Z5520 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2573,(R Z6600 u64 64),Z2573,Z2573⟩⟩,⟨⟨(R u78 Z262 78),Z3585,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1090,Z4688,Z1090,Z1090⟩,⟨Z1805,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2732 53),(R (R Z6928 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z506,Z3799,Z506,Z506⟩,⟨Z1224,(R (R Z5118 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u111 (R u103 Z2023 103) 111),(R Z5839 u112 112),(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨Z2895,Z7243,Z2895,Z2895⟩⟩,⟨⟨Z710,Z4168,Z710,Z710⟩,⟨Z1388,Z5355,Z1388,Z1388⟩,⟨(R u111 Z2226 111),(R (R Z6278 u46 46) u110 110),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3001 57),Z7459,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3375,(R (R Z7737 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z958,(R (R Z4461 u32 32) u96 96),Z958,Z958⟩,⟨Z1595,(R (R Z5592 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2634,(R Z6686 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u103 Z317 103),Z3641,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1121,(R Z4934 u124 124),Z1121,Z1121⟩,⟨(R u68 Z1853 68),(R Z5695 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z6981 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z555 4),Z3840,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1270 121),(R (R Z5195 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,(R Z5872 u124 124),Z2068,Z2068⟩,⟨(R u57 Z2914 57),(R (R Z7283 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u111 Z744 111),Z4240,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1422,Z5408,Z1422,Z1422⟩,⟨Z2255,Z6354,Z2255,Z2255⟩,⟨Z3068,Z7504,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3469,Z7821,(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R Z4563 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1700 65),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,(R Z6763 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z353 4),Z3712,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1157,(R (R Z4986 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u117 Z1907 117),Z5766,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R (R Z7032 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z613,Z3877,Z613,Z613⟩,⟨Z1325,(R (R Z5242 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u121 Z2126 121),Z6042,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),Z7344,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4308,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1472,(R (R Z5438 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2318 u46 46) u47 47),Z6442,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7574 u46 46) u110 110),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3531,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1036 53),Z4628,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1755,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1755,Z1755⟩,⟨(R Z2713 u124 124),Z6843,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3758,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1181,(R Z5044 u124 124),Z1181,Z1181⟩,⟨Z1966,(R Z5804 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z7200,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z651,Z4088,Z651,Z651⟩,⟨Z1363,Z5330,Z1363,Z1363⟩,⟨(R u74 Z2182 74),Z6190,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u57 Z2950 57),Z7409,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z882,Z4392,Z882,Z882⟩,⟨Z1518,(R Z5500 u124 124),Z1518,Z1518⟩,⟨(R u111 (R u103 Z2447 103) 111),(R Z6529 u64 64),(R u111 (R u103 Z2447 103) 111),(R u111 (R u103 Z2447 103) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7644,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,Z7700,(R u65 Z28 65)⟩,⟨Z928,(R (R (R Z4441 u32 32) u96 96) u112 112),Z928,Z928⟩,⟨Z1569,Z5557,Z1569,Z1569⟩,⟨Z2582,Z6634,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z274 78),Z3591,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1100,Z4703,Z1100,Z1100⟩,⟨(R u4 Z1822 4),(R Z5665 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6937,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z517,Z3806,Z517,Z517⟩,⟨(R Z1232 u96 96),(R (R Z5122 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2044,(R (R Z5851 u112 112) u124 124),Z2044,Z2044⟩,⟨Z2900,(R (R Z7253 u46 46) u110 110),Z2900,Z2900⟩⟩,⟨⟨Z717,Z4192,Z717,Z717⟩,⟨Z1392,Z5362,Z1392,Z1392⟩,⟨(R u111 Z2233 111),Z6302,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3011 57),Z7466,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3382,(R (R Z7783 u46 46) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z967,(R (R Z4467 u32 32) u96 96),Z967,Z967⟩,⟨Z1599,(R (R Z5596 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2660,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z327 103),Z3649,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1126,Z4958,Z1126,Z1126⟩,⟨(R u68 Z1860 68),Z5704,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6995,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z3859,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5970,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),(R Z7292 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z748,Z4260,Z748,Z748⟩,⟨(R (R Z1443 u96 96) u124 124),Z5417,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2266,Z6378,Z2266,Z2266⟩,⟨(R Z3075 u64 64),(R (R Z7518 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3475,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),Z4584,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1724,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1724,Z1724⟩,⟨Z2680,Z6787,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z367 68),Z3719,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1163,(R (R Z4990 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u117 Z1914 117),Z5774,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),Z7176,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3881,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u74 Z1330 74),(R (R Z5246 u32 32) u96 96),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2138,Z6058,Z2138,Z2138⟩,⟨(R u121 Z2938 121),Z7365,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4319 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1484,(R (R Z5442 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u111 Z2334 111),(R (R Z6478 u46 46) u110 110),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3183 u46 46),Z7586,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3546,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1056 117),Z4644,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1763 u66 66),(R (R Z5638 u32 32) u96 96),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2717 u124 124),Z6901,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3762,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1192,Z5052,Z1192,Z1192⟩,⟨(R Z1974 u110 110),(R Z5811 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2847 117),Z7213,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4108,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1370,Z5338,Z1370,Z1370⟩,⟨(R Z2210 u47 47),Z6214,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2954 57),Z7426,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z891,Z4408,Z891,Z891⟩,⟨(R u78 Z1532 78),(R Z5507 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6549,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u111 Z3245 111),Z7655,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3259,Z7665,(R u1 Z11 1)⟩,⟨Z899,(R (R Z4423 u32 32) u96 96),Z899,Z899⟩,⟨(R u78 Z1543 78),(R (R Z5513 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6566 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3566,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),(R (R Z4663 u112 112) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1787 u39 39),(R (R Z5643 u32 32) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2724 53),Z6910,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z3780,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨(R Z1207 u32 32),Z5076,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 (R u103 Z2008 103) 111),Z5824,(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨(R Z2881 u64 64),Z7229,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4128,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1377,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1377,Z1377⟩,⟨(R u111 Z2216 111),Z6238,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2979 121),Z7435,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R Z7717 u64 64),(R u65 Z33 65)⟩,⟨Z941,(R (R Z4448 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1574 u32 32),Z5573,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2607,Z6666,Z2607,Z2607⟩⟩,⟨⟨Z302,Z3602,Z302,Z302⟩,⟨Z1108,(R Z4724 u124 124),Z1108,Z1108⟩,⟨(R u4 Z1833 4),(R Z5677 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R (R Z6955 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z540,Z3829,Z540,Z540⟩,⟨(R u57 Z1242 57),(R Z5131 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u39 39),(R Z5860 u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2905,Z7263,Z2905,Z2905⟩⟩,⟨⟨Z736,Z4216,Z736,Z736⟩,⟨Z1404,(R Z5387 u124 124),Z1404,Z1404⟩,⟨Z2243,Z6326,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R Z7478 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3422,(R Z7796 u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z976 4),(R Z4488 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1604 u96 96),(R (R Z5611 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2667,Z6725,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z340 4),Z3677,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1132,(R Z4976 u124 124),Z1132,Z1132⟩,⟨(R u53 Z1879 53),Z5755,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R Z7008 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z3864,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1289,Z5230,Z1289,Z1289⟩,⟨(R u121 Z2112 121),Z6002,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2927 57),(R Z7306 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z758,Z4267,Z758,Z758⟩,⟨Z1448,Z5425,Z1448,Z1448⟩,⟨(R Z2290 u112 112),Z6402,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7538 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3495,(R (R Z7844 u46 46) u110 110),(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),Z4600,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1736,(R (R Z5627 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2690,Z6798,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z379 68),Z3733,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1172,(R Z5018 u124 124),Z1172,Z1172⟩,⟨(R Z1946 u46 46),(R Z5783 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2817 53),Z7186,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3886,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1342,Z5290,Z1342,Z1342⟩,⟨(R (R Z2162 u10 10) u46 46),Z6094,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u121 Z2943 121),(R (R Z7384 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4369 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1497,(R Z5478 u124 124),Z1497,Z1497⟩,⟨(R u111 Z2440 111),Z6506,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R Z3207 u110 110),(R Z7626 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7678 u46 46) u110 110),(R u1 Z16 1)⟩,⟨(R Z911 u66 66),(R (R Z4432 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1548 u96 96),(R (R Z5517 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6582,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3575,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1076,Z4680,Z1076,Z1076⟩,⟨Z1799,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2728 53),Z6920,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z3787,(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1212,Z5107,Z1212,Z1212⟩,⟨(R u111 (R u103 Z2014 103) 111),(R Z5835 u124 124),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨Z2890,(R Z7237 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z706,(R (R Z4140 u32 32) u96 96),Z706,Z706⟩,⟨Z1385,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1385,Z1385⟩,⟨(R u111 Z2222 111),Z6266,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z2998 u124 124),(R Z7443 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3359,(R Z7726 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z952,(R (R Z4456 u32 32) u96 96),Z952,Z952⟩,⟨Z1592,(R (R Z5589 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2611,(R (R Z6675 u46 46) u110 110),Z2611,Z2611⟩⟩,⟨⟨(R Z307 u39 39),Z3620,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1116,(R (R Z4924 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u4 Z1838 4),(R Z5687 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z6971,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z545,Z3835,Z545,Z545⟩,⟨(R u57 Z1254 57),Z5179,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2060 103),(R Z5867 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2909,(R (R Z7279 u46 46) u110 110),Z2909,Z2909⟩⟩,⟨⟨(R u111 Z740 111),(R Z4228 u112 112),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1418,(R Z5405 u124 124),Z1418,Z1418⟩,⟨Z2249,(R Z6346 u64 64),Z2249,Z2249⟩,⟨(R u121 Z3040 121),(R (R Z7484 u46 46) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,(R Z7811 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),Z4508,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),(R (R Z5615 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,Z6755,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z347 4),Z3707,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,(R (R Z4983 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5760,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2782 117),(R Z7026 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3874,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1311 u10 10),(R (R Z5239 u32 32) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u121 Z2121 121),Z6022,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),Z7334,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z780 u14 14),Z4296,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1469,(R (R Z5435 u32 32) u96 96),Z1469,Z1469⟩,⟨(R (R Z2294 u112 112) u124 124),Z6426,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7562 u46 46) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z175,Z3527,Z175,Z175⟩,⟨Z1023,Z4616,Z1023,Z1023⟩,⟨Z1746,(R (R Z5631 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2699,Z6823,Z2699,Z2699⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3739,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1178,(R Z5037 u112 112),Z1178,Z1178⟩,⟨Z1954,(R Z5796 u112 112),Z1954,Z1954⟩,⟨(R u117 Z2834 117),Z7193,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z637,(R (R Z4071 u32 32) u96 96),Z637,Z637⟩,⟨Z1348,Z5321,Z1348,Z1348⟩,⟨Z2176,Z6174,Z2176,Z2176⟩,⟨(R u57 Z2947 57),(R Z7391 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z864,Z4376,Z864,Z864⟩,⟨Z1505,(R Z5492 u112 112),Z1505,Z1505⟩,⟨(R u111 (R u103 Z2444 103) 111),(R (R Z6518 u46 46) u110 110),(R u111 (R u103 Z2444 103) 111),(R u111 (R u103 Z2444 103) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7634,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R Z7687 u64 64),(R u65 Z25 65)⟩,⟨(R Z916 u66 66),(R (R Z4437 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1566,Z5547,Z1566,Z1566⟩,⟨Z2574,Z6602,Z2574,Z2574⟩⟩,⟨⟨(R u78 Z263 78),Z3586,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1093,Z4692,Z1093,Z1093⟩,⟨(R u103 Z1808 103),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2735 53),(R Z6931 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z512,Z3800,Z512,Z512⟩,⟨(R Z1229 u96 96),(R (R Z5119 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u103 Z2026 103),(R Z5841 u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2897,(R (R Z7244 u46 46) u110 110),Z2897,Z2897⟩⟩,⟨⟨Z711,Z4176,Z711,Z711⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨(R u111 Z2228 111),Z6286,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3002 57),(R Z7460 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3376,(R (R Z7755 u46 46) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z961,(R (R Z4463 u32 32) u96 96),Z961,Z961⟩,⟨Z1596,(R (R Z5593 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2635,(R (R Z6694 u46 46) u110 110),Z2635,Z2635⟩⟩,⟨⟨Z321,Z3642,Z321,Z321⟩,⟨Z1123,(R (R Z4939 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u68 Z1854 68),Z5697,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6983,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3841,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1271 121),Z5199,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z5954,Z2072,Z2072⟩,⟨(R u57 Z2916 57),(R Z7286 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z745,(R Z4244 u124 124),Z745,Z745⟩,⟨Z1423,(R Z5409 u124 124),Z1423,Z1423⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,⟨Z3072,Z7507,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3470,(R Z7822 u64 64),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z4564 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1703 65),(R (R Z5619 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z6780,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z361 68),Z3713,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1158,(R (R Z4987 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5768 u112 112),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2786 117),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z615,Z3878,Z615,Z615⟩,⟨(R u74 Z1326 74),(R (R Z5243 u32 32) u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u121 Z2128 121),Z6046,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),Z7348,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z785 78),Z4312,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1473,(R (R Z5439 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6446 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3180 u64 64),Z7576,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3534,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),Z4632,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1760 u66 66),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2714 u124 124),Z6854,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3759,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5048 u124 124),Z1182,Z1182⟩,⟨(R Z1971 u110 110),Z5807,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7201 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4092,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1364,Z5331,Z1364,Z1364⟩,⟨(R Z2183 u110 110),Z6206,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2951 57),(R Z7422 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z885,(R Z4396 u112 112),Z885,Z885⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5503 u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R u111 Z2450 111) u112 112),(R Z6530 u64 64),(R (R u111 Z2450 111) u112 112),(R (R u111 Z2450 111) u112 112)⟩,⟨(R Z3237 u47 47),Z7647,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3331,(R (R Z7701 u46 46) u110 110),(R u65 Z29 65)⟩,⟨Z930,(R (R (R Z4443 u32 32) u96 96) u112 112),Z930,Z930⟩,⟨Z1570,Z5560,Z1570,Z1570⟩,⟨Z2585,(R (R Z6638 u46 46) u110 110),Z2585,Z2585⟩⟩,⟨⟨(R Z277 u66 66),Z3593,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1101,Z4704,Z1101,Z1101⟩,⟨(R u4 Z1825 4),Z5666,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z6940,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z529,Z3823,Z529,Z529⟩,⟨(R Z1233 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2045,(R Z5854 u124 124),Z2045,Z2045⟩,⟨Z2901,Z7257,Z2901,Z2901⟩⟩,⟨⟨Z719,Z4200,Z719,Z719⟩,⟨Z1393,Z5373,Z1393,Z1393⟩,⟨(R u111 Z2234 111),Z6306,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3012 57),Z7472,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3384,(R Z7786 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z968,(R (R Z4468 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1600 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2661,(R Z6710 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z328,Z3651,Z328,Z328⟩,⟨Z1127,(R Z4963 u124 124),Z1127,Z1127⟩,⟨(R u68 Z1862 68),(R Z5705 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R (R Z6997 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3860,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1279 121),(R Z5215 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5974,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),Z7293,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4261 u32 32) u96 96),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R Z1444 u124 124),(R (R Z5418 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2268,Z6382,Z2268,Z2268⟩,⟨Z3076,Z7520,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3477,(R (R Z7833 u46 46) u110 110),(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),Z4588,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1726,(R (R Z5623 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2681,(R (R Z6789 u46 46) u110 110),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z372 68),Z3722,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1164,Z4997,Z1164,Z1164⟩,⟨(R u117 Z1917 117),Z5775,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z7177,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z627 78),Z3882,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u74 Z1331 74),Z5268,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2157 u46 46),Z6074,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2939 121),(R (R Z7366 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z833,(R (R Z4320 u32 32) u96 96),Z833,Z833⟩,⟨Z1485,(R Z5451 u124 124),Z1485,Z1485⟩,⟨(R u111 Z2336 111),Z6486,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3197,(R Z7587 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3548,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1058 117),Z4648,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1764 u66 66),(R (R Z5639 u32 32) u96 96),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R Z2718 u124 124),Z6902,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 (R u74 Z467 74) 78),Z3763,(R u78 (R u74 Z467 74) 78),(R u78 (R u74 Z467 74) 78)⟩,⟨Z1195,Z5053,Z1195,Z1195⟩,⟨(R Z1975 u110 110),Z5813,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7218,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R Z4112 u124 124),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1372,(R (R Z5340 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2212 u47 47),(R (R Z6218 u46 46) u110 110),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2955 57),Z7428,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z892,(R Z4412 u124 124),Z892,Z892⟩,⟨Z1533,Z5508,Z1533,Z1533⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6553 u46 46) u110 110),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3246,(R (R Z7656 u46 46) u110 110),Z3246,Z3246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41240 ok41240)
