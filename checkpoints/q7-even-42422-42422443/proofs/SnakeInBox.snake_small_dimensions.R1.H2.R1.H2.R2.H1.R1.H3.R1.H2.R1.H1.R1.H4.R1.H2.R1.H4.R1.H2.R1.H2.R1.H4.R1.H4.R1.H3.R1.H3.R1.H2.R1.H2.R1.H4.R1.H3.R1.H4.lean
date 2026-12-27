import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s33517 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 7231952427191074488352) (lf 90117)) (node (lf 4228112399) (lf 783713203023888414) (lf 4228112399) (lf 4228112399)) (node (lf 12819226783) (lf 1144050653250650190) (lf 12819226783) (lf 12819226783)) (node (lf 108807751488355205353373736) (lf 1152999579327774732) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1384581) (lf 3457387) (lf 7010591507102250238000) (lf 1384581)) (node (lf 3825606697) (lf 1144001175227432990) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 124805308178464) (lf 7047094345) (lf 7047094345)) (node (lf 17114718439) (lf 6124994650483552600078) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1144009971924451374) (lf 1153040265150922822) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 1144013269854961716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728709) (lf 1022431474689376278) (lf 1728709) (lf 1728709)) (node (lf 8523817079) (lf 7674566191972782178324) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393367) (lf 139646903238734) (lf 12416393367) (lf 12416393367)) (node (lf 16577405095) (lf 1026922977944174650) (lf 16577405095) (lf 16577405095)) (node (lf 8523538463) (lf 1130506872374657072) (lf 8523538463) (lf 8523538463)) (node (lf 1148555360443678910) (lf 7674638250666331865110) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335429) (lf 3506491) (lf 7305793446681575456800) (lf 1335429)) (node (lf 855771350710796430) (lf 7896044219945569435678) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441185969646010416) (lf 9150621006130030886998) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9150666052579047833768) (lf 7969669056758351577100) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403029131) (lf 3187075) (lf 7674728336952530599984) (lf 10403029131)) (node (lf 3959775267) (lf 95663954690094) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 1044959917515800588) (lf 6107553867) (lf 6107553867)) (node (lf 132506789224625) (lf 7231862345302922264590) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 1080962875541815348) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849681) (lf 1080962874132398132) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106488855) (lf 140752723329050) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 7674638249566820237332) (lf 2039929) (lf 2039929))) (node (node (lf 10671579275) (lf 139646433181701) (lf 10671579275) (lf 10671579275)) (node (lf 3825639465) (lf 1080981565829988428) (lf 3825639465) (lf 3825639465)) (node (lf 59930162274341) (lf 1022435875017654328) (lf 59930162274341) (lf 59930162274341)) (node (lf 3383707) (lf 1153040261929697302) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3260743) (lf 1153018272636338212) (lf 565253)) (node (lf 8338730055520019054755) (lf 1035914782559551518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 1144040757645852762) (lf 55530236715075) (lf 55530236715075)) (node (lf 1958115) (lf 1153011673955860492) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 8926265351) (lf 7674728341350577111096) (lf 1171471)) (node (lf 15906250917) (lf 1035923578652721198) (lf 15906250917) (lf 15906250917)) (node (lf 1712209) (lf 936826794463068174) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7674701296663068655630) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 102263642095674) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 1144013269855338548) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1044959918857977888) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238713) (lf 7674737328758622568468) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1548443) (lf 139647037456480) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665770) (lf 1144039658134208588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273252903) (lf 936853182742134846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260687) (lf 7674692296060883664922) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598023) (lf 3490139) (lf 6789194543922755797030) (lf 598023)) (node (lf 10847144904496058220550) (lf 1026907583170740254) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023060679) (lf 1117024657037197408) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974509) (lf 1153024868095590412) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 1144001175831429150) (lf 8560226102284798001212) (lf 1187857)) (node (lf 26941189316623) (lf 9371783757939645825076) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027391120) (lf 1022425976996937748) (lf 14027391120) (lf 14027391120)) (node (lf 1859763) (lf 7231799298206673846292) (lf 1859763) (lf 1859763))) (node (node (lf 118208171532435) (lf 117656804573262) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 963872581281824826) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510305359) (lf 140754334023716) (lf 6510305359) (lf 6510305359)) (node (lf 1007675) (lf 7010483406417541988374) (lf 1007675) (lf 1007675))) (node (node (lf 2214846491) (lf 131950321827952) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 126450683084878) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243941) (lf 140754334302278) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195163) (lf 6936723457217891975200) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155655) (lf 3260721) (lf 7010609512704666730528) (lf 155655)) (node (lf 88521357582479) (lf 9371729702649489375262) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 1080981565830021206) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789404873) (lf 6493920523659648335884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1646737) (lf 3408241) (lf 1153022671488221232) (lf 1646737)) (node (lf 11879653543) (lf 810743596881182766) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 1022401787203895308) (lf 14564270279) (lf 14564270279)) (node (lf 62129454063665) (lf 5903651735997144842254) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 98961147199495) (lf 1153049062452035672) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 8855401024664405458996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007257) (lf 140754333909014) (lf 2007257) (lf 2007257)) (node (lf 8523800663) (lf 6789140490831622602772) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 117656804655190) (lf 14563877013) (lf 14563877013)) (node (lf 12013854871) (lf 1144016568390221882) (lf 12013854871) (lf 12013854871)) (node (lf 6510223393) (lf 1022425978875985968) (lf 6510223393) (lf 6510223393)) (node (lf 17249059064) (lf 7674674279463350894614) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1335431) (lf 3408193) (lf 8560181050895361425440) (lf 1335431)) (node (lf 6509830169) (lf 837756400431480862) (lf 6509830169) (lf 6509830169)) (node (lf 1441184869865881632) (lf 125351037239386) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 893003) (lf 6051252709085342334988) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3416479) (lf 1153030368069730352) (lf 11476787339)) (node (lf 1532075) (lf 95663954706478) (lf 1532075) (lf 1532075)) (node (lf 44535388872717) (lf 1022399588314824718) (lf 44535388872717) (lf 44535388872717)) (node (lf 8892402629997261095088) (lf 6936723447322287325198) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013756563) (lf 98965107212340) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8486529193584326639668) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1022413883174158368) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466033208) (lf 7231952420594004721684) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776339) (lf 125351037239301) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 6443188300) (lf 8120639513) (lf 8120639513)) (node (lf 107598678076771388835266596) (lf 1022421581634715708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3457357) (lf 7231970443788607258660) (lf 1613957)) (node (lf 10773348921001831055364) (lf 1144001175227056158) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11953940559313576148996) (lf 136347764326490) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859787) (lf 7010555458514021908492) (lf 1859787) (lf 1859787))) (node (node (lf 81605370651179753903570950) (lf 810734803271188510) (lf 1153035866164822072) (lf 81605370651179753903570950)) (node (lf 12684927117) (lf 1144009971320225838) (lf 12684927117) (lf 12684927117)) (node (lf 62128917192783) (lf 140752723230734) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 1153029266276384782) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 8926117964) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 102261024456762) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584074776) (lf 1022413883442593828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303956054201) (lf 1153049057888632852) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12684894349) (lf 1117018060839911524) (lf 12684894349) (lf 12684894349)) (node (lf 105016045559963) (lf 117654187327566) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777063) (lf 140752723623998) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195157) (lf 1153035864151556122) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3375461) (lf 7674674288259443916838) (lf 598033)) (node (lf 15503532199) (lf 86869740879902) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 1144050653250650208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523751535) (lf 1153029266142167052) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 95666437734446) (lf 7674728344649111994430) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 98962489573428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131955422724240) (lf 1044959918052671508) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389599349) (lf 5903651739295679725588) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 9060433998) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 1026922976333479994) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8523620439) (lf 1130506871703568422) (lf 8523620439) (lf 8523620439)) (node (lf 14020088513050675347516) (lf 8560009908611962896406) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121423) (lf 1144046255808168048) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341807) (lf 139646433230926) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642343) (lf 140752723771472) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211553) (lf 8560036935707285307424) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 8560136014899087638560) (lf 286731)) (node (lf 105014032031895) (lf 810734800385507358) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325425) (lf 1026938369496318038) (lf 4228325425) (lf 4228325425)) (node (lf 136905372803301) (lf 8559955859918876213260) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793767374980) (lf 3539313) (lf 7674692308155511570480) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 7896044228741662457902) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 1022413881831981068) (lf 15638012101) (lf 15638012101)) (node (lf 141303419363561) (lf 6125039686479826386958) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812111379) (lf 963869285229969460) (lf 1812111379) (lf 1812111379)) (node (lf 7583703087) (lf 98962489688116) (lf 7583703087) (lf 7583703087)) (node (lf 16443449493) (lf 1022418280818081818) (lf 16443449493) (lf 16443449493)) (node (lf 16712130775) (lf 8560027921910960783380) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969822190145161576596) (lf 117656670666838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577257623) (lf 126450682937420) (lf 16577257623) (lf 16577257623)) (node (lf 843875) (lf 1044959919931719728) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 7674692293861860409366) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1153040262600785952) (lf 1335443)) (node (lf 10805829777) (lf 86867459014686) (lf 10805829777) (lf 10805829777)) (node (lf 13356277955) (lf 8322285658) (lf 13356277955) (lf 13356277955)) (node (lf 811051) (lf 7010483400919983849484) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 1153040263674527792) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 963865983809404974) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 1022407284896333838) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974965) (lf 7010555459613533536270) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 102261024309253) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482931) (lf 9371972909123995729972) (lf 1482931) (lf 1482931)) (node (lf 135804116066455) (lf 1130506871300915232) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956299961) (lf 7010609506107596963860) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805797005) (lf 131950321729632) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 125351037239372) (lf 16711622837) (lf 16711622837)) (node (lf 134705812644005) (lf 1130512370738184252) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 7674584209669826576410) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3244369) (lf 7674701308757696561188) (lf 581639)) (node (lf 15369281699) (lf 963857189998084126) (lf 15369281699) (lf 15369281699)) (node (lf 1026930679425286276) (lf 1080989262411497568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023323630321834) (lf 8560081960708442816524) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 87420906365067) (lf 86870479028254) (lf 7674701321951836094524) (lf 87420906365067)) (node (lf 1062952877965000844) (lf 9372062977818008420398) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62127843418129) (lf 1022405086275698708) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056439) (lf 1153040261392826382) (lf 2056439) (lf 2056439))) (node (node (lf 10256777031044749778950) (lf 117656804573260) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 93091568025196665124454420) (lf 102260621819962) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 1022424878559035428) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 6789095455934860443670) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220749) (lf 1144039658604183652) (lf 1220749) (lf 1220749)) (node (lf 9224218816401005428890) (lf 117656066375758) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407143297191) (lf 1022435875822960708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 6936714450018637217824) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 7305766428382346068006) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 1026907584781385758) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9372026978707803340900) (lf 4899528773) (lf 4899528773)) (node (lf 7449927759) (lf 1153049057351761932) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 1026916381478387758) (lf 1153035866567475262) (lf 3288604689)) (node (lf 97318524477583) (lf 1144013269854945332) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 1022405086409916438) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 1153006176934510612) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 126450682937349) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 102262903619642) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523620383) (lf 936839988602601510) (lf 8523620383) (lf 8523620383)) (node (lf 2089087) (lf 7674584207470803320854) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870935) (lf 1144050653854679160) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 1080990361923141710) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642341) (lf 140752723837016) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 7010555469509138186272) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 7674701306558673305632) (lf 548899)) (node (lf 720663361889681550) (lf 810734802667208734) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4094107681) (lf 117656066457686) (lf 4094107681) (lf 4094107681)) (node (lf 9150666052579048063176) (lf 6493929530858903093260) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885787659) (lf 3252619) (lf 7674701315354766327856) (lf 2885787659)) (node (lf 15637881001) (lf 9371783754641110941742) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1022424876948422668) (lf 1663051) (lf 1663051)) (node (lf 141303419347177) (lf 7010483402019495477262) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570256915) (lf 98965106982964) (lf 5570256915) (lf 5570256915)) (node (lf 11879702697) (lf 98964368736308) (lf 11879702697) (lf 11879702697)) (node (lf 1098997070428668052) (lf 1022425977399590938) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2089207) (lf 6789194534027151147028) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707987) (lf 8926265434) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107986675349635222) (lf 117653784674380) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1859747) (lf 1022424879901212728) (lf 1859747) (lf 1859747)) (node (lf 3326211) (lf 7674728322658879438870) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3342661) (lf 6789194542823244169252) (lf 1089541)) (node (lf 11208532131) (lf 1144001175227039774) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 125352647884890) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 1153009474932572172) (lf 1941731) (lf 1941731))) (node (node (lf 1207006482650996740) (lf 3441023) (lf 1153024871048380472) (lf 1207006482650996740)) (node (lf 12685025451) (lf 1080959575597465646) (lf 12685025451) (lf 12685025451)) (node (lf 5436465167) (lf 1022420479036063758) (lf 5436465167) (lf 5436465167)) (node (lf 974947) (lf 8560117990604973473806) (lf 974947) (lf 974947))) (node (node (lf 1243022086067363844) (lf 1035930177937129530) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1532083) (lf 9150666023434607001652) (lf 1532083) (lf 1532083)) (node (lf 9076770979996205891734) (lf 882793496149786656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956283625) (lf 7231979442191768993812) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684845205) (lf 8926494816) (lf 12684845205) (lf 12684845205)) (node (lf 136901614280857) (lf 8322285644) (lf 136901614280857) (lf 136901614280857)) (node (lf 8707908163813707907236) (lf 1130531062436134972) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326221) (lf 8560081968405024210970) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3227993) (lf 7674737337554715590692) (lf 1630343)) (node (lf 1368103) (lf 1080950779504443422) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1080990361923141728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 8560117989505461846028) (lf 8389501029) (lf 8389501029))) (node (node (lf 711647915559436422) (lf 1026907585385365534) (lf 7674728343549600366652) (lf 711647915559436422)) (node (lf 26941189349415) (lf 837768492777685044) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901283135817486237712) (lf 1022418280415428628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056419) (lf 6051207677487115059220) (lf 2056419) (lf 2056419))) (node (node (lf 118207768879251) (lf 126452763508812) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 1116994970222968890) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711884953) (lf 936838890701586468) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 6125039690877872898070) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 126452763689062) (lf 1302559) (lf 1302559)) (node (lf 8389107771) (lf 131948912263246) (lf 8389107771) (lf 8389107771)) (node (lf 8781695141208057757862) (lf 1022431477910601798) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277079) (lf 8560027928508030550048) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3228009) (lf 8560226090190170095654) (lf 1384583)) (node (lf 7046766631) (lf 1080950780309930014) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 9372063008604333998182) (lf 5436416069) (lf 5436416069)) (node (lf 7449731119) (lf 6936642382528994508814) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 1116988373152940039) (lf 8560181070686570725444) (lf 10805715087)) (node (lf 96218744414351) (lf 1035926877187457076) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 1022413882503069718) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 6789122476433113088020) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 131950455947342) (lf 3825475609) (lf 3825475609)) (node (lf 12819308711) (lf 1080966172667281466) (lf 12819308711) (lf 12819308711)) (node (lf 8523571279) (lf 140752723427366) (lf 8523571279) (lf 8523571279)) (node (lf 1153061709118619886) (lf 6789194535126662774806) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 4228112411) (lf 783713201681711134) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 1117024657037197390) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738601) (lf 5903597691702104670220) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162407) (lf 8560081971703559094304) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 7674674284960909033504) (lf 155653)) (node (lf 88521357615255) (lf 8486285987109820284958) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 139646433460302) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 5534689831825006821388) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1646725) (lf 3506539) (lf 7231952435987167510576) (lf 1646725)) (node (lf 7046832169) (lf 810743595539005486) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 1022395190134030348) (lf 7047159881) (lf 7047159881)) (node (lf 16040911023) (lf 7231799294908138962958) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 837768495663366196) (lf 1153049061244076102) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 963869282344288308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728661) (lf 1022435872735952918) (lf 1728661) (lf 1728661)) (node (lf 8121147495) (lf 8560009907512451268628) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877015) (lf 139646433083399) (lf 14563877015) (lf 14563877015)) (node (lf 16577405079) (lf 9371972912422530613306) (lf 16577405079) (lf 16577405079)) (node (lf 8523472927) (lf 1022421580829409328) (lf 8523472927) (lf 8523472927)) (node (lf 141304358969585) (lf 7969786155846221561878) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1597573) (lf 3522875) (lf 7674728328156437577760) (lf 1597573)) (node (lf 1318945) (lf 837756398149779486) (lf 1318945) (lf 1318945)) (node (lf 1441185969646010400) (lf 1035945570361720918) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9150666052578913616040) (lf 8559964867118130970636) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476770955) (lf 3219847) (lf 8560172052492199690288) (lf 11476770955)) (node (lf 3959775243) (lf 95665833738286) (lf 3959775243) (lf 3959775243)) (node (lf 13624688778) (lf 140752723214348) (lf 13624688778) (lf 13624688778)) (node (lf 141303419117745) (lf 7674584203072756809742) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 1116991672560844852) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 1116991671688233012) (lf 16174686377) (lf 16174686377)) (node (lf 5839052823) (lf 140754333941786) (lf 5839052823) (lf 5839052823)) (node (lf 66527500640313) (lf 7969786154746709934100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550660251) (lf 139646903238746) (lf 12550660251) (lf 12550660251)) (node (lf 3825639449) (lf 1117010363385823308) (lf 3825639449) (lf 3825639449)) (node (lf 64328208785445) (lf 1044959920468590648) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178761) (lf 1153049058022850582) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3293511) (lf 7674674287159932289060) (lf 1155205)) (node (lf 1351717) (lf 1080950779504345118) (lf 1351717) (lf 1351717)) (node (lf 55530505150531) (lf 1117024657037197402) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056431) (lf 7305658327697637818380) (lf 2056431) (lf 2056431))) (node (node (lf 25840603766799) (lf 126452897726469) (lf 8560172056890246201400) (lf 25840603766799)) (node (lf 12685025421) (lf 1080959575597514798) (lf 12685025421) (lf 12685025421)) (node (lf 44535523156041) (lf 1022431474152505358) (lf 44535523156041) (lf 44535523156041)) (node (lf 679987) (lf 1153025967741452302) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 1144016568860000314) (lf 12147957909) (lf 12147957909)) (node (lf 29140480991253) (lf 102259816497210) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438467608) (lf 140752723378208) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641107641) (lf 1153030366190682132) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805747853) (lf 1035953265466703877) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550665754) (lf 131949717749836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798918) (lf 1022431477373730878) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293455) (lf 1153024869035114522) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598021) (lf 3318163) (lf 6936768496512700645414) (lf 598021)) (node (lf 10847144907794660253702) (lf 1035914782559698974) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023044291) (lf 131949717749856) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941733) (lf 7231979437793722482700) (lf 1941733) (lf 1941733))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 1153035866433257532) (lf 1140973581)) (node (lf 34637904994319) (lf 98961281613876) (lf 34637904994319) (lf 34637904994319)) (node (lf 131955422724240) (lf 936830092997951508) (lf 131955422724240) (lf 131955422724240)) (node (lf 1728691) (lf 7674521155976508391444) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 6040436741) (lf 14429642899) (lf 14429642899)) (node (lf 134702591025317) (lf 8855401027962940342330) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523620443) (lf 1022413883576811558) (lf 8523620443) (lf 8523620443)) (node (lf 2089211) (lf 7231844335302459260950) (lf 2089211) (lf 2089211))) (node (node (lf 18144022421519) (lf 1144046255204073477) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548475) (lf 131948912312398) (lf 1548475) (lf 1548475)) (node (lf 66527500755045) (lf 1022435876628267088) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244315) (lf 7010510433512864399392) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 7305757417884556427296) (lf 286727)) (node (lf 105014166282391) (lf 6862999530218191224862) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358201) (lf 1117010363385856086) (lf 4228358201) (lf 4228358201)) (node (lf 132506789404841) (lf 7231790286609372577804) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1384601) (lf 3441009) (lf 7010609521500759752752) (lf 1384601)) (node (lf 12416524455) (lf 9150395804158429397038) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1022405085738827788) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510992464) (lf 7010456380421731205134) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 98965106819124) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 9150548929844295155764) (lf 1450033) (lf 1450033)) (node (lf 1777813) (lf 1022405086678351898) (lf 1777813) (lf 1777813)) (node (lf 7986798679) (lf 7010501419716539875348) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 12819161239) (lf 6040436812) (lf 12819161239) (lf 12819161239)) (node (lf 53332287299617) (lf 936845486160740400) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249059056) (lf 8560117995003019984918) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1597575) (lf 3440961) (lf 1153030366995988512) (lf 1597575)) (node (lf 6509830161) (lf 9371783745845017919518) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 126450683084890) (lf 1597507) (lf 1597507)) (node (lf 892971) (lf 6493974566855176880140) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3441021) (lf 7969930285327948841008) (lf 13624270987)) (node (lf 1400971) (lf 1035923578652573742) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531386436) (lf 1022401787338113038) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464107209818288) (lf 7674593210272011567118) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161240211) (lf 1144013270325116980) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 8855464075059188760628) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1130500274231050272) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543862660726840) (lf 7674674278363839266836) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 102815008776331) (lf 125353251864672) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 131948912263244) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 130307766132933) (lf 1130507972691607612) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293449) (lf 7674566195271317061658) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3457359) (lf 7674692301558441803812) (lf 122887)) (node (lf 88255274414891845003001860) (lf 963857187716382750) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755716) (lf 1144050653250650202) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859755) (lf 7231916387398939181068) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723237347941498886) (lf 86870478929950) (lf 1153049060304551992) (lf 81605370723237347941498886)) (node (lf 846773498378748044) (lf 8486529190285791756334) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62127843434513) (lf 140754333843470) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007267) (lf 1153030365788028942) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 5235113991) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 33538661720085) (lf 1026922976333365306) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900407449987383320) (lf 1022418281489170468) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136904835801273) (lf 5903651740395191353366) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319053) (lf 1117018059967332359) (lf 1319053) (lf 1319053)) (node (lf 105015911276699) (lf 1026938369496236110) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288199) (lf 140754334236734) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227925) (lf 1153040262198132762) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335897) (lf 3391845) (lf 8560118003799113007142) (lf 335897)) (node (lf 127005338427555) (lf 1144001175227203614) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035945575462789254) (lf 139646433460320) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584211023) (lf 8560226075896518934540) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 95666571952174) (lf 7969876249829001691198) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 1080962874132234292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 140752723279892) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 6493947549655459119124) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910037) (lf 8926265422) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 1035930175722438714) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272543) (lf 1022421580158320678) (lf 6510272543) (lf 6510272543)) (node (lf 1711436586065756220) (lf 1153009475603660822) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2214846479) (lf 136348368339064) (lf 2214846479) (lf 2214846479)) (node (lf 4228341791) (lf 1035953265466703950) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243913) (lf 140751448006736) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244321) (lf 1153012774809681952) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 1153024869437767712) (lf 548875)) (node (lf 105014032031887) (lf 810734800788160542) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228325409) (lf 1035945568885276758) (lf 4228325409) (lf 4228325409)) (node (lf 136904835899593) (lf 1153002877862707212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 3359091) (lf 7969840213335401267248) (lf 1138699)) (node (lf 15637749925) (lf 837765194242801710) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 1022418279878557708) (lf 14564335817) (lf 14564335817)) (node (lf 132507192074449) (lf 6493974567954688507918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 98964972716084) (lf 3422724115) (lf 3422724115)) (node (lf 7583703081) (lf 1026919677798596660) (lf 7583703081) (lf 7583703081)) (node (lf 1613973) (lf 1022420479841370138) (lf 1613973) (lf 1613973)) (node (lf 2040055) (lf 1153011674492731412) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 117656804884566) (lf 1269787) (lf 1269787)) (node (lf 855785096216887446) (lf 136347495546956) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1876195) (lf 140752723509296) (lf 1876195) (lf 1876195)) (node (lf 3227907) (lf 8560136009401529499670) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1153049058693939232) (lf 1597587)) (node (lf 88521290481808) (lf 86867861667870) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624713411) (lf 139646433230938) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 7231844329804901122060) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3359103) (lf 1153049059767681072) (lf 1155085)) (node (lf 12550758563) (lf 963865984212058158) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139599) (lf 1022408384407977998) (lf 44535523139599) (lf 44535523139599)) (node (lf 958563) (lf 7674638246268285353998) (lf 958563) (lf 958563))) (node (node (lf 1243006692703223812) (lf 1026922978548154426) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12550840499) (lf 8855473082258443518004) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068102) (lf 1022421579755667488) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775456473) (lf 7231970434992514236436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12684894363) (lf 136348368306272) (lf 12684894363) (lf 12684894363)) (node (lf 16711622825) (lf 126450683084876) (lf 16711622825) (lf 16711622825)) (node (lf 128108474179749) (lf 1022431477239513148) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 6936768489915630878746) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3260753) (lf 7969849213937586257956) (lf 1171591)) (node (lf 12148088997) (lf 9371909846634584522782) (lf 12148088997) (lf 12148088997)) (node (lf 1630279) (lf 1117018059967332448) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 1153018271025725452) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938927759) (lf 86867861291013) (lf 7969849227131725791292) (lf 96217938927759)) (node (lf 1062952877562298508) (lf 1144009971320455214) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62128917192777) (lf 1022407285298987028) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 1153049057485979662) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 8926265420) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93091568025198314593222676) (lf 102261024473146) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136903762043081) (lf 1022425978070679588) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 7010456384819777716246) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1548437) (lf 1144039658134208519) (lf 1548437) (lf 1548437)) (node (lf 9224227823600260169882) (lf 1144031961552699470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805189808295) (lf 1044959921273897028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 7010501426313609642016) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1106053) (lf 3424615) (lf 7305793449980110340134) (lf 1106053)) (node (lf 2751782949) (lf 9371972897029367824414) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 9372063007504822370404) (lf 5436416071) (lf 5436416071)) (node (lf 7449927727) (lf 5534689832924518449166) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 1035923580733145134) (lf 1153040264614051902) (lf 5436088337)) (node (lf 131403519221927) (lf 98962086936628) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728707) (lf 1130491477466808342) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 6051252713483388846100) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 126450682937351) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 1144016568389943354) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107619407) (lf 1022431475763118118) (lf 6107619407) (lf 6107619407)) (node (lf 14093884496544902529086) (lf 8560027923010472411158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080595991) (lf 139646903238780) (lf 2080595991) (lf 2080595991)) (node (lf 8523341855) (lf 1117019159478976590) (lf 8523341855) (lf 8523341855)) (node (lf 62129454227529) (lf 140754334449752) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227941) (lf 7231916398394055458848) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 7969849211738563002400) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 9371756724247253647390) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4094042145) (lf 1144031961552781398) (lf 4094042145) (lf 4094042145)) (node (lf 9150666052579048063144) (lf 6789077436038792790028) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812062219) (lf 3408249) (lf 7969849220534656024624) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 95662746730542) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 1022425976460066828) (lf 5302231115) (lf 5302231115)) (node (lf 132507057856721) (lf 7674566188674247294990) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 1026919680013271092) (lf 10134659219) (lf 10134659219)) (node (lf 11879702673) (lf 1144013269855060020) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1022431474957811738) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 6936768486617095995412) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224882845061103626) (lf 9060483162) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1107989974287171734) (lf 117654187327564) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1876069) (lf 1022425979412856888) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 8560172038198548529174) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3162439) (lf 6936768495413189017636) (lf 106501)) (node (lf 11476967587) (lf 963857187447881758) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1144039658134208602) (lf 14161633475) (lf 14161633475)) (node (lf 2056429) (lf 6789140486433576091660) (lf 2056429) (lf 2056429))) (node (node (lf 9731940491) (lf 3473791) (lf 7231979461982978293816) (lf 9731940491)) (node (lf 11879669901) (lf 95665833852974) (lf 11879669901) (lf 11879669901)) (node (lf 5302214671) (lf 1022421578547707918) (lf 5302214671) (lf 5302214671)) (node (lf 974931) (lf 1153022669206519822) (lf 974931) (lf 974931))) (node (node (lf 10268876947) (lf 1080966174076698682) (lf 10268876947) (lf 10268876947)) (node (lf 1466531) (lf 9372026952319524274228) (lf 1466531) (lf 1466531)) (node (lf 1108004270018969750) (lf 1022425977802244128) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956283609) (lf 1153025968144105492) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269909) (lf 9060712544) (lf 1269909) (lf 1269909)) (node (lf 1116994424494424216) (lf 139646433230924) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9003056068993060733092) (lf 140752723607612) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162383) (lf 1153018271965249562) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3277145) (lf 8560226089090658467876) (lf 139271)) (node (lf 56628003282983) (lf 1116979577060278302) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 1117019159478976608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 1153022669072302092) (lf 7315693645) (lf 7315693645))) (node (node (lf 783705509597364358) (lf 1080950780913909790) (lf 8560172059089269456956) (lf 783705509597364358)) (node (lf 34637904994347) (lf 837768493180338228) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901350691461298454544) (lf 1022420479438716948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056403) (lf 6493929535256949604372) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 131950321729612) (lf 10671562903) (lf 10671562903)) (node (lf 103915996995749) (lf 102262903521338) (lf 103915996995749) (lf 103915996995749)) (node (lf 1117012018962432152) (lf 1022435873675477028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1024123) (lf 6493974572352735019030) (lf 1024123) (lf 1024123))) (node (node (lf 18144022454295) (lf 126452897906790) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860085) (lf 136347495645262) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 1022435875957178438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293463) (lf 1153011675298037792) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3309929) (lf 1153035864956862502) (lf 1646727)) (node (lf 3288670245) (lf 9372026940224896368670) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 1144040757646032998) (lf 5973286981) (lf 5973286981)) (node (lf 16175194343) (lf 7674512145478718750734) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 95666438111278) (lf 1153035866970128452) (lf 11879456911)) (node (lf 105015105904783) (lf 1080962874132250676) (lf 105015105904783) (lf 105015105904783)) (node (lf 1777875) (lf 1022418280549646358) (lf 1777875) (lf 1777875)) (node (lf 2007269) (lf 6936696429023057936404) (lf 2007269) (lf 2007269))) (node (node (lf 5972959257) (lf 8926494798) (lf 5972959257) (lf 5972959257)) (node (lf 12819308695) (lf 1116994970223116346) (lf 12819308695) (lf 12819308695)) (node (lf 6107553823) (lf 140754334040102) (lf 6107553823) (lf 6107553823)) (node (lf 9445881521099734106302) (lf 6936768487716607623190) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 34636696838159) (lf 783713201815928862) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325087) (lf 131949717749838) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642281) (lf 6051171644292049518604) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 1153018272367902752) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 8560118000500578123808) (lf 548869)) (node (lf 88521357615247) (lf 9150368773764572102686) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 117654187360342) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 5903624713299868942348) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1253521) (lf 3285391) (lf 7674674293757002055728) (lf 1253521)) (node (lf 7046897705) (lf 810743595673223214) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 1022398488668962828) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 7674521152677973508110) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 837768495797583924) (lf 1153040265822011472) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 963869282746941492) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14161584277) (lf 1044959918186889238) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 1153009475469443092) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 139647037456462) (lf 10805780629) (lf 10805780629)) (node (lf 12819259559) (lf 9372026955618059157562) (lf 12819259559) (lf 12819259559)) (node (lf 6510288977) (lf 1130507971886301232) (lf 6510288977) (lf 6510288977)) (node (lf 141304291852528) (lf 1153018271696814102) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1138823) (lf 3350935) (lf 8560172043696106668064) (lf 1138823)) (node (lf 2214846481) (lf 837756398552432670) (lf 2214846481) (lf 2214846481)) (node (lf 1441185969645944864) (lf 9372062999808240975958) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 909421) (lf 1153003977374351372) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3375485) (lf 1153029268558086192) (lf 13624254603)) (node (lf 1433771) (lf 963865983540903982) (lf 1433771) (lf 1433771)) (node (lf 44535388921925) (lf 140754333827084) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445818464107210014928) (lf 8560027918612425900046) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 1116991671687872519) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 98964368785460) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 1022407286104293408) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164312) (lf 8560081965106489327636) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 139646433181703) (lf 12550627475) (lf 12550627475)) (node (lf 8120639541) (lf 117656066375756) (lf 8120639541) (lf 8120639541)) (node (lf 107598678076773038304280644) (lf 140752723574840) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 6493974574551758274586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3342663) (lf 8560118002699601379364) (lf 1220741)) (node (lf 55528894308389) (lf 1116979577060179998) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 131949717749850) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958091) (lf 6789194529629104635916) (lf 1958091) (lf 1958091))) (node (node (lf 43433863667727) (lf 8926494727) (lf 7674737348549831868472) (lf 43433863667727)) (node (lf 15906349233) (lf 1116988373153349678) (lf 15906349233) (lf 15906349233)) (node (lf 53331750412365) (lf 1022435872199081998) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 7305793436785970806798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253525) (lf 1144016568994218042) (lf 1253525) (lf 1253525)) (node (lf 33538930286629) (lf 963872580610654266) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691900407449987498008) (lf 140754333990944) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956185305) (lf 8560226080294565445652) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684894357) (lf 1035953267547095140) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550600218) (lf 139646433460300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563847118798886) (lf 1022435875420307518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326223) (lf 1153025968546758682) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204817) (lf 3490145) (lf 8560081975002093977638) (lf 204817)) (node (lf 11745435815) (lf 1080950779504492574) (lf 11745435815) (lf 11745435815)) (node (lf 963880284776317062) (lf 1144046255204073568) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 1153025967607234572) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 837765197128482862) (lf 1153040264479834172) (lf 2214731791)) (node (lf 34637770743823) (lf 963869282075770932) (lf 34637770743823) (lf 34637770743823)) (node (lf 16107839632) (lf 1022431474555158548) (lf 16107839632) (lf 16107839632)) (node (lf 9224480056518695862450) (lf 7969669061156398088212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 8926216270) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 963872583160873018) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510305311) (lf 1022418281623388198) (lf 6510305311) (lf 6510305311)) (node (lf 2056379) (lf 7674566193072293806102) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121431) (lf 1144046255673950320) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548469) (lf 136347495694414) (lf 1548469) (lf 1548469)) (node (lf 57731273498697) (lf 1044959922079203408) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277083) (lf 7305658338692754096160) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 7674692299359418548256) (lf 548871)) (node (lf 105014166282383) (lf 810734799445983262) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228358193) (lf 117656066408534) (lf 4228358193) (lf 4228358193)) (node (lf 136904835915977) (lf 7305577262904345001996) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1646745) (lf 3457393) (lf 7231970450385677025328) (lf 1646745)) (node (lf 15637749927) (lf 810743598760230958) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 1022407284762116108) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510992432) (lf 1153006176531857422) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 98964972617780) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 963869284625989684) (lf 3288719401) (lf 3288719401)) (node (lf 16443449541) (lf 1022407285701640218) (lf 16443449541) (lf 16443449541)) (node (lf 17114800375) (lf 7231862348601457147924) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 16577454247) (lf 6443089996) (lf 16577454247) (lf 16577454247)) (node (lf 1585320401054597152) (lf 1022431476434206768) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249009904) (lf 1153022669743390742) (lf 17249009904) (lf 17249009904)))) (node (node (node (lf 1204363) (lf 3522881) (lf 8560226086891635212320) (lf 1204363)) (node (lf 10625756950164884619280) (lf 86866653708318) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 131948912312410) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 6789122472035066576908) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3473789) (lf 8560226095687728234544) (lf 11476885643)) (node (lf 11745452195) (lf 95665833754670) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 1022405085873045518) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9445818464106941382832) (lf 1153012773601722382) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7748434236364146507923) (lf 1144013270459334708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 9150611980239078457396) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415255) (lf 1022418281220735008) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496542763149099064) (lf 8560117993903508357140) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 837756402512576650) (lf 125353386082400) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622761) (lf 8322236492) (lf 12416622761) (lf 12416622761)) (node (lf 130307766132901) (lf 1022424880169648188) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326217) (lf 1153009475872096282) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3490127) (lf 1153024869706203172) (lf 188423)) (node (lf 10773348927599102173188) (lf 963857188119035934) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13490495683) (lf 139646433460314) (lf 13490495683) (lf 13490495683)) (node (lf 2056363) (lf 7674638245168773726220) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723245044590043142) (lf 86867458637829) (lf 7231979464182001549372) (lf 81605370723245044590043142)) (node (lf 1062952877965000868) (lf 9371972905825460846638) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62127843418185) (lf 1022399588717477908) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 8560226076996030562318) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 117653516156933) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 1080966172667117626) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 1022420480512458788) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 6051225692985136201750) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1548449) (lf 125353252061284) (lf 1548449) (lf 1548449)) (node (lf 9224227824150620029098) (lf 1035945568885194830) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135805324288167) (lf 1022425980218163268) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 1153049058291286042) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598041) (lf 3424613) (lf 7010609516003201613862) (lf 598041)) (node (lf 15503581351) (lf 8486529181489698734110) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 9150621013826612281444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1153035863212032012) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 963865986829303854) (lf 1153029269497610302) (lf 3288473613)) (node (lf 97318524510351) (lf 1116991671688069172) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 140754333892628) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 6936669407425293664276) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797335) (lf 9060483150) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 1080966172667232314) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8523620431) (lf 1022424878693253158) (lf 8523620431) (lf 8523620431)) (node (lf 1711436586065690684) (lf 6789140491931134230550) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4228128799) (lf 1144050653720461432) (lf 4228128799) (lf 4228128799)) (node (lf 8523341883) (lf 1117018059967332430) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243881) (lf 140754334384208) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277089) (lf 6789194540624220913696) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 7231979448788838760480) (lf 286739)) (node (lf 105014031999119) (lf 8412526032412612132894) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228259873) (lf 1080981565830070358) (lf 4228259873) (lf 4228259873)) (node (lf 136905372803273) (lf 5903633720499123699724) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3424627) (lf 8560136023695180660784) (lf 1006739467)) (node (lf 12416589993) (lf 837765194645454894) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 1022420478901846028) (lf 15638077641) (lf 15638077641)) (node (lf 132507192074417) (lf 6789122473134578204686) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5570207763) (lf 98964972765236) (lf 5570207763) (lf 5570207763)) (node (lf 7583703057) (lf 1080962874132348980) (lf 7583703057) (lf 7583703057)) (node (lf 2007189) (lf 1022421579353014298) (lf 2007189) (lf 2007189)) (node (lf 17114783975) (lf 6789149498030877360148) (lf 17114783975) (lf 17114783975))) (node (node (lf 32437673615379) (lf 1144031962022789206) (lf 32437673615379) (lf 32437673615379)) (node (lf 1107989974287270054) (lf 8322138188) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1892579) (lf 140754334122032) (lf 1892579) (lf 1892579)) (node (lf 3260675) (lf 1153024868766679062) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3260741) (lf 7010510435711887654948) (lf 1597603)) (node (lf 1335331) (lf 1080950779504328734) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1035953265466703962) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 7674566187574735667212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1206973497100812292) (lf 3383707) (lf 7010609525898806263864) (lf 1206973497100812292)) (node (lf 12550758539) (lf 963865986091106350) (lf 12550758539) (lf 12550758539)) (node (lf 5436465223) (lf 1022413881966198798) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 1153018271159943182) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 1026922978682372154) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 9150620987438333214772) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 1130507970812559392) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905775456441) (lf 7674692292762348781588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319067) (lf 136348502524000) (lf 1319067) (lf 1319067)) (node (lf 16711622809) (lf 131948912312396) (lf 16711622809) (lf 16711622809)) (node (lf 9003074085041039229124) (lf 1022435875286089788) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260685) (lf 7674638252865355120666) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3178841) (lf 7674728330355460833316) (lf 1237127)) (node (lf 15369412773) (lf 86867861782558) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 125352647884896) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 7231952416195958210572) (lf 8389533805) (lf 8389533805))) (node (node (lf 96217938911371) (lf 86867861291015) (lf 8560145037491505184828) (lf 96217938911371)) (node (lf 1062952877964951692) (lf 837768491838160948) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62128917192721) (lf 1022408384810631188) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023635) (lf 5682272796012252938260) (lf 2023635) (lf 2023635))) (node (node (lf 87421443301523) (lf 125353251864652) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447603) (lf 1035930175722340410) (lf 103916265447603) (lf 103916265447603)) (node (lf 136903762043033) (lf 936838889090973732) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 7231817313704694988822) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1548429) (lf 1144039658738401380) (lf 1548429) (lf 1548429)) (node (lf 1548349) (lf 6443188302) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394310) (lf 140752723673156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 7231862355198526914592) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3457383) (lf 7674728331454972461094) (lf 1187975)) (node (lf 3288670247) (lf 9150620975343705309214) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1144039658134405220) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 5682263785514463297550) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 1080959577006932014) (lf 1153049060707205182) (lf 5436219409)) (node (lf 105015240155279) (lf 98962489589812) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 1022407285433204758) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 6125039689778361270292) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 126452897726542) (lf 3825410069) (lf 3825410069)) (node (lf 12819308723) (lf 1026922976333529146) (lf 12819308723) (lf 12819308723)) (node (lf 8523571287) (lf 1022435873809694758) (lf 8523571287) (lf 8523571287)) (node (lf 141304358953151) (lf 6789149499130388987926) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696870927) (lf 139647037456508) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576082975) (lf 126452159529038) (lf 34638576082975) (lf 34638576082975)) (node (lf 62129454227497) (lf 140753059471464) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260709) (lf 7674638256163890004000) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 8560145022098342395936) (lf 1138821)) (node (lf 855771900802187406) (lf 837756397210255390) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 3825606689) (lf 9150611998930776129622) (lf 3825606689) (lf 3825606689)) (node (lf 8855486620552901755048) (lf 7231799293808627335180) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885902347) (lf 3424633) (lf 1153025970023153712) (lf 2885902347)) (node (lf 1400875) (lf 963865983540887598) (lf 1400875) (lf 1400875)) (node (lf 5167996995) (lf 1022431474018287628) (lf 5167996995) (lf 5167996995)) (node (lf 141303419314385) (lf 1153009475066789902) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 1026919677798285319) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 1026919677798645812) (lf 16174686383) (lf 16174686383)) (node (lf 5973401671) (lf 1022435873004388378) (lf 5973401671) (lf 5973401671)) (node (lf 2023655) (lf 7010555462912068419604) (lf 2023655) (lf 2023655))) (node (node (lf 10404368998033136959498) (lf 131950455947354) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107989973884518550) (lf 1026938369496236108) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 59930430971941) (lf 936849884207251512) (lf 59930430971941) (lf 59930430971941)) (node (lf 3514795) (lf 1153030366324899862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3211591) (lf 7674638258362913259556) (lf 172037)) (node (lf 12013838499) (lf 86867459031070) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1117019159478976602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941707) (lf 7010501415318493364236) (lf 1941707) (lf 1941707))) (node (node (lf 1155211) (lf 3539327) (lf 7674701319752812838968) (lf 1155211)) (node (lf 12685025445) (lf 1144009971320176686) (lf 12685025445) (lf 12685025445)) (node (lf 5302181903) (lf 1022424877082640398) (lf 5302181903) (lf 5302181903)) (node (lf 974899) (lf 7010609502809062080526) (lf 974899) (lf 974899))) (node (node (lf 12147925139) (lf 1116994971095728186) (lf 12147925139) (lf 12147925139)) (node (lf 1466515) (lf 1116991671956865076) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 1022431475360464928) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283577) (lf 7674728321559367811092) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684845197) (lf 139646903238752) (lf 12684845197) (lf 12684845197)) (node (lf 34638710399003) (lf 1035953265466703948) (lf 34638710399003) (lf 34638710399003)) (node (lf 9003074083391570215076) (lf 140754334220348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211535) (lf 7674674281662374150170) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204807) (lf 3342681) (lf 1153035864822644772) (lf 204807)) (node (lf 10846892702916925472774) (lf 86869740830750) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768226848774) (lf 126452159529056) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501005) (lf 7010609501709550452748) (lf 8389501005) (lf 8389501005))) (node (node (lf 783713206245908614) (lf 86870345089054) (lf 1153029269363392572) (lf 783713206245908614)) (node (lf 26941189349391) (lf 8412553066105004310580) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461164236816) (lf 1022421578950361108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056371) (lf 6789077440436839301140) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 8926494796) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 1144016568389845050) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388194831515674) (lf 1044959919126413348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1040507) (lf 6789122477532624715798) (lf 1040507) (lf 1040507))) (node (node (lf 18144022454287) (lf 1144040758115811430) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389107765) (lf 8322236494) (lf 8389107765) (lf 8389107765)) (node (lf 9076870067985174806694) (lf 1044959921408114758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326231) (lf 6494001599448057430048) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3359083) (lf 1153040263003439142) (lf 1187973)) (node (lf 3825541157) (lf 1116979577328959518) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 1144046255204171888) (lf 7047028805) (lf 7047028805)) (node (lf 17114734831) (lf 1153002877996924942) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 95666572329006) (lf 1153049061109858372) (lf 14026940559)) (node (lf 131404458745999) (lf 1116991671688085556) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564352197) (lf 1022424877619511318) (lf 14564352197) (lf 14564352197)) (node (lf 16443547829) (lf 7010483405318030360596) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893333) (lf 9060712526) (lf 10268893333) (lf 10268893333)) (node (lf 16577454265) (lf 102262903668794) (lf 16577454265) (lf 16577454265)) (node (lf 8523571231) (lf 1022418282294476848) (lf 8523571231) (lf 8523571231)) (node (lf 1153061709118619838) (lf 7010555464011580047382) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2080563215) (lf 7895990176750040891422) (lf 2080563215) (lf 2080563215)) (node (lf 17114325179) (lf 1144046255204073550) (lf 17114325179) (lf 17114325179)) (node (lf 108807751456828358694338600) (lf 6493893502061884063756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227943) (lf 6936804522011184791584) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 1153022670414479392) (lf 90119)) (node (lf 105014166282395) (lf 783713204902936606) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551768223) (lf 1035945568885227606) (lf 140200551768223) (lf 140200551768223)) (node (lf 136905372803303) (lf 6051198665889813790732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1384593) (lf 3375473) (lf 8560118009296671146032) (lf 1384593)) (node (lf 11342766245) (lf 810743596478529582) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 1022399588180606988) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 1153003977508569102) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 98961147199493) (lf 1153049061915164752) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 8412679166894570913844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777861) (lf 140752723296278) (lf 1777861) (lf 1777861)) (node (lf 8523800679) (lf 6493992585651732906004) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 117656804606038) (lf 12416393365) (lf 12416393365)) (node (lf 12819259543) (lf 9372062984415078187066) (lf 12819259543) (lf 12819259543)) (node (lf 6510288929) (lf 1022424879364341808) (lf 6510288929) (lf 6510288929)) (node (lf 141304291852528) (lf 7231952421693516349462) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1204359) (lf 3375425) (lf 1153029267484344352) (lf 1204359)) (node (lf 6509830175) (lf 9150422816960100646942) (lf 6509830175) (lf 6509830175)) (node (lf 1441185969377509408) (lf 1144031961553010774) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 893027) (lf 1153006176397639692) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3391869) (lf 7674737344151785357360) (lf 10403045515)) (node (lf 1400995) (lf 95663552053294) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1022398488803180558) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107210014896) (lf 1153011674090078222) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161207443) (lf 98964972994612) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026295952) (lf 1144013269855109172) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748119) (lf 1022408385615937568) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 1153018271562596372) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 139647037456474) (lf 12550627467) (lf 12550627467)) (node (lf 8120639529) (lf 1144031961552699468) (lf 8120639529) (lf 8120639529)) (node (lf 107598678076773038304280612) (lf 140754334187576) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 6936696432321592819738) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3375437) (lf 7010609514903689986084) (lf 1351813)) (node (lf 10773132748219717271556) (lf 86869740732446) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953832472922519257092) (lf 1144046255204073562) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958059) (lf 6936768482219049484300) (lf 1958059) (lf 1958059))) (node (node (lf 81604190059559036492267526) (lf 783713205506916382) (lf 8560226100085774745656) (lf 81604190059559036492267526)) (node (lf 15906250893) (lf 95665833902126) (lf 15906250893) (lf 15906250893)) (node (lf 62127843434573) (lf 1044959917650018318) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 7674728318260832927758) (lf 2023669) (lf 2023669))) (node (node (lf 1482901) (lf 5235113989) (lf 1482901) (lf 1482901)) (node (lf 33538930286613) (lf 102260621803578) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 1022408385884373028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185273) (lf 1153035863748902932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319061) (lf 1035953267681312868) (lf 1319061) (lf 1319061)) (node (lf 94905178115550791936065562) (lf 117653784674382) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563297027211302) (lf 1044959920871243838) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178773) (lf 8560226083593100328986) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335889) (lf 3514795) (lf 1153018272770555942) (lf 335889)) (node (lf 127005338443943) (lf 1116979577060327454) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035937878814244998) (lf 136347764326496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584211047) (lf 7674728317161321299980) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 95666437718062) (lf 1153049060572987452) (lf 3288473615)) (node (lf 34637770711055) (lf 98962086920244) (lf 34637770711055) (lf 34637770711055)) (node (lf 131955422724240) (lf 1022435872601735188) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007157) (lf 1153003977911222292) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 6040436743) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 102261024571450) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272591) (lf 1022420480646676518) (lf 6510272591) (lf 6510272591)) (node (lf 1711436586065756268) (lf 7969714098252183502870) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214846487) (lf 1144046255204073479) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 8322285646) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 140751447810128) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178785) (lf 7674593220167616217120) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 7969840204539308245024) (lf 155659)) (node (lf 87421577519247) (lf 810734799580200990) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228358177) (lf 1144031961552732246) (lf 4228358177) (lf 4228358177)) (node (lf 136904835915945) (lf 7674512144379207122956) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1646761) (lf 3482023) (lf 7305757426680649449520) (lf 1646761)) (node (lf 11879653541) (lf 837765193437495342) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1022408384273760268) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510795824) (lf 6051252710184853962766) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 98965106835508) (lf 1543675923) (lf 1543675923)) (node (lf 3288719377) (lf 9371909858729212428340) (lf 3288719377) (lf 3288719377)) (node (lf 14564237461) (lf 1022408385213284378) (lf 14564237461) (lf 14564237461)) (node (lf 16712130791) (lf 7674584206371291693076) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139161) (lf 1117010364392734806) (lf 14564139161) (lf 14564139161)) (node (lf 16577454231) (lf 125351037091916) (lf 16577454231) (lf 16577454231)) (node (lf 827491) (lf 1022435874480783408) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 7010609507207108591638) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1153035864554209312) (lf 1597579)) (node (lf 10805829785) (lf 963857187447865374) (lf 10805829785) (lf 10805829785)) (node (lf 5570617411) (lf 136347495694426) (lf 5570617411) (lf 5570617411)) (node (lf 909355) (lf 6936696424625011425292) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 3506557) (lf 1153035865627951152) (lf 13624369291)) (node (lf 12550791339) (lf 1144009971320078382) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 720654013959503886) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818463007429755056) (lf 6936768483318561112078) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220629) (lf 102263507484730) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 1026919679409291316) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 1022420480244023328) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956299993) (lf 1153022669609173012) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805797013) (lf 126450683084805) (lf 10805797013) (lf 10805797013)) (node (lf 12416622745) (lf 139646433181772) (lf 12416622745) (lf 12416622745)) (node (lf 134705812644037) (lf 1022425979681292348) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178765) (lf 6493992588950267789338) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3211601) (lf 7231979450987862016036) (lf 319495)) (node (lf 12148056227) (lf 8412679154799943008286) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 1035953265466703968) (lf 15369543875) (lf 15369543875)) (node (lf 1663147) (lf 7969786150348663422988) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723245044522893318) (lf 86867458637831) (lf 7305766440476973973564) (lf 81605370723245044522893318)) (node (lf 1062946280492531852) (lf 9372026949020989390894) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192781) (lf 1022401787740766228) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 1153035863346249742) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 117653516156935) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 1144016568389828666) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885015) (lf 1022421580024102948) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 6493947550754970746902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684796045) (lf 125353386279012) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029082) (lf 1080981565829988430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608413863) (lf 1022431477776384068) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 6789140497428692369440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598057) (lf 3457381) (lf 1153024869840420902) (lf 598057)) (node (lf 8486285992611741450374) (lf 9150611968144450551838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 9371981942711529554020) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 1153040261258608652) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 95666437881902) (lf 7969930293024530235454) (lf 5435957261)) (node (lf 105015240155303) (lf 98964368621620) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839151171) (lf 1022401787874983958) (lf 5839151171) (lf 5839151171)) (node (lf 8389566565) (lf 7231817312605183361044) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 125353386082382) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 1116994970223067194) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510207007) (lf 1022425978204897318) (lf 6510207007) (lf 6510207007)) (node (lf 14020088513050675347516) (lf 7231862349700968775702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 17044242358287) (lf 1144050653250650119) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 1144039658134208590) (lf 4228243487) (lf 4228243487)) (node (lf 66527500754985) (lf 1044959922616074328) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178789) (lf 6936768493214165762080) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3309881) (lf 7305766425083811184672) (lf 548883)) (node (lf 7010483411371519295630) (lf 9150395795362336374814) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094107697) (lf 1117010363385905238) (lf 4094107697) (lf 4094107697)) (node (lf 136905372803241) (lf 6051207673089068548108) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812045835) (lf 3539315) (lf 1153024870511509552) (lf 1812045835)) (node (lf 15637815465) (lf 837765196524503086) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 1022421578413490188) (lf 15638143177) (lf 15638143177)) (node (lf 141303419363537) (lf 6936696425724523053070) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812127763) (lf 98962489376775) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 1116991671688183860) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443285653) (lf 1022424877887946778) (lf 16443285653) (lf 16443285653)) (node (lf 17114783959) (lf 7674593213570546450452) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738740763) (lf 1144031962157006934) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974287270038) (lf 139646433083468) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1859779) (lf 1022420481854636088) (lf 1859779) (lf 1859779)) (node (lf 3293443) (lf 1153025968278323222) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7674593222366639472676) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 86869740716062) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1080989262411497562) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 8560009903114404757516) (lf 1958125) (lf 1958125))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 7674692312553558081592) (lf 9887797105876965343236)) (node (lf 11879669925) (lf 95663954804782) (lf 11879669925) (lf 11879669925)) (node (lf 44535523106831) (lf 1022418280012775438) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 7231952417295469838350) (lf 958515) (lf 958515))) (node (node (lf 1243022085866012676) (lf 1035930177802911802) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12148170899) (lf 9371981916323250487348) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 1022424878290599968) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775325369) (lf 1153024868632461332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094669) (lf 8322285573) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280873) (lf 136347495694412) (lf 136901614280873) (lf 136901614280873)) (node (lf 9003074085041039229092) (lf 1044959920737026108) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293453) (lf 7969786158045244817434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3211609) (lf 1153029267752779812) (lf 1368199)) (node (lf 8412526037914533249156) (lf 1035914782559649822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 1144039658134208608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 7674674273965792755724) (lf 7584194637) (lf 7584194637))) (node (node (lf 6420178585566483398790) (lf 86870479077406) (lf 1153025970828460092) (lf 6420178585566483398790)) (node (lf 1433647) (lf 837768491972378676) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1022413882368851988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 126450682920965) (lf 10268893331) (lf 10268893331)) (node (lf 101716973740197) (lf 1080966172667134010) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885001) (lf 1022431475628900388) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 1153006177068728342) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 846764701211852940) (lf 126452159528965) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094124085) (lf 126450683035726) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266394278) (lf 140754334285892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227927) (lf 7674584212968361459744) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3211625) (lf 1153029267886997542) (lf 1253511)) (node (lf 3825541159) (lf 9371981904228622581790) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 9372026979807314968678) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 5903624714399380570126) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 1116988374025961518) (lf 7674737355146901635140) (lf 9731956877)) (node (lf 131403519221903) (lf 1026919677798498356) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 1022408384944848918) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 6493974571253223391252) (lf 2040053) (lf 2040053))) (node (node (lf 5972893717) (lf 131950321729614) (lf 5972893717) (lf 5972893717)) (node (lf 12416606359) (lf 1035930175722487866) (lf 12416606359) (lf 12416606359)) (node (lf 6107619359) (lf 1044959919260631078) (lf 6107619359) (lf 6107619359)) (node (lf 141304358887615) (lf 7231871356900223533078) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080595983) (lf 6862972508620426952734) (lf 2080595983) (lf 2080595983)) (node (lf 69823216705583) (lf 1144040757645852750) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500738633) (lf 140754334580840) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309861) (lf 7969786161343779700768) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1153025968949411872) (lf 1204357)) (node (lf 855771900802154638) (lf 837756397344473118) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11806195463340117327904) (lf 9371972927815693402198) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 9150634525732254580904) (lf 7674521151578461880332) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 3449251) (lf 7305793455477668479024) (lf 9597722763)) (node (lf 3959808043) (lf 95663552036910) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 1022435872064864268) (lf 6107537483) (lf 6107537483)) (node (lf 141303419314353) (lf 6789140487533087719438) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013707411) (lf 1035926877187244037) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849705) (lf 1035926877187604532) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973401623) (lf 1044959918455324698) (lf 5973401623) (lf 5973401623)) (node (lf 2023639) (lf 7231916391796985692180) (lf 2023639) (lf 2023639))) (node (node (lf 10671579283) (lf 9060712538) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 1035945568885194828) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 1153035863883120662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3227975) (lf 8560081973902582349860) (lf 303109)) (node (lf 12013854883) (lf 86867861684254) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 126452159529050) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 7674584201973245181964) (lf 1941675) (lf 1941675))) (node (node (lf 1187981) (lf 98964972404743) (lf 1153025970560024632) (lf 1187981)) (node (lf 11879620749) (lf 1026916379263762478) (lf 11879620749) (lf 11879620749)) (node (lf 100949364581849158054887438) (lf 1022425976594284558) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811091) (lf 1153024868229808142) (lf 811091) (lf 811091))) (node (node (lf 1220755) (lf 102263507877946) (lf 1220755) (lf 1220755)) (node (lf 12550824099) (lf 9372062981116543303732) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1022435873407041568) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 1153029266679037972) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269901) (lf 139646433230855) (lf 1269901) (lf 1269901)) (node (lf 34638576050203) (lf 125352647884876) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 1022424880303865918) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 7010609509406131847194) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335879) (lf 3359067) (lf 1153049058962374692) (lf 335879)) (node (lf 88859811084653856798556166) (lf 1144001175227154462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497987) (lf 1144040757645852768) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177957) (lf 7674692288364302270476) (lf 16175177957) (lf 16175177957))) (node (node (lf 783713206178758790) (lf 1144001175697211422) (lf 1153030368875036732) (lf 783713206178758790)) (node (lf 34637904994343) (lf 9150422829054728552500) (lf 34637904994343) (lf 34637904994343)) (node (lf 16107839688) (lf 1022424877485293588) (lf 16107839688) (lf 16107839688)) (node (lf 1859795) (lf 6936651393026784149524) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 139646903238732) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 963872580879171642) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510305367) (lf 140752723410980) (lf 6510305367) (lf 6510305367)) (node (lf 1007707) (lf 6936696430122569564182) (lf 1007707) (lf 1007707))) (node (node (lf 34636831121435) (lf 1144040758250029158) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 139646433181774) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 140752723689542) (lf 1908841) (lf 1908841)) (node (lf 3162395) (lf 6789149504627947126816) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3391851) (lf 6936804530807277813808) (lf 1253509)) (node (lf 7046766629) (lf 9372062969021915398174) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 1144050653250683000) (lf 5973352521) (lf 5973352521)) (node (lf 16175194287) (lf 5903633721598635327502) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 1144009971790233646) (lf 1153035867104346182) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 98964368638004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352149) (lf 1022425977131155478) (lf 14564352149) (lf 14564352149)) (node (lf 2007221) (lf 7231844334202947633172) (lf 2007221) (lf 2007221))) (node (node (lf 10805780631) (lf 139646433083397) (lf 10805780631) (lf 10805780631)) (node (lf 12416508055) (lf 1144016568389992506) (lf 12416508055) (lf 12416508055)) (node (lf 8523538511) (lf 1022420481317765168) (lf 8523538511) (lf 8523538511)) (node (lf 1153061709118554302) (lf 7231916392896497319958) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 4228112407) (lf 783713202621235230) (lf 4228112407) (lf 4228112407)) (node (lf 105015911243935) (lf 136347764326478) (lf 105015911243935) (lf 105015911243935)) (node (lf 108807751488355205487591464) (lf 7674485122781442850828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309863) (lf 7010591498306157215776) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p33517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16dc14a8109009202448aa89550eca36f41ee83d904aa24124aac6430db21b442eb80590eca276c4a0895507ae095449449559b7235a42e08db0926b47bc3218955126a0a5430b86a6a3df1b4432186c90c2a1a944e7c4930e9924d656e87f10c9a190c8f786ab126a27344e7809102060b4249ac7651b7a36541ec841b126a24cc6a291f3820e02428f7cadd0fe21d948f78dbd07b224d449991eaa3df2b744e689cf23d5255656e87f10da21b243a786170c2a36f46d38419082e35146ca86a112a92b763f886d10eca1b244b78dbd15ba1d446d3818d0832351256ec61107722b745c083d7165d2b761dc8611135b0f741ec8adc92df1b44364874d031e1d3a3f8c7f123e5255632186ab1bda2554082809122a6014c6f08ccb096e25ba3f8c6c90da21fc43a791ef0c86369c8fc91fb0d5625548ff86d10d921d3c30b8615135a47aa8ffc5891bd947f63d888a30fa947ee350841d1b2947e636486d10fe215643a851f78aea15e45e551f5935626b404851e780e209245a5d14b0f491fc63f8861523de2d2c8f38d950d42255419282bd1ac209cc6bd83b522a9479e13a827b1af635841ae917096971fc43a5861523de2d2c8f391f3839a35128f3cd9501e237cc0bd81d319da00f46f986db0d9214640248451086237840e0805108ea348c03881110f531ea409988850f9945d62a58bbd80e245d442d4b4b83aa47bc3f886a112aa1d2c6f98ded0616181c30a839f23ce0f543908ca516962ef25e0cbc10f4d444642c8bc1913221425a5c0ef007611fc3ac8451086237840288b4b0cba1db44538513115233b4414817700e21ea4442885b0a96162c2144b4b8ec61d945a54bbd994a37b43b187651bae12a45a5cbbd16962f041f69111235925566f680490086375c65284a912a91fc68f787630da2190c36486870e421a9c352874d052a0424249818f23e237dc18e82c3057a32946b0803b04fe47cc300887711461fc412482371af60de48aa8dcb07e223c28f9c47708fa37846eb8059009202423f9c8990fe547c64e889d5012147be36c86430d92184435382bd0b6d47b607e8090a3d70c9404851e983aa0b3a8f3c76318ea30e42b18c54a223444421051e5831e02425e8c57917a1478e18e867f060947860838233011a139a8efc7630e2a1a043bd4867820a08ca426c867109947760c78295021202428edc82f104521d64478874916722cc40c87738eba1dcc35e83c0a3b3139445251d78d1a0c2c18051458ec20fac0cb9113078618cc8a2511387d6444a2e3c5910b8d475607d80d8a3a711542e151d1852a0eea8e7c49101211f7e45087dea39b45d403851cb8526188240bc863102d47262e7861ea38f220431a51c58cfa1de28e1c67f0601470638b87788f371e6c45351bf898e1a3a8c7c339231d446e3b2911aa37b068c1e7485f916a217a432c8a7115220a23cec79d10c946ee15a81ab234546e60d191a387f61d948d143cf8eca0ce41fd83cea36f13cc27a8036a36b45ec40051b38e3e05941ce453b8e3e0e7229ac53b0daa14d28d8c75d0ece46be8c691ad8eba1c1c3378772a357100c3bd487d8b2a166413747a18f4221f431a51a98c6a229445a887ca34f19848ac82cd063a09ba430c79d10c146968c488b8a3470ce41e951a18b2e166401b519f915a21264478848a33b229c4548888a33713c429c51998cd2465e3ae8772a2ff0ce43b283fb055e45fa8c9c3fb232546561f182cca3270aa419c876522fd46462c9866322ad463e38f8165072d46368bd88b2a3171b8c29e5189913e21ca8c3c29f05d146161f183cc90ff21fc31a45c788aa171a8c1c101064d46060c783baa2ff068c1e9517d90be45ee45a88a4a2f3223c402517781be0374016808502cd45d644287a8a2e70cf43728127072d1726218846685e7015c2e482f304dd45c602382870472095a1b9c04102ee04e21b4c3690d9e0dca8b7c7c922db228c3f4411f8242047c372516b86660f328b4c331072d442e38e910aa2cf1b5c3718532a2cb45947f682851ff1459614082832009458e0228187012145861b683690df21bf4149861ea2bf1bfc1b6443780b210da8aec057054a0a9c137515ba02e11dc80e515985120a1c1665029a2b2409423c902ca043408481484712049408623b847d204110de21b8464a2b3120423e9022a2af1d9415486508003004c0008446a2ab015c1458090a2a701642458090a2a340cc344902ea29f16543b187150dc9453624a87470d3a18828a5c8a30fe145260c58232a28f04040818ff49077228441d476f8f4222943b751458d8615728a1c2a905a606fc1e85141892a0242313c6270ede22943d0881911260f0431886c48c4f189c315913f8d8a0f0444a889f1039139645a881889bf137c04484e4a27b131424d84aea277433472e84a921a144e60b28536a26344c463b421b84360bd410c51378b2616d289ac7d711321efa899c71f0dc944c62b68bf08f3f1e7c416512f891e1d32896c76d0c560f02895c253012144a63b282a907a1449e15491258eca0ce41e65123916e4486454881aa23f0cac1e0511d8922188288dc2a907c60ce41e8487f915221fa88cc6e90cba1da288bc5410e0a445637683a50e51444e3af819707894446413910f916a22ca886c14706d9442e2ca868304da177230dc7190f01186630c808f0c35) (ReplayFast.packedGroup 6 0x23ea917c08100e62194303802104de23ec36386cf0e820e541cc897b018a23740b28405132215fc4f9522d806a489c43285df00921fc44e6858f0086011c35082cf05aa0a7415483d5127e1d84195922b8782206445a88690b4a48a632d895ca447011402392229ac3358435552238662488a913c3f124021c344f94801916a2002912c0450086011c16782d5053a0aa41ea893f0ec20f04194832b124e488e1d8836ea443012403e801d00e6036c764521f84e635da902d20500e1219637b8864a43b0bb417a83d2a43701c490280b8a433010c023829d053e37ec169521786920d2c20f5215808e012482b4dfb87c624fa3ddc2a90f752f065e08043008e37ec0758e8e9783010c0238bc0a4030f9c1f889f323df19f43bd4de187aa0f8c1a7893f101a1d8414f88b510320f026d3c043008e1a9c6b0c647059d2f0607280e31c51257e33d85d692b3011c0248fcf200a167c8004865806a21944f9870d0cfa1d3c353877b061626e420288dd044e24be1f3839f07fa100c1d8893f11f6249c3b0829f06560f5c20f83c111fb1394413486592f615b44dc48598d4a01f404184e08fe3164c3f8485186720e523f8c6f50c2216d23e4c0470f770f8c16940358c9a219401a804700861f243dd804300921b244ae47c9806a219430387f10cb21bbc3e4804300921d8c42886c912bd214602180490eca1b244ac892f07da46c23e4c0350086011c432864d0f771a8416747a78a9e14ca3acc88f10dd1b266f68dd7095232922e1c04b11421eec06445558cde170a26ec8990f4e01c21b9c4db178201c201ac3730d921b448f788650c2e190c3ac86ab11fa480430386871bda351426e874b0f9202442aa8183031233b401a8de108e600f4684804d1b4e05e46f680f30c861aac18e8859046a21446b0827d06922d2e0388b4b048d21466d382bd10a1484637786590b1e0dbc1b6824307aa480e2d3876923ff21b444f88aa806b11a401a831d10b31b74368826f07311f266d381791bda03cc08080fb06423294665809500961f2406487bb11421f9c8ff822c90a310646de47c98ec61d940ec81e90812372a26ecded0d921b449008d4501e61c846f9847f02f6162c26d8851113221642a543738d921b448f788650c2e190c3ac86ab11fa480430386870e4237b46a280f324221d446f9817b0b160dcc235920301f648221b9cded1be611fc36d86d10a36152442c88571132228c42887c909ba0dcc901853901f6484e0c0809086e717246eb84a9194a075415f81d11b7a3584676834b06e548466f692110aaa024407d84b9199548466f6846b096a3782177c2ef04dd48261da8090a40324e449a87509af721543e9c8a10fa524d60c5893491fb014c02c92010e9623f46bd92039bda378425b8cca9af71b6c02a80590da214e44b08df30a42378247ec0551a111d663f888fd10ca185c2ef91ef0d42480c9048d7b0da21b243a886ef0cb2163c3ac86db22c6146421f85a510da227c45587668f531ea40384941845a25043eb4d7b9be6365436d86d10c9a190c02a805300ae01646848ccb1af60c0c6f0853905c21484476520f90ae483645187c8a41347bc3f8886511fa480c35085df01c2040c08380fd2411482e23d854aa4131bbc32c858f0eb236546f98d45194a332c0bd803b012a012c3b388ad111e21bc2d385a504f611ec903c071016a48164b787a4a4071a843a59205020e369c9018d94a40b1d2c35086171b4e36549008091031a480e20e8d44a403015c02a86d10dba0e628fdc10f029935a63b18d6923f347e42af85610ac62f4a8fcd1f917d215cc60d51f98aea45b62bc8bc89ad31d8c6b48c331b732f542bf8c049ad31d8c4c989bb981e159c5ef49938ad224162b68bc691fb23f436886c90ea2153c48247b1a2da1ec247ec64311fa1aac432861723de19344c983e71ad20ed404880fd060a1d8c3b289bb17120fc454b49bb87da26ea6b4c3e70dba1b444cfc05500ae0e724c9c8650e96190c47e86ab0c0e185c3f8859b23de19341da899302060b446b482ce93271d2c3b186db0da202448a98055133e27d429c8575132536c644f8895912a1b126b4c6db0da20d7412b80350052372c233837b0a722412606c89910b12f463f38add91421eea4edc22d12fb21644a0c8990fd524163b18955189a300c2b98c2691fb21943f891ef0da21b244828751076a23f2494c5690afe2f9a47ec6170da21b243a88add0db623f4190809122a6015429c895491fb185c30386d10d921d4456e83b10bbe163c3ac86db0da21d94192809122a601544a089db11fa24a429c866f0e0e0fc414f83d70656264c4be83c123a621d440f4add8ec627d41da91ea93770fa4569484f909e25be45187b092ab25542ba8bd092ab30342bf8bdc920b219430b91ef120a15644dd91ea920b21943a586a10c2e47bc36e86d1120a24e48ff8d449273063449ac1050121241602a8057073121963f891ef0db21b4432186c90d4e1a943a7896f052a042443289350122455402c85d7120a276a432c865126b011c0248df71ac2167c6eb486582121b24368874f052a0c2c4b7809122aa190c36c86d10bae016437786590d921d3c1cf87630eb21d94482893913be0f641f6842110ca1da2482cdf71af617046f047f1a3de1b6436886430d921fc456e89350c221a9c35285b50e9e)) (q (ReplayFast.packedGroup 6 0xfc440287bb1265201633b80490fe20a7c19583c1103e208c447882f100a22f48d689c50c0e257c42c825906160ba242cc6070cf61a9a416c3fd23dd16861a187210b421eec41688650cb2163c378875b008a010c01c804700921a1c1ee88811fb6415c7898e410ed205cc07588ad114e223c454886f1052169c2ef847d1b4e0c2c21083a10bfe21e443d889910c61ecc3d580b5000e01c2416c035068616843dd871310b247bc47f894307ba0fa4416485987ce0d0c2d087bb0e260f7441683dd0cb2163c378875b10b2177c90148598cfa2162416c6590b1e1bc43ad88ff12860a7c19583c1103222d4434880d0b4e0d342ef839f10071bdc3a745a1868600d4401871323de1964378875b07ba231441685a10c0e2774479893707e219dc472c29f11671da48bd88b28b430f743ad80490b42219447245a19b4e0c2c8f788ff12860fa42d048e5a1ea167c876484b911e212a462c3dd0e2647bc32c86f1105a220444ac8ff12860fa44154881894a21961f883ed11c920b619c82a92309200e1a186590de21d6c1f388030c0e219447983dd0f7620b449b486587ce0d0c32c87130de200d41ee84a50f764714415c6590de21d6c4a1882d11fd200e1a1882b0b3e369c18583e70cb201141ee86f10eb6200c7a4482d853e0cac1e0876f8ede2062415cda706160f9c32c804500920f74378875b1e7e200e3b483490d2b22c43cf84208b43250c4ee88ff053e0cac1e0895f103e09644478981100a19e417444a58eb646bc3b443438b460d0a24cc74b0a310d0e1a186d310ca181c4ec80490fe2273401a88fb240212ec49388fb0ce6192c2ef8043008e0b3c16986a107aa25746fd865b0de6163c3b0829f06560f0440c881f116a223c43488810b4a18d425384a519390d0e2d18342883f0cac1a64343868601243f889cd10ca177c47d858f006a489c25d89270de61eec49f8761053e0cac1eb83c1103222d443492290b4d0d0e25d83430086011c3dd841f039a0b5220fc03511f6489c49f8761053e249c1eb832b0782207c4478881103222d441380490fe2273437988650c0e2764339808100e6008413783430446177c2c7804306161a54350841f073e1bdc79c85a109311eee02180470f750d0e1a185a38086011c18e82a5059d0d0e1a1892709771be4911434380921fc44e688fb06861bcc01a9227008e12ec37b85a3208210747ed45a38086011c16782d5244a0aa41ea8819127e22d4195880d069912ee02487f1139a1bcc01a88fb244e0d0c040807310ca181c010826f13b20c2c35086f709764854914880289771c4c37988fb0ce6163c4628045008600e40238de11cc61d2c25d85a31a7240d47858fd31c7a414c828825b02e603ac23d84a92435168e03e801d00e6011c46e80d721d23a3a25dc8fb00fa007403980470092413c7508d3901ad0d0e1a180490fe2273441585a30b42010c02386f709763584401c6f70976488c493803511f6489c432860713b219cc0408073004209bc02487f1139a163c02186951006398c1948339127e1d8414f83d70782207c4478881093318d424c865112ba0ae425384a51cbd200e38989d9008a01243a5882d10061b8c28c48038ef627cc47d8803010201cc010826f236624a44c8482da446249c38988fb0b1e20b225dc03511f6489c432860713b219cc02487f1139a163c02180470d424894167881f053a0aa4447893f11021d8431a84bb12f520b669c880391ba03144bd43438086011c44a8d6100921fc44e6882b0dee488c49385a3006a23ec91388650c0e2764339808100e60084137858f06161a546f08e631006407c38988fb0ce6488c4938de10dca13ac03e8045003a01cc69c892f01ae27cc73b8caf0e0e485c1a1882d0d8a20bc44b4e63a446249c389875124620e526f0c329067224fc3b0829f07ae0f041758873a2f2207a401d223124e1c4c47d89d90bbe163c3a590e911ba34e43bd89f310e61b8c1bb83390a6e24fc4c8829f100521ce3bd89f3010201cc010826f11f627648d989912432200e383867305d6200c44f887323a625ea69cc375227e13ac372489580921fc44e6882b0dee488c49382450e26168c2d0803511f6489c432860713b219cc2c7807d008a010c00e8073008e1a4c3509225059e0b5440f8823053a0aa4447882f127e201444088bd0ec20bac31a830f112a34e406d8e95069239da69cd223124e24fc195871311f6489c30389d9118a010c01c839f0e96378469c8e312036129c0bb847b243534e647d83750dca13ac89f91c5081122568d689f30ef61014875482b806a23ec913808100e62194303802104de276402487f1139a008c0419221245e48b4415907705c225ec23390a1096e427a415c8fb0616488c41586f3124d20ae2ef858f008a01243899223124e091479c8e631dfe34e480a892f242e0d0c1ba89f310561b94383889f09d6225279cd223124e1c4c02280490ea248ac79c8349217548ae493858f24620ca419c893f0ec20a7c1eb922aa46301fc00f80730dca0e642758527227e059a731d223124e1c4c462874b1cc60dd437284eb227e43ae46e90e9844e26e2731c0e5008a010c01c804921d23ce473190eb02e6025405a847f240944fe1fd913f053e24fa89fc3fb080a24fc4f9876107ae0cac383913ea45b48bc02487f1139a488c49386f3245a) (ReplayFast.packedGroup 6 0x47ba90bc6590dde1d9a90ac2a91e25484615982b5236d480e38a86810ef146368c68768a40303f418251fb886211928f7c76923c747641e151d5888e209403845b58c2616d28e9c0a701ad471e37b85570ea147163cd889aa3830a6430e51af8dd6178c39351ab853218828d3c6f70e9946163d287ff04b945ee15783cca2ef0cac1e1516b814e037a8a6c25506d5451e37c836ca287053c3e98798a27f1bec89b512f814e0362896c685223f1c343bc51198d0a3ce2880c6850efd43d632e8766a1db03f406e50eb9d3a079474350e9852e187285dc2970c4141f607d80dc9d1f41f42e09100926b10c423448b580a23a3a1b9c05106e522ce01d921a91531d6c90848a38eca450a313c75b0c4d22863ad912c8153014c054489f8b2622ca44ec057234d16d62c985b491331c2c8e945c58b221712416c7631059225e3b191aa91271d9490e48198ec22062447c04d23f515562c8855485df015c177488d852a24d2442c05522ed220e24984e0878b1d841e245a58b1e1692124c03f0491092e01f824a848f00fc12344478082111a224c041089102d601d80b4816f00ec05b40b9807602e20a7c04d029d0536026814c82a701340a94151809a05420a5c04d029504d601e8134818f012c06340cb8096032a064c04b0191033e02580ce819b012c066425f809e097a130c04f04c10976027825c827300f409c444b8082112a126c03f0499098e0278262826f00f409b4133807a04ca22cc05108b1116e028845a88af014422b445d80a21172435c8a910d51eae45a87aa8f2b22143ca4835910a20d23fac8850fe91ed644287b49013221440447c1910a1f02429c88510a5210644288408f2722643c94833913220ca3fec8990ff91f5e44c87d68f9722643e5483f913220fa43dc88f238d21b6447888c90c7227c44e480f913e203a41cc89f10d92096412883890bb209442e4845904a2112418c86310f5202e431880a8fff218c3ff47f790c61fda3c8c8a30f211fe645188308fc3228c3f0478f91421e3a3d6c8a10ff11b1644b86c48f57224c3624635910618d2038c7ad00e11e963d580708f471e9403847998f4601c200dc79900351e563ca801a8f2f1e5c00d47938f26006a3c8c79100350f063b083c087871d841e143c78ec20f1a3b3c75b0ecd1db63ad876ca13f1d6c88c455d8ebe15722d3c58f0b4d16a62c785a886871d8c1a150778ec647ba829c05323a9257e2ca895ea09f0a948f150358ec6471279cc76323810bce14482f28b9301642e44f138eca45aa785c0ff228d3a8614c914c84df015c137446980b211a2236c05908d9119e02c846688cb0164232446b80b211aa3bec7630ef91dee3b1877a8eff1d8c3bf47798ec61de23c0c7630f01186e3b1861a87a71d941e942418b32090221ec5970879036e02980da81bf014c06f45dd8b2a17720b3c05502cd037602980dc81af014c06b40d980a603622dbc5930b6d16ee2c985ba8bb716542ed45d98b2a17622ebc5950bad17562ca85d484af011c12b4451809211421e6c76507990f463b283d08b73164c2dc45bd8b2616f2657c053195d23963ad88e48fe3197c3f845a38cc2168a43ec05710f91e3e3c7801a9d1f03d41b94e638e1a200a1b9c47306e502a606b80a901561942098c071026248343d24e4188d2165c21c86e49c7b1b940968da69bf7192c15a82b30dca13de27b84f9006d378680990e30b1643926d3c64b0c9202c48d04d61a02642e420e90968b8b19bc2e24caf81fa32ba69cc6cb0da61d32657c0ab01b1276681d84151fa126460298057060520162ca826d100924de37a86110e9924be19c83fb236523be47785710ac62972477cc310afa29a2472c75f0eba3132462c0590a6922ce2cc864b04ae0b3a437c3b510dd16d637a912f0b691d5e4408756914f1c4437b854f0ea122562788518910315b42b18bdc8eaf2f9c2bc8c308eab1d54363875690f3060c0c0875090df0ecc04848698e26185c1d9874e90cb1bdc2ab874c8edf1d6c3b7482f853e0fdc33b882b8eb622ca40dc6ef0cb21da63ad87688b43165440244bb85520b3a1a1c70d23dd01ce2d1834300921fc401a85a110ca206c369859500fe01f425d891b11c6240c41786590dde0fa449591ef080a08cc039481b86861bc443285a10da6165402487f100fe01f401a83dd103623c44798659110223fc8f78405118e08cc47782271a85206e1a183dd10ca168436980490fe200d440d91ef10d2250c1f4882b13a121a61f88dc8903716843258047008621941a183dd059e0c2c378875b00921fc402283e719d6357c1a48421105222a4453881b0ed2206432c893290cb16841f1864b1047010c02382d28b430d0c02487f1006a168441187bb097620be432875b1236238c48186590dde19dc1ec88e490471c4c25d91c5125501ce48183d9003a01f403980d71192238c3ad8021010209bc48a82270ed23a7445388a910523fac17084248ed71d6c3b54819853e447a402c6070e1e257a2d0c34106861d6c02487f10e26168441187bb103223c449989ad10ca201240cc22306861964378875b0086011c1ee886511021da445288a7116a22a440c8829084a0c2c1678859053a447c49b4823806a1c4c8e280490fe2274401a8713238a0d0c1ee87bb1129168638983430eb601243f880350b4223c41ee91c513a2))) (q (q (ReplayFast.packedGroup 6 0x11cc2409017203a0a5c8a94fd380c23fc42378fd322b71a842744fd3a2b601847f8846f00924acc02c8091051e3f4c1448fe3046e0a547ff843104be406c228850f0b364afa030c25f20360184957d01908f2141c80a406180c238c4966810308de4aba966c46f203a120480c852582061382222c1290dc90d6e019846480c311140308fd304be406c237835b203a456c240847d203240542928087050e47ec2e4852912be139a964c10f026514968ad901d08fa4054240901900b23bf402392b308de024407e8e990a4a47ea699c2ab006d149612f901b00da146c2958f61021e4b221adc25f203614240308fd30526097c80d92b308de34cc69a8525202e11c480a84fd0b664b34372823d06b6095a966c7330c3e1c6c2ad452584be406c23785250b9614a4235452584be406c2378d331a6a4b4c29292cd0dc9149621c852508c94b360308fd306b70d6c1ab92cca5b71f2c40352d380c23f4c149825f203634cc69a92d3202a13f42d986e525ab08f412b52d380c23f4c14992b3008e454c2228efd08f2406407e8e9925a6095c04a825f20364acc036806908de02d43d987cb0266043c7b0852b0ab6181423552d380c23f4c12f901b1a6634d411e84fb0dc90d9e1498031023e0d9c967c5b104ad4b3680484171ffd1ede2d9862280c3018477e844584be142c80d444180da01a403782470fee1f3c3db8063826a003c05a406180c601849598441256e111480b8471202a473c02a80531ec23a640878095259d4ade036806900220054966444580c2018c95980590882473c80a846f0122007c011825f203601b4034806f25a61f340998139001e043c0888349016a3d847d48fff0f6614ac3f9816708d20dfc124820f0b7e3f8c22292b71d314b4e034806f0f6a1fd405c844504911106036806f051a0a647f18fff046e0d2409c8235a576091a031c06104be406c036806900de11bc80e915b08fa4054218850f1dfa018c3d980b5001e004409984510f9a166c3fa824880c7097c80d847d202a143c77e8049256601b4037846f0f961ff40998139001e00541a492d51ffe17948aa82611fc50186030901d22b6120423e9019202a03f474c809504be406c237850f259e3bf40878f610a5647ea030d2db202a11e480c80fd1d32025403492d3010e4b6c80a8479203203f474c8061002a11c480b825f203601bc23782490b36111403185bf0b9e4adc7f14063810e187c2a7846a80c30254238901704be406c034806f08de02d43d987b70f5e1fcc4058061049208d411b8fe30b9e09bc16b83170d0e11ac2a7862080c311c480b806900c60184037846f0b3611043c78235046e3f8c2e7826f0c3a0b5c3438316a5bb172c30f52db84be141c80d52d987060ddc37252d787121b9296ac06900de4b3c00a824925a71fcc968c7b301694b3e12f901b00da01a42878efd259b02d4931813284bf11ec80a8475202e10c423f901909064074237845104be3a6407e92c084bf120c80e847b202a11d480b843108de11442d98fd30b3611fc80c806f08ce4b042df85cf02123f8c7f8823705c2097a965c23704914af6088813284bf097c95e8248a56f01a403782e1012a097c05b896f0ff54ace23792b3203611fc80c808509064ada95fcefd06924afa964c1fd258f223c962c7d52587483409952c188ce180c27152bf80da01bc12592bb02714af63d687eea5771fdc3e752a9812a4aa295cc96f0f794ade957901ca56b04d4936814ca56711bc2a892b32032021427052b388de11cc23c901723f64052958c337006d4abe274869d203d032e04a80caa55b07f408780c925174a2c3df52a981924aa43de52ab822e06740a687d70fc54aa64b780b6a54f027c07b80d88ee7443c2728772a54b1b843698398a5471ae436092a1a32e4a7e89183c0a53b0a3c12b529b820a4522679c17b02e233ca8e7c049239d4a6637f91b70a3130a62b4857518514a5e8ff85a4a52b0df41bc895ea527045c0a5529181ce03947fa435f830e0d7c1dd528f81360322946c0f301d23a4a945c7d702954a2601e8041007e3c32943c4f50dc94a161528302a50711fc6f252819bb635d42e08deea4ff1fdc3d2527d8f4a20c4300527b89ee14da2aac707235a46942aa5279853e0baa49ac485126949de38391ad235e218c45c5275846e091a939cce906963572938c6f1162544ce3b28339226549be09a926da41a1f52935c80f069d49a613f91cca4cf1ba43b55265816a498e3da87cca4c30cac1eb83c2a4bf0214193525ba39a496a92ecd7b0a8d496e42d8546a4b337ec1e652478e26491a91ec33907f248f292bc26d0739213e42780b6a4ab048c0b3523d855e48f48bd51478762451a91cc2a92471494e14f9112969b2d5c2628b4ca4a30ce437252478df2491a927c6ff0dc9493624b8622a4970f6c40c51478662451a44bc7190d0a225a924c7031b61491e1d88750a48b0a941684305854a0c12921c6fd0dc9490612a837095d72bac2628afaa47f051c8af523d83820f4a91dc6f121e9453637e914c976b19745da523987a607041e652378e1a1df291ac09f006d48ce38785dca46309542db522f8dfe051c28c522d8de21daa3d5c7ab114948ae26e87bea4531ba487a52278c9e0b42912c0890465488e04284e8a4430ccc1b6512987c644a290ec2552437198c2de521987d6) (ReplayFast.packedGroup 6 0x764953505d81d600ec0b981390f9a1ed48e68007016d398e3e987ad029609740ec82d701ad14a62e5852908d11a6e075803b009a043c3d44693892a13a434d86930ca137ae3fc920d00de01ac0998139002e09142244de78dfa16f25c8c8450fb927f6216844690171a043c047af8f4a202c18b477f888e1d5641287b884b71884045855a8133096c04c8311112e1c643be84050f5e15bc3d7856713f9129e38c84050ef902663aa86870132132425388972599129e04c825b24061a1c23584a709ce042407e90a9097a3ad2253c09909921d5412d8687205e42bc87f822b0b0e12f476780fb0efe036c1938e63012609c414b828f051239b405a910720ba41ec71387b281331d5412d92030d0e2e442678657112e4b3426f902f215e379c6f582290456161c8828e631cda00ec92f855b0a16141c3868f4721f61de423584a70cca43fc3478051085a11c44458889107221fc04c80b50f6620fc3e5883309ba116409c84490bda1bcc12285a6a59b022404783271ff642bc2c3849321614aae08484e89c4b02142ad4b918eaa096c3438b911c4a16242c388971cc74aac7318089011e124c19390ae9cc7398c0458085064e13a485752aba1624b348824e638ab61bdc3868e63215e478608184e69cc704041938297052a1d3a712cffb0202389481785852062225c193808f01160a5c14a8e630ab5389644b92cc97231d543438b91045613547fd8e39205e038c74e877f25992e463aa825b0d0e2e4471291e11c723a7495481d903ee07f47d68f6b0246225c0b3925f8116497a8f0ce250d0e089c2c4858723c24aa47678feb1da147867368e6f1fd70424747c49309cd38963aa86870efe389471c8589259a39b2712c0fb0d0e1dfc1938289051e0a5c138875501721ecc71290331fb63fac713c7f30ffa08dc9744e2581f61a1c3bf8327052a0a5c047825b240608a42c485871cc638923bfc68505ea1dfa712d0bb09ce11ac882910721fe156c0288477031e432414288b297231d543438e531ff6089c2c48587215e42c424992a91d6a03f427347af954a15ac4fd475597221c343aa810501fe1de4323863725c51d565c8870d0efa47843aa818d04660764103820b041a1ebc7678fc901363e7c0e581c71cda3d1c0b58e250ace15849554e2581c60324700c7bd184325bc05a47af8992135426781cb039a071c7128ebf1cfa3a347008e87022205ac04b80b70f661ebc3e587df1841389671292a91c4d3896947809b0f7e1ef43e5896f0fc202dc7128e611c26045c0b58c21826a0f5c0cd4755972244b43438c21064e0a5414b875498432e443868c209723225c5c881050e323086972877897234bfc8f0825b24061a1c980930325ee0c9c85d829505124be461084c9099e16147478b909843441487f90c920f6147439185c118414c0e901846aa6031a1c047832725ef478497f92f70622096c55852ffa3c2096c343818d25e60224047846f091e122411992fb064e4bfc1888ab0a5ff42bc85490a5039606d426a84cf085a394c7dd8447012e20cc3d980b6a5fb122c23552fb8d0a101c3bf52f9a20e161488452f7a162161485752f5904a1f42979c18d0ab54bc60bb92bca5df071c79351e1a3c24b4e38c877ca3c31a1c20291e095632ac42af8567154d2ac655885611549096e969825b06163ce4972c6470c6e4b92976c4e5104e108a975c1c9059d479e01f85eb0bc2479a969c5c304b60c4438b877d22324b4c113840513f64b9e2b089fea5a740bc815c4c9099e2a6a2e1c68709bd109e3a5862084b71a1c26f87170efa4464901868725a64b9c12d80e109aa0c9c817808b0466083476780e3039639b212dc51b22321c5c3be920325a64b9c815868707ce3ce4332825b099e195c817868f020a2244193879f011609c41478289084e1094119905d20f60d140ec8207041a08dc1238fc91d9e1fbc04d85c2a0571a1c264856f205e1584082832701160a5411990c9040e08341058fc91d9e3e7c04d816f2555096e88c92e724064b4c79c86470c6e1c5c3be868704b604140e681cb064e0a3c169425b8d0e40bc2c284d32062096c1938271052a0a5c1478289200e40cc7ed8feb046e013c81581751e0a074c0e882d2a05700fc3d1914b049217845c8425b8a36040407d8e391d3a00ec05c804b012a1ecc3d7883f15ba032406581f703fa3eb47b581bb0a563c14815837b071611748038feb04b605d426e52e98492178413052e7a40644649698f390c8e18dc7fd92e583964b8e0e682d0a5a74b4c96fc589215d4b4e1158229044e1a1c96f8327011e09c414a8297051e0a242c490c9220e417483d8419007e013c87182c325a639b406d802f0126119c05a90ff0f664b8623b84dca5bf040407d92d38a3616242c38e6d1d9e441404a80b50f661ebc3eb8add0192158425e90ff0a563e7c44792ab1e8e06ec7e452cd8212139c95fc08f064d4ace32a86f107ba1da28c5c71f02ca462c8d952af8e3a1a0c13685d68daf18f432782cc873709f401f804d02de47321c9c39b0dae0e4a956c299092e1d2c311515b82ee043c290814ea02f1c8c1d550158756178c1254fd38ab61bdc38786e489fb13f428686e484bf05ac956406184be406c0308ff11fa604249574fd380c23fc42378fd3202a11f423c901d22b640627e9c0611fe24acc0248fd32032)) (q (ReplayFast.packedGroup 6 0x8b48b78132a7cf12148fd5141821245029f2c49509c54f8e020847b23994f8604d80c6a7bf33542e08ce0a7bb148468253db882a103c6bf53d9a2b20bbc1cb53d7a7ae35fc20e8d96a7af106420d8d7ca7ab161c6f753d3814e46829e8cd1d0b16346a9e1c64b27854f3e1d8936ca79b015402b92a4a797014c03a8309064d4f269d28d4b1b2e0d2c66c48b5a716088c6be8da31b3e366c344858911694f1e0728cc2a78b192c0e593c385a64a7416853c18d1234f29dfc4a901de02e29dec1bf0396342a9ddc34702ea04d29dcc16b276f043c0a54b2d8da61b841ce899f02be369a595c6d30dc20834104839c9653164c2ca8b29165a17a459553a1883233629ced39d1ba611e46f2521fa742487c6ae53b584562c729d9c015048d4ec61a59274a75f1a7c30c53ad82f605cc67353ab8f9a04ca9d4c0eb274f025c05a529d8b26166494e4b3981ea039c6614b3596722cd29d2d3a519b60d1466953a5868e0d246a653a39b66162c6da53a184fe09e46a3539f808200fc6a8539d890211f46e7539b846e2d2a9cad3950f454e6607580f319394e5e26e87a30f66018e9068062a72b483409c5393807a010466f539186c24db29c7cde50b1637ba9c6c09f01b54d463449350a7174e2c6c882751aed4e2e14182791ac54e262c485871bc54e1e673858b19c94e163ec814c916b12d401e85952706349c6b181731169335e2ca8ce919ca335c66a868919c24e0e25a85c117e14e0635091c0999b33842908ccca6e703ac04b9372a6ff30843f4537d810e02141dd537b811a023c1dd49cb80fa272a9bcc14d1af6150a59cc5e116714dde07191cca6eb03ac04b81db26e702d43d8c7b104594dc63e9814aa6df164c2ca82990c3e02341dd536d8b2616648e34c5198a2313c2f88c5898a3178c2f48c50901b13944064d0d9a2234341a48ccea6d7167c69b536982da05329b3c051009a33fa9b2c18126c71b4c36f85950b2e119c29c53619be21c8c6d2535f8da61b842ca859904de100c1cb535d8b2616641498256a6b70c94355489f80fa021c0818109113d4d662c98595238243a47535355a6aa349a9abc8310f494d562e08d3aa6a7040c355535185c21eba9a7cdf11bd2162c6a1534d891a11429a5c5e11be92ef60228bbca68b12348f0534384120e5a981cda3083a364296bcd4b0b3e366292ed1710601273e36986cb092a273a918c57f147d47262c18bc8a38f0a4412b501782e609e434d4ed18de6167c1a64db98ee247e46dc4ead9a5a34941a48cd09d4f350c6d2841d1b2539f618e86a6893b196c221849d09612ef608e80a1234127be2c98595011a022c30e49cb810e041407f889e924b1bf491848f98aea158c5b045d3891647222e8c3bb0e4249740a7405f809a017c7434505977a150a02fc051009e3b2c75690170b9e17442e991c700be1d34981874e80bf3324665804f1d5a014476590170ba6471c2e7805f0a0a3b441c484fd268d14160278ead06fe3aec80b838b1d86477c47c405f80be013c756837f1d76332466580511d96405c2e991c70b9e3b4c8b88ea713de3b444e58723124a0d2473e850525ad27be0278ead00be45c47538cc91996014476590170ba6471c2e78ed307121b9427e84ff13dd471e0288ecb009e3ab480b85cf1da6174c02f8ccb19921b3c37d837f22e23aec75393431da213f428889ef9d9227bc73e501780be013c75680511d9601546658cc907220e241bf8ebb202e14ac29888a71da21bec8b893451d4e4d0c76950179d76013c75680511d9624d476491c70dee1bec8b88ea7268a3b4c9a1859f1da224742889016a68b0a349a251c780a23b2c49a8ebb009e3ab46658e410912122c8e38ed113964d268b893478cc644da4e5ced31d923a9c2dd89caa68b122c30f53438df61bdc4e587231d92249428b9017869239f202fc04f1d5a01447658ccb19921bfc02f83890a61017e02f86ff009e3ab40288ecb199633241c883890dca13cc232405f828e0144765848b1da612247688341009e3ab4004805d00be39f409a87cf102e0dfc80b8ebaa3930a348e449cb8e46167c4e549ef8692167c48e48f9809e3ab40288ecb0b9e09b4769872313de0fc447c45318a5e14c437253418fd2483409a533f85ce418a99ec289052e176a1e6c33f05660f3299dc5bd052644da99cc3fd0c35493e2ca871b0d5f13c492746ad8d5e18dc35648998b22226299bc17f02cd45f68be855ca66b1d9c8e28724a66722b4436868aa4a31c4c3b29250a5630a9c15592b0a663465c31783c0883f0e9420f532f8e36175279cc67d1e714cb60cb9260a65723f421053298ec61c64993c3310dc94c962ef830b0d194c8e38e86e4a643095433182cca63f13c42ad486b90d6226a98ec18d2637041c1195319866e04f41b64d3385aa0b441278d32a62f051c1b453158e260ec48b45313828e451a988c6f107b61da2918c663246144c68988c58a61f4c240c181670a4e0e1c399530d880a059a985c61700e60242984c125024e1cce39f87330dc949ee018802d02b249ea983c2e704b94c161a48246a6071d2c39b837f0bad4c0609381250dc94bfe22b87c5908a1f1297cc0e9016e1ecc41f84b708ad4bde7318798a5eb060c2958166a5d3043c09a52338c3a48cc31152e5867e0acc1e852e388e210b409992f5088d4b3633185b6a0f7) (q (ReplayFast.packedGroup 6 0x46dc12b833709fa1ccc38e861e824305ac086803122b61f549068121211a16cc09dc5d104ad04868ad87d5241a05ac4fe92e90b360d0412b406f87223dec28b907f050a4254090848b211e125c8498521092242342168495212201bc035810d029e1f6442084b508ad048628b907f050a425413e903b04ee418c1c88f7b00d6019c138810d1afe3604967811d02420d9c7d986c70b9a4c8c16b8713071a187c84585ad03e2052c3ec87c127c23abc17c82d1004e007c07b813b012127f621689fd22b551be0c6884ea59f145c967833722bd4b3e013801f006200b48db851720fe0a1484a827d207609dc831839104e235fc6c08257259e16b48ae82d1067a06fc0965323806209bc19e9322a2bb45742e6946d867a1b92a30d2a921254ff62a392c310ad4d062d9861ea50f4d041165243a1221d0624384648ba744bc75745b1831e50b228bcd811afe16c481d827320c60e0419e802d0062007c013803304fe425428b85cf28d613dc37287410ba6490c08683911ef601ac28d93fd029d145e2d8903b04e6418c1c0827f212a0cf46bf8d810a2e1d049434517a11e16c481d827320c60e0413f9095067a0e447bd806f00d609c4086802d004e007c0188d7f1b02145c0c7849728d2146c27b814f0dca1f642868841211a10b422d85bf0c3e490ca164517a11e16c481d827320c60e0413f9095067a0e447bd806f00d604340168027003e00c46bf8d81212614840a787d50fb21f7490687f9108221748db85430dca1beca36908d0a2e5182a36c06f04e210b422b845b088e16fc262861f092a42422d8c3911ef601ac08680330b621c741c087130e3e418c13c909528d2424ca35908f0a42053c3ea920d0ff251b41a08361026a3c6aa36c06f04e200c412b859b0b6642342168448a8d7122c2345469831e519624b855a8b6336046bf833d0b6213d43728363212a09e4831837921160e447bd806b021a00b4a32814b03b207940fd8fef1d5e519e07c80d8a8cb00c413882570dea4ff63ea920d00d604349fe946182663c6a9fec271030e0eea4fec7d50ff21122309d34704ad17461a081348b6316c46bf8d8109ea0d8a2d8cd7f1b020d9c78d833d07223dec138810d0062095c2d886e509f204ac7d985d103163fbc0ed93b68ba30e447bd806f00d609c40868033077618143a58613212611a484785210ba10e461388d7f1b020e4483f837f0706418c13c8273212a517481d439193fa35fc6c0827704fa0a14831903b212a0e449fe9300a5c71d0c98049fd823627f4092915e93fb4b8c84a89fd04e235fc6c0837f0e3a418ca2e8273207527f64fe909525c709e414292e293fb0d0408d8f1b00de01ac0338271021a00b46bf8d8128c24c0437e86f90c3e02242458495092e124484790912126423409a87cd106a27f42548e4703963fbc2c593e903b2516ca31c0d91d5d518608d812528bf1b1c1c1836ca8bb049c018930106c64b3aa2dc1e303ba3dec0918fb2a4870cc49215459821e05ac28d92c6a8ab1f2c099540b81de502aa27c097016d51362398456928305b40ed89410299512e14c8090a55350ac0c6944b1f664aa47bd944f289a07bca2a8eaea8af0634a2ac0f904655136a26942aa8a7141c8465451831a08caa27d42b03b25136a258fb325523dec08b81c71e364ede0b593b6a553142ca1592a9284f072c72352e3a0fe0dfc83152a9a8963ecc78d81112856141c284908d25c607641048eaf2552509484852a981c612a425c92a8a5c706346bf8d8102ce4c04a1383830926122483f9091211e05d425492e2a89706d4a15544984064952a23c09501c60322a17c6110cbe1a9aa15cfef285e50aaa21d30102cd50ae7f7942b1afe142c28484fb1e365124a2390912886512c84b87490ab61e24994937aa89741fc7f784132116512c2c493e8a89735fc6c0810f288a3deaa21c1832885511e7f7850b1e3613ec284942b0926510c6bf8d81030651142ad8713288e422aa24c0eb01e6391c84884930a49511e3728377082641faa22c387071e1b92a21cf7b021e4ede09987c70fa64eda1a1c783068551063a587451ac150fe2448464a87b043c9f4543b841e5022a1cc52308ad50de08d821502cd50d61be83750dc950ce1499152a8631194847542f83b207840f38f7b28123eca470c8e111be0242a16c299077550ae6bf8d8102e605e40b68f1b20fe3dec27f851125b14b8602892e0a853007c013809086c70d8c1ab86e480c725bc03154278e261c7c979531f810a022498f54258926041c270542388661142a10c2990c3d507e0f3936886e709f401f817901e60dca052c1732579028e05180a50ca150762d98450a83712e40f580c8a8330b9c0635417896e0322a0ac1ef251d1ea601e87a8a82700f40bb847f0f51504621685c108b1503e10991d2a81b0254a05c4a9016d4d6e330935aa813060c92a540789e214f2427c04301fe024226cc47901d212a404a884f09b150161eb83e91031500e374876885db0bb417b8650a80304449ffc34902691ede24887b692fb08b44be8542a7fb16c48b853fb809e11dc2e087a527f31ffc13053f7807e05c4026848324d14fd60b6811703b625040a553f382224fc60bb8133241e150a912c18d244a4bca9f7c273046e092a9f6c299052216da9f5c4f10a9e1bdc28c4005908247340028456a7d3) (ReplayFast.packedGroup 6 0x42442d58f7b009a4c8c240806f021a1ea22d5c18d006635fc6c08127024a16ac84784890a563f4c23445ab810a425409d9091090206341658f1b00de0434013801f00a216ac846848f258202422d5c05102463ecc240803d00de072c72384fd812e03bc902940a85973c6c0b4806d02e605ac0bb81751fde3dec849907f02463ecc1658e47012e13f48468545211e10b416a90910277124c09d45459afe3604244852b05f24b8c2ad44fd824a35fc6c0848f09fa0be639b852d0ab50b56254877f28150b2e78d81730b5d021678d802705f202140b981771fde0b2c849408585f20b54042903b1e3600f4037810d004e007c2a285ab2126125c1658fef0b9602442ad80e101ee040c28d8eaf2122516c962888f1ef6048c2958fb3211e026c239922b282d172e01382cb0306063c7bd907f0692043409a87c70fa6053c28d942a8b573c6c16a82f9021a01bc2d59091282603cc2d745ab810a0be478d82d50b9e1b5c08681330f9a1fd429f806f092a50a42d5908d27c600b4013801f006235fc6c091b70a32072c0df86cf1fde1a4c09680e5054a055406b8eae8b5700b4013801f006200cc22891b70b361bec2d585ca8b9f01bc08680e10206504c84845cba07601bc6bf8d81059a09248ae823720c5151617c80270a8a424c16594408a8b043478d81330fa2217439080330b9e423424885cb0a96151423a851b211e51ac30284508b97173c846849105f20b5478d806f021a00cc2e5941321224d1430884508b97172c17c45cf9e36043409987d110ba1f3439082f905aa01bc9f1920b0b9708ac2d7c1cb1fdd0be678d82d51c8e0be42e5909302ee174408681330d8e01bc01985af0c7e173c3d484752861173ea14909301d63fbc0bf85cf0ba6423a2e8c06f021a11bc24a85d10f5118fe28d8e47021a3c6c17c85cb212605dc09987c70fa616bca148159029e3dea2d7c10d02ee04cc3e682d500de00cc07093e3211a16bc22845cb85aa01bc0868027003e125c39f850d211a172c7bd816b02661f1c3e9863f0122156c070851b0f5211e4848813b283e3fba31fc16b25b9172e24b82d500de0434013801f0306024407085cb0f5211c4847852b0ab5172e0918fb3012e007c24b802703060244036817302ea3fbc83f813b22c203e4a3490911d5e146c295908f085a4be217ccf1b1afe360417c816b02ee05d47bd909320fe4c24427930085f3391c78d810d004e007c01981330b96038407580ef1fde424424a813b0122424c0bf85d3211e0be42e745d39ef61f1c3e9915a8b9f009c00f803324f611922e5c10d1e360b54037802d004e007c01880331afe36043d4846f0b9611d484791b705f251b22e5cf1b05aa043403787a902661f1c3e9909328a611bc0198d7f1b0211c423c908f212214a409d93011fde174c7bd42f98b96119a16ac04d0b9e3dea165c49728dd030e165863f05a9021678d80c31ef6454c2e780851fde05fc17c806f021a009c00f87a901c2024424a9091264703bca1351539afe36040bb8175212641fc984945d109f14b4a3445cf80660144027908f20c6058c24585cf08d1055e02887a8810b030c7bd8027003e02144279091092a055c048484f810a0be40618f7b1e3603cc2e690930306125c8a945cd81e605cc037810d005a162c3d493e900961732042cf1b01863dec0918fb302e60be40868089010a0384427909122a6424c2c592cf83c24fa28a9cf1b01863dec0b982f900de04346bf8d8126121ea42ad80510a56423a427c0e102e601bc08680fd1d5e13e602587a885f3030c7bd80331afe360423782f9211e4b3c846847b21260486295846481873c6c6bf8d810242423c967908d018605ac23d9093003e043423c9091091604ec7f784f922a64b1496e44f983ce11e4848806902d603f40818eaf1c8e025496187e90f7a1f5411680c90ace507a09dc18d020e50a2061cd811afe048484792cf211a122c78d816b009a00f40378027018604ec04280e10f3213743e987b30ba63fbc427810701f2391c848940d1d5d04ee0b5804d007a01bc086801f006200cc8a992dd0faa1f6490691cd09f204ea96ec18d1fde174e08681e7029513e60c68fef091613e2061c121211e3c6c0b5804d029201bc086802d003e030c2d685d325ba454c0c887a90396391c16880e3054a036c75752dd82d60134037810d258303843d445d382d60134037810d0ba61ea28b0c085109e041c72384a92121174e245801f006603848a9818b1fde13e607992c12121030e090908f09163c6c0b5804d029200f4037810d0062095c1a0833725d21f1c3e687d30f5a473407084f922c20db42df85cf0d9a418c096814b04c6076406185d289f3007c07091530062095c24580331afe36041dc861f0b960d8c27c8464a53300b4013801f00624a62967c48b005a009c00f80310b6646dc12b83370dfe457c372873525b9174607790908b9b0764a31412185f204821b3c071104a112217cc47508e2424c17c908c82433c6c0b5804d007a01bc0909093092e0be4846842d0b9a01c441283670b3611221b3c03106ce095a2e6c027003e0384048818d1fde03ac0798e470a4a42421b3cf1b02420d9c8494517829e0e465c8845a86cf0cdc24b802d004e007c0188d7f1b0246dc37f873306da51a4927861e85f3125c0168027003e00c46bf8d810b66))))) (q (q (q (ReplayFast.packedGroup 6 0x20b638c882c80bf012c02f52e381ee4e3296ec7151015487637e921c806b18ec01a45c9890a1722967c3dd06221a54959515387fa449219bc33722a5107e376841ea5930fa49959404a48b0c7492252c5a3b622c43b54fb38e1a3eca961c231045e0242960c4e507811896312862b2541479614a91e48bb31a0c2ec45bb8df616ea3aac4912681112e07784a908961d5405c52b7841e44ba954c04d02e2137293dc2790b3e4b2a2dbc6f50b6d490e2d98256906719843544447808220cc26e800d088d482e07d91d2a3e74adc220517b869204e28b0c1dd27c145760248103012200ac228515b8f964af28a0c297228102b605780ad0ca1454e19a8036a2871fa4116501581fa1382255c65d093e12aa7e9c17f23e53ece3c190348ef71a14203877a9c4b0f741d2881b238a46ba6bfd12922ae2b460d381a5234102a607d80a8909f126c2554817a33a1a3a3e7c3110d191ec624384668eff505408b928a8e872b743e980c9001e052a183c0891c490bfe183864705fd1cfe33682ea8e77164433387a08e671814957469395a2442c63c45a9915a1d642d4463f867245ea2e7c6552621173633d85d48a93043c9db444588f210b425a9438824305ac964406da39a216c2a4401f9afe360400f808f011604847bd806d0a36111484985cf0ab5111603684450a3a423a222c01f011e00cc036851b08c90d6e32f85b680db04847bd816300da423c00f808f06b501be37b930080db04847bd8125024e007c045808f1afe3604036847508e211dc849908d212a1ccc286855b0a5a4c02036c1211ef6046c78d801f088a418c145907f050e40ec1a4828d212a01b40918fb300de50043e387cd0f9e20ec3fa88170c7e007c043802d097a1734757463f88ba115c00c90148ba31eb412e4445888a3abc016801f010e173606c81211ef605841048fef00da04847bd811b1e36048c7d992a92126161c2a1920f014911160908f7b02463ecc04d85cd03b217440728fef0416422c25e82e7088a033c00c92fe8ba307640908f7b02463ecc028806d02363c6c01e806f09ba1efc25e928e8b9b04847bd81231f660144036811b1e3600f400f806f0ba23fbca2d80e509ba1efc2e645d1803e1516045808704650be617c8456888b04847bd811b1e36007c222845d0b8242541498299207641fc1a4806d02423dec08d8f1b00de043411ac235026911160908f7b00da046c78d810d05f34b0c41e406d82423dec08d8f1b02463ecc00f808b010e023c0168d7f1b0201b4032817702ea424c83f828b0a8a0be414c9063211e4c0484a85c10e86156c28d816101b23abc0fb809b097a03243e2845c8243048428d85d128c104ae09584448ba3048428d801f011e00cc29094308253025431f412182423fbc09481c71e3504a6094909302e204342e8412982423fbca1281288c7f038c05b4129a12204a40b58f1b0242071c7f74129825204fc78d4263885a5132094c1211fde007c043808f00de0434019812901de03a47238eaf254e4e340ec820505ae05347d987db0faa1f643ff920d108218fc831826304ba16fc00c8467211e12d4a264129809a04a43ea87d9241a00f403791cd003e0434240909505260a6481d93ff20fd18fe00f828b050e41fca00903a825304340a74121809a01bc086803302da1a4c7d9812b0252047478d803d0c7e42440798121228518fe3498fb3023a3c6c0b6810d0c7e4b149b44737846e0972349c6932122007c04386d7811e1382349c04d02da04340ed93690fb201bc07989410b16424ca29804108f247322e6c087011e055c27090908b5f124c04845298f6202da00fc13f003d0b2e244809082b3162c11641578136505a090c46f090211cc84a8121211d055601d80f302da076c02693710f3104866bf8d8108f211fc84690930a1a14a4372408587021b9200fc06f021a009c00f8f1b010a425416581212126120c349815902aa05fc2d79091020e02442438157211d16be349815502fe056404290950242424c24182cb1e3601bc0868027003e1ea409980510096001c3e6908f1d5e1ed407c8091090a4234a05942682ab0564349812121260b2c78d8fef02aa42442c581231f66043496741558d26048c0eb8f1b0d26056404290950242424c24182cb00de04340168027003e040c3d480510096423c75784870122055406c415982b2423c0708693010a4254090909309060b2c78d810d004e007c2d78091030241fc391851d27f916be04680e10d2600b40af80d91d5e03941198fee82b30384349802d0b9a05640b09429090e424406c85ae8b9b038404290950242424c2418f1b00661b5c7f785cd24851b5e34980e102fe50a4243909101de03a47238eaf04124a9a349c12121260b2c78d810d1ef6147c2e8c1330f8e1f4c0a745af81d23aba09dd1cd0fda08b2090cf1b02763fbc2d7908f059604847bd803309120434232851b258a507a090c489006604822d7c2cb010a425478d806f021a014423b85d12122124c2d78f7b03064b04a1445af8ba242442d780e1110516be09d8fef0ba2424431f8f1b010a425423b8051059600f403785ae8c7f0764016945b1d5e174e07e80d88ba3021484a847700a204ec7f782cb1e3601bc08680f30f51173e84b85cb8e761cbc98045af8f321f4c086814a8b57076c116413b8596021484a8f1b0276) (ReplayFast.packedGroup 6 0x42faa8dc177022204c2910c6ff06e10f861f081470dfe4882a8cc5df23ff50448ff9216aa2f11f42555515a40a4ea2958c86d103d46be1f28147243a46bc920844f2561544e08787a8a6430a9418e83e52641544624f887aa9d3164ca74549d8cbe52720d4c64b03512efe32a8bbe884f125c21352f7809e4bda8d7c66307ca051c90e825505a6490422780bd066d21ae43591aea8bb05cc3d440ab81565172a5ac7152969543e30185b8aa1b1314427550b8cd6132434555098cce1a2a95ac10f2569541e14f83c0a16b195c85a51e387b2478c3b55505a3fe1d9aa81c31d106554061eb834ca9ff10c422854fd8df64d1a73ec6610cfe39f2a7dc4c90d1d52e626786570d1d2f0e2648bc2a93b19eca5c537982e24de2256c68b293a12b2a4dc65d293553cea79881ca9f3218c3184b8f8992133c5c74ae3899e2b8aa7bc2a50cfe0c7418042b7856e0b04328446188c21752a7ac62523194cbe341932e8edf1dbc1e05243854e490aa79c80f069953c6a2985dca9df19543b347ab8b1e1eac90b526ba4d622aa135c2ad04d553b624a84e0a9d70a7c3d054e98b2a18646fa54e78656539638092a187ee19dc14f92a0a9c70ac418447a18cf2126c3d0549989425262a70c64705a1537e33082cea9bb443c2729330a9b7198416853ed8b224fb2918c3f7246153662f88c4ea98f0f6ca6354d786561eac98854d58e325322a69c0ad03ad53465dc8be7098e318aa66d4cd15d1533e11e86e4a8f70ceca3d54cd9642131c57a54c98efa53243c054cb808e01141b854c98cfa1e32a0dc17d283553161f89230a7ff10049ff475da98a2b6c1ee8b7c8c5b1d7431652318cee465a8e4c71d12bd36c6143826e8b0336c42c092309b63472452646c58cd219548c64631903a18c2316c62d0d8a36c48ed863191724cc2316c6310c5952f6a5e8b7f07e22a52a60d4c12992160c2be8bd4a99330cc2bd8be8a98f4b1440c54c587b20f5c59254c39d7e07ac80954c194d629542bc8a3ea97f15e45a953fd8cfe4ff2a5ec3ed07d22b2295fc089257d41de38c840520ed52ee75f81fd1f294cb61f5932ca973180c35454b7880a186a937c10f02d649ba0a1c33102860ebc1b654b58d021752a2dc31128b54bb61f483d7074a4bb4a0254b38e2e52b2400c3e91112221c448912110021e7ca4954b1862219b434754af8446075aa56c685080e1e02a55c40502ca087a504c3eb07d22822a54c3312299529e18586fca493100452f51a38c064aba0d5c591249106a6369833907f6468c0d5899f035246826fdc71f1bf552962729324a94710048eb54a1957a09b4620514d87ca45329b9c17b26e54c9631886c1078109ae13593248df31c4c37c83b10ea5527e24084dca93b177c21f91368e1f1c3c2ea4ab9a8d62ae2a4dc49b10f5526633c887aa90b4a3c0bc9484a92f015c02c85dc8c9f193c16754958b7623c2a49c3110cda0f1493c81dd0849524611c8398a91f0ff48df4529812e03ac294526fa4de052aa46c11102694a1e0888173250d522e8b7822ca91317a4a43c7030e4d44961fe9124a90b12049155483818212fa19ac59106691e5e3ff8796a903131c427547f8802495a1e2c3e9053e0f1243ac875113151f61d7814302ba06429f6c6710f411bf61f286fd243a249412a9241229a4fb424880c3017e458aa3dc33d006d51e638e85daa8e719aca39441f87ae107aa3bc71d04da0e62a15d2af2856442aa3ac417083a4042a39c4c70d150cd63858db084830cd412054718d021c542eb4241854e0902a36c0470086030aa35c6850806186aa34c7eb04592efe32b8653177d2a5e54b8a2907d2281aa31c0330359518609581ac952f0fac1f78a96a4831bf492044b1893612c2a2ec4330945485653c8311140d46fe1ef9214a16b19ac8df5081a16a420420d8ffea8b719b4346463f8e1e175a1fcc3f90c7d514e02c8463006d5106145826ea4af1c7492b54398bd231ba99dd33b0c4244da892d1250c8e186aa1bd093081e3fda1ffd3390c8e46e2157c2af07fe0f4aa18c7a1110d50ae14c848b0c4550a633086aaa84f06040b3541d84da1c7495783950bbe0e7c39353258d060c0499285d6a837046c0b354178be21f3aa08c6590dde169a3e7c66d0f9d09061278240a81b068ca00c3332251475e34192af04da177c8eb53ff8cfe0a9418e8661060245c416652c1914a18bc96053fd854a198432853fba2164abc9f4c48b08c946368c69196a7974c448ec924aa78b18e49e251e78bda479a985c615261549663b29258a78709e49fd53b780f24f2a002c05100094b260b993e89c4f0a147134dfb8eca37ea720c0591c814a8e1eb92c8889711e422547cf8caa1f3a3bfc1ef0efd250608b894093fb11d44fe4155822e05522d5c16d0b551a6e0b6869a84b7125c12d462d8c5a4a8a405c717101545ee0ba917aa2bb12348ae4fd380aa3f4a9d8c1752801055e0748156a71b03a4a0b537581d2506a9b8c47d28214d06074940ca65709cc9d8532382da4dd2982c17302654a6613e9304884f0a6421351af8e0646ba3aac2930ea9490e14992428283050494c530982fa50da3dbc2930f6d4bfe248941ca4eb09cc93a49cb8c72272a44fc639113d4be631c93c2913319c444c40cb81c6032a948c0e925214a3607a928c8b8b1c1c2e2488f82d6223a177c28905dd)) (q (ReplayFast.packedGroup 6 0x279e6dd8da50832350a1dfc9e5077e2e144f485cf8c82192437086391afd0efe2c985950da61b8436583bf0f16173c30c89ef28661d441ca8399092e18749ac808713c7082c11945e5a7b24a922e7c59318e2165463b86d30d9651da1dfd4a70b2631c42ca8c770bca0efca798b3a877f529c1cf8c7d0682179497c89e913ca1b7c37085990b2e02f401b81bf1a26173c0e8812d077e0dec6d445cf8b2631c432c832b0de6529c36f86e113c60d3c09785cf025a0fac0af8a7a93c7164c6388659101e22ac3b445e5a94a54dc1d893cf076a164c638859518ee54e42f285e716760caca9b82c3073e529c4f189e718fa19642ef86f3039a07043b4926b1156203c76895150a0e1e2c69c55159a6e326468b80eb02e65452a9ccb3b05860a541cf89e913ca1b7c3659539012211bcaab8491092e074c28c55578b2631c4379832b073e529c63e865913c6279c6508d5d048a07346a0926b2aab05cc07584dd2aa747343d987cd016a553e0079304aa730c2c18d92a3159d54de2c98c710b2a31dc5bd85e32a6d52962c98c710b2a31dca52954f16f6178ca9c554fa94a4f3c8f4c64b0c7247a2a9cc64b0c7254e49b691e8aa730ec4a9bc78729d15296a53859318e2165463b94a529e70ec45bd85e30c3236daa53c3d918f95296325863926da0b32a4bc0bd2341520e3a8849721d14f4e09193d2a8ef1d3c5bd85e31be950ce36985930b2a1b2c30c828d0ea250ae24b861c860716542cb80c508aa11b465f42658c82192c132830288c31824230518f892a19d259bcb3f1662178c59b492f94fe29ec2f48a76856b463c49782b4a3db124c8f6518f925e06a45f2c4f117c924be03f8045009224bc1fd918f051650349f583ba856b24bc1fd918f05161c7c19c899f02ca50340d1937b26fa0abc1e992c3056a036c10b526ba4d61da299ac54f0e994a7e1ec876ca353197437485e9266643d28d2c6150c2e0242634cecf18cf12f487f4c618dd24cd262dc07700f63ecc2ad8c538e2e13c461747158d021c54a4b470f8c0e1c3a621c047286530be02a80590a79305e4bc8977006d2fe62c2901897cb1bdc8994bb78836105486b42cb80b20b2a5bdcc43066615845fc4b2385520f8c8a94ac589da0cd2533c677105526d61ca8211073126ce2b68571148917168d691a50b8920be24384688b9f0cac378876e8b8f1c2c2e34333985e319c19985ce8d831d843b488ad114a5294a9b46bf8b1e19648d4881a8d731afc35986b90d82189a199c82f0666299a417c82f182e1c5c20294c8905f15cc5f24765a80a4ac4a2d46758b2a164c30f45cf976e1d945bd83d918d21d945bd83ed18d2173c33a8be48b9f173c6308c690eca2dec415829d0c660a7c5628661063a20bc4528c69221e46b462d867f29e621343c486ab0982442c13684530606520c5f2482f8eca2dec14f8ac52622553a415c82b105e1adc94f482fa32e1ac441545cf98d219543b28b7b13662c8c2e783db0de222b4452882f10da443c56282a50cd219543b28b7b07da46b462d91d708022f942c18a66936731a43348655136a0cc44d988ad10da314c33189250bbe529c3464c538caa31a434387851366229488783310dfe19a41f28c530dde1d945bd83d907da54fc6de8dbb105e46b43848ac518b6305ca15910b0a6251da4d9c76516f626cca9c8c52a9e7319c45794f318c21d945bd83d91036314c2e78b23136726d44d991aeaaa319543b454f3a9e6319a998c32b266153ce41088af0eca2dec1ec94f31036314caa88ac526422c8c19583c107da51ac63455518eca2dec1ec88af10420fa4a8386b70ed22ede32e8bb6a9e71d945bd829f158a0f6445794f32a9f2c8c990881b18a553ce3b28b7b0c5622bc988465b8cb61bbc3b4433f8656492c1ed86f129e50ace19f82b307a553d67ca81e31d7d171e33885c68ecb464c53383e3224a31a42be8c2e866715ec5f241a5a802069c0d291a107be46fc19986ff0eca0f840a38371049e46dca1a46c3814200da35dc6c30d761ad41ec83ed25831894a7a92c10ed155364528768aa971bfc023804506dd26ee8fc89baa1df162487746fd8cc61bf2aa4c7cb0f26017409a539b809e4e6aaa3c48b08cd49163309244a9d71d84a755545a8ee1022175c66d0be6012c17555438ade2f7aaa0c3d5103554fe1ec83ed231954ce12c9532aa7b15b45a8553b84da53daa9cc3d9103554de14f9498aa1303cc09d51b58fea205253ac5e114e90bae14f83d90622206c8da82ea9133178444c522ba4be219a8c3c5e12a1117ce188866d0eb6194c2c783d907d20a7c40d88ad114a22c48bc886d10f613943cf918724f252c4a2d83c50842109413c80e9096617cc9478179245547661ec83c523b2500aa9ac48b0526188aa99c30b230d54c6a7b8661063a099435386ab092a187a99ac7030caa17a499a552f915a21b43e753578dee1d422dac6f50cfa1c342da45ffa6ae17faa17c48908d1477618890b4926f071c28c45b58cbe1844a1789370b6a1a948ee874ea8c302b4a30552da4c60482a95c123014e06b2a25c495289554a61d286ed0e4d549e3898752a9ab1014a6a4353825e0d4a5bbc67d296d2dae188842496ab2ddc5aa856116d55496278854f0a6d548e3868780a73709cc9cd5521812a031aa8fc04f23995476247804900a603ec8f250bf882a) (q (ReplayFast.packedGroup 6 0x44f628c83dd065604bc93540b38cb2192c31c913d01660b3a637c8ab101e22b44248659164e2dfc5f48bbb07ba0cac768884e94e7177c31c806d0c82180435386a904ca31bc1d8874914e6377e2c98597269929ce2c98b310de20f744e8839f0dbe192c37086cb0a3204bc0dd876b115622c4407879f069e0cac5c181a907a629cc1f3842298df177c31c806d0c8218044f8c7890d4d1806300826522b231bc2ca89f100da177c31c86410d4a042414a92091bbe36ea904c5930b2e0af46af859f269a37526efc06d0bbe18e432086a50dbe1b842c985950d960f541ee8b37075e532c0488493091a48ba637c06d0bbe18e432091590d4a0a542c985950b3231bc9048ddf0b8235e473e826ea413164c4ea89d102120a5436986e10db21654365848723e247949b28e40a2b318043c44e278b2627544e886410c921b8431c83d91afe2e0a4f8c9df0bc627c2300c30b073e099403686df0c721b2c1d88c750c02012402280731b531d2428c4c758da61b842c9892d13aa267c1ee83e70d2b1a5440d460187624f3c03685df0e420a54185839f0d0e164c63a808908de0c7443e921f1b522cc45668601254621dc5c1914b035229cc8a48d252596349a6d4c06d04ca177c1d888690e921a8c1cf86410c921b8431c86590dde35fc214c06d063a0c2c2148b2716fe4a8c5644429861636a457083dd085136a618583d908531da4458879f271210a263ac06d064a21ba4e7cad107a121a632086390d4a273c084886e84cb177c03686d30c82164c31c85950d9631d44fa89f318f6178c63f82650d4a1a9c434874f139e04249044d398da61b842ca8599072e0bbc952426580da177c2c98c750b2a31ec2f18c7f04ca2d044fa89f318870f942a945e5a6d634922a9c6f907621b2c36986e10b2a16641b6836b0312310c14782bf063a1794192826f023602441ca855326125564a0d4c438dc21b2c1b68c771c4e4c644f3c1c3035e369a132c59318ea165463d85e318fe177c32586390682310c132839f26da0ed43a482cd18d627cc036830b0d4634e443381a913ce2e2269ccd3917120f5c9d18d2e84cb01b436586d30ea609943518341253a4f246358da91a722e241eb8db30b1234ba6d4c34103864be2132c9f313ea01b436986410c961b8431c86a9092631dc0c68e27020e0244119826503522b4c5c483e907ae36a48ac934b93c60e62621c59318ea165463d85e318fe1b2c2ef86d318861d4c6358c4d0a9e157c61351c18da6192c3708639059e372418e832307321024a538df182be08546d34dc98c9618e4167831d064621f2621c06d1a7207546214d3993e627d42e74c4386824db41cf864b0c722e24167830b13cf0c749518ad293a70a4c62184972465272ea8285a4937f37646e684a919351a4e6438d01095233f22f5cd7f16a90d3619583db069901b63c5806c877f020c03d86d30dbe1b8436c86cb038e06d471e406d8d26164c2ca85eb0c3247043a5849500da37c42c28de880db1a4c2ca85930bd618649e791c109224e7c245846f07621c843a585df077e192c31c8c57137e317c59386530cce37c46af8ddf048a31ac1ee92b31b7622b4436868d06160c54167806d0392350a036c17b082a01b46e4852106f6341a2f5c3bf0b2616542f58c572696317a2f5c693077e37d44f38d39077e16542c9935918de17ac4f383b113aa27449e78d5f04fe272c2ab886e9397164c4e980e11396227c6a18de90452133c45980bf19454d664f393cf1abe167c2838dd48d271b4c37085930b2a1b2c349861913de54dc3c587512866125c1ca839913c64d62aa3cd5f1b4a0d2467555418da61b7c37086d90d96082c1038e3caa6f164c2ca8089010e1872a52d541059950e61d591b524e94d0e2ca85972a8d279e2ca89e694e7315c1138a729c4f063407c86d30dc208cc106934293cf279c2f885e118f1279e2c98595287231ca497c6891b251a4e36986cb29e61a4c32586390f0e44a449782cd038a3a9a497c6930f0e44a4a5293cd008a046c8d0864b0c7224bc05e81c505a524be2ca8787077e37d43499129294a4f34a9b8165125e011408d91a1012636946af89e71a860b0c11284131946372405a838b0f66389c6bc5537823601146d2941b2a6e555c4f38d430586104c6e493092ab308446d355578406082c1048dc91b4e102c1618dbaaa6f36947538d93041610446e454a58da6192c37086390b2a16641cb92a505de0b340e782cea2531b84365836f0b2616546fa8d5f1b4a33ac1a48b368d271b4c37086d90b2616542cc86cb294a095c8b8808f072a0e64aab812302c6057c72095370f0e44a42048df51b4a35e46ef82d70d25555e02393cd234202f402393cd234216642c994a50da61b848b88399072a095c047929d0b2a165c97c83c91b4e0854a9b87872aae0b5c2338df51b4a35e46ef8693966e0e942e08692aaaf190432486e10c7254e66bf8408aa6f1b4c36594f38f161d3a1e4c6e10da60e541e480a7136a099420454a5808e4f3437086cb07ca0db463e828f057e179408d94a51b4e06bc3c589e6a94f1b4c37085950b3209bc1ca89b50811529607d9477064d1796369864b0dc218e42ca85990bc951de36986e105ea0bc41ca53c18236369a63ec6e10d960f941b6864b0c720b440e18c77a7ae34bc69684171a5129ee6a093c11a51) (ReplayFast.packedGroup 6 0x1b8431c936d26de0b4c1678dc9052a474418e835f030233a41ce8d05081216360ec8548885301b405d83df279e0ec42c6839f0c9618e4167830b063a173c2148b8915a64a8c5a045cf81760ec4059806d0da61b7c31c85950e96099402a8059125a277c48089450a7250144c2899710ea207a214c3df01760ec431c864b279e01b405982d3059e0c2c6e4839f194231d46ae921f0b461d243518def085205ec0bb8d41038a33a2214c0b31bde379423f80ef1aee013c01d80bb073e4e6c45986f10cba10a22d1c63900e621a22c6c325050d0f7e32586390f9202cc32585930c7216341ef940105a6090c2d18ad08b5f21aca0845a393aa47fc4fa458d87c64be22a9cca11a0a4c8c68f43c9892e1462132c3b50e8e4c2a09ec35d05a102ee09e826518ee075405d43658e06389205dc0bb04ca0a1e3258639059d099609e80b300da09941434353817a0b4a143c2871a821a7c6a14287850e10646d1869f1b4909961f186e10da601b405d82c31b920e541f3831d1a72165451c84092a9627cc49589dd11fe250c0b2875b0de2492c1958995103a2b144d1413d80da16542cc813d109e0992143cdb70d3e36ea132c13d1a7202ec9e6806d0da61904324864b0dc218e41ca820b04ca0a1c20488231afd0a1e036831d0279099669c820b279a07240d9911b0812168c8e0413d8c7202ec32582cd14e602ee03680bb027a4a749ae8352827b011c9e6806d0da6190432486e10c7231f469c828f063a21f41ca85ff02ca54e205dc6d30d9609943a9935d01760f943658142817701b436986cb04ca1d443a9869f0c2a4d7402393cd0dc20f941b6813d017509961328047279a01b43208639050e1aa494e82bd0aa50a1e02393cd0da6190431c86cb0c2a185c3a2935b0d56024443c8d3884cb01b41b2828704c90d9636986cb0ea61a743a8426580da02cc1b286d30d9609943a786a326050d966a082658d421a7475340b380da1b4c2ca86cb0bbe099405985af0ea61d3c29f85cf0bd61304351860106ca0f2462f82871a5a34a420b881b115e1e742c64287808e124c9e686d30dc2041c0c68091050e29de9a58394879301b436585df0da61d4c1b28047279a310c24986d30dc2164c2cc825722e2227c0458395073226444f1935486cb1b4c2ef86cb0ea6124c036874f0d461b842c9859906ca095c8b8839913221b4c3708399072a088c02393cd0b2a31dc59b82c90792317c1138df114ed0d9636985df0d9601b43a786a30dc20d945a7c3e506d92cde59b841d1b1217046b14b379aca17046cd43c98da61b841cc93cd0b32165c1e48123006d0d96111836518ed180630086d30bbe02cc36585af00da1d3c2f586a30c9618e41668a738c9618e4975460180da1b4c36585df016616bc3a785eb0d46173c3a9850725ae179420e8d490b3e361a2f5c5cf0b5e01b436986cb0bbe02cc3a98721279a19042c986390b2e1aa469c81830c0226444da84510bd526d6023828f23d517ae32086390bbe01b435486870b2a16642f5884f85120c7413745eba5ae177c9ce8d390da61b841ca884f0bd526462ca85970a5611a2427c10513c5180636985df01661b2c2d785570ea517fe2ca859905de34e49e686d30dc21b2c94e82bd057e0db408d941b261226d46d345eb850a4e7c2f281790bd6013c3008d571aa603cc2e085fe8c03167c11b8dcf1b9a03cc9e145eb9a8e167c6b645cf8166164c2d786d30d96177c62b87530a9e307c2b38bee8b5f177c03683530b5e099471385cf0b2616bc03680b313a231cc9e686410c921b8431c85eb0e46365c15e8d7f147117ae03685930b2a36846da83a5057a28e41ef8b368b9f164c2d7806d0bbe02cc69c81830b9e17ac19291f08bd7190431c84930f121a922e7c32300d916be0368601064616542e78c7900da177c059884f0c0209949e68d390bd6190431c87890d4a44a49b0810902fa16ba2f5c595109e190432486e10c720af44c883d90bd526463c48dba8b9f02cc30086e10d96173c94e82bd2219173e4c8859504ca02cc37085930d96173c1b58d4d07ba2cda2e7c0b30c021654427806d147202cc2ca884f279a173a4c8c0b3279a26442ca884f0b9d26461218265016618042f185951a72213c9e6806d170e0f644c88a39a79a1b4c370831d06460b0c43e91c1072926461218595109e192c37085930c721b2c1b58d97166e4e9408d949705a51806300806c909f27742f189ec8177468431c85971a6602ec89546018bbe0d4e31c864113e102ce2ef806d0c8218e430086a70f12177c31c806d0c8218043538749279e099453986a90dbe1b2c1a98ddf0166011428c43538c9618e4a5240b38c020ec49e788a509ca02cc31c86410c9624b44c88901280a46544a240b38166177c31c806d0c82180435387490d5221bc08180fd0dbe1b2c28c81bb027e369a059ca7304ca485c456884900da190431c85df0c021aa424680890d4e1d241d893cf0d960994539865909820e7c36f80b3229217941a98b2717d22eec1ee884f0b3e14640e98d4c86a728e41138a491156203c45688490dde196436f86cb0ade543450d859f07ba0d4c28c4a39972e15bc51c40b3915a212403686410c72177c30086a9091a1a9c3a483b1279e1b2c1328a730dde1964260839f0dbe06a4637915901662bc489e8b4ea2b31b7c3658b0116ba)))) (q (q (ReplayFast.packedGroup 6 0x240668b890113aa24b4088825d241a04d41a0834b26da35424eac18b019a040c021825d229605dc0b58dd119fa124c8aa8fd31ada0a444fa8d50920334dc3e4cd1704ba1ebe90680a4819b09748a5812f007a1b7c37085990b2e03346b6804f13ce27c46c3827513be34dc0b984151b7e1ebc16b82e1197a014c48089d5008603dc04f80370f92035a4eac90113be03346b689f11b0e09d402789d5007a5452480c9f11b0e03346b6803d009e09748a589e704ea277c69b8173082a36fc3d782e1197a014c16b920d0b32165ca0780a700fa00dc08693048f5f373c48089d50f5d24064808dd493bf09748a580cd1ada279c4b789df039632624efd3a713bd28e604a80b493e328e465e89f11932025412e914b019a35b44f38c2093e30b0c15f8d51019a35b412e914b13e122ce08888b2947309748a580cd1ada279c906805314e6354451c8d3702e629dc021809f234204341618dad069604d253bc03d019a35b412e914b13ce29cc6a8827313aa013c51c932b1b5a0704a8a4a7380a609744b7804726da0afc1a08c9900c64e9c0b58d1727a633f251cc25d229603346b68d51039a27c24fac1c913e34cac6d649e79b9e03d407780f31b0e326469b81c9057e36b49958d50819b27546e7828b10fa033407a80e91b0e0bc465e49d588de2752066c0cd06fe33f40b583791b7e174401e91cd0fb227c2066c28b10fa0b5c1bc8dbf06fe33f44f387d90f8227d46c382f1197a07eca9080cd193212dc15f8dcd1aa24d0c13f8dd293eb0de46df859304f635448b8835d081a36b24f8c1ff277109763ea825d13cf0dfc1bc8cfd1b7e4ee40f281f11a6e277e0da8d1693ab164c2ca8dcf08fe4e746e8874b284124062c985950d0e1a246e987470c311fee104823284bb35b43fd86d30c8224041bd87811baa27546e9827913be097411b8d51279e1e224efcdbf0da619043c083f100d9277610791d293ab36fc36986411baa35b436f864b0b2616543a38ea128424ebc6e7848b092e361c1808dcd0a66374416f851d096a2a92480c7d519fa05ac087814f10d7146c2ca85970a3e148c6e8942f1b991fbe17a907c8bcb013c13c87a28ba3013c0268d6d06fe33f20c2c105073e09640c285d11ba61c8c6e8818d0da61b8453b4185830a354411b82770fde0eac8da8246830b061416b8277009e0a3c15f929d19320d041d588151baa00ec08283270d3e1a8c6e7939d01de47320c2c5e5030a05a40bc816f1a6e33f402a811b10d608244334185830a240413b804f13aa0afc64c803b0f461e644b787ad04ba004405a49d5809e35449cf8237230924062c9859508de3754480846f273a273e08486a309cd26d64c88dcc8bcb0e7c2f289458dc21b2c15e836d2539179666f8175272609dc12c804f1aa208dc1a4825d0ff61eb48a588130bca0eac0c285d10f3217dc6e94131821e04c23f7c341253a35441a489ce8ba31c842c98595275e375205dc46f01764e720c2c277030a354411b89451b0e17444da8d370fde06146a8823724ea4a644e7c34519be07146d649b5883203ac6d682c3193106160c28d87128b03c407684171a6e3264496c1c91b5906161cf86e10d960af415f929d1b5a32641b684190816038c69b8dbf197a0614106886692030a5c34f861c916705cc09a48af883a361a43cc1a1234121d607280f119690d4e325863906a521ae02289e690d3178c2f08b7a909f1a348ce955090471b4c2c985950d96520c3a7411d808a16642cb80a7023a00da3e4c21502590dae37086cb2a960dac1b682bf27811e76a8c86a88eab4a042a58857241a04d49ef8ce88c2f18046ec45ff8bfe34ea30ac615090612046f14615a50637ba300cde50b8235ca2ffcd270b8235022d4c6590dde16a490b45eb88fa120c6e845e59aa24fbc6b645cf9bea37542cf8d5e8b5f17946a043b58c961b844e743b38b26165424a938086e308348a4435f892e02ea132c299231d02ee14b867481670e94951406d80da1e2405d80b31be902ee03680bb053216542c9861f092e16bc2f5936e80db0dc44fa835f017601b4320863907661d1c132810126a50ece1b880bb07622d041da83b3279e0d7c059806d0c821b7c2c986390d96173c9398db705861aa4353915d1b51173e1b880bb07622d044fa835f01662ef40e7864b0dc236dc1e8842987ae2e221e4c3dd07b22b821b8c35f03a20d7c05d83c9085216bc0ea83708b5f164c2ca82990bfd10a61e4835f017601b42c9859707660ed48ae842905860dc424cc49108a110a632086390d521d1c35543c987920dc40ea835e86e30d7c02180bb016601b432086e10c721b2c6db83dd07b210a41d88371057e27c2214c6410c921b8431c8ae1125a35fa1efc6df0d9614621e4c0bb05321b7c2c985950d960f2405d86df0d9612621afc0bb0b2a0f7c214835f075a173c1b085af0eaa18522d7c60101760f7c214835f0b9e0d74121839f016616546db83d91c4e2d542d78b868c2b1b7c2c985950d960f261e4861e8c0302ec1ef842906be173c1ae806d248a0d841a080b30b2a2e2456983e90c2a1d54300461599d2371c1bd84091a0a0764937460187be02ec214835f0b9e01b41ae86390c960b441d789f5136a0d8436f86cb079117fe248861e8bd71b7c91745cf87be10a41af864b0c720f94169435f817602cc03686d30c96) (ReplayFast.packedGroup 6 0x16542e48dd88227028408985e7038e277c6ef8de508ee114c32080c10c96165467289751b86180449c86171ae60c241738aaa92730dfc68081fb0a9118066e18d9f0c0210446c646019b3e33946f280490da61b842c985950d9625146ab836f06922be457b890f0c02178c1448afd0ea6123c49c497599ca030437085950b321b2c4f182ef0c2e25d46cf89451aae0dbc1a48af892eb16544ba81050092072caa0914893c7379402580c10c8218e43548d8d16720a0c4f1899306f634024f1c5071b3e379436985930b2a1b2c6f187530e462fcc4348bec932705aca8947c38ffe1f0a350c17f13c504562c985950229179e6ef8d3c822b1a84874411388a6012c05086d30dbe164c2ca80e908e6264c2838d3f13be3504289811319a233c429c81770a42544c5e585e71799044e4c980a108a6277c6a085071a7e1b4c2c985950d96044c5f585ff06fe34b43a9872317d9044e05084531326144c668850713be350469f8c8101d2012c36985950d96044c5fa85ff0bc62ffc1bf8752822705dc01e84730dde485c2d488ab04fe504c0388017022a044c4228459066a51324efc5930b2e12624c9c0a10c92190406084c101d20124369864b0b2618e42cc85970396141c0da81cd0162114403d8089011a0efc01b82d110ce278c0ec81610f0201b44c98095016a4ae49c649d584fe1ea24e5c6590dde12924dac5950b9124be6fa892f1bd1264e64f8c9d0b0a36e24c8c52126f125061fb806c925b01b436986df0b2a172429e91f91203264c6dc48af8dde19644e5486b90d6147428f8cfe90d7376c2918d02905f05fca2445eb80aa048c2f546c3897212f46ec461d891226422d1c0eb128105a60b4833286db014c91a425d8926156a0b4c5930b2a314208dc11b234104be0a392f88143028466f850b02d2028466f8dd10b0e04ba0b4c0a119be05a46e881bb038e074468b8d37193207849b9411d80a604720c2c5950b2e20ba0b4c0a10a16337a097c1c71a6d03364b793a6814303340508d99025e0a0413e8d87128a3542066c0cd1b9e02846cc817502d233f4087825d19320db409a818501ea34e46c3436d814236641a483471aa20b246d6425d82d233f408780cd1b9e02846cc81750b2603bc0c2813506820d246a8917125490616087804d1b9e02846cc8175007a16542cb87c70f9a1f4c8e6846f08e63734234851b029d05a60668dcf014236640ba803d02d209743e681850b4632f402587a322960db46a88349276604d22f5c5990b2e010c361436d819a373c0c28169014236640ba85a3197a09743e6812f0dc21b2c2f5834106da04d408881c11a2d17ae050812f128a361c0258d9902ea00f42c9917126ba35b49a88dd28b4703346e7818504ba1f340b48055014236640ba803d0b26168c6c385eb1aa2011c9e98d17022204d41a0834722e24d746d68d6d1ba60b242f28c9912de1f222f5c25d0f9a03346e7818502d202846cc8175007a0d2409a8009002a2d2a2d1c0a11b3204bc4a28d512762345c1079477241506160508d9902ea038407a80e901de03cc6c38cbd193234dc0c2809f041235b417880d684bb03346e787f504ba03d407489e71b0e32f46b6844185120ece178887c84bb03346e78169014236640ba803d0da6190431c86cb239a0144027804b1b9a35b465e825d011e1224245887d1ba2374c3a982f10e46361c354868916f5097601e80cd1b9e05a40508d9902ea47340288dcd0b2a165c233416988de11fc23989b51ba10336050812f0dc21b2c5a780a11b32097469b88af04ba34dc0b48d17022202846cc8175019a04d43e687f5025e25146a885950b32104c6df82ef24ea35b212ec1691a2e04440508d9902ea033409a87c70fbe19042ca8599020e09740c28d6d051234e4137817f28ee08cc65e81d902ca52dc04d91f9033909760b48d17022202846cc8175019a04d43e687b51b0e09743e48c9884bb361c0508d990392105c6d640cd82d2345c0508d99019a05d4097803d0b2616542cc859706920d1c6a88dad128a095c9ae82c91b0e023c6e98c9901da4e9c3d992e108ce37320b4c169036a34da0b4c0a11b3205d4097816901e203ac0728d87193232f44a28043037a014c9e993c919fa21ac0f392b482d302846cc8175007a16542cc8419082610746d68dbf1b0e0af40de82ef1aa232646b68349046e11049cd40cd8b26165413882850502374c6c386a1092a1872050c12f0dbe1b2c28c81691a6e02846c380f1019a09744b78883020603f42f58c9882d306d42d140a18b46097490681691932010c05082bf037a35446d6834b036234dc0b98135021a043c8d0805519f905a612e896f076605a42f5ca39197905a61d981690b4609742f58d3702e6018a2f5c18b040a219a1d9c0cd0212168c07580e31a6e32f4102912e82d3168c1a0936d1aa20d2c6d6816901d606cc69b4169868209744b780b5001e05a48e883b30e9237522e8c2f5281d0ece1a0936d1aa203341d98dd304fe17446e885eb02ee1ea20b4c25d241a05a409945a3819a09744b78d17120232643e48d87125a0ecc2d18dd2925b097468b8111241a04da2d1c25d12de345c4808c990f92168c6c347c981da4e9a2d1c7c91a6e0d042ef80cd020e062c68b8901193209744b7829523a24e9c0718cbd00a6168c19382f11656219a2d1c6a30b45)) (q (ReplayFast.packedGroup 6 0x4f60898a39000608ac13f836b04e20a0c09e80670142377c11185950b3209bc1bf8553269e162c6ab82bd279e49143c6413d8c9618e46a4813d26d9154e2ca859904de0b5c1bc811308820ed46698c8d1a9e33d465881e52a4244d49dc43b5857a4f3c922816880d70ed4035806719aa4e2c647921f19ee4db41a0806326461fa4687822d03c6079465983bf1ad50ed61bf938b06fe487c15e8d67081e0dec6b5422b9472000c035806706d602846ef81130c9618e49c78ce904564db41a0835d1b6e0ed465082d100c61fa4116840f1b8e0dec682855303c6331c1dfc0fb0ba10ed651c8ce902260dac00180a11bbe4e3c115936d06ba36dc15f841b1b2108ae03580670226487c1bc837f1b8e34140f2943c802f37bc13f8d5a80070284289800319ce044c9d6836b10fa29cc0508ddf1bc603cc30a8ac51a3a005c0df8c9e802f000c08980a11bbe18549d68ce71bc603cc1b5887d14e62b1468e803d1bde376c97087eb14ee012434d822d1a0601549e9837b198a07a46e240038226000c11581130006162c1b580a11bbe185443e8a7302f60ed401e87a300e2483442289b5158a4f4400b81bf1939005e6ec93050d36005c680845b06fe185a1dac113000602846ef8513270d000e1b580a11bbe185443e8a73022605ec1cf85930b2e11442898649000627c428283b50a3a33821daca7302f60e7c4f891750e421e8c906813906824dea001c0a11bbe185443e86490b26165c228807b0a260dac53983bf022605ec0248595037e07541da8ad1199e336c5698003136e24c44d489af07b60ef42f1875506f23372569ca7302f61414666840f06f63372568c17b158a264c6898cef081e0dec68a46498b26165c050845100f6377c08980490c82192437086390b2a03cc07886c32732363422081d51afe185c6d98b5507b23172552d54f016d27c601e803f007627c46424a73925a0dfc9b349b58142377c28e8dd890fb26d405043bf814216542e4811302f602846ef938f10fa32846f280f30c2a3774028803b09ba1fac11681d90f4648341b585130a0a33a428d83bf260a0604086816690fb377402881130142377c6f280f3271e05ec30a851319d200f4568436b8142377c30a81130b26165c43e836b14e62a946f78de519424e3c079851319d2114401e84851bba0144568c5050f460efc90685eb014a347a552c0a106d629cc089887d1bbe18542c985970a262a946d08d9f192633642c580f3007a11442428d9b00a214143d18521241a33ec05285eb1a212a96050851306d629cc36986cb0ea6044c43e8ddf0c2a2a945688de319ce327c07981bf0f52044468e4ad18e46161c1994aa58142164c2cb86cb08a212146ef86d30ea6044c0288ddb1bb2162c5524ac582221ea21b5c6d30c961b842c986390b2a16641388ac505060a1413f82791afa352c6b28257057a251402b844106d64f62562c2710b2616646d1828104ee09f46c88d771aba015c2208257057a251469c836b83760daa539ca77022603ac01d86d30d961d4c43e80a11bbe18542ca859914e6368c289833319d2104c98183a51b8e04e417787cd2a3e35da539c0a11bbe29cc6d08a77022603ac01d887d0c2a26d46cd80510a3a1412539ca770da61b2c3a980a114e62a942898ce694e729dc08986d30d961d4c43e80a11bbe18544da8a73154b1c8c1994a7394e6376a53bc1130142377c9c44a73850a044c075803b00a24b84aa94a398a2602824fac6410c9616542cc828b04de45541bc8109240127c664693911925046e02a811a89af11fc26b91110a85279e07880eb192124b6028804f1add21f60bd81791b4121a6138887d243d205640a83aa8d8703cc9e343bf9bde4f746ee42358d461e32089c2350142044c361808d077d12662ca8b2913ce21a42f88b32877f03e436986410466083410487811259044e11a81130142012436986410c92192c3708ddf198606d40e581cd0d8626d465580b119720f4403d8089011a0efc65f91a10466082c0b08cbb0f020ef48fc84b516a108d60508113195a164c2cb84991bbe08d21d9c3ed16a908d62898d411a7a12046688235191603bc4f883b302ea05dc696951d1a7d0ece1d98d250882349c11b804f1a8209fc01f80490f4648344fa92bd1a1527d62208d2701f6014c2cc8597014e4f4c01b8cf1021a4bda4f8c23507660a1a11accd1046a05dc2838d3e846b014c2cb85990092027c01b810d19a234f46a083b31a4a09fc4f880f51a5211046938237046a3344692834b058634ba4f8cd410766349413f8d3d090227c402985970b32012404f8037021a1ea466849f18b26165c0288d3b090a11421d9cd41076634b46ef86d30d96141c69f87530e4627c4289894493e3190431c8a7b0d522dea1d9cd411bbe34f424085930b2e0a449b6939106820d74668803d0a0e34fc0bb83b3057e11446948485277a03d41418d3b00a2546a1d9c03d0902192c31c8c8b05a203bc03185e50766349a4f3c595166a2ca2361c5930b2e1142089c1130142279c2ca85c90d85279e6ef80a093c705ac95a49758ada530249cc56d1b7121e625e8c9a8bcf051c12b41138142165408985e70b9234ea2f3c0a11bbe179a0cfc19f10f1179e05081c7039626d467085e701d2164c2cb8c9b012a11442478ddb02ee06d468c9265257918063da80b48bcf) (q (ReplayFast.packedGroup 6 0x32d40748d8c80b700540e88015037e046c00a8043003601940708003087e1b7c370812d00b601b46688cad021e03a40738d3d1a52124c15f811506d634942d78d2703aa34bc1a5813525764fba036c1cb0029016e02185990b2e0db200ac01b000610fc36f86cb00b603b408e8015126e34a200ac11d00b6038c00d8003087e1b7c3658015088224dc65640159a7204f408a811d00da061402d80e300360194034806701c2000c0a081611a7e349c2ff8d3b085a148422d8517108600549fc4161a29205845958cc882c3452414a86d30d460c9ca56878a828334e402d80e30036038436986e119e20504654406d8da61b7c0368538823b047409ec05b01de03b46c680e31986110400d8d3d01c21b4c370813d02830dc41ce413d80b603bc0768d391b190476a12849300b603b400d80e11a52139c3518d4280db121c9b1405b80b6326c36986df0b2a165c03685950b2e11b2036c5370912119a02dcc8700061b4c36f8453085a016c642810f0a4614f4036811d027a320c0fe84bd045504f6070912e823b01b42918003085a32240f9822b149a1584525406d8a46000c21684530036322c369864103b208ac43c8c83041a1e0449c806c8237000c21f83de80b7006c0e38c8a803701a400180eb01ca04f40a09399190604542208ca1191e174464d842d0b82006c643811d1912045c0ed805b0236116c5c893688237174464d85210a16327a02dc14101d6006c643806927320394641813d0882323c08a8ca10ba2326c2e0811d1912076c02d8003085a014c0708c850236148464f849302c1047600185d1193610b408e8c8503ce148c08dc391111d006e0758141027a4e6408a8ca101ca320c2208c8f0ba2326c2e0805b00a64f4c00d405b8006164c2ca80470236271200dc14101d604f40728c830882323c9cc81151942174464d85c100a6000c36986df0c961b842c985951912006c022817d00b632541e88b55077a325c10a93090a6647b40f0828f14da046e2cf8c8c80b7006c022811b028203ac09e80e5190611046479399022a32842e88c9b0b82000c2c98595057a32342cf805b042a0894536405b99121b4c320864b0dc2164c2ca8c9707a6077c5aa8a6d01aa1e044a08aca803703ac0a08c89027a03946418441191e4e6408a8ca10ba2326c2e0805301c2000c2c98595295e0af4646859f003627142a991a1192e077c0af8a6c80370504075813d01ca320c2208c8f191a08dc0019399022a328464281110ba2326c2e0842d00b601a4020809305ea325c0ef801b0f2a21143f2937108b615cc0ce42f5800604546508c8d0b3e321437085930d9608541bd8c9306de07841a48a14828303cc0a0813d0d860b0c6d982f5081e370a17ac2f525c5079628f814c8283166409e8593057e039400186d30b2a1b2c08a8141198e32c42cf85d1197e185466283b300ae0bbc65d81e50bd60dfc6558753196e185c0ef872317da29bc22a81651839079665d8cc5197e088c00186d30dbe164c65485390a4227f40f28ca7149e2ef410b43b381ca050430a85d1197e000c09e8115198e0afc658859f00d2019c0708cb30b82185c32485fd076621da324c2950c82192c3908cc90d460c9c18484030f0d185e6628cc70da6164c2ca86cb0ea632dc3918c6c8c2b03940a085d1197e000c09e8115198e164c15f8cb10b3e010c0708595092618541b58cb30b82271c0b046158926000c07281410ba232fc216813d022a331c15f8cb10b3e010c03480e100aa060c04882891966170430a88370891185611b806727f10ece8a5927a86d7015c0b0422b80ca01a41154161a3ca34e20a0c1bf00a6010c04f91a1027a110415f80e10da61b842ca905301b60bd4449836b0ba205040b094ad1a8e354c6a7806d0b820eca0a0c6df0dc205022e8c5950b2e1ec20b0c00306d6167c04f80e101b604f482980530086468422086d30b26165408d8161295a061403685d119aa185467045d1813e414c36980e101b652b403680030b3e076402980432342043422085930b2a17441a582c31ace36bc30ad1f70b8230d22e8c06500ce164c09a87c70f9a1f7c3fa93ef0496343c00891f703390dae09e809f01c2036c16b836b00a6010c8d0810d0882045415f806500ce34146bb8d5d023633a42e881350f8e1eb439b45d199d20afc6ae834b058636da2a9c21505ea035a08ac49502290dae83d809f01c20dac06d422b845605321dac42d08ad0dae04f80530086468436f86e1029204b41b5810d00ca052a1b5c13d05ea0b5c0e78441057e019c3ed87ff06d6103c6a787371ad50dae6b387371a9908ae3ec884108ad04f607880f30dbe1b8443a89e71b1a014c04f8043234204f40a481bf02830744096413d99f2014c021809f2342000c21f864b0c7207549eb82cd03020a449b691ed028102864b7920d1549000e05085070005044e07580a524c6513a035c11103ba4b2200bc4772399000e05089df0142377c08982230b2a16641b5800304e201ac6f78017050609e49b68d8f1aea0d7415f826f076a49149e7878d269d01ae51c800306d602846ef86150226164c2cb822b050609fc0358451090a04f41bc837f0aa64db415f835d27b6360a2a9ccd31aae353c67a8d530b16043c0f28990827b4e2c15f921e80d7000c115827914720dac0508ddf022604f46b9858b00d5) (ReplayFast.packedGroup 6 0x3aac1a587690b824cca122c46d11f619743788045008e3d0482c834b0ed246a445688f710da0db4345859f11e108ae2368039018a23d4263807d0106138c03980232406119c633846d003a01f406d8ece818b00e411580c5098a26c2062c0390456278432e80430de21d6c33c807d0106138c039801d08da036c04080c5198243d445688a5293653ac193893b1d660ff416d8ec0818b08ac01c89e10cba010c378875b00fa020c27180c511b6091417182e505b21e84452876685b300e4236807d01020c9c6c542458072278432e807300864f2c1ff893a845701f4041803909c601cc00e846d01b6011c263822b048a35546ac8ea3018a237416c840520a10b6632b82e305ca42d43d08886848b00e4122846d00fa0114040832706223c82122c043007211b403e808106920914193831121090916122803908da01fc03e8081064e0eec188836d215e27343a3859f2159091601c846d00fa0124040832706224282115c65700861d6c3788767098e195c33c849b00fa020c01c84e300e6007423680db0086008404088ad114a212c436868f0d16177c11584bf1982114c3d094b505b209bc755422b898e195c022804705c60b7417087a11ae237046718d5506f20d246ce4073845600e44f2846d008601f40408327045611b447f89f32566229427294050a7a250a021c039124211b4471831100fa020419380450092020c486891509ce1324857878d27d6159c4884039848a08ac4958073048a249c22d832d00861a7c185824508da238c2dc890307d2249c1ec86e907be22fc115892b0072500c45688ab114a22c43ac886309ca1e7c2e8950708421094a0885a50d7a0cbc1d483a7048e41dc39287f7119211ec11287a48087091423688e30b72240c1f4892707b21ba41ef88bf0072010c186830f090a500c45688ab114a1d6443184e52a0e1af419787270e4a0ea42e894110b4a091c23d927e890b091422d892680870914493804308b719642e840438b72091423688e312060fa449383d90dd20f7c45f8045008600e402380492806476445688ab114a22c43ac886309ca1e7ca838421084a1af419783a9074e1c9422d8f1f1e0e382423d824701d649fa22dc3df048a249c0a094110ba10cb6122832d124d01ce039892287bf091449385df065b0cb448d822b125619f423688e316ee23241ef881b114a139499c890324a6244a1efc245124e08ac49583d507b244944814245845611b403f807d0102020c1ef824511fe27cc1ee845b0bbe0cb48f8881b114a198427294050f76250a22dc22b13da116c4e885530e460cb222dc22b13e60f741d286f108da23fc40d88ab114a198443184e50e4e50143828943132a116c15a830b11be0fbc34a445b8086011c25d432d808e01242424245808e0124196848507be020403f83bb0e1e091422d802108da09bc47b89c90cb2136449e84f987d24f2a26cc71907fa214222dc46d11ee0f7433e85531392206c45284e5280a4ce449e432d87be11b4040807f07761c3c12288f707ba010c023845b1392206c452866109ca501449e82a9105a1a7c167424587ba1bc40408083074a13642cd8659103622b445588b10eb2203c431879f065a177c30f87272822169439686bd0e0a091423d834f24061a7c34e84f908460f9c96e44f982ee00e427c80430072391472b80f10b16230428244f981d655540038009016a498c982432d874a13641ee881b1156218c40786f108da01fc03e8045008600e400e804700922ddc06b823312b20cb48228e5921863cb475c872d048a012c23d9554865b0e940228043007201242fc85f7065a3ca472a8eb702e603ac0258095240d0cb62fb85f9074a0114023859f1da23c2474f8bc1065a05cc27c44d9808e012426c8485074a0f7433e94b7135611b4478807f00fa08cc46c83ef044e3ffc2118829224250141fe893289b301fc03e80810106136422d91f489b311b426c845b11e113661d2867d296e1a1c236807f00fa010c00e804901ae08cc391855311b2089c80090071c5a3a5434e80c509b2400a391c0810106116c30f470f87be27ac1d2846d11f616e449f83d707d250142728827084626e41138b7711b91b0e1959405101a54021efc3df00e71e0c330807287bf012402293eb04560f7a351c3a52195016e02d8ec7096a3b12324c32b2541185e1ec85eb87ee17aa30ac67b0e1d17ae14f8a668ba3116c48d45538cbe154a0efc3e503bd16e633087ba8b5f0fdc9254553808e0124a87453d87c651b21b6c04700920db212cc2590b4114e602689928a2f1bbc87a44858cbe16e2236c07f00fa0204041818488b7011c02486fb0cbe16f21efc9951346157c4de43d18caa1db21d9cfcf06963ff21c8c27f06e311f434d436d8dea486a1b5c4cf215d0bd604a80e31c0254820c2c185012208ac0c2809128d626044de8561134508ae11589990ada2592115c5630af225aa0efc6ff0662532a0c2d46b03be261402c946b03be015c0c288e10802462c4cb85671381077e0ef822b12c215d44b4422b8ada15fc4c441df80b2015c02a871f0a7a1b8c1ce840103be15f42c1896883bf232c2bc88d0830b15ec4d3417d890a53fa0b0c03b00964dda0a0d29925764ec209ec1f527c104d61f983eb1531047627f85110dc9016e25e84b921ed005600d801500b6072c678406d9672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c2ef857d149a1ba4380940d298a23e455983ed07b212949578c1291a33e549378f3690f70fb48cb912324c120662a783328fbf0a5414880c2801b00340058009000e1f7c968479781c64e9a357c03b01da47321b3c3db0d5d0066005801906cd16de33185b68e7f121c80a40818e7e11840408c5c8e7f1e5c39f857b08c202045f047978f2e1c84a6a4797a96e19f4230808128d61e5c2b98be08f2f10146098ac118b20ccc15a81650caa4c545aa84f9163d1cfe230808114c512c61f484b08d8303ac96446bf893e45f487a40818d7e1a04a5b808114d11afe04086798af62f9a040c681267251ac33c857b16a62aa40cb80808cf31a04a5b8679149a15cc51f46b58d6e554233cd46b0d0252dc99c85950e321d8c27886b50dca1bec5128a01147e298414f83d9094219e435f46b58d6a4b749018681267252dca35838528e228945008a3f0f1a0a7c1ec84a10cf2180c35f8a608d6b13c496e87190dee54941c3914e89630f6436044618abe15942b084610ec651ac25885950d024b74a5b933907ce28ec4fd8a1f148e1d9c2a98a0e896311842b085650abe12c4a358bcd155629044b994b7056a19f45aa8bf117ea0fd61f483d907e9182e0b284b38e3e5492230c4610ac615845fb44618966158c2b091f90aca292415a8b5d07d205944c1898512fe1c7460183d90ece0fd45808bfd08c209a404081931126086430580910aa251f2040c3d9078a476c04088b10d6a1daa305c3e90ece2c044c1897f07b20fd45fe82d725c603f407d949d17de0f94115426984d2182c8e446b9884a23f440c44b38ac2158c5fb85610aca158c8fc8a49130a2abc2008165221609b4341925708c621e406a94e284e7013c3cb827287eb1ae414f875b0caa19b4188876d115a2294458917910da21ec272879f0e7e0ba4a58945b078a0fd4212842101d212cc13c94848ebf1d7ca8844e3891a138a450c3d907da465c45b91210f361dac35b88a09187467c3b445a9807600fc0209057057e39a2258c9d712ae25c4461803f0082197425885a91092270c45690f50de2223448f44b18076010425848cb87ba0f6456a41f1822e07c40cd48c981da09d490287c8918f4cac1a587f50f9a1ec200ec01d13e9067e00e819e918300748f648bf803a5502454c01d2349224e00e92c28597007416545b5803a16d2446c01d235d21f600e94f090f30074a3d4877803a37ea0d4c01d035121d600e9452866f007419b486f803a2cb2430c01d1a65217e00e921090a3007492c44f7803a13da421c01d1c7920de00e886e904f00744464821803a46da406c01d23411ffe00e9154806f007401b4091803a0242057c0af0945069600e81a483f71a14340826e83d343ac0fd81e91ed5052e0b7814a8fbf00f4aa442eb87d20baa024c47f0091028607580a08607146c18146bf8eb61afa3edc03f27351e8637787a0869b1bc41a647bb8ee225d23d8c16b25d11cde08893ba876b11c41da427384e61cda3d5c0e522c1118633d846082871bfc0a147a78dfe4ca21fac3f529251e863ad87aa8f3b1bfc45447878eb6526a3b3c6f1298d1d563af94988e4b015c9db44478cae5202021d3750b122f4424240138952111c3d980b7000e004c021472383fa05ac08785230a664e12024c58500911c3e387901f04023a72387c1ed03d63b0a35ed013082642e2357c79b22420cac988862b07811a5638c81652a490ace00e86f7035246ec0d19251056646da345c64b07a5049e1ce8395024e509a314c05900aa1c442a7919a8bf30e1c37245f7846e05021b7c6ff06dd174604d80e503c21f1c9068add0fbe1fa4947819d0ac212122dcc01d28f646ca2a9c3310aa516964ba94c10ac2297a2aec01d2895154e38f86ae8a7b076c0a6406b81ca01aa299c7c11082032400984568a0b09ec16f873689b310b42388448897711e402080f302f21e8a242c1eb045911b601d80e30f31116e1d2813887bf03ac0798e6c875313c438887a686db1c7c299432f8112021c310432d8e021c1c61e430f8e621cf409542e58926273a16ec0eb289d0b6e23c848121f10b66201953a848b1c4437b93348457198416880c30c8e090c3ce41df83be407c208900683bf107485f40cf807e49a2062c1710299020e26784c716a5020641091db10c222c42ae86290ed901fe42f84e5228901f600e809123ca0a5c3a74073803a04248a091e50e9d016e32f86110b6d01260bb851f03fa150c6bd888e808f0b9c9838011019d011600e80552425010e02084a908f2475201cc6370c8e0b4a011ce9305ce3f7200ec1df003a257400e89490072256c23688e70caa010c95988ad10da52c42648952804354bc959401d88da0074474803912ee19b44bd865d00864acc18888ad10da1a3c267896a803b11b401c80c511ea131c03e808309c601cc021807f008a011c02480810456008496e801d20aa3cf41a490c107761d1c1bc9470803b01cc01092dd08da00e406288f5098e19ac47d865d00fa020c271801d01b6010c023923b115a21b434585df004651c4751838b080a3dc40fe88c6804711b402380490bbe167ca4a402188da00e406288f5098e19ac021807d0106138c00e80db0042008c024808104de119c479805b048a12f42368039018a23d4263866b11f6197402186f100fa020c271801d01b601140238ea31cf6) (ReplayFast.packedGroup 6 0xd0400389e122a203c44e688d9139e141c459868905063d1c73690fb02e627924e6c5c313c245440038975028e279c4e68689028e3d1c0b98e6d050603c41a0850721f62796006847d120927368a88341139a0d744f249e78b8627840de89cc93cb03c47388f4902e60c4c006890523e6417a4e6c9cd22a127864ba800713af1a1c4d749d18ec64c343ba93008c03162c2a54007939e170c4ba830b028e0d0434389c722a203c430088d9000e22ce7388f4911661f343da93a88c03170c3438975139e271c8a880f1028e0d0430080078d120a0c7a38e6d220a05cc003460192ea070434389c70c01273e2e189c922a207544e6c6010d12106c87149c992ea1a1c4e3c3b10f19269e02b89a6938b051c4e1c3e52441270609c87b102ee3e824dec6ff1bee4b624ddc0e701da37e20a7c10f029d26e613d91f30a7126de0b9948b027126d6a5680da93630b8c17a49af8e921e324d5cfa303c63b4a4d4c0951251269e19b8037047248824d1c17702d63d9a4ccc16d02f63b924cbc6f90f19265612080bd104124ae7a491031f464424738892b1da51806819841b21cd005e0288016800f120c09c89050f9a001c30049938d120c2c73687c911b1264670a8e33130711f429c497d8d0e1e9c3c544e3820e138a46dc6e311b5138e27484e312f926060f08cce8b97172c0b344bba41a12ea4bfd1e1268a25f6249851892f73e4c20c8f6892e303b44b84977866248fa4bac33111b525ce04b892891fb082c37f8553071e23f24b8d3a702221ecc3e5813692d73c0c29c8f6892cb198c37a913692bb51642ad495b911e49b40904959891214ac4abc1830ab5255618c92e28f8b2dcc2b08b5c89fb1594aa144dd88f213f216ac097085a0b5225bc4b702ae1f141da40b781de1e6426e8add0f66511c26280b692a70b8417a4949809e012c748494380a2013c7f249419282250c141827520d5250e4a0906104f2421a4a0c277050a0a04832493f84f20a147ef493d9fd209dc802493b850a527a49cc4870ba921de19c887692672dec26784c9172517e629385f8926305b40b58ef6925711d4488472388e612d43914929aa5a02d2493c1750f51244625e8910924712e425a8eca924311e4009491f8ec20a7c3369431296116d63c185b492371bfc2ca871d264d245615289138b26198c32848c180a62302488c0e30e45243624692aa81af00b40af80d6920b00f49cb49038206123427047b982f625f222cc471085a12dc9a084590b6721143dc42f384720bcc24885b328460ada480c123284d23fe087941e91fb4c0499b48fb8eb6535a35cc3e907ae1ae247cc17502f23b5a47bc58b1f91152e23f854a91eb03ec04847bb8f7616062c08a6b183615dc61948f391e6383c0798e0491e703bc0758f0091e3015c146809091d319b433586671555239e9f5817d0751238e56184c7155123860418b4d16f1020e0418b4909922d0a46ccfbb1f921a247e647bb8f7615c446c47bb8f76237e52f855f14a523762c48587220923662b7856b17a51eee2b6856914751c2e8fc870a8f431eec2b1857114791c2e48089bb18651c262cf847d24f90bee17d8caf0ca11b3637f83b10e9d189e19583d7078116860da8ffa89d710fc00143e1889a155c28c41ab914a4a7a046c08d2445008627891f90356239401085a1189a1b345b98c33175e197494f88ab114a13942758b1b07b213ec28085030dc6487461d83e10f12312c2a083e521c913ae43183d90dc613ac378832b280a1e843138335157a30ec1f38c41283a1ccc62546cd8b4206ac36689c11866217c8dc857714d51b362d0855f0b4206ac4d3885f237215ac52f42b387f60aca010c0210b4313c40d591f9181d00860d5870500420ccc2af8c4a804306ac0108c4d0abe31aa010c1ab09e20084252d1f91865008638584a5035613ec27884f30daa1b8c36685a10e9a177c2af8c410c0e311c01093fb1579168638586b10f16157c5d78c4121ea181c2d088a50ea64a54a5084e5280a48e45b944a5835613ec278870911b212946078b1b0e0a1c2c62588dd188123665938c1b0e0a1c2c19988dd18bd1c266138b410e0a1c2c63f88dd18f512960d584fb0a0213c4281855f161e1294612870308c11296252921d183d129637183e18df20ec42ef879c855f158c58b41ab835613c42b48563055d06ae1f084a5035613ec28084f10daa13ac366833311ca1c2446c87f10f161d342ef860511be23842ba8b1091c31bc41ee876b0aea22ac6168c2b066a00841958ab7247a2d9a46fcb05182a304c33480210e0e228446f47098e1245b460248df956648f45b04709a42e229488787090f4253142ba8ab7162248f41958b6691b330a460843e1894a06ac27d850109e2140c37188d90666237c37c83b1248e177c1f0878b0f3a1fc43038b75189e19bc45048df8e0e1c2460988dd8df2491c303878a91b306ac46e850311b1237627885630ad2302a46cc3e5228d1afe4948c18835706ac252c4f112a906ae27881ab12010abe4828c0483571ba438088e509e21b8c27585750ac612942be8a4d17362c1487a86bf115622940c9910f09ca06ac5b082af298a2aca0d5c8630dd21c042d7832b07b64cc455981ab07ce2362252c6e3094a236e1f2923e91b3507460944a58dd215d427887010ac62e6c87a88a5221e22ac431865d073e)) (q (ReplayFast.packedGroup 6 0x1244372873512361882056cd45194a33b40b98ccb163e37b202fcb87153227244ba82950002051c37f868713820d740eb805f0a321b6c36a84f309e200843a68897064e4afc12a824f00ea208405681a10d02240423284e3125623742d4405f92ea27041ae8331170e27240a386ff0d0e10fc280800301964afc12a817d08a200bc019914700be0e0c96c837f137a37b42ed85fa80bf2b5402f8147228e075c54c834109c626641be91bf035a0764468840f1d863e5c79d89a91cc926660008147068213ac3218df319da37dc2ea8cf30beb17d449e464d93321b72065c43f000614044ba86ff0c9a0b5c21f80030a022e1c0a389c900020d0406587a70aa61c2a4e0c3311389264e28c8897004119361bd92d906fe190c3268308819733b46528ccb1bda032c4e042c1892205f491940ad8dbe0b0412780ac93072c3c4c94977809639fa49fc1d5057e488236ec58b13b618022f9c68711c6238426784c9171e17cc5ca42ed84fe09e481b40ab8dc21b7405582ec927b00f49ca48db91b6146241ad0c9082643c22fdc687138616a64e6833286c705d40b9816b1eb904de49f893c816b36546c986e48003170c00040858382451a00bce451c12394472589831c31000627d80070d0e02d44d78085166a021434380b5135e005c0da81cb0a0e001c0a383411e4e394c46c8111026e1f343da8835000242ba042c687016a26bc00b81b5039607340c6850709f6051c082886715960c9c16581d922fe48749568ad506c615247788e13010a3d1a1b1c33124421a1c5658105064e10040ec834106c60e0c4688f9f1eae3e5c1de88e086c7100419882d703b22ef417a85a904120dfc43783628b530e741788e8686c7332c1b142d59e4242b4850908513063e0205ac017039a25da042cf3f05aa3d0a00bc147000e1a1c283921d12ea4ab44d780171e4e0d047fd81730272483401e84fb0dfe02d46ca8d930b520cc404245a9a16642bc5949066816b3fec07990ae802f1a1c283921d12ea4ab44d783e509f6051c37f8acb170e075c198914724422f041ef80171c2633b46758f491e8e3cfc48d92d9090217d4773816d0025005e34389af07be1bfc1a0817302721f343da801700aa048c1c18bbd016a02e404986c9101a4b6200bc1730d0e26bc1ef92ad002e37b487d91071cda3e7c48d847d0bea1a6a00bc34102721f343da8687135e16a49568b9309022d3424492bf221617d400b85391f3917d62fd85f50bda31b25a6c687135e063c47a855b0e3e2d325e0d0291c723c146a290271a8640bc81980ef25b2112c7b585f50a712d365a68bbd994a328c1b14b939ce24efc87e4b87828e0f9415f8b75866248825a7c3bd21392d369df80b5012a3b22271ce9d1c7202542714b4b88323c6a59cc17902721f343da8b39016a02547668ec71d0a0a141b84b399cd6399c4c18e1e91eb014c47a4b3781c22a640298090966b109c6ca891a800342cc852848109520004a054b059e423c947048f19160a3c7a599c05701212cb6856847d21412aae5528ff51fe640a47f68ef722ca2aac7154b298902179258fc0cb02712aae0ba801293070a144c140cb8f8e1f3456e87b51556032a587cb0f03ba076c7394b0f9dae07bc73b4b0582f20a1423e801295a33c048148ef91dae38147818eff02de2b4221bc43729692be60bb816b1c412bde7fd909708324222570cfaf1f723d3c9fb8fb695ab2b54883847721fd2b56240847322052b4e090813902ee3e0a568c28500252b2e147829506d12b0e3e387cd15ba1ed4a238aab898e04a2265c4d509a2132c5c64aa5954a03ac0798e4c954b38ac0778ff48f6f1edc74980e31c552a6654c8aab154928b626784c914592aae07780e91bf12a9671a80e31d352a6607580f301ca37fa53bcfad1d3a07bc7b546cd8e261b32533cff51ff23d6c527c4810a712756087848113a928e676781e31f3d27f60bc816d1db9213e7fd8eb503d6213a4fac05301ee02424f9c76302ce274438c917293e34a449468eb2939b17a4a6c49c3926617c45c7484f82e604e48b7822d0f6f03ac0728dfc8e2b3c9c7c28e531252025475a46058caa1ba442745ada1123fec209909c80d73ad47fd8f2700d63eea003c9750762001a271ce391e0a24a47b5432f892210c40be860508cd001e2718975139a001c34380210b5a480c19794d5229116b62718501000e1a1c2d6921d0c3116b62718975139a001c34383e50042477c34086d50dc6051c91087150f6e16b4a9a83790bb91ede36f86db0146534a271c331138625d44e68007028e1bfc34381cd0396138c91087b70a32125c956842725e6166c9278dd7194a112c6f649c38662270c4ba89cd000e141c4f849c3800e051c343922f0f6e0cc44e149f1831e125c2ad8687255a109c37f924f0c7635142de835d083636f24f6c81b0dde4a5a4f5cf2f1f1a396c4d48eba93cb0c2c4f249e79f9240bc0ed8f9e93cb35844f0c41b082e401a38ac715049e20824e7d0c9083a40ba4e6c687000e25d43a3878c815b02b441049a382e6268a4c9ce751dd2078c76a49718d0e1e32471c6872056238c55040e781ce3a6a459c7450f19001e18581470682170c45989c911b2001c4b886891e8e044409b87cd0f6a264a4b8c3411ce225c47a440078396001a275c6ff245e13ac37248b3836a001e2e1830b028e) (ReplayFast.packedGroup 6 0x40b47eb90230692167c5838b1d0abe2c4a032d0290a723d9200cc5590e5e1d242ab854f0e8a1bdc3908763000e142c27d850706aa019400c806b04e20adc47a80cb026e0484042827f1d3e01c471d40859d723964038c1e3158501ae079928900d6021423c80711dba386c1b1801280e311e4079816d002601c2035c0f3251216ec003817900d611e400980711c06385c71183490b3e247449e4071809a14e43d280711c22381c41888250b3e17f422484d90b7e10ac2348e0c80d716ec03584cd09a612045dc88af176101ae0bc80f3000e01ac7708e1d1ede0d2449e905d099e245a035c17901e614e47868e0b02aa3bbc0e0806a8033001c3b184fb0a0e0d54285868703aa06fc08082bb02020b0407992890032021423c81e91dba3dd47a88363009e2b120f4c04d02da14e43d28f2d1e120df478a40859e52430c5278f86803304041609289010a00640c8c95511e9006623c817901e60644120897b00323b645628f4c8033167c00c81e88483013c0258e8083d347343d287cd0fee45ec120824a832305e4079804d0a7247343cc89830fda2b741168419099239e4a0a8eec810b040416080f307c202147708f771ede17dc7aa408582f214e41dc806b9e660d140f440658b761304814806b00ca0da4802827f1f9d01962609029010a01941cd83b2810b1304814896b15a20d8c4c88539076d01ae0ea81bf02020214160806b1dae3bcc77d8ee91dea08dc77c816f022e0d140c883ab013e398c409406b86c601aa1f0c4810832436a15dc2712306024415d868508061c921dcc41920910ede0098f62876738a47ea80ef00250e6e07784d509a238dc719859f17610df63fb927a86d309f41428fd886ab4a7414794cf0c250cde0268976858f0f7453842c180ae0a24048406b80d60ecc1a383491fa101ae01e8139241a01ac29c896b0bca3d6215bc2b71e5a09fc78442b784fa0a147884241868a3b7a0f4c39b102906460c88ed71df23c0c779894902de12040678814832303a40798e76826f3e2c13f8f6c819709f41428f7301963a92042c271166604da035c00700bf13542688ae8800f1a1c0a380070002017c03580851392137c0f48021245e10fc00180af0dfe0d0412090b11b2a3c9c8578ffb08fe05dc079858b0666064496c908884830d0439090b11e4e42bc7fd81770c02483c09c41e9810a01ac0578001010a27249238687028e137c02f8007068242c479390af1ff611fc0bb80f30b160ccc0c8908906f64b4a0c8c3a7082624f484e804f0716419a057c0f902fe1fea042c00700be1a1c0a3808509be02bc0da81cb1e4e3e148578e531f7603bc4b940af810a017c0008007028e42c47fd8f271f0a42bc23f858b021e147c9f8408580021a1c035878b010a03f49f28996810b1a1c3c68147010a07348a340858d0e1e3438687210ec601ac02f8001000e051c1a08191015e021455281ef04822b4c3e687d10f6a21744d181e884833bdc77581db1db507be7fa8fb503b63e020f4c1e903de513c267854b1fee076c7c141ef9c56076c70c41e99f6e18047d240af8ec61c340a380850682001c02f8001028e1c840358191154a07bc56987d110ba1f343da81d703d21d1c1ae835515c213ac28082c1015e513c1208931056d02be55281ef15f202ba160d0ab1f0242b481e8177009a120c06741e98e422a940f78ad30fa221743e687b506c602bc0f4944f056e15247c042b7899e26dc2a58ff683df3c8c790864d1ded07a67db8fa50dba3ed2057caa51c56393405789b68323014c0a381d501ee027c0c883b9076e02440f484f309ea269c4ca41e9828e1bfc27583e1066d06460a386ff247e0da40c887530dc6094c8e7922e80d71a1c26f81ef03d201ac0da81cb00be00040038147068242c46ca90af1e4e364c75a8fbb1ca605dc09c8ac303ea23f484e41ef8d0e137c0f4806b036a017c00382b71d6a3eec0f78f84856f07a403581cb00be00040038147068242bc7938eb51ca62b0c56942419efe12a47c041e980d61a1c3c681cd2625062e7fd8eb503c63e120becffb03b63e12035c68709be01aa065c1e30a9102b656e944680d700040a3800700be0d040358687138e02b2057c6dd099e3c8c7db81131c9d02b637f8001028e236c003805f0002051c1a080ad00d742c47fd90af1e4e01ac2c581bf109d01ae8588ffb215e162c03540ad887e000c280897c815707a4761901f03c63e5a02fc975052a00040a3868700be06d4082818b25360c9c055805311ea082406a82f104822084917844d006e0cdc09640ab8d0e25d414a805f020a0c9c94d8001028e1bfc05585190daa00844e3877a81571a1c4ba829500be041419382d7253607640da81cb087e140400189c7015a1bfc19880aa815b4a6c37f86d125b250d411040ab8dca329417a8cca80bf25d414a8001028e1a1c4e4805f00a603ec19383e5111a0bc412080ab03ae029c410922f121a1a1c14a80fb064e0bdc17882c102fa176421f80030482014c05388210dfe0d045ba8357015a1b4415b8433015d02b63a686e51a8a32946768df715aa0f7c00681730be902ae1788053028e24fc1638995015648ba02fc68709be27244ba82950002051c343833100be02b495f83e52482491c31140ad80be0cc45c389c912ea00040a386ff06821a1c16b80ad13260a5437f850113be))) (q (q (ReplayFast.packedGroup 6 0x4e00b81830dee1d142a7872f0a0e07a4a91864113e6142c009405d84de020c47186b9058e0fa4028804f20e1004e02a80130566155c2a792dd08d6548c34286410cca191432386370b761bdc3b18007177e017427d86e5087a21e40d081d707aa0b3c185868f111244843cd876d01a207eca0282d483f72bfc58c8573161903465568ab50ae62aea02ec191037e0872009c5570a9e4b7423581fb00aa060c37b87632a46190415981d90d0a19142dd8007099609bc471808309f61b9421e838910f2068410e809f01a20244138829b06161ae419b8051009e0174721801320e50cde1379289058f020c47184cb177e0b1c3b241e98e8a141c2a786f7002e060c00386870eee2744986861d027e048c26f939d03d2355c69e8d1b19ca37946ec827f00360c6602882ec83d34c3409183e7099609bc7568d0d071651ac99c94b7125a487c0f4898105db05cc56242db8de2554216acb6516b615cc5b842c78106238c95185f302f224eca3442c5892e472a161c03d008200ec70541558c264b540aa424b8b52089c0f7423f849608fa15dc4130832434215cc3631dae05bc77c42b7945a28ca144c26f0106238c195866d053e1a3495883c684df1a1ca6684c915c5093680c90030816403206ec0fb11ea0c6406e424b81e22a9211fcaa501ea03b471a423d805e518a0f7c1ef14de17a453641fb88e60b6a0f7c5f114e907a60f48a33142628945008a690cae4f2a0f4c4cf13f228745068767146d073e26984cd146504b6096880c832303dc04f89b5254d039ea7e9170819f03c44f8408583d23c0200cc01913e101ae0b989fc80bf0444964401981ea039a00bc6870f1a001c37b87450e920064283801703221a1c2ab805f00d6033c0424191850609ec1408190819f1d243a28687019e07bc23c847d03f63a3c07e841d1cb23e2c0e78eb883f7107486341ef83de10747c341ef8d0e07bc74780fd083a395475b81cf83c60c4417a40cf8d0e033c0e784df083a3e2c3448f88839f1a1c26f853902da073c009841d0a163caa0e7c41d1cae1a2472c40cf8d0e073c0fd8f871f3605e43448f991d1e03f4741804b019d07ee343804d02da07bc74780fd019e107475b41ef883a430434490c2839f107472a40858d0e141c3a2808509be40a2042c7450e92017c28380170d0e155c035801922ca073c0f780851eba3da43448f651d1e03f419b8e7f019e142c47c4085a2ca1a1c0fd816f010a137c80141fb8a720134343801303f63a3c07e80cf0a1639da0fdc50b1e0107be3438e370d12137c71a41cf8d0e409434484df2045033e04a803b240d01ae07080f101ea03b42738e34802f142c00b406580d62cb200bc50700be00643a485570e8a1bdc0038687039e005c78c90831ef2421c1b1812108fa01343e68539019e04dc81c40178d0e006402f8507000e1bdc3a2874900ca155c0e7801709be0b520e7c0e109d22a9200bc4c100d62a945558017160a05e40e74065826e01920e7c53900263dfa02fc1d100bd05562cc86e4826f4d244a0406b88f21204851406584fa0a1481f405f80321d242ab87450d0e141c02f806500d604dc8f08f2a826f1a1c20e91e11e4101ae343806b026e03c40aa868723c105568608f89218e11f41418538826f4784842406b8d0e10748f081371f0206f40f7854880cb017c28380190e92155c3a2868700ca478478040658d0e01ac8b28687062a4784032406b9fea3c2c274405f8a0e006439787490e8a1bdc003805f010a0554079836300d61a247c590c3009a043c23c87a904f606464a09349208901ae07987631ef2420c0c88d7d009a043c23c84fb0f521b94138823d0c25017e02f806b083a07545a5406b83aa01aa02fc4c1000e459481481e9039e03d40ea805e83d33bdc3448f02839f13044b5868914cd06467bc9039210e01344ea41559e321a2479640859fda1a24802406b810a03cc3448481050a01aa02fcfef14ce0d1c02f4137883210748484085a8ea106484a406b8a7210647bd40198e5e1d1437b80070d0e006403580cb010a142c09b86f70e8a155c39780cb0e9205549558f891e56431c86090430722395a0aac6f70aae032c2a791fb255643147c48f2b218e410c72b847704fe1a6a09bc6f70e8a155c397855901961d2408082c1026e16ec0aa81b7039e0b947de8f89216e431c860904303b6167c0f48191043107a61638a1482ab16ec08082c1058647847c48f2b216e431c860904306960bb42cf847d276a14e209bc50f268a0b0c7c48f2b216e41a4463904281971d8c28384fb06a9021603580190ab21cbc3a485570a9e1d1437b87210ec6142c27d850705ca4a240f48137010a0a24160935f11ea2cdc37281550496032c7a24155851208fc0fd876305720b1418d8651086e09ba042c179010a0554125c27d08323cd47c88e5f06e24362042c1c1010904de0bc8136810b05e40428f451f8e17dc83c408584fa021477188f31e7a3c5c026824188fa49fc93d41e983aa06fc1208f711e1e412c7d8834703d1090620c8f351f223f041a481e983b649ba0aac27d21c241e41a29438826f3dc47878e3f20aa416c026810f01d611f414287a881970d2459c408584fa0d248bd87cd0fea093493a859f20e901c61a4926e80d7006439787490a9e1d1437b8763000e142c27d850705ca0d542dd8f012006) (ReplayFast.packedGroup 6 0x7640ef8319042a25747b5841d1f190b160b28218843b0b5c17a41b3a3fa0b720c8c8f10601062e108817d83be16b2092d24d0c42379c31d891a80fb01f47d681f31ed501f60f081b28033129ca0d40018a16004c44b86870032049434380132406000400c818b09be24bc1e3821c80df2d6c1eb8afe803300040c180130ec61c3491b911f261a19040374001800200640df8363078e004c16381dd00f9040624b90ba80fb01f41e380190d0e137c00982c7240604dc29f8190811b07ac0f38e8680fb004c000870d225a0064343925f257e1bdc03e401986c6000434380190202023400992030d0e06fc0be818b8a0e062a080c019000207541b183c700261a1c046810083230ee41c2418b858a1864284921a80331a1c00c800102063a3a00cc01300021c340c88363003207740c581bd0e960e6a00cc001037e0d8c00980010e1a064400c9203026e48dc1f3912d078e1a1c0ea83b913f6291c04c81db073e109c967839087970ee404c8a3e8773248c6344363878e000412dc0ff28a103a607480f51d6907f67b581fd1d39000600080130d0e0d8c12d42c78fde440483e425b80021a1c04683c700260b1c12d837d912e2212183c1c103b5096e1e3837d058e000400992030d0e0c1c12d83b902fa026416a43b9912e474a163c3c700260b1c38c87790c820876284821c858f004c90180010d0e096c1634385948e29146308a40858f004c1be9203026e0f1c0c582b7058d0df600083c724490dd607680ef215d0b5611f82d303c6017c46c425f84be0b52163cad51f3e39b47a390ff12223b3a161c655102e554212fc37d0f6d06ce0f38f5680d721cc93c4001800206cc009911f00d648dc16383c7225a45ac38686f70c821d8c0959203026e070427d86e5079606b4049868709be2a641618ecf1e8e3e7c87f84bd04bd0b0e15b808304de0f5c1dc41b38026447c03583c7036618dc2ac8647086501ae3b18013223e190438686f709f61b942838557078e087421b81d7246e447c31b912d0e1a480c3438375070a1d3c1f0868709be01ac1a288e306220b0a21bc013223e0f1c3238637039a1564219c86705a10f8615e85bd21d10f1e00984a6877353d48094395a7220a6a0f7c3b7077207bc2fd8394877326ac15b9106876f40cc2fd902e83170b4c4d5818b0d120e521d9cf8507571524793439b9ac227840c54395947240ba1c8c8d905a64a1c0f140cf819e42ca161c2c320cd0e2636586e10dbe210a1bec0f113750dc67d18f850d123e7a067d0670b8242a200cc0cf003109ce11b827285670acc30c4101856e0dc203ec101230601e403e4371a05e438c20d90ae83b7279457b417d85a623640ed89e702fa1a247d1436b9ca639c43448e6c86d301ec03b855a86c7225c09241e383c63c9a046c493011a156a0f1cf490d123d1a0eeca7703ba3a340f18f568587013c1618e53214a42247dd827709b90d56088811306d64b220eec1dd03b63a1a1a2c9cf215d0cde7cf8f47125239b218ccf05083a3cba0bec17d1f750b5638a84e3083a27aa169d1511ff50b1e1089408814302848a142bb88223fba096c6e10dbe04b215bca2d056e131c51f421d8306087215cd0211a5a249c66842b38cc64cea14bc29711e903460c780d0849b0b7c1718e9080bb0174126429b8c72192c16942218c72192c168421d8ec6059c38c930083f71e9c9be41b18c7a489a0d0c63729c101ae03582b8826f12242354125a4be4afc2ad410d800617fc6568d3d1a761164645410b8e561ac43964013802601b62a78970802f1bec966401380260634036810b002e1d8c003850909f6141c0e594fd25f225c4397823310ce1b9404392d5018502c631e864e802f042c4b88013002e1cbc05884050f0218dc323810d05a100e618888e2802f25c439794ad0026155c2a78745046202c40c6868706160b041939471051e16dc08583ff295a088c003803907ce005c4748bbf0d1e22443cf88890f36222c8c48425024a4acc1eb821c824b07ec46585171359005e343801680731e0401c810d83620644110410b839a004a00bc26f002e2382073c933066502c60588013031a1d8c0038687039a1e342a793c50b9502c6009820b25ba082410180550ec625c437b854f0aae1cbca9186470c8a190423584fb0a0e072c372843d016221e206bc3110d7103469bd855a8027275c00940cb83064dec0b2855a810b00dc410843c80db1d14a32405d857642f420790b6806302fc08540178d72238a009c01703061a1c02e88b3002604fc032930c80271a1c032800700261a1c00b805d01a2039ca38877503061d8c9868031021a13d4092808528d61e3437b85570b96184c1aa8e41125a4e2c04380d709be01b2042c40500b901b69ce8a7b00da335c49388b480cb153c3c6405d8d0e004c96e80650a160172032c7450589017696e8013002e060c02a8763000e1a1c28380e70f1a1bdc2a785570e5e548c06586450c8211ac09b83950dc610f443c80bd0b960b0c34384df047e0e54a9186450dc610f443c8637227e001c0ec94ad0566068402e808500ca107420a90bc80cb019479090a706323ed2042c2c3010a40a44a190031f563fd47f38e3502ea232202ec8e30622017210ecb5516ca2e0444c8b5a80271a1c009878c83d3195499982da81a310fc001850d03061d8c3ba85f913a1)) (q (ReplayFast.packedGroup 6 0x33ac6908da504fa12ec9d8401d802a176c3a28ea6802b07042ed874b06ba063c3a486d30b2a165c36584dd092600742a7921f285e29cc0d981d5050e01cc02a80151a8633ac1768d2089bb176c3a5835d0e9216542cb854f285e29cc0ea82870712487c00180411a8637a46758d21194605cc26e44418b76110449645db8236176c097c1d1025d13ae69e8ead09d50e560e883948bb7074c08d435d800610fc36986df0db2164c365829106ba05522eccd93083636ea2e9c003274e4efc68d45cd803634f407a8d288b97357c3ed8d788b7b35343ed8d668b7701440258cbe8b630f949ae43898da61b6402b844106fe0e22181c59514662e345cd8bb306062a821c9d169262e0e4c38e8db08b5b120c954439980f601e433a428d851a0e621cbca6b07da289215bd0f10b1643ca041c083056d0e36204838d2509095e0d080c30362464412b433986720e5a1e5c3cb1f95169635586ad0cf6187a15bc2b714c913d6061924305a10b8e17184f48b3f13c4a0382cb0a6d156e9f5832f0751152e01e80411e7d1266a749547093114f62b6856317b512de25b90ae8a2f1ff440343b7876e39ba25bd0a91d6a429425b8fba8a1b312c2b08c0089af12a426b42e385be0b8a280d06d21160b8475e42e385c63aa2275c4eb299913f63a4918089eb4cfc75744f3962a157c58444eb84de2baa274d1210c4d139e2f08c3a89c713145e144d58b2219cc3af44d38dee2084928426784ce183c31f44d1903e02321fdc2430b6d0f4e27283e9264a53aa069c68301a50ce6a20839c83530fec19c81a907a61c4c4cf44cda1ca147c7ca4191a9da39f206dc401063a036c0c844cb8cf61c743048833090e1732256c6f111f512162ef810a88db19fc18e942888d315cc5f144658d7a435a21ec3d30dc21a2a0ffc2bb1f5207fc7a5442781c61dfa1e9c6f724a20ce442f83d287bf10c497f42c185820f641ee8a0a810728b4041436b8fbe030c1b083ba863f0c7c1b543cb91ee3eb21dbce390b1639b21b8c915054a497218fc8dd063d0dae46e903086c7041c8a443558dee24da1a2c33122bd0cde2e9802f0e810c8e32a8bb486430684419431f8b0a40ba15dc1f303f23d82144c28920120aec7fe43198e621cf40c09442860b2edc84b840f21390c061a5926e85ef09b41c942d58dfe4c9a162c6eb0e4d0b0651483d7143109fe13f8708854f0a9c01b42b3a5b2549a144c289081a102c7f64289a102105c7f8416982d253a212fd4bf16cd092e38083ed065653e488a423f942629a4530836514c5086e33e94288163063c8e8408581620b3c155808483230a9473e867f032107be24b84930d51077e24990148367000c23e84711bb90536337953e824b0c7c190809082270fa43b3410186460c9404840fb81f615942b78bd881f729642b08a4281cf030411194aa81bb0fb41f889f681b719fc069c0d3060902361f49506810728d42628a42807300e408985930b2a1a1c2a7878d29d217ec6f4406d992632246428c8d0bee323a01cc0070d0e153c3c685510a9a044c01c830b07aa01b40a680dd0106446490182bd02020f8c00b81ef177e0edc295824b079607841449106810701b42a786870f1a070401c814d0a1204940464071874a284a036c54f29aa044c0e081cd0d0e153c3c682c500721c7c2a8854d11ea0a3c07d82c1052e153c00391d103a6075428385bb007203ec0ec868707aa06cc10d807101b60f7c1f1809307320cdc194806d01ce238ca72808283671a1c29582150bb60edc41a826f0bf61a8c073414f85ee41f20a6c18d10cd04960a6845880db01b41b184c9172d044e3438feb007101f632a881707a101960fb8e9880731a1c032803900fa170c497407d83821a1c01c859513de125ca9b88f10b2619044e9842703a636946bc8d5f1a4217dc6754039839a00e2036c4cf06c500e60e0806d03aa153c08984970d0e13c42a88507024a00e40d985c30a3601f40ef40398226153c0d985c3092e141c284868712b20acc28484f10a5a053c18083190dca17e419c8345221600e409a90f083bf0adc11f41b383aa076408984970a9e142c0b2855103663c144ae8f6a8367141c2a884f102ca153c08984970d0e06cc092c299285a0d7409241b38d0e154424b850b09be146c0ec81b303be097a0d9cf851f76394c79381b3215d0b4e2c4822c847f39b47cf902f06e23f220f1c3e522e101c678290071ed601c47ed41138d0e137c089414f88ca1df20a6c52d0632053a089c1d500da0dac0a6850b03c614b428385090382073446c846905a608fc08982d506aa1b2420a85890bf243c20a6c1d500da0dac0e081cd02990dc608b846d08790536169851b08d223641b8816d022e0534236c7d512de4ea20d9c5a3111e133c0d9446b822e10f20feca230ac2287a046c459011a07f20a7c5f90e1d048609087c70fa6053a234c2d303c22362232c7170ec617e222cc5a529821e84524445181ca1212077c0ef1241010e0798042824f1b8c093444d841a22fa224c65913d90036075800c887b05b429e4437809611b2219c20f2a55053e0b5814e87c31d2c2d843c78cae12b2039c49300e50e6e33f95308723199c8d443858e3621f21b1cbe9098e2eea1a2d09d03f23eea18ccd4503c2348a180c2b706890b76a6087a109f904d61f78134858f33b44f18d0883bf) (q (ReplayFast.packedGroup 6 0x2e7c38182e5073e0e94a548ae485cb1ba41ec83e912a21c9c44d912106ce023457283290df909661f4892515ca0e9419f8243002d00061ec8a9d12a21bd412c800106222e849a389250b6a2b945d386490e0e2e7c9f38614800309641ec83e900020e7c1d892a315c909661ec85df0c222e843e7888922421e6c35a808c80031bd414f952700022e9c2f58655124a2e8412c85af15c9096633b881f23b645e445e91ad05d209645cf400192a216d40008ba0850f41dc386877b129a2e841ff828717490b5638886f7057f13c408642a78cf6257ca9986a6849b0aac1534023849a008a15dc171021e4b1a15cd43f21bd02c680f81e71f2d015e05880568567198408a429b82d232bc8274287929e2a741fa8b4484ff168c72942738b2219cc31a426795760c44622426586222ab20f7d0ed05fa07ba125c0fd225d08d623a87b88007000c269422180060c6210ec00305a907fe001944283f7000c0fd41ef80060bea0f5c00305e5078e00185528367000c18741ab80064b6208ec0030239067e00194608153000c054416980064ff2051c003014504ae001812a82ab000ca1a4141800614c2097c0030f4d04b60019250824f000c987411f800644ca08dc003023d04560019156821b000c37240ef80062f9205bc3d9016d034e33f95028177197c35440b780fe06aa05ac0030565015e02b81ff03ce3d4a058c1ed03fd019603281f903da08047444065816201947d440b183c207ac745406d80065112031c31b01a5015e0f082ba80830f5c12540378daa049a00ec68304cd006e02580b6802b05cc22d400b807e09ca001c00300161b7c36985db002a01ec61792f28017000c00a839900b2015c02a86d30dbe164c2ca8c2f06d221ac4c78989131626342f193d50bfd000e00181d3025d000e0058003003607340da811525360e242268b2b10dd002e005864b0c720b4400dc1cb0005002e0e680038162002c00e8115003a02c4005859903ae067c00d827f002a000c21f86d30b2a0a5411a80bb01de1e24a64811b05de0dec1df818f08060c942cf82cb021a00dc2c48de51ae6339464e90171a0100de001843f060626fc34981e70a46293200dc1150c821b4c3bc827f000601046a18ceb1bea328c3dd801b02e611f428d829b253a0d0403187d50bca23fc6bc837f1a0d002e00e82bd0162000c096827f00160ae40a08dc91a8637d4aa3801b097611f42e5400b803a02c415e812d038209fc00a8003008210fc05d80ef063a3724434806d001602d400d84bb006d04b600e801507ca0a1a058c6e1037e00742cc82bf03aa09fc91080150c9616541a9812d0236187422081b302aa0c7444e80b110d205a46858cd11a4a34b42fb8d2682d34f2400d84bb127a4e842de41558d961b7c4bf80ef802a1e340b4401d8c9618e407782d101de31dc00e80150c8218e40df8155052202f405f812d023601140f7878c82ab192c31c82cd01df075436f86390c8203bc00e821d0d52000c21f86d30c961b642c986cb07ca0b3c0aa889f0dad03be00a85930b2a03bc149861f092e046a077c0ef18ee1b84910801526dd03be325863903aa16c416740b5800634f46688d2d02ea03ba00ec6410dbe18e436582e5003a02d4353897f044102d636580150da61b7c3708265016a36ec20b8da4803b078c0ea801d1d4d078e172801503c6463a172c6410c721aac0b4c01502d237a42c48d428573005411a42878162046a01bd205006d09fe00a835f0235087600a878c83c70a4c8f44141802a1b841b78498806f174c036400b809e002c6b28d4719aa0504687401d86ba0a1a00ac03704fe00543a493cc802b007400a9425006d007600e86e1002a078c0e581c7057200dc13f807500a601e400a86410c721d2c94d86a503b20c9c651821d199109fe00e8015006e1b840e381cb03c609fc15cd15f25f109fe00a8557104d078e00a81cb044100de3658015000610fc36f8936803b073400ac1e3279a00740a3801525f200742cc8597027e02f401b4115928a0a6a00ec5db022a000c21f81e3003a00549f585570ab225149e486e106de04043c5800109e62c8208ac1e3002a1b8491f85db0a16007494e81e304fe00549e4890f1232242c00e86d30d96078c3a78115098a37a213fc5db0ab2007436986cb03c61d3c2ed84970202208a0f1c1e3002a0e520f1c3b10bb600743a58749002a4a7431c86e11146000c21f85931b7633ac6af85cf135a0d2c597401d8bb6007400a874918ed007600a85d91a8500560e985db0da61b2c00a801d03c60454172874e83c7176c00e81e30e8a47a413f8087110509fe001843f0da61b7c36c85930d960f940aa41e3802a3a9a00ec0150bb61b4c32085950b32165c365801d0e9e153ca1781e3128a110415c80010f0607040ea878105da0bbc00d84bb243e09fa176c6e106de13aa13fc003087e4e7439080410f4625bc2e98c8d04fe328215cc5db0a9e1c2a0f1c5950b2e176c00a801d0a9e50bc001843f273a19042c986390d5217340e084dd000247a40f1938b125a335c15c8d1b1a1e34649c18d1e8573000c21f811105da0ae226ec6390c82007435486d30d960054a7944bb82e605e466c401d802a176c3a284bb0382007225dc6410b2618e42ca894505261aaca15401d802a176c3a2801d0b2a165c2a7942f0882000c6a18de91abe) (ReplayFast.packedGroup 6 0x41c24982cb16660244854906705fe148c173918b11d900fe0218fbb035e08bc01f4043808e3e1428f81d9022e03143ea896f241a1f840218e53009608343cb8eb4807f081c84e82051d6a011c7c2851f0a7e006c793810f009242bc083806701222ccc041906705fe0b9c476401b803600fc7c2401b8036033c7dd403f80363eec0ec803f035e0eaa01fc03f073e006c7dd8ffb03b606e417d404383864bc4793401b803600fc043808f03b2022c7fd817901fe394c07580430e7e42bc2c48529045a12a43f490a5241a144c094c0a51e4d010e7fd80971d6a010c13040ff8316022e01f81d9008e03fc7c2808b1d6a08340a587d5241a1f840258e530392070c84b87371e4d012e84e80471f0a025c025408b807e011c7c2816f01fe09c4043808f03b2022c729814b084e1f543ec896f02c2138409484c3215d022e0238f8503b207240e190971e4e0d1c937401b80363fec04581cb1ca5022e0458fbb012e00ec01f90a900363fec0238f85022e05d43ec87d50fc205bc0fa80e31d6a083484e804b80960c0a0fac05104e207d48e64175808e3e140ec814a80370764047808704e200fc854808b1f760d74729801b1d6a03ac028820321660a4c82081f501d600ec0bc8223073e47340ed87cd276205d2101c03f04460e7c138847703b605f40e982150405006e0bc826108e6006a1aec223031700fc1cf81d503b5022e06790a9037e394c0c58ffb011607d623a8471029242c20c5ce531f0a0764291818b04263ad425e94470f7e1f5c47f81bb1e4d062e111803f073e05f2067c03f073e011c0c5408b807e011c7c2816f04e207641028eb501c610dc25e8742807f42240fa8ffb019e0d7c857829906ba0a448208087011e022c3ff906704e200fc0b981d11e4d00fe079803f009e1e8c8a581d103aa3c9c995909686bf033c0478524836f06dc7dd435da166120423e8301a15e240c852426189c242ba067d08903ea3fec72980eb0522410401f8087011e022c3ff9067009e0a64859827103b2090485880cf08fa052628390a4819f09c48448087011e022c3ff9067009e0a44820803f03ea3fec72980eb019e05243d1896f05f23eec10881bb04073e1429c8f2682933fec0b6837b1f09033e0fa8ffb1ca603ac1489041007e021c047808b0ffe419c11b804f053242cc13881d9213a080c75a81491f0a083c7dd82412162098406781731e4e143c85282f90f661fcc93d426188fa11dc85290a9086214aca1f40cf84063ad40759067009e1e6409d87ad0b120984857873f019d09060bd84830b0e04ea0a4c1d905320a4482081f51ff6394c07590b302da052485893f70fb2147c0a8414982da052472980eb053242cc043808f01161ffc833829104e20ecc820803f009e143c12090a485f34ea4729420381d6419c04a94190f7e1ff498341f5839a011c7c282912082076484b81f506023c9a0fac1c30fbd05d60e98f2681ff011c7c28117021e0bf47dd40679e4e11bc249848d090e42c485290a902ee10b425e851d05f1011e02381b51f75011e05780470d423ad407f8e5300ce1ecc3cb4067838e3c9c023837b211205d48ad4047815e3ad484e81c71e4e03041ae81d9040605947dd92d30222026c0e69097077a102c0fa819b2112019c3f187e506fe1ff43e0906705fe011c17383cf297a159c548435da13a071c793817f0466038407f8e53012a06d47dd8111060607d60fa83bd0816066c84487e506fe1f04a0c90668697030c0d081b106e10bce173906706fe05f2160cfbb212e394c1ae87cb291a1cdc1a0834b21120b04820829125ca0bca1aec7b3274d0d4e10a8304867f074c182431b86f6076a13fc1bb03a209fc7dd4319837e3eea187c375274d0c0e0e6909685fb06bc79342bb9f0a147c15d42fb9e4e0bbc2a442f38682095a177c2ef03ce3e12177c1e103da3eec84e837b05dd00568e687cd002a45d2177c223060d036607080d885db36540bd817902da05cc85890891f0a3c9c175d41b07060ddc288852702190ba60ed837b06090aa615483e322a6446c0d182dc82bb057438f85510a6d0b9628f87b885bb0b7422c41f1800e2dea06fc7e70a8601a4116404b877a07c200dc095009603ac01d801b0275020e02a88c480bb13c41d4872110321bdc17280b50916156c197835500da06ac0dd81d3114e53043c1880b28d6137c233802f01be0194041805c85cb1d8ca60406b87d201ac046428784f603c418b92db014909661ec829f09621acc35b875509a1086e32b947283bb34244f1814719d9049e37487010d8900065cd8001174e158c5cc4001964651ac00040b387fa407a000cb45153a0fa44a68ba507b200045ce865901662e8c093881b0bd622c45d3879f084a2e6c1138a2f05d60a1c3c18ba0824f2a7432c83e906160c445d0812727962b92093c0b317460ec437f87130cb20f6440d85eb114a2e9c27287630f060d0c1e282870ea21b3410d8193145e125c0939015263a0772059c65907b20a7ca0185eb115a22945d3886d09ca505c5d0867d296e28bc8898b9880032e9454e8b4500022e8c12c82e501662b92172cba3168a2e941ec89250bbe0b945cf8603174219b430242e5924a487424885df06622e8c5d28b4507b2254433986051742453437e83af020109665d28b4500022e8c54e830b06222e8412c85df0c06))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c041808f16f60c44915801a811f20b4041cb17066602042b28a1681031e245bb878c80fb089c9764071856e407a024c8d701022984024888d142501261548a2500e229ac0248a0114d20f6c03e85ea81030aa4512807114d601245008a690cb2185a024c07114d6012453482a9144a28cc32e808114c21bbc1cb83d913961da453188ab100a4abc43183330bbe1c04a9492c1058a284c194839f028e1e72040ca6914661974024807114d602041998083100a298a041c7070b220aa451286bb095a4c845094081946619741548a250dd21c048d1814d14c501c6534804900e229841548a2507b228cc0418a01053e196452a865b115a1354040408394d20124038840306860ccc16c831d054a413c11f92a707ca536a038c2a9144a0f6446b86fb0b6a0ccc3748083142601c493388ab114a203c43184e5083e50141218a0106b6468c2ef948714c5020e46b888c80fb197451940698e3e475c136910b0d0609ac1588463070a21e40b192568093299453482a9144a001c50992b3114a139452a940514020124a358396809328cc95988b10f3e229427288ab101e22b442482a9144a0f6c19580490caa2354469876f078618bc15182a1033201a40418421084a01f41d083a32a11020e18a831301060d3c1a883a30f4625bc8a587910f9212741244083a592249c2114069839e545c0f4406781de1eea024c6f1000e284a023c1410a75010e193801a807f14540eb401b807e3fec0238f850036010c0f98fba808700fc2d0401b80863c9c00d90b1007e3fec02382ba808700fc0e38ffa803700fc7fd818d00364c6c01f8ffb0396394c0da8fbb038e3c9c0e690970086422439b87cd0f6a0c3a021c03f1ff6072c0e681b5008e3e1400d81c71e4e05ac8a480e1058100fe01f90b100863eec0dd8f2700ce42bc0248e5301d6006c17682ef0a0e429425485890141019e0218fbb0036019c1258eb480cf012472980431f7600fc858801b05de019c7c2940902464bd428d90a9097a511c3df883f076a0522033c0491ca602540218fbb03763c9c075892880971f9c56e80c9001e4b22024c3190087010c024803f0a1642c2024c03f2162006c17682ef1e4e044405292c90ba2162475a81df215d010e0758e530036039475a809f01b100fe00d803f0a36147c7c2941b0b0e088c0218e5300963eec48083068087161c00d82ed05de00fc28d851d2152010c11687e9241a147c7c2941b1e4e06fc0474043803603cc07290af066e3ad201fc58700360bbc01f90a908ea1ee407580e51ca64a9c75a403f8b0e0bbc00d82ed044600fc0218f8500923eec0e082e880930bbc00d8a4d05da00fc0218f850a5e0124793811100ce01a49f8406785de006c52682ed007e010c7c2852f0092017c793404b9e4e044417786c08093006c6ca81d30376145408f806d212e3eec5a78a2480870bbc13f8048807f1f743e9885d01bd006e0218eb5010642bc39f801b2162019c7c2851f007e3fec2c3804b1ca603ac0ec82352151020e00d90b108fe00fc7fd858b0096394c07580671f0a0764172404b8096006c85880670a3e3e12025c01b216200fc7fd80671f0a05b40ec80830fa61f9c02580431d6a022e07b92e30322137a041c0671f0a00fc7fd81d9111e11ac0db8f26809742bc0798158803700fc7fd808325be00fc0218eb5003623040c4818f211205f479380431d6a084c7dd873f00ce3e1401f8ffb03b242a4291888f13c61f541a3834912de425c02590408107019c7c280431d6a006c0ec8083215e23040c4818f1e4e4ee40338f851e4e043c844803f1ff61f543e9920d0fce4eec84b808b01d6394c0de808f814a3eea045c0671f0a010c75a803f1ff6104c2d5909d04263eea041c0671f0a020c793810f007e3fec07981d92591020e0218eb5007e3fec0458fbb0426020a045c189007e3fec0338f8502da07640478e530a5212a4045408f80ce3e140218eb5007e3fec00d80f713ea0b2c24790a9214a148c2228b9108d5019e0218eb5007e08540338f27067e3fea033c0431d6a085484e803f1ff6019c0758e53081e075484b406780ce010c75a803f1ff605cc10a801b03b208b40be85870b12060485888c1215d019e01f8ffb00863ad41078fbb0f5e1fa2021c03f1ff6010c7dd806704223e1407281bb037e3c9c4d48e528117143c852408383720c12033c03f1ff6010c7dd81c1060901264478f26808700fc021819301820862021c0430092365428a850300d9010e0218193018200fc84e82f3042d012601f8ffb1e4e05cc08885d10091012e16482f8809300fc0948ffa808700fc7fd87ab0f7e1f2c02183e7060a074c094404383b200fc7fd87ab0f7e1f5c0218f85213a0dec8448419212e00fc7fd87ab0f7a25bc0ea82f8808705b4949403f808e3e1400d81d9007e42c40c680431d6a014c07c88c10596024485790a9091e148c8528445108a1f7444792ee808700fc85880471f0a006c021852321520164244889280870304021803f216207640248493091e122425b40498036224c02180471f0a3eec08b81d900b242a425e80490fb2054a024c7c11082511c0ab83b50602394a021c2fd040a3ad402190af097203a401f90b1008e3e1400d81d902d6043c39190a900b21224a378e532516511a021c207213a081475a803f216206340238f850036) (ReplayFast.packedGroup 6 0x404c6de85890b0e438c87284930306255c37b84fb02fa06ac03990b8802b0014016901303b20784a048fc2801303cc04590e2800b002486e809b21c600b4809805121ca161c079851b000a11ec0df87b903c23f0a002c02d20260144872858702f6146c00490dd08f6150c42a8add000a437c0198e6101d6135c871873f006600b475f94c3288d0026016901300a243940bd85870a36026c871847f0a86215c606920d0fd611fc016901301e605ec2c385131e6e4c140c8800903da07c400a409b800a437c39f802d202601448728587298605940244005805a404c02890e50b0e114c00283a90665001604d90e30a3601448728475006600b4809817b0b0e150c42a883b08ae10ac1da90dd08ba216c057808b000902be13885ef036e064c873801b25fe09ec826409b8a3600cc02890e508ea00b4809817b0b0e150c42a883b08ba16fc1da90dd10b6214c22991671b7a03cc0c284db04e217b434390e705aa4472028c02d202601440b9850b1e6d0146016901300a2438c2c480f3013614ac86f85270a5a146c6de80af01961bec08680e3009207b40f540e3806600b480981d9041e06447e187e70fd220ec9068263014a073a057c02d20260144871858901e6026c2a7854d0a56437c29681830a36032c057801b01c607b40dc90d681c7060c296852b0a9a153c02890e30a36437c04d802d202603cc2c480cb015e0d4c02440cb806600b48098ebf298614cc3f68450815f00b4809858921be00cc47a8297267a0a5414790e70b5242e41b9904c80a300b480980af01160142057c54f0a4e14b401690131b7a05e40b990b91e6e0bac288810d06b2032a028c09b0a56437c02885270a5a146c0198dbd0a16141c2848f3721ba152c08683b5107a20ec90687f90f3204e426c82711bd60d042cd92d52099026e29590df08e2141c86e4073830600b4809807303e900ce04d80af0065026e057809b005a404c06685890b0e438c87284930a4a50240eb40cd805a01242c0837d298502be016901302ca02bc87285870092530c0f690d70fde0c6a057c52b21be12d425e90e303be3afa00cc0190e1501b603684648137026c0b28032811703ac0728e6101163afa04dc02d2026026c2c3850b21c9026e016809b21c602bca618048815f00b4809824b1f860784024409b805a404c25c8ebf009207b40f090d71f860dec1df81da805b071c01680af013606bc8728f370a36438c23f858527e502be0a481650137026c4178fc3005a439406690e30b0a01240fb80af1d7d03360a4809b905e3f0c016820904163afc86b81c703b2072c73080e31e6e044404d80cd0f7e1f8c09e83e9033503368728f3702ee5152016c02d02ca096c0168165019a06d47e18e61012e00b429590df0a3612d428390dd076a16cca0540cda63a438a016c17f005a059c019c4a70e1500b64178fc3005a080c0af94671cc200cc75f81f7019a511c25e82b8819b398475f80e3019a1ef2101c15f04b507d620e801a83e30dec86b41b7a17209f40db4015a02600f485c817b002a42e413b906f071611920dbc1b7209907ae1c390d6839f3cdc28790dc837b148c4ad41b986f6107485c41b7a17236f413b8281050a41bc84b81eb21cd06be0da8fc2835313fc0d541a5850603c429c4193891a0424022419181e60b4a0c6cb8516ae15e45b6418b8abe2e2a0c4c18917b2157c5e741898ac2159c60440918d0609b488581410612118c06a8090830b03cc25a800482fb14b4389825c82eb0f74a9491c5213d05be18e82a529bd030618e82a50802537c8b894f6816f030405b41638f2a4eaa05dc611017505860fe85650ade2d42041c6f10dd207c4041407780ee2a3a05ec4fb248d01de54a8561152500be017802d017a01da095c3eb0845046e08d812b03ad0566957874705ed055e2b185791719054e19886ff2836517c0ff414d88120e4a0a5c71f043905260bf931a82830594a3f4069844e0fac21183671051004e0098068826f004c12640038026000a094c013087904960098124810b004c04241018026040208fc0130b71045e00981a480e7004c03940ff8026157207cc01311510246009887880f7004c43b40798026223203bc01310c101d6009885080b3004c27b4055802620da029c0131041010e00991628057004c04840298b0e43ba013c653230d009638092c08027004c03a807b09c1004e009805500b20094021805300ee01d403c807b030a23aa012c9e9004e0094014802b182e15e44ce40e9834606a202cc0550026014c4bc809912d9014e009805301f10156009805900a60ee44b6805512c23ce407440f980b20ee207bc8872971004e009896d01ee314c4b080558abe25a2009c0f700b2015407c899b0ace004c29a89868027316c009899c81f303dc02c80550ac215cc4c48717280d03de38586290f1103a64c2856312d1010e343807500f20b5c188804281c319aca7d40dfa03e07847e240d9a126033e2c38fee818b2004a58405d80ba12ca060c3c9085102de1e48b408167232c57740a182aa1d4204fc13725fa1d32047cb3d01072c5c0418b0b0abe0cca041caed0cba020c56f808f016e285a047c08f167e2bf4576865d01062b7ca5982591515023e2b1833281070f8c04183f91515020e1998083055e2cfa041c08307fe285a041c3330106089c1f780b303b2)) (q (ReplayFast.packedGroup 6 0x1bc43b491ef115a1d64055839f100a310406580b1017630ea065cc4d07ba1bc402d862b0ed222ac0548b7305420a8c19589a1134a23942a78c33181e0cd408c84ef0f261f8c2b5819c81771bdc18e86612a4e177ca0882430117022c0b740b18dea1844a9340ab989a0f74378805b0c561da4455880f16e60d9c414832b23de1a1c14f842108460d34143834e81532dcc02d829f157a312c62683dd0c56500c455880f083e090c0b7831d053a1984045c1d50599016e5b98c4d07ba022c408881f115a50143138abd00b6312c84f8bae80b731349598c4707ba028c02d881b1875028e1f3904f29ee0c7433f8341189a090c8b8834d0dea184405d839f03be549a045cb73189a0f74378808b258a189a045c86d16e60f9c1f48abd054a028c623808b18821644054408b989a195404591d6815331343338bdf0f0e2eba051cabd189a53dca508bdf175e164433887868007069c0014091827e1e22045c66b17bd02263c4800480e70624616846918290156389805480cb0764964822d001e4dfa02fc497031e00aa02bcb630abe2db2019c0ed240d00a6044805f01161e2c0ec805703ae506c03980650f120244094814707521d7439f9245006600a2048c54f2835022e06f81ed03f23eb2044d07b00c9017e03281d900be186a039c07303da07e47d34073a01207847df4069807e057c045405fa54e053c0d0403784aa04fc330807307ca00dc321805f068a0ebc3c48153011201a48a440898f1219fc1a08091081200cc79d80a31f2d017e12780370cfe01cc1f2836128360e4c0488408806f0f9404883e500e6093c12a813f0cc20cc43c48089006e0d14a0d814d07360c7473e846d00be12540aa405f8da207bc1c64037811201cc09f878907ca093c3308341075e0d8402f8409006600dc79d8dcb07063e5c0559429253602a4065926e81573e5c79d8363014702c4937405fa48a39f402f846c806f0cc437f84090066510419c8dcb006e06aa044c073027e1e241f286610e3a02241d783610146040430489390d49028e04483af0e3a04fc3c486610dfe0d0435584cb06c6032408180fd248a35a4204803303fe3e5c055926f1e75022638e8331068a506caa2916880e70f9409780730e32523c33e8763049e1bfc0a181ff22d20d8405186610dfe05dc127866110ce00bc02940738cfa04bc38c824f04aa094c09f83e50286028c0bc931b10ce08cc190810501120d14039861e82f3093c38c812f291e1d8c33e83e50146198437f814702ef067c0eb40a38cfa1d8c33080a300a504fe1d88974820b04fc38c84052836070c0e280c3003205dc0d88763020a15142f3417786765242082c25112260aac09b86fb00a6113c9128936817b1c4c05e821c819b50dc20a80cc81ff0a2407f81050826107484540559006219402a40af82e605dc80d4033806602ba0b5c7890e2e532207bc6670e7603da0b3c01504bd057e38f82be82bb1ecc0cc945482570f5c0954155a8420a3430f407386f201cc21c85dc82930fb41f88076828307643dd413d9d5e103c75840a18e260282099c333026626cc53f4133800e0ccc09984c9148904ce53e808f256622b443686870f1a1954a58813282730f94002413587c60012099c897140904c62c18bd8824351ac03b410f8ec6078a084c079186d041e1718500820b0e7c1ea8419051103fe1449081081e105483f40f38e8e50b2072c3330a7a1432071c78d23bd00f60b5803c81bb06ac10f40cd881a403a065c789015503261d683af005500f6026803d0261012e025814122160ab4158833d10e902be09a8a09145502b61e6825681370a94168863b069502468de912505b900a60148bf92035022ea0d925503ad01ce2ee93e90bad01a60448087020e04142d2405f820603fa028c3d700d1012e2008090805f0f94017403387e60372016c4f102b900660c3836a802b158ca9e4005803200147ca801502423cda00cc005099a00147ca80191f8607cc0164019802a3cdc0028f950b1a006487180051f2a00cc80981e70b120122019d4570032438c00294bb009216240da9012805b00542a48f36803300542498019005a088c29281d6805b50948094019837e39840028f95002a3cdc087816b036a404c0f380eb0032437c016813325921cfc3e38567015a3afa016d013000a3e540f3801512b63cda00cd013000a3e540f38015037a3cda00ac1c703a2002680985030a2a002400d841d217236f40aa83048013142c0048de121ca00147ca8109002a148486f848709c1005673081bb1f86404c0028f950a16439428990dd08f603ac0b6804d08d61f643ee93e310ba151c39083a72172051c0a291d0801306ec730901301d600147ca93f51f850016002801900123cdc0169013002a43940bd80510066017c75f94c30096114202fc02d2026014479b800900be3f0c002820f0199017e0f0805e80db075c21983f913b900260168009202500560168015071e0e0c2324015805a404c004801500a236f4039822d0136022c79b851109fe01b2045c7e9241a1f9c56e801500a20014019802d20264b24052800f1f860324045409b805a404c002800900a20054039822d0fd248343f38add1b7a0dfc1bb837b20de435c08e8f37259202940078fc32832022ea1d8ebe80e700b48098dbd02f205cc85c8f3706ee0472028c005005a) (q (ReplayFast.packedGroup 6 0x1e32018c031007b0ec407f4031801a006c3c686970c361e22008c0ff0196220a006c341001e03fc20d80f11cba00140068f8f002200c482380af06b226e4798403186820d8479887b10f9a1ed472e80f1017200c4868913b090211cc86a83df219d00c623780b4802305b4026841b000a39746d580f10dfe0d04008836106ae00f4798828304ea1ec486a906d0f9a1d1c1c087b50f1a043405c869d227610d497f40119cba411c13d8010801b003c20d80051cba36ac078834101fe0414018904701920034798810b21a605ec3ed806082171bfc0d4400d81e20d040b9800d0021032619880af88de488405790d1016b02d406440af88f211fc866850f21a500c607f800f08360014082829106c202bc01e846f008a46fc05a80310866075a082c27500c102d6082878d0e8e1d2405a41058d3a032c05ad0d50906434a01ec41b007902be027806186fe41b201ec0f106820d8479881731279004601d834100661e9448280110fee3cc41238361208d003e7f89009203e03fc0828747203a0a0c3a4901b1c6203b401d80611a6a1f7c06180af1ec201340b880330d5e024c00780970fb23ea40d9803d015a06b40ec81e4807b01841a08361007a3bf2057c0ff0e7a1d243a383b101fe1f7c7f8901d050638c401d80611a6a02b41bf8fe3016a013c2818efd03ae02bc2198033012a3a62082c0ff020a4df49bd81031dfa3fc480f878d1c6203b403080570fbe491405680451ec2042c1eb8a8d061a00f2085c077061a14e2082c6ff0682040c77e8ff1203e1e3471880ed00c234d407f81d70cc206848df8105007a3d841c1837f1fc6067c21981d912a63a62082c6ff068234d413a8fe307020dfc7b0926f03b2067a081c01901fd040632e805707a6553207ac049020221b407a946b242a29e4503866d297228da080c81f28d6281c07a8a79164628a40039405143103d65918a2900921d8c7d98a7d01ea1504528946b03c6281c50c858725d903d607a876303c62944024855f14b903d60808fb314fa2c8c5148a190dda03d4538946b074a281ca0286c3103a090c431848506b503d67d98a7d14321bb45918a2914ba51ac07a8a0682033ecc53e8b231452297436386e70dfe1beca648a1914e203d42018a0681eb163c1d2829f280a1b0c40f881d10c6042c2ce875500e102ee32a88c3088d029603880a514a615e452540a580e2159c024407180e22c8c16e407180e228ec024855f147901c60388a49143e02ec1f480a4817701c450f8a49148e043c5078767014b51ac4fd408b86560e948bb8423014a0d3a038c0490ac628f202bc3dd0202015c05d8ae915ce158c578405780ae045c08083dd00e22c9c588857915e901c604583dd011e1ba487a88a5221e015c1ea80f500e21c04a6283f9150d03d61ee80f50ac6159450d408b80ae022c080cb2300ad03d602b83d5237902ee08b805787b2040407a805716ce15b405d410181ea0f642bc8057017503d602b83d916fe0f6402b8015802a1f1202bc10100ae0f6407a804916c215dc5b340f581ea015c1ec813f0206289c2b78b58820703d402b83d901220f5437492291156218c0a3810314421c142a08729073e0d12081c3d90aca15ac5af4101821e03d202bc10101ea0f645bb8b790206015c0a3807911cd040e3c684a68203001c07ac3d907ba2b6c1ec83dd15ae0f641ee856115b1037e36386cf0739032e3a4931f03f61e2205dcb5d002a2d4a058c3d90cee02c445088a50d621daa058c29f07ee19dc3b940ab82662dea054c3e3237e1f7c05640a3800e2bfa048cb47169215845a1405b80b62c6c0488c4d00e22dcc1ec805b02722c6a038c05b022e2c6a02dc07100b6022e37b8021025901c602d83e3189a0f74044405b989a1bc45b9805b053a18ac317829f157a022c62392b3115a22ac436886300e2312c1d294891882528c52f8051186501c6626808b188e4acc455880f115a21b43ac8b7300b60a7c55e82a1054618bc315829d06560f7437889a1134a239403880a901460d341cf83a301561e2c002854f057a303c00d841123de044405885df282230ec3998c41066a13bc0b140b18e26200a055c0ab189a1a34a08830b083a30ec33185b7059e0b343a281c91fb5028e626808b188e016c31783dd0146090c0458c4716e6016c14f80ab157902a6626808b188e4acc455880f16e6016c14f8abd0c5e0cac1ee86f106a2090c05480ab8bbe4abc2db84e7188102a662680a383d22ebc2678c3280e331340458c47256622ac40788ad10da1d645b9805b053e2af415082a30c5e18ac14e832b07ba1bc44d089a5014647bc0388c4129464abc3998a5f0bbe30ec0ca81e90d1a11242d380f5062611e4054834f07461e643c78443175d02a618983dd03d203d495988b10f3e0d2421181e9089211e4a2e4071989a2dcc195805b0de20f7404580a3188e4acc458879f1156203c14f8abd054218bc4d280a9073e1084211834d069e0c54111817323ce07a4260878b18660144924807081531c4c045878b26ad028e5b9805b053e2af43178c4d0116311c95988ad10da0a7431583e723ae3104455880f18662f7c07084c92a16104401385df069a0fec61d408b96e6016c14f8abd0c560a7462683dd0de2198418e80a90ed202ac455880f0146022a055c0a916e6016c14f8abd0c560a741958c4d07ba) (ReplayFast.packedGroup 6 0x1a7c00440478d3a0022022c67d0011010e3308008807f0c94004403b863a0022018c6e90de2023a015c3e3011100a6004866d003e02ac03886e909920c4402b82c28047015c4e5401d8ee2050200dc05707a1002600d8023003a00245c2878b0269002600d8b23001200ac2b28b788037006c018803a80370024015801b0aca00a200dc32b00361bc40158009032e008c90c403b801200ac2b28b208063008c0a383e5000a451c3c6401d801215f4015400980e600c400480178d2a5352004c03b005600fc00485631675002600d802b00e600c40048b7b007600fc0b282b50dd21e1428d8043170a0f6c195922d1156229440784e5083e00741d2824300960d3c898895b06ca3e34638937b2356005a021c563005500fe0158c650af22f8a01ec4f10a3605940a58d0912b6142c676403b80e613c41a080090f0a00c428d816503ba052a019c71f227100260398009076200f2004c073006200cc01d854f0dee225400d84f1007e0f6c49b81d103a61e2c004403f856a063201ec78b114d00ce0398033006100ee0158b3b0af22bea019c54f0e221e2c1228165065e466a018c0fb009100ae039871f005600cc62384050d2a5322015c07314b213c4015812f0262311a015c07300762db41f5802b1052006c02b8b150de200c445588a5101e1394a02803d16f600fc095839f114e2ae43c5403f844e30b201ed40507d60e9420f808b0256108413d87cd044a202418b403b8036015c077878d026900ce616856d17b100c600d87690cba2eaa015c01b00ae1e6c1b3881b02122c52014c323003500763c5801b00ae00142b18acf280a0072011c057003500761f28b3a803731145fd856118c5006695781590c1a00740ad80630055004602b9266801f133c2648b94801b02cc1eb8090800700443908019001e003407f80031c5e3fbc7af803b01da013400287470e924044066828302e2120c28f925a8007004407f800d001e0ec402b840d0006026c0a480b7068600f426f806f09c63fd2001c3cd000604a2008d127001a03fc00881870032003c00d8f5f1df6008c002401b81fe00440c3800d0032003c206801b1eb63bdc011c78d00461522008c0ff224e00a4008800d001e103400d878d004600647ad834124de051c77b4029a24e00340078fef000a1e343438e2f01da03fc014937b26fa0eec3ff827105223f847e882df0a0a145c18b4029801a003c002878d004600647af834124de051c77d402387de0fac9228076803f03d45404019801e003407f81810032015c206801b1a56007c011801101fe060437f80291e2601ec8de8152805303fc1bf878d0246020454b81ad0562470a011c0ff001a0064206801b003e003c695837f00460f3439e81a3034e088402c812c804710347158057086606849428e9300462a5c0ec82f4803f0064006840d001e34ac01480fe803300c40eb800d001e3fbc002801f0f1a03fc00c8e2f024626c474b81b10342083c05382b3035900c600f8102805300fc014401f81fe00340078fef003200147178d310e7a007c4d88e97041e00a60eb85030355007e007800d1fde001407f8747202234c439e873100320604110837f06ee3f84023807500d20b7c80594790866170417f8a028033001469881d900321cc439e822100520ddc100807508663a5a00cc1d91a6200a410089011d2e078c9be92b680231f7c1dd400f801a07b40068415081e003c00280ff00220604079909506fe418c13c804f1c8e03ac01d80190e92007a00cc0ff00220e0c1bb800d082a103c0078005030203cc84a837f20c609e40278e4701d600ec6c08019023a007e12080cc8033003420784151c8e003c07f801106fe00140c080f3212a418c13c83bb0522276411b801926fa01b200cc415081e418c075813d020e025498387c3018d0046007800d081e105472380eb000a03fc7bd816d002208b43f387d30062425400c873d01be4dec9be828b0086007a018c0f3030e007e9dc8f1a803305b4006840f082a391c075800f002208b43f687eb0076360400f800501fe177c00c80cd0b5a4fdc13c903b20c645c411c81b10342026c4899347288204dc218871d0ba900660b6822d0fce1f4c3f5804d0e9246043c6827104d204ec970815108fa423c28d8935211900462078005082a03fc00890930e9205ac0684011881e1054067400f801a07b40068341081e105472380eb001e26dc0a38f1a801f0034207841501b200342078005082a00442c49090801b003c07f800d0062106c0788dab1cba001401d80530fbe02b427e90d302f6006439887470e7a435408d8283090600cc04980971f7e06b40ec824080331f7c27e90d3018639743c6937b26fa006433094db008a3cc411d8f8f238e166c02f90d50d3a13d4868844b2199017e24181a480a7013c026906d06fe3e3a018c00f001a03fc018909909be003c006908b01fe00f4113801b1b0a1f7c06194db0476471c02983bb0032060478e85491ef9014e398873d0fe2046c22781368063422c01e801b098200c42c58321135e426a01ec0a90eb900c6845801b0e8e0f843c6909b0d321a442c5875d03620452006c00f01fe003472480eb003600c43a3878d0d3a1a6484c803d213605ec2c581471e3a075c061824f237e00bc0328053047a4bfc917403d8532032c02f4031801a006c018803d0642)))) (q (q (ReplayFast.packedGroup 6 0x2dfa006c00d001e0ad43ab8004801b1c2c0078b230019003e02b80172aa222b443680130cd61954007857f2326009c00d8019024e15b42bc8ab70bd62dbc3058b5e804f15fc33586552326009c8d8857907da15b45b3402796aa54fc2bc832d0c16301a007c057002e5544456886d0026003c85a800080370a94a51400f8622004c007805b0ac20004007805b0026015c00b95510ae61284456886d10962124335865503b2131c05d821b095e10fc2ef82f529fa12fc2298ac91836315c99785e118bd005e0098017001e001c2b086f10af22c9a00bc6f10026003c0ec805b000e020c00b80e915b1005e37786f1000e2c4c04186b70d621b9c33580570caa185c1f6882b29ba46643198847110e198c45d80011096131c1e382f5097e15fc22983a91605004e007801700b619a402b865500362f54aa88569115a2f1c43682b516a200ac1f68401002646c45eb401b8de2001c5794019a326052200bc0570caa005c00c876d115a21b4013801b0cda0c44a5c8000804f45fc00c8563001e005c5ae4019802e003c00c401ba32601da00cc05700620f8c5a94017800e003c00b8af50ac62c0200bc00f00ae0b6c19588a509ca023400b8aaf0ac62aa200bc00f054a015c16d88ab10c61bc420080170ac600646009117074a52245e9804b17ed00661528401002e158c305855f17a5005e02b82db115a21b4378865517d219a41f691d723622f82007c0570eb62c8c003800f002e2f5457a8b530de20b6c19588ab114a13940468aa9080e52cc5e484ed066a2f8444b80190151005e0078007002e009c00d8000804f4acc588401b915a21b48ee804e802f006c456800110da212c42484a10cd6003c32a81d9098e477410d84ab095e177c21f82f5097e114ca5a80270d0a101c00b92fa804f2b041c88027005e259455f400f801e000200bd52312e1003e04c89710e1a52b4267865500ae1db4456886d2962182c5584005801a005c02c800f0002133c5c48c4d000e02dc00281c103a607540e685c3076e40bc1e58f47045205749d4400f802e00340148c270072003a014c55f1899003e0078030802f0034635400f800e02da006c009002e000400784050c3651ac96e866500522f9c5fa8b5b155a0a7c3b08657001a099407b4029a5ba00a401b8b650abe2dc201bc49b25ba195c2b38ab51846164448f40298936195c5be8c19158e31743b0829f0b22115413993ed10fe21344438871097e42d417085c6802f005c004400d8936127c5ee4001806e00a45e28009006e00a45e28045006e00a45e2804900020ffc04894b315460c44336800715de003419580d701ce01aa024c0291772157c5d64029805200dc5dd8029006e2e5c2b08bae805300240148045808a52da014c009164601245c680292966062c000404980920184a7788a509ca2c8c048800700a250145508561153d018659180910de2001c028ca831212241c1fa4049a9660004024857317510126a598567000100ee0ec8165058d00de01b85630ada2e2a01bc1571751003e007808e80630164002400980621d8c0f18331000e051c1f28009244100c600f8051006219e461840318092014401b801f07d600c401d832b28d601840cb91e280c32f5455b810117510146024801f006e51ac030856500a215bc5794051803e159402883a50ade2f6a030c56516322aec03e8c48809301241548067003d0126154816080772c442bd8af4806f00ec01b805700da1954591801f00920b6c458879f00c20fbc9e58b6b044e019e5a9857b16cd018659181210092015c16d88a509ca007c996804f003e51ac2b78aa6809f51ac55b40499646007c027946b0091013e02b8655009e09bc062404f95b615bc56b4049951215bc542403b800e01b201bc06d28d62c8c00f803b006e2f9c556822701ae028a01bcb23007615ec6188227000e00da01dcb7d0ade2d6a01bc09515761ae458c402f8666535400f856517b653542b7801e804b539c0128ac680572d44553896312ce0fd2014c091128e252c1fa8a9a803f007c02b802f005200ac5918029809200a40fe402f805e01b4033803b005200da01dc049005228ac07788de805f00ec0178b2301de029201dc01f00ae25c400283e3005f00ec01481210052007c0178a0b256622b44368049062219540708070805f045c017810f007700a45158037806e288a017c0290092045c510855f144500a616e801f00c22334467802907ea51ac4ff4029803e0184014804f14b61ba401789ff14620404038402f80f604bc0218763007601bc017843b094501ee00f80610052013c52d8763142202b44ff840300f6025c52b80ab0e06177c0ba8a30815b044c00f4029803e015c00283e505ba225c014923707ce02b4030c0490ac201c2014c2dd0092225c38c802900c102b600f8a110ece27fa014c0710ee200a4973402586561bc402b83ed004900de2b18048803f23bc00f40298d0e00a2004c037001102ae069800881531a1c07140838d0e020a053c0c10011026e1538008812f0a6c00440958d0e099a049c0db0011023e34394d08117049400440818456002203dc2d9001101d607c800880e74ffc004406f82d20022036cfb3001101a6402800880cb1fc4004406390b2002201ac0350011018681a800880bf184400440598d0e1e2a029c6070011013e3c18008809b) (ReplayFast.packedGroup 4 0xcf496a80bf0dee010c01f808500c6027a009c011000a15640094015801e0044002822f0462004e03a8054802300240078789000e003400980e500b600242b08c03002222ac43184f103b2118401987030a7e00f488a8b0080270024009853f000e15b42b1800d0a36003c3c480e5056a00540208af303c6051c01d4013801a003c2788032800f003c0028007002e000c6dc8012800701a4200854f09e205941b685c927d60d540e981450376074410b800301aa022c178845f023d004e00b860b0025005e0048007000a1e24007800d09e21c7c0b2802d0a6e1534049400d80121c2a003c009000a005c3c48333055252f40068c6b16fa2b1c380867724620a7c45d88b9116e45e443191210086001c1f28079028e0d1462a839f24ee0b1462e85df0e3a026a006c009055252f400b8057011200345648b7f07ca1d9c593400d8012005c02b808906660aa4a5e870100ae1ba41f2800d231a19dc03b80251511005e00b860b001d005e009801705522d842ba8b66802f004c35f80b1156615d455b401380121292007c00905b9003632e8000801300240228005800a003c02b800d003e0fcc093857d0b0615c400e805d17b5003e002800d11dd001e592862716f90016003800d00120aa400282a9016e003400f805b0caa1db4452807f0aca)) (q (ReplayFast.packedGroup 3 0x2e1548007002a30e461f8b1916e219bc38385c5235a155437983d70656192443d862d0c6222dc312842f023220e489085a7078202740054015804a00548d680230c5622dc58984e916d100962b68bd6802b1c1c3378057231a008c93840118022001a009c6ef0de2005a008c88100121584012400f802200140098007002a0c7c389800f006a469ca7680fd0e261bdc010935701420372004c00900b500860048020805700243c4402980122aba013c00916b900960048c02803b0024580401b80122e0a00cc0091599005e0048b30802700240088713001e001401a8013010e182c37b8021017a141c08680650676) (q (ReplayFast.packedGroup 2 0x4e00385610011002e09f80050016001c02f8015002e0044004805700261dac45284e50552006c2b29405003e0064002807303aa029a00ac00500221ce43a2804d008e177c457843f002a051403a8005002a02fc0e98080802b008428c400b827e00142ef805f00a6002c2b1800680170aa400583ed02cd) (ReplayFast.packedGroup 1 0x400f800d001e182c0154001800215c40034001800a0034007802b01de153c00880070026009c00580090df2159400e801f0002000c32e84f90051)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33517 : (runProg 6 (evenMask 217) (s33517,get4 s33517 0) p33517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h86 h91 h96 h103 h106 h110
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33517 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z7436,(R u1 Z4 1)⟩,⟨(R u47 Z725 47),(R Z4930 u112 112),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u91 Z1596 91),(R Z5751 u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2692,(R Z6730 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z166 68),Z3806,Z7634,(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R Z5056 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z5895,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2843 117),Z6904,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4252,(R Z7826 u64 64),(R u68 Z372 68)⟩,⟨Z1177,(R Z5372 u103 103),Z1177,Z1177⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6210,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u57 Z3000 57),Z7076,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4550 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1376 91),(R Z5575 u126 126),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u47 Z2420 47),Z6456,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R Z3263 u111 111),Z7232,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3595,Z7461,(R u65 Z22 65)⟩,⟨(R Z757 u111 111),Z4970,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5808,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2717,Z6759,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z206 65),Z3866,Z7661,(R u65 Z206 65)⟩,⟨(R u53 Z1041 53),(R (R Z5251 u102 102) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),Z6022,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2904,Z6951,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z422 65),Z4298,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1218,(R Z5399 u112 112),Z1218,Z1218⟩,⟨Z2198,(R Z6290 u64 64),Z2198,Z2198⟩,⟨Z3052,Z7112,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z627 78),(R Z4645 u109 109),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1405 32),(R Z5676 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2579,Z6514,Z2579,Z2579⟩,⟨Z3341,(R Z7286 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3647,(R Z7511 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,(R Z5007 u103 103),Z859,Z859⟩,⟨Z1715,(R Z5831 u109 109),Z1715,Z1715⟩,⟨(R u117 Z2742 117),(R Z6805 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,(R Z3947 u112 112),Z7706,Z281⟩,⟨(R u86 Z1115 86),(R Z5293 u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2030,Z6077,Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z7003,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4416 u126 126),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1288,(R Z5417 u126 126),Z1288,Z1288⟩,⟨Z2248,Z6342,Z2248,Z2248⟩,⟨Z3093,Z7152,Z3093,Z3093⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4672 u112 112),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1469,(R Z5697 u102 102),Z1469,Z1469⟩,⟨Z2623,Z6577,Z2623,Z2623⟩,⟨Z3386,Z7356,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3739,Z7567,(R u4 Z147 4)⟩,⟨(R Z941 u27 27),(R Z5036 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1799,(R Z5847 u112 112),Z1799,Z1799⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6847 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z334,Z4120,Z7757,Z334⟩,⟨Z1135,Z5339,Z1135,Z1135⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6142,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2943 121),Z7045,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z532,(R Z4520 u103 103),Z532,Z532⟩,⟨Z1328,(R Z5552 u112 112),Z1328,Z1328⟩,⟨(R u47 Z2403 47),(R Z6400 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7193,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4714 u126 126),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u78 Z1532 78),(R (R Z5733 u103 103) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2667,(R Z6652 u64 64),Z2667,Z2667⟩,⟨Z3443,Z7413,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,Z7444,(R u1 Z9 1)⟩,⟨Z736,Z4936,Z736,Z736⟩,⟨(R Z1603 u96 96),(R Z5792 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2698,Z6736,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z170 68),Z3827,(R Z7642 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R Z5201 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5966,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2878,Z6917,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R Z4267 u102 102),(R Z7848 u64 64),(R u68 Z379 68)⟩,⟨Z1181,Z5386,Z1181,Z1181⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z6232 u64 64),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u57 Z3011 57),Z7084,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4596 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1381 91),(R Z5586 u126 126),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2463 47),Z6466,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7242,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,Z7472,(R u65 Z26 65)⟩,⟨(R u32 Z777 32),(R Z4977 u126 126),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5817 u109 109) u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2724 53),Z6779,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3875,(R Z7672 u64 64),(R u65 Z213 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5261 u103 103) u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1937,Z6034,Z1937,Z1937⟩,⟨Z2908,Z6961,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R Z4308 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5403,Z1235,Z1235⟩,⟨Z2223,Z6302,Z2223,Z2223⟩,⟨(R Z3075 u64 64),Z7120,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z637,(R Z4649 u112 112),Z637,Z637⟩,⟨(R u32 Z1413 32),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2585,Z6534,Z2585,Z2585⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,Z7523,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z887 u22 22),(R Z5011 u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1736 u42 42),(R (R Z5835 u109 109) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2747 117),Z6820,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z303,Z4058,(R Z7722 u64 64),Z303⟩,⟨(R u86 Z1119 86),(R Z5297 u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2038,(R Z6098 u64 64),Z2038,Z2038⟩,⟨(R u121 Z2931 121),(R Z7015 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,(R (R Z4470 u102 102) u103 103),Z493,Z493⟩,⟨Z1302,(R (R Z5525 u102 102) u112 112),Z1302,Z1302⟩,⟨Z2267,Z6354,Z2267,Z2267⟩,⟨Z3097,(R Z7172 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u78 Z692 78),Z4682,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1476,(R (R Z5718 u103 103) u112 112),Z1476,Z1476⟩,⟨Z2646,(R Z6598 u64 64),Z2646,Z2646⟩,⟨Z3413,(R Z7387 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,Z7582,(R u4 Z154 4)⟩,⟨(R u91 Z952 91),(R (R Z5040 u112 112) u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1815,(R Z5851 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2808 53),(R Z6862 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4210 u103 103),Z7770,(R u4 Z341 4)⟩,⟨Z1151,(R (R Z5356 u102 102) u112 112),Z1151,Z1151⟩,⟨(R (R Z2082 u102 102) u112 112),Z6162,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2947 57),Z7053,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,(R (R Z4524 u103 103) u109 109),Z546,Z546⟩,⟨Z1335,(R Z5560 u109 109),Z1335,Z1335⟩,⟨(R u47 Z2407 47),Z6412,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3180 u64 64),Z7200,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z713,Z4720,Z713,Z713⟩,⟨(R u32 Z1555 32),(R (R Z5737 u103 103) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2671,(R Z6670 u64 64),Z2671,Z2671⟩,⟨Z3470,Z7421,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,Z7451,(R u1 Z13 1)⟩,⟨Z743,(R Z4944 u109 109),Z743,Z743⟩,⟨(R u32 Z1611 32),(R Z5796 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2703,Z6746,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z174 68),Z3832,Z7646,(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),Z5226,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z5982,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2890,Z6933,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z392 1),Z4278,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1191 32),(R (R Z5390 u109 109) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2178 106),Z6250,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3028 121),Z7093,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z595,(R Z4614 u126 126),Z595,Z595⟩,⟨(R u91 Z1387 91),(R (R Z5658 u102 102) u103 103),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6486,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,Z7251,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7482 u64 64),(R u65 Z31 65)⟩,⟨(R u78 Z786 78),(R (R Z4994 u102 102) u109 109),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2732 53),Z6784,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3879,(R Z7681 u64 64),Z225⟩,⟨(R u117 Z1065 117),(R Z5277 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),Z6046,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2914 57),Z6973,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4393 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5407,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2235,Z6312,Z2235,Z2235⟩,⟨Z3085,Z7128,Z3085,Z3085⟩⟩,⟨⟨(R u78 Z680 78),(R Z4658 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1424 91),(R (R Z5687 u102 102) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2601,Z6544,Z2601,Z2601⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,Z7533,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z897 86),(R Z5027 u126 126),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1761 u102 102),(R Z5839 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2752 117),Z6827,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z309,(R Z4092 u109 109),Z7735,Z309⟩,⟨(R u86 Z1126 86),Z5311,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2046,Z6110,Z2046,Z2046⟩,⟨(R u121 Z2935 121),(R Z7030 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4480 u102 102),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1313,(R (R Z5534 u103 103) u109 109),Z1313,Z1313⟩,⟨(R u106 Z2272 106),Z6370,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3101,Z7177,Z3101,Z3101⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4690,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1498,(R (R Z5723 u103 103) u126 126),Z1498,Z1498⟩,⟨Z2658,Z6610,Z2658,Z2658⟩,⟨Z3420,Z7401,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,Z7598,(R u4 Z158 4)⟩,⟨Z970,(R Z5045 u126 126),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5859,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2818 53),(R Z6883 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4230,(R Z7786 u64 64),(R u4 Z351 4)⟩,⟨Z1161,(R Z5362 u102 102),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6174,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7067 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4533 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1339,(R (R Z5564 u109 109) u126 126),Z1339,Z1339⟩,⟨(R u47 Z2411 47),Z6425,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3211,Z7209,Z3211,Z3211⟩⟩,⟨⟨Z717,Z4728,Z717,Z717⟩,⟨(R u32 Z1562 32),(R Z5743 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2677,(R Z6686 u64 64),Z2677,Z2677⟩,⟨Z3489,Z7425,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,Z7455,(R u1 Z17 1)⟩,⟨(R Z753 u111 111),(R Z4950 u126 126),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1618 32),(R (R Z5800 u112 112) u126 126),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2713,Z6752,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z181 1),Z3854,Z7654,(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),Z5234,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨Z2896,Z6937,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z405 1),(R Z4288 u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u86 Z1209 86),(R (R Z5395 u109 109) u126 126),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u106 Z2186 106),Z6266,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7107,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,(R (R Z4622 u109 109) u112 112),Z618,Z618⟩,⟨(R u91 Z1391 91),(R (R Z5672 u102 102) u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3327,Z7266,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7501,Z35⟩,⟨(R u65 Z840 65),(R Z5001 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R (R Z5826 u109 109) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R Z6792 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3883,(R Z7696 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1104 86),(R Z5288 u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u47 Z1986 47),Z6062,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2920 57),Z6990,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4404,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5412,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2239,Z6319,Z2239,Z2239⟩,⟨Z3089,Z7137,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4666 u112 112) u126 126),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1436,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1436,Z1436⟩,⟨Z2609,Z6564,Z2609,Z2609⟩,⟨Z3380,Z7341,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,Z7546,(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,(R Z5032 u109 109),Z917,Z917⟩,⟨Z1788,(R Z5843 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2758 53),Z6837,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z329 u103 103),Z4098,Z7742,(R Z329 u103 103)⟩,⟨Z1130,(R Z5332 u109 109),Z1130,Z1130⟩,⟨Z2053,Z6126,Z2053,Z2053⟩,⟨(R u121 Z2939 121),Z7039,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z523,(R Z4494 u102 102),Z523,Z523⟩,⟨Z1317,(R Z5539 u103 103),Z1317,Z1317⟩,⟨(R u106 Z2284 106),Z6379,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3105,Z7189,Z3105,Z3105⟩⟩,⟨⟨Z705,(R Z4702 u126 126),Z705,Z705⟩,⟨(R u32 Z1504 32),(R (R Z5728 u103 103) u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2662,Z6630,Z2662,Z2662⟩,⟨Z3427,Z7409,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3795,Z7621,(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R Z5052 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z5867,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2822 53),Z6891,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4243,Z7801,(R u68 Z365 68)⟩,⟨Z1167,(R Z5368 u103 103),Z1167,Z1167⟩,⟨(R u121 Z2125 121),Z6186,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2976 121),Z7071,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4540 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1372 91),(R Z5568 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2415 47),(R Z6446 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3258 u111 111),Z7227,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u47 Z721 47),(R Z4925 u102 102),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u91 Z1590 91),(R Z5747 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2681,Z6716,Z2681,Z2681⟩,⟨Z3498,Z7432,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,Z7438,(R u1 Z5 1)⟩,⟨Z732,Z4932,Z732,Z732⟩,⟨(R u91 Z1597 91),(R (R Z5752 u103 103) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2693,Z6731,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z167 68),Z3808,Z7635,(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R Z5196 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z5954,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2845 117),Z6909,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4258,(R Z7832 u64 64),(R u68 Z373 68)⟩,⟨Z1178,(R Z5382 u109 109),Z1178,Z1178⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6214,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u57 Z3001 57),Z7080,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4551 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),Z5576,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 Z2421 47),Z6458,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3295,Z7233,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3596,Z7462,(R u65 Z23 65)⟩,⟨Z758,(R Z4971 u109 109),Z758,Z758⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5809 u126 126),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2718,Z6762,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z207 65),Z3868,Z7665,(R u65 Z207 65)⟩,⟨(R u53 Z1043 53),(R (R Z5256 u102 102) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z6026 u64 64),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨Z2905,Z6953,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z424 65),Z4302,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u86 Z1221 86),(R Z5400 u112 112),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u47 Z2207 47),(R Z6292 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3072,Z7113,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z628 78),(R Z4646 u109 109),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1406 32),(R Z5677 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2580,Z6526,Z2580,Z2580⟩,⟨Z3351,(R Z7292 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3649,Z7516,(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,(R Z5008 u103 103),Z864,Z864⟩,⟨Z1718,(R Z5832 u109 109),Z1718,Z1718⟩,⟨(R u117 Z2743 117),Z6811,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z289,Z3954,Z7710,Z289⟩,⟨(R u86 Z1116 86),(R Z5294 u112 112),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2031,Z6078,Z2031,Z2031⟩,⟨(R u57 Z2928 57),(R Z7008 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4418,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1296,(R (R Z5521 u102 102) u103 103),Z1296,Z1296⟩,⟨(R Z2264 u42 42),(R Z6346 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3094,(R Z7157 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z689 78),Z4673,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1470,(R (R Z5703 u102 102) u126 126),Z1470,Z1470⟩,⟨Z2634,Z6578,Z2634,Z2634⟩,⟨Z3388,(R Z7361 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3756,Z7568,(R u4 Z151 4)⟩,⟨(R Z942 u27 27),(R Z5037 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1805,(R (R Z5848 u112 112) u126 126),Z1805,Z1805⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6848,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R Z7758 u64 64),(R u4 Z335 4)⟩,⟨Z1137,(R (R Z5352 u102 102) u103 103),Z1137,Z1137⟩,⟨(R (R Z2079 u102 102) u103 103),Z6145,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2944 121),Z7047,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4521 u103 103) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1329,Z5555,Z1329,Z1329⟩,⟨(R u47 Z2404 47),Z6402,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7194,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z710,Z4717,Z710,Z710⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5734 u103 103) u112 112),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2668,Z6654,Z2668,Z2668⟩,⟨Z3445,Z7414,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,Z7446,(R u1 Z10 1)⟩,⟨Z737,Z4938,Z737,Z737⟩,⟨(R u32 Z1607 32),(R Z5793 u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2699,Z6740,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z171 68),Z3828,Z7643,(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),Z5205,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z5970,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2880 u64 64),Z6923,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z384,(R Z4268 u102 102),Z384,Z384⟩,⟨Z1182,Z5387,Z1182,Z1182⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6234,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u57 Z3013 57),Z7086,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1384 91),(R (R (R Z5655 u102 102) u103 103) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2472,Z6469,Z2472,Z2472⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7246,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7473 u64 64),(R u65 Z27 65)⟩,⟨(R u32 Z778 32),Z4978,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1659,(R (R Z5818 u109 109) u112 112),Z1659,Z1659⟩,⟨(R u53 Z2725 53),Z6781,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3876,Z7673,(R u65 Z214 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5263 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1945 u46 46),Z6038,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2909,Z6965,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z431 65),Z4310,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5404,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6304,Z2224,Z2224⟩,⟨(R Z3077 u64 64),Z7122,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z639,(R Z4650 u112 112),Z639,Z639⟩,⟨(R Z1418 u27 27),(R (R Z5683 u102 102) u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2598,Z6536,Z2598,Z2598⟩,⟨Z3357,Z7301,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,Z7525,(R u4 (R u1 Z89 1) 4)⟩,⟨Z888,(R Z5021 u109 109),Z888,Z888⟩,⟨(R Z1738 u42 42),(R Z5836 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2748 117),Z6821,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z304,(R Z4080 u103 103),(R Z7732 u64 64),Z304⟩,⟨(R u86 Z1123 86),Z5298,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2040,(R Z6100 u64 64),Z2040,Z2040⟩,⟨(R u121 Z2932 121),(R Z7021 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4471 u102 102) u103 103),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1305,(R Z5526 u102 102),Z1305,Z1305⟩,⟨(R Z2268 u42 42),Z6358,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3098,Z7173,Z3098,Z3098⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4683,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1485,(R Z5719 u103 103),Z1485,Z1485⟩,⟨Z2647,(R Z6600 u64 64),Z2647,Z2647⟩,⟨Z3415,(R Z7391 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3776,Z7586,(R u4 Z155 4)⟩,⟨Z956,(R Z5041 u112 112),Z956,Z956⟩,⟨(R Z1816 u103 103),(R (R Z5852 u112 112) u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2809 53),Z6872,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4212 u103 103),Z7771,(R u4 Z345 4)⟩,⟨Z1153,(R Z5359 u102 102),Z1153,Z1153⟩,⟨Z2083,(R Z6166 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2948 57),Z7056,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4526 u103 103) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1336,(R Z5561 u109 109),Z1336,Z1336⟩,⟨(R u47 Z2408 47),Z6414,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7201 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4722 u126 126),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u32 Z1556 32),(R Z5738 u103 103),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2672,(R Z6671 u64 64),Z2672,Z2672⟩,⟨Z3471,(R Z7422 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,(R Z7452 u64 64),(R u1 Z14 1)⟩,⟨Z745,(R Z4945 u112 112),Z745,Z745⟩,⟨(R u32 Z1612 32),(R Z5797 u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2706,(R Z6747 u64 64),Z2706,Z2706⟩⟩,⟨⟨Z175,Z3833,Z7647,Z175⟩,⟨(R u68 Z1012 68),(R Z5227 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z5986,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2891,Z6934,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z395 1),(R Z4282 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1200 32),(R Z5391 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6254,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7094 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z599,(R Z4616 u126 126),Z599,Z599⟩,⟨(R u91 Z1388 91),(R (R Z5660 u102 102) u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3321,Z7255,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7488 u64 64),(R u65 Z32 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4995 u102 102) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1692 65),(R (R Z5822 u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),Z6785,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3880,(R Z7687 u64 64),Z228⟩,⟨(R u117 Z1067 117),(R Z5278 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1981,Z6050,Z1981,Z1981⟩,⟨(R u57 Z2916 57),Z6976,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4398,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1268 121),Z5408,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),Z6314,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3086,Z7129,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z681 78),(R Z4662 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1429 91),(R (R Z5688 u102 102) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2602,Z6546,Z2602,Z2602⟩,⟨Z3375,Z7333,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3692,Z7534,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z901 86),Z5028,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1765,(R Z5840 u112 112),Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R Z6828 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z315,(R Z4093 u112 112),Z7736,Z315⟩,⟨(R u86 Z1127 86),(R Z5312 u126 126),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2047,Z6114,Z2047,Z2047⟩,⟨(R u121 Z2936 121),(R Z7036 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4486 u102 102) u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1314,(R (R Z5535 u103 103) u112 112),Z1314,Z1314⟩,⟨Z2276,Z6374,Z2276,Z2276⟩,⟨Z3102,Z7179,Z3102,Z3102⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4691,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1499,(R Z5724 u103 103),Z1499,Z1499⟩,⟨Z2659,Z6622,Z2659,Z2659⟩,⟨Z3422,Z7402,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3787,Z7605,(R u68 Z159 68)⟩,⟨(R u4 Z973 4),Z5046,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5861,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2819 53),Z6884,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4234,(R Z7790 u64 64),(R u4 Z352 4)⟩,⟨Z1162,(R (R Z5365 u103 103) u109 109),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6176,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2955 57),Z7068,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4535 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1340,(R Z5565 u109 109),Z1340,Z1340⟩,⟨(R u47 Z2412 47),Z6426,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3233 u64 64),Z7213,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4730 u126 126),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u32 Z1563 32),(R Z5744 u103 103),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2678,(R Z6688 u64 64),Z2678,Z2678⟩,⟨Z3491,Z7426,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7456,(R u1 Z18 1)⟩,⟨(R Z754 u111 111),Z4951,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1620 32),(R Z5801 u112 112),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2714,Z6753,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z186 1),Z3859,Z7655,(R u1 Z186 1)⟩,⟨Z1018,(R (R Z5247 u102 102) u103 103),Z1018,Z1018⟩,⟨(R u53 Z1874 53),Z6002,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2897,Z6940,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u86 Z1211 86),(R Z5396 u109 109),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨(R u121 Z3039 121),Z7108,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4624 u109 109) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1392 91),(R (R Z5673 u102 102) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2560,Z6506,Z2560,Z2560⟩,⟨Z3331,Z7270,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,Z7502,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z843 65),(R Z5003 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5827 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2739 117),Z6795,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3884,Z7697,(R u86 Z257 86)⟩,⟨(R u86 Z1105 86),(R (R Z5290 u109 109) u126 126),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u47 Z1992 47),Z6066,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u57 Z2921 57),(R Z6991 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4406,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5414,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2240 u111 111),Z6322,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3090,(R Z7144 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4668 u112 112) u126 126),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1446 u96 96),(R (R Z5692 u102 102) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2610,(R Z6566 u64 64),Z2610,Z2610⟩,⟨Z3382,(R Z7342 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3729,Z7555,(R u4 Z144 4)⟩,⟨Z924,(R Z5033 u109 109),Z924,Z924⟩,⟨Z1789,(R Z5844 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2759 53),(R Z6838 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4106,Z7746,(R Z330 u103 103)⟩,⟨Z1131,(R Z5333 u112 112),Z1131,Z1131⟩,⟨Z2055,Z6130,Z2055,Z2055⟩,⟨(R u121 Z2940 121),Z7041,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4498 u102 102),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1319,(R (R Z5540 u103 103) u126 126),Z1319,Z1319⟩,⟨(R Z2293 u112 112),Z6382,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7190,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z706,(R Z4704 u126 126),Z706,Z706⟩,⟨Z1507,(R (R Z5729 u103 103) u109 109),Z1507,Z1507⟩,⟨Z2663,Z6634,Z2663,Z2663⟩,⟨Z3428,(R Z7410 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,(R Z7622 u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z982 4),Z5053,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R Z5868 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2833 117),Z6895,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4246 u126 126),(R Z7807 u64 64),(R u68 Z366 68)⟩,⟨Z1169,(R Z5369 u103 103),Z1169,Z1169⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6190,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7072,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4546 u103 103) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1373 91),(R Z5569 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u47 Z2416 47),(R Z6448 u64 64),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3259,Z7228,Z3259,Z3259⟩⟩,⟨⟨Z722,(R Z4926 u103 103),Z722,Z722⟩,⟨(R u91 Z1591 91),(R (R Z5748 u103 103) u126 126),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2684,Z6717,Z2684,Z2684⟩,⟨Z3500,(R Z7433 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z7442,(R u1 Z7 1)⟩,⟨Z733,Z4934,Z733,Z733⟩,⟨(R u91 Z1598 91),(R (R Z5789 u109 109) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2694,Z6733,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z168 68),Z3823,Z7637,(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z5197 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z5958,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2847 117),Z6911,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4260,(R Z7836 u64 64),(R u68 Z377 68)⟩,⟨Z1179,(R Z5383 u112 112),Z1179,Z1179⟩,⟨(R u106 Z2171 106),Z6226,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3002 57),(R Z7081 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4552 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1378 91),Z5583,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2459 47),Z6460,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R (R Z3311 u112 112) u126 126),(R Z7237 u64 64),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,Z7466,(R u65 Z24 65)⟩,⟨(R u32 Z766 32),(R Z4972 u112 112),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5815,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6763 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3873,(R Z7666 u64 64),(R u65 Z208 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5259 u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1925,(R Z6028 u64 64),Z1925,Z1925⟩,⟨Z2906,Z6957,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z427 65),Z4303,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u86 Z1224 86),(R (R Z5401 u112 112) u126 126),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2217,Z6294,Z2217,Z2217⟩,⟨(R Z3073 u64 64),Z7116,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4647 u109 109),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1407 32),(R (R Z5678 u102 102) u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2581,(R Z6530 u64 64),Z2581,Z2581⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,Z7520,(R u68 (R u65 Z63 65) 68)⟩,⟨Z879,(R Z5009 u103 103),Z879,Z879⟩,⟨Z1724,(R (R Z5833 u109 109) u126 126),Z1724,Z1724⟩,⟨(R u117 Z2744 117),Z6818,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z301,(R Z3967 u126 126),Z7712,Z301⟩,⟨(R u86 Z1117 86),(R Z5295 u112 112),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2032,Z6082,Z2032,Z2032⟩,⟨(R u57 Z2929 57),Z7009,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4420,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1299,(R Z5523 u102 102),Z1299,Z1299⟩,⟨(R Z2265 u42 42),(R Z6348 u64 64),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3095,Z7161,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z690 78),Z4674,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1471,(R (R Z5707 u102 102) u126 126),Z1471,Z1471⟩,⟨Z2635,Z6582,Z2635,Z2635⟩,⟨Z3390,(R Z7369 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3762,Z7576,(R u4 Z152 4)⟩,⟨(R u91 Z948 91),(R Z5038 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1813 u103 103),(R Z5849 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2806,(R Z6855 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),Z4198,(R Z7762 u64 64),(R u4 Z339 4)⟩,⟨Z1143,(R Z5354 u102 102),Z1143,Z1143⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6146,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2945 121),Z7048,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4522 u103 103) u109 109),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1331,(R Z5557 u126 126),Z1331,Z1331⟩,⟨(R u47 Z2405 47),Z6406,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7196,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z711,Z4718,Z711,Z711⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5735 u103 103) u112 112),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2669,Z6666,Z2669,Z2669⟩,⟨Z3446,Z7416,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z7447,(R u1 Z11 1)⟩,⟨Z739,(R Z4940 u102 102),Z739,Z739⟩,⟨(R u32 Z1608 32),(R (R Z5794 u109 109) u126 126),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2700,Z6741,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z172 68),Z3829,Z7644,(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R Z5206 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z5974,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2881 u64 64),(R Z6931 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,(R Z4270 u103 103),Z387,Z387⟩,⟨(R u32 Z1187 32),(R Z5388 u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2176 106),Z6238,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3026 121),Z7087,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1385 91),(R (R (R Z5656 u102 102) u103 103) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6470,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7247 u64 64),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,Z7477,(R u65 Z28 65)⟩,⟨(R Z780 u14 14),(R (R Z4991 u102 102) u103 103),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1663 1),(R (R Z5819 u109 109) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),Z6782,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3877,Z7676,(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R (R Z5266 u103 103) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,Z6042,Z1947,Z1947⟩,⟨Z2910,(R Z6970 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z436,Z4312,Z436,Z436⟩,⟨(R u57 Z1245 57),Z5405,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2225,Z6306,Z2225,Z2225⟩,⟨(R Z3078 u64 64),Z7126,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4652 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1422 91),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2599,Z6538,Z2599,Z2599⟩,⟨Z3359,(R Z7306 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,(R Z7530 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z890 u22 22),(R Z5022 u112 112),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u106 Z1740 106),(R (R Z5837 u109 109) u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2750 117),Z6823,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z306,(R Z4089 u109 109),Z7733,Z306⟩,⟨(R u86 Z1124 86),Z5302,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2042,Z6102,Z2042,Z2042⟩,⟨(R u121 Z2933 121),Z7025,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z515,(R Z4477 u102 102),Z515,Z515⟩,⟨Z1310,(R Z5528 u102 102),Z1310,Z1310⟩,⟨(R u106 Z2270 106),Z6362,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3099,Z7174,Z3099,Z3099⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4686 u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1495,(R Z5720 u103 103),Z1495,Z1495⟩,⟨Z2648,Z6602,Z2648,Z2648⟩,⟨Z3417,(R Z7397 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,Z7588,(R u4 Z156 4)⟩,⟨(R u91 Z961 91),Z5042,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1817 u103 103),Z5854,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2810 53),(R Z6873 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4220,(R Z7775 u64 64),(R u4 Z346 4)⟩,⟨Z1158,(R Z5360 u102 102),Z1158,Z1158⟩,⟨(R u57 Z2095 57),(R Z6168 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),Z7058,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4528 u103 103) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1337,(R Z5562 u109 109),Z1337,Z1337⟩,⟨(R u47 Z2409 47),Z6418,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7204,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z715 47),Z4726,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u32 Z1557 32),(R Z5740 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2673,(R Z6672 u64 64),Z2673,Z2673⟩,⟨Z3472,Z7423,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,Z7453,(R u1 Z15 1)⟩,⟨Z748,Z4946,Z748,Z748⟩,⟨(R u32 Z1614 32),(R Z5798 u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2709,Z6749,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z176 1),Z3837,Z7650,(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R Z5228 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z5990,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2892,Z6935,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z396 1),(R Z4286 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u32 Z1202 32),(R Z5393 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6258,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u121 Z3036 121),Z7096,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z611,Z4618,Z611,Z611⟩,⟨(R u91 Z1389 91),(R (R (R Z5661 u102 102) u103 103) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3323,(R Z7256 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7492,(R u65 Z33 65)⟩,⟨Z811,(R Z4998 u102 102),Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5823 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),Z6787,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3881,Z7688,(R (R Z249 u14 14) u22 22)⟩,⟨(R u117 Z1069 117),(R Z5283 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1982 47),Z6054,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2917 57),(R Z6981 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4400,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1270 121),Z5409,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),Z6316,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3087,Z7131,Z3087,Z3087⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4664 u112 112),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1430 91),(R (R Z5689 u102 102) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2607,Z6550,Z2607,Z2607⟩,⟨Z3376,Z7337,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,Z7540,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z908 86),(R (R Z5029 u109 109) u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1782,(R (R Z5841 u112 112) u126 126),Z1782,Z1782⟩,⟨(R u53 Z2755 53),Z6831,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z321,(R Z4095 u112 112),Z7739,Z321⟩,⟨(R u86 Z1128 86),(R Z5328 u102 102),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2050,Z6118,Z2050,Z2050⟩,⟨(R u121 Z2937 121),Z7037,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z520,(R Z4490 u102 102),Z520,Z520⟩,⟨Z1315,(R Z5537 u103 103),Z1315,Z1315⟩,⟨Z2278,Z6377,Z2278,Z2278⟩,⟨Z3103,Z7180,Z3103,Z3103⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4692,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1500,(R (R (R Z5725 u103 103) u109 109) u112 112),Z1500,Z1500⟩,⟨Z2660,(R Z6626 u64 64),Z2660,Z2660⟩,⟨Z3424,Z7403,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,Z7606,(R u68 Z160 68)⟩,⟨(R u4 Z976 4),Z5048,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z5862 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2820 53),Z6885,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4238,(R Z7796 u64 64),(R u4 Z353 4)⟩,⟨Z1163,(R (R Z5366 u103 103) u112 112),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6178,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2974 121),Z7069,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4536 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1368 91),(R Z5566 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u47 Z2413 47),Z6430,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3244,Z7216,Z3244,Z3244⟩⟩,⟨⟨Z719,(R Z4732 u126 126),Z719,Z719⟩,⟨Z1567,(R (R Z5745 u103 103) u126 126),Z1567,Z1567⟩,⟨Z2679,(R Z6710 u64 64),Z2679,Z2679⟩,⟨Z3493,Z7428,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7459,(R u65 Z20 65)⟩,⟨(R Z755 u111 111),(R Z4967 u102 102),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1623 32),Z5804,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2715,Z6756,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z192 1),Z3860,(R Z7659 u64 64),(R u1 Z192 1)⟩,⟨Z1023,(R Z5249 u102 102),Z1023,Z1023⟩,⟨(R u53 Z1877 53),Z6006,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2902,(R Z6945 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z418 65),Z4291,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u86 Z1212 86),(R Z5397 u112 112),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u47 Z2194 47),Z6274,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7109,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4636 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1393 91),(R Z5674 u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2573,Z6509,Z2573,Z2573⟩,⟨Z3337,(R Z7277 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3644,Z7506,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z5004 u103 103) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5829 u109 109),Z1706,Z1706⟩,⟨(R u117 Z2740 117),Z6797,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3886,Z7699,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1113 86),(R Z5291 u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u47 Z1995 47),Z6070,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2922 57),Z6992,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4410,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5415 u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2241 u111 111),Z6326,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3091,Z7146,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z686 78),(R Z4670 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1450,(R Z5693 u102 102),Z1450,Z1450⟩,⟨Z2611,(R Z6568 u64 64),Z2611,Z2611⟩,⟨Z3384,Z7347,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,(R Z7556 u64 64),(R u4 Z145 4)⟩,⟨(R Z938 u27 27),(R (R Z5034 u109 109) u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1790,(R (R Z5845 u112 112) u126 126),Z1790,Z1790⟩,⟨(R u53 Z2761 53),Z6839,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4114 u126 126),(R Z7747 u64 64),(R Z332 u103 103)⟩,⟨Z1132,Z5334,Z1132,Z1132⟩,⟨Z2056,Z6134,Z2056,Z2056⟩,⟨(R u121 Z2941 121),Z7042,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4506 u102 102) u126 126),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1325,(R Z5541 u103 103),Z1325,Z1325⟩,⟨(R Z2320 u46 46),Z6394,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7191,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z707,Z4706,Z707,Z707⟩,⟨(R u32 Z1513 32),(R (R (R Z5730 u103 103) u109 109) u126 126),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2665,Z6646,Z2665,Z2665⟩,⟨Z3430,Z7411,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R Z7626 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R Z5054 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R Z5871 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2834 117),(R Z6900 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4248 u126 126),(R Z7817 u64 64),(R u68 Z367 68)⟩,⟨Z1175,(R Z5370 u103 103),Z1175,Z1175⟩,⟨(R u106 Z2164 106),Z6202,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2981 121),Z7073,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4548 u103 103) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1374 91),(R (R Z5570 u112 112) u126 126),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u47 Z2417 47),Z6450,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨(R Z3260 u111 111),Z7229,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u47 Z723 47),Z4928,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u91 Z1592 91),(R Z5749 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2690,Z6719,Z2690,Z2690⟩,⟨Z3501,Z7434,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7443 u64 64),(R u1 Z8 1)⟩,⟨Z734,(R Z4935 u126 126),Z734,Z734⟩,⟨Z1599,(R Z5791 u109 109),Z1599,Z1599⟩,⟨Z2697,Z6734,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z169 68),Z3826,Z7641,(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R Z5200 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z5962,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2859,(R Z6916 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),(R Z4265 u102 102),(R Z7842 u64 64),(R u68 Z378 68)⟩,⟨Z1180,Z5384,Z1180,Z1180⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6230 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u57 Z3010 57),Z7083,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4592 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1379 91),Z5585,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2461 47),Z6462,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7240,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7467 u64 64),(R u65 Z25 65)⟩,⟨(R u32 Z768 32),Z4976,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5816 u126 126),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2722 53),(R Z6778 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3874,Z7667,(R u65 Z212 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5260 u103 103) u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨Z2907,(R Z6958 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),(R Z4306 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1233 u96 96),(R Z5402 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2219,Z6298,Z2219,Z2219⟩,⟨(R Z3074 u64 64),(R Z7117 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4648 u109 109),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1412 32),(R Z5679 u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2582,(R Z6532 u64 64),Z2582,Z2582⟩,⟨Z3353,Z7297,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3671,Z7522,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z885 u22 22),(R (R Z5010 u103 103) u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1734 u42 42),(R Z5834 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2745 117),Z6819,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z302,Z4054,Z7721,Z302⟩,⟨(R u86 Z1118 86),(R (R Z5296 u112 112) u126 126),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2033,Z6094,Z2033,Z2033⟩,⟨(R u121 Z2930 121),Z7010,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z4469 u102 102) u103 103),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1300,(R (R Z5524 u102 102) u109 109),Z1300,Z1300⟩,⟨(R Z2266 u42 42),Z6350,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3096,(R Z7162 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4676,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1472,(R (R Z5717 u103 103) u109 109),Z1472,Z1472⟩,⟨Z2639,Z6594,Z2639,Z2639⟩,⟨Z3412,Z7386,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,(R Z7577 u64 64),(R u4 Z153 4)⟩,⟨Z950,(R Z5039 u112 112),Z950,Z950⟩,⟨(R Z1814 u103 103),(R (R Z5850 u112 112) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2807 53),Z6857,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4206 u102 102),(R Z7768 u64 64),(R u4 Z340 4)⟩,⟨Z1146,(R (R Z5355 u102 102) u109 109),Z1146,Z1146⟩,⟨(R (R Z2081 u103 103) u112 112),Z6150,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2946,(R Z7052 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z541,(R (R Z4523 u103 103) u109 109),Z541,Z541⟩,⟨Z1334,(R (R Z5559 u109 109) u112 112),Z1334,Z1334⟩,⟨(R u47 Z2406 47),Z6410,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7197,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z712 47),Z4719,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1553,(R (R (R Z5736 u103 103) u112 112) u126 126),Z1553,Z1553⟩,⟨Z2670,(R Z6669 u64 64),Z2670,Z2670⟩,⟨Z3469,Z7417,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7448,(R u1 Z12 1)⟩,⟨Z742,(R Z4941 u103 103),Z742,Z742⟩,⟨(R u32 Z1609 32),(R Z5795 u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2701,Z6742,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z173 68),Z3830,Z7645,(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R Z5224 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z5978,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2883 u64 64),Z6932,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4272 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1190 32),Z5389,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2177 106),Z6242,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3027 121),Z7089,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4612,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1386 91),(R (R Z5657 u102 102) u103 103),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,Z7248,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7478 u64 64),(R u65 Z30 65)⟩,⟨(R u78 Z785 78),(R Z4993 u102 102),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u1 Z1674 1),(R (R Z5820 u109 109) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2729 53),Z6783,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3878,(R Z7677 u64 64),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R Z5267 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z6043,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2911,Z6972,Z2911,Z2911⟩⟩,⟨⟨Z440,(R Z4374 u102 102),Z440,Z440⟩,⟨(R u57 Z1253 57),(R Z5406 u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,Z6310,Z2230,Z2230⟩,⟨Z3084,(R Z7127 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z679 78),(R Z4653 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1423 91),(R (R Z5686 u102 102) u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2600,Z6542,Z2600,Z2600⟩,⟨Z3372,Z7308,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3690,Z7531,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z895 86),Z5023,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u106 Z1746 106),(R Z5838 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2751 117),Z6824,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z307,(R Z4091 u109 109),Z7734,Z307⟩,⟨(R u86 Z1125 86),Z5309,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2044,Z6106,Z2044,Z2044⟩,⟨(R u121 Z2934 121),(R Z7026 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4479 u102 102),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1311,(R Z5531 u102 102),Z1311,Z1311⟩,⟨(R u106 Z2271 106),Z6366,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3100,Z7176,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z695 78),(R Z4688 u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1496,(R Z5721 u103 103),Z1496,Z1496⟩,⟨Z2649,Z6606,Z2649,Z2649⟩,⟨Z3418,Z7400,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,(R Z7596 u64 64),(R u4 Z157 4)⟩,⟨Z966,Z5044,Z966,Z966⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨(R u53 Z2817 53),(R Z6877 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4226 u112 112),Z7782,(R u4 Z347 4)⟩,⟨Z1160,(R (R Z5361 u102 102) u126 126),Z1160,Z1160⟩,⟨(R u57 Z2097 57),Z6170,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2951 57),Z7060,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4532 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,(R Z5563 u109 109),Z1338,Z1338⟩,⟨(R u47 Z2410 47),Z6422,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨(R Z3183 u46 46),Z7207,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z716,Z4727,Z716,Z716⟩,⟨(R u32 Z1561 32),(R Z5742 u103 103),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2675,Z6682,Z2675,Z2675⟩,⟨Z3488,Z7424,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,Z7454,(R u1 Z16 1)⟩,⟨Z752,Z4949,Z752,Z752⟩,⟨(R u32 Z1617 32),(R Z5799 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2710,Z6750,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z180 1),Z3841,(R Z7651 u64 64),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R Z5233 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z5994,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2893,Z6936,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z398 1),(R Z4287 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u22 22),(R Z5394 u109 109),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2182 106),Z6262,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3037 121),Z7101,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z615,Z4620,Z615,Z615⟩,⟨(R u91 Z1390 91),(R (R Z5662 u102 102) u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6494,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3325,(R Z7264 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7495,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R Z5000 u102 102) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5824 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),Z6791,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3882,Z7691,(R Z250 u14 14)⟩,⟨(R u86 Z1103 86),(R (R Z5285 u109 109) u112 112),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1984,Z6058,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z6984,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4402,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1271 121),Z5411,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),Z6318,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3088,(R Z7136 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4665 u112 112) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1435,(R (R Z5690 u102 102) u112 112),Z1435,Z1435⟩,⟨Z2608,Z6562,Z2608,Z2608⟩,⟨Z3378,Z7338,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,(R Z7545 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z914,(R Z5031 u109 109),Z914,Z914⟩,⟨Z1787,(R Z5842 u112 112),Z1787,Z1787⟩,⟨(R u53 Z2756 53),Z6833,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z328,(R Z4096 u112 112),(R Z7740 u64 64),Z328⟩,⟨Z1129,(R Z5329 u103 103),Z1129,Z1129⟩,⟨Z2052,Z6122,Z2052,Z2052⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4493 u102 102),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1316,(R Z5538 u103 103),Z1316,Z1316⟩,⟨(R u106 Z2282 106),Z6378,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3104,(R Z7187 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z699 78),(R Z4701 u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1501 32),(R (R Z5727 u103 103) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2661,(R Z6628 u64 64),Z2661,Z2661⟩,⟨Z3425,Z7405,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3794,(R Z7611 u64 64),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),Z5050,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z5865,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2821 53),Z6886,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4242,Z7797,(R u68 Z361 68)⟩,⟨Z1165,(R Z5367 u103 103),Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z6182,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7070,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4538 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1370 91),(R Z5567 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u47 Z2414 47),Z6442,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3246,Z7219,Z3246,Z3246⟩⟩,⟨⟨(R u47 Z720 47),Z4923,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1568,(R Z5746 u103 103),Z1568,Z1568⟩,⟨Z2680,(R Z6712 u64 64),Z2680,Z2680⟩,⟨Z3495,Z7429,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7460 u64 64),(R u65 Z21 65)⟩,⟨(R Z756 u111 111),(R Z4968 u103 103),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1627 32),Z5806,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2716,Z6758,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z202 65),Z3861,Z7660,(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),(R (R Z5250 u102 102) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z6010,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2903,Z6948,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z421 65),Z4293,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1215,(R Z5398 u112 112),Z1215,Z1215⟩,⟨(R u47 Z2196 47),Z6286,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7110,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4644 u109 109) u126 126),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1394,(R Z5675 u102 102),Z1394,Z1394⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,⟨Z3339,(R Z7282 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3645,Z7510,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),(R (R Z5005 u103 103) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R Z5830 u109 109) u126 126),Z1712,Z1712⟩,⟨(R u117 Z2741 117),Z6800,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3911,(R Z7704 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1114 86),(R Z5292 u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2000,Z6074,Z2000,Z2000⟩,⟨(R u57 Z2926 57),(R Z7000 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4414 u126 126),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 Z1279 121),Z5416,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6330,Z2242,Z2242⟩,⟨Z3092,(R Z7151 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4671 u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1461,(R (R Z5696 u102 102) u126 126),Z1461,Z1461⟩,⟨Z2613,Z6570,Z2613,Z2613⟩,⟨Z3385,Z7353,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3733,(R Z7566 u64 64),(R u4 Z146 4)⟩,⟨Z940,(R Z5035 u109 109),Z940,Z940⟩,⟨Z1793,(R Z5846 u112 112),Z1793,Z1793⟩,⟨(R u117 Z2780 117),Z6842,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z333 u103 103),Z4118,(R Z7753 u64 64),(R Z333 u103 103)⟩,⟨Z1134,Z5337,Z1134,Z1134⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6138,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2942 121),Z7043,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4510 u102 102),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1326,(R Z5551 u109 109),Z1326,Z1326⟩,⟨(R u47 Z2402 47),(R Z6398 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7192,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z708,Z4708,Z708,Z708⟩,⟨(R u86 Z1531 86),(R (R Z5731 u103 103) u109 109),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2666,(R Z6650 u64 64),Z2666,Z2666⟩,⟨Z3441,Z7412,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,Z7633,(R u68 Z165 68)⟩,⟨(R u4 Z986 4),Z5055,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R Z5872 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2836 117),Z6902,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4250,(R Z7822 u64 64),(R u68 Z371 68)⟩,⟨Z1176,(R (R Z5371 u103 103) u126 126),Z1176,Z1176⟩,⟨(R u106 Z2166 106),Z6206,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7074,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4549 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1375 91),(R Z5571 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2418 47),Z6454,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R Z3261 u111 111),Z7230,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4929 u109 109),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1593,(R (R Z5750 u103 103) u126 126),Z1593,Z1593⟩,⟨Z2691,Z6725,Z2691,Z2691⟩,⟨Z3505,Z7435,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33517 ok33517)
