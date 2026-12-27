import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s41030 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 210015244697710) (lf 1153022670682914852) (lf 90117)) (node (lf 12148056227) (lf 1035926879402246196) (lf 12148056227) (lf 12148056227)) (node (lf 140750240546992) (lf 9371927886321861476428) (lf 140750240546992) (lf 140750240546992)) (node (lf 9224371956382669815962) (lf 1153029266276384782) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1187973) (lf 3244321) (lf 855785088431390776) (lf 1187973)) (node (lf 33538393350181) (lf 1008926169741606917) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 138003608764448) (lf 6107521091) (lf 6107521091)) (node (lf 15906414757) (lf 140752387735572) (lf 15906414757) (lf 15906414757))) (node (node (lf 11879456909) (lf 3211609) (lf 999920076709396548) (lf 11879456909)) (node (lf 11879702673) (lf 9150503889449974857772) (lf 11879702673) (lf 11879702673)) (node (lf 1071978770662473870) (lf 1153006176397639692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2056363) (lf 8117459187627968741398) (lf 2056363) (lf 2056363))) (node (node (lf 6107389979) (lf 783720902088310828) (lf 6107389979) (lf 6107389979)) (node (lf 1405154423310975000) (lf 8043699249423435006004) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 48934106488855) (lf 8117243010447808053262) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 1153011675298037792) (lf 958547) (lf 958547)))) (node (node (node (lf 1335429) (lf 141304358969585) (lf 6789194543922755797030) (lf 1335429)) (node (lf 15503532199) (lf 981886982274367546) (lf 15503532199) (lf 15503532199)) (node (lf 1459208065542299652) (lf 9150593984532266614870) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 123710025195735) (lf 6789077440436839301140) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 10403029131) (lf 3522861) (lf 999920075904090168) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 1080987064797626464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 104460248924220) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 6789122477532624715798) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 3490145) (lf 1153042464845299792) (lf 14161207443)) (node (lf 12148170915) (lf 9372026947921477763116) (lf 12148170915) (lf 12148170915)) (node (lf 15101206733) (lf 1153011673955860492) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 720660606801412122) (lf 1957999) (lf 1957999))) (node (node (lf 14832279693) (lf 1008900883591462956) (lf 14832279693) (lf 14832279693)) (node (lf 16711622809) (lf 8486511179185817124916) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 6051252710184853962766) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 7674674284960909033504) (lf 991349) (lf 991349)))) (node (node (node (lf 1155205) (lf 3326211) (lf 999920074696130598) (lf 1155205)) (node (lf 7046897705) (lf 1144016568389681157) (lf 7046897705) (lf 7046897705)) (node (lf 15503794375) (lf 9372063002007264231514) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401323098192) (lf 1153009475469443092) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9731940491) (lf 3359035) (lf 972891874627551292) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 1144046255808168048) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301325) (lf 140754334302278) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257833) (lf 1153012774138593302) (lf 15638257833) (lf 15638257833))) (node (node (lf 5838675991) (lf 3457393) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025196665124454420) (lf 9371783754641110941742) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107619411) (lf 122055186415628) (lf 6107619411) (lf 6107619411)) (node (lf 1958063) (lf 1153018271965249562) (lf 1958063) (lf 1958063))) (node (node (lf 4228046863) (lf 963865986829303854) (lf 4228046863) (lf 4228046863)) (node (lf 9224227823600260169882) (lf 9371864826031473524794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769417) (lf 999889286759481358) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089207) (lf 8560145022098342395936) (lf 2089207) (lf 2089207)))) (node (node (node (lf 335879) (lf 3293453) (lf 140749300006960) (lf 335879)) (node (lf 3959808043) (lf 1117004866834595916) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 140754333843470) (lf 7047094345) (lf 7047094345)) (node (lf 123709890896033) (lf 972858889278554132) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187857) (lf 3227975) (lf 7969930293024530235454) (lf 1187857)) (node (lf 8781442908838841073806) (lf 8855247897879028072492) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 7010402336126691033100) (lf 14027382927) (lf 14027382927)) (node (lf 892971) (lf 891795194289553430) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3416479) (lf 5972959257) (lf 5972959257)) (node (lf 12819259559) (lf 9150593962542034059310) (lf 12819259559) (lf 12819259559)) (node (lf 14564352149) (lf 1153049057351761932) (lf 14564352149) (lf 14564352149)) (node (lf 132507057856689) (lf 999907979262738458) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11208532131) (lf 918833285130780677) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 8855473085556978401338) (lf 17114325167) (lf 17114325167)) (node (lf 16711884953) (lf 1153022669206519822) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410315186392) (lf 8560262115688654241824) (lf 1153058410315186392) (lf 1153058410315186392))))) (node (node (node (node (lf 155655) (lf 1720444884563640382) (lf 7969849213937586257956) (lf 155655)) (node (lf 6641602578041397330052) (lf 1116991672695062580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140749837828256) (lf 8855473095452583051340) (lf 140749837828256) (lf 140749837828256)) (node (lf 6241869901) (lf 999913476015652878) (lf 6241869901) (lf 6241869901))) (node (node (lf 1253521) (lf 3195173) (lf 999903583229427768) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 1080983766262743130) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 140754334023716) (lf 14698520779) (lf 14698520779)) (node (lf 15570862244) (lf 6789095455934860443670) (lf 15570862244) (lf 15570862244))) (node (node (lf 14027202705) (lf 3342681) (lf 8117504250012521594950) (lf 14027202705)) (node (lf 16174686381) (lf 9371909854331165917228) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 7010483400919983849484) (lf 62128917192781) (lf 62128917192781)) (node (lf 925805) (lf 999913476552523798) (lf 925805) (lf 925805))) (node (node (lf 14698111115) (lf 837764092583575557) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 9150503893848021368884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12618104419007622332438) (lf 5903651735997144842254) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974899) (lf 6789194540624220913696) (lf 974899) (lf 974899)))) (node (node (node (lf 1597575) (lf 17249067249) (lf 1153018272770555942) (lf 1597575)) (node (lf 15503581351) (lf 1008908580038639674) (lf 15503581351) (lf 15503581351)) (node (lf 13758963909) (lf 9150666042126304673878) (lf 13758963909) (lf 13758963909)) (node (lf 140202833862871) (lf 999881590580625428) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 11476787339) (lf 3244337) (lf 1153049060304551992) (lf 11476787339)) (node (lf 1433647) (lf 1144037459580928096) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 118753900298300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1108013067185733798) (lf 7305631311597431685142) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1220629) (lf 3457383) (lf 140752388292696) (lf 1220629)) (node (lf 1466515) (lf 8043591159733843034158) (lf 1466515) (lf 1466515)) (node (lf 16174948553) (lf 7010555458514021908492) (lf 16174948553) (lf 16174948553)) (node (lf 8523735143) (lf 7674566195271317061658) (lf 8523735143) (lf 8523735143))) (node (node (lf 120957017735308) (lf 1080958477495304236) (lf 120957017735308) (lf 120957017735308)) (node (lf 11584834534455804051482) (lf 8855473082258443518004) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571270) (lf 7010483402019495477262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 855771894291857440) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1105927) (lf 3514795) (lf 828759092486406192) (lf 1105927)) (node (lf 15637749927) (lf 963882479369502796) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 9150666047623862812768) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025212121) (lf 999889287162134548) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 11611021453) (lf 3244349) (lf 990910671452045372) (lf 11611021453)) (node (lf 105015240155303) (lf 6862972516317008347180) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 138003609223256) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835915945) (lf 8117360108436166410262) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429659287) (lf 3424627) (lf 14429659287) (lf 14429659287)) (node (lf 101167217918100) (lf 8855355985369596788782) (lf 101167217918100) (lf 101167217918100)) (node (lf 6107586579) (lf 1153025967607234572) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510992464) (lf 855768595756974106) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1288063580033433614) (lf 1008901980485435399) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 4094074925) (lf 8855401027962940342330) (lf 4094074925) (lf 4094074925)) (node (lf 12691900407449987383320) (lf 6789194530728616263694) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2039929) (lf 999906880153747488) (lf 2039929) (lf 2039929)))) (node (node (node (lf 204817) (lf 3195157) (lf 1153029268558086192) (lf 204817)) (node (lf 12550774955) (lf 981902375571374166) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 82470016352278) (lf 14564270279) (lf 14564270279)) (node (lf 141302345441441) (lf 999903580813508628) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5435957263) (lf 3375437) (lf 8117540274411494113342) (lf 5435957263)) (node (lf 1450033) (lf 7896044227642150830124) (lf 1450033) (lf 1450033)) (node (lf 14966939847) (lf 6051198665889813790732) (lf 14966939847) (lf 14966939847)) (node (lf 811083) (lf 122055857504278) (lf 811083) (lf 811083))) (node (node (lf 12416393367) (lf 3539325) (lf 12416393367) (lf 12416393367)) (node (lf 16577454247) (lf 9150666020136072118318) (lf 16577454247) (lf 16577454247)) (node (lf 14832836805) (lf 5682272792713718054926) (lf 14832836805) (lf 14832836805)) (node (lf 141303419314385) (lf 1153040262198132762) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013854883) (lf 963869282075574277) (lf 12013854883) (lf 12013854883)) (node (lf 17114325167) (lf 9372026955618059157562) (lf 17114325167) (lf 17114325167)) (node (lf 1558296054712647754) (lf 990869989521588238) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 1153058409375531192) (lf 1044957170078908448) (lf 1153058409375531192) (lf 1153058409375531192))))) (node (node (node (node (lf 286731) (lf 141304358756543) (lf 999906880422182948) (lf 286731)) (node (lf 10846892702916925472774) (lf 918836583665713157) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 9372062994310682837068) (lf 13624729795) (lf 13624729795)) (node (lf 15101305051) (lf 8560262105793049591822) (lf 15101305051) (lf 15101305051))) (node (node (lf 1646745) (lf 3326245) (lf 999907981276004408) (lf 1646745)) (node (lf 97318390292621) (lf 1117012562409111559) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 96763667513392) (lf 1663115) (lf 1663115)) (node (lf 108203214782563847118798918) (lf 7305604289999667413014) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3473755) (lf 1153042464174211142) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 9371927868729675431980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62128917192721) (lf 999887087601975308) (lf 62128917192721) (lf 62128917192721)) (node (lf 892973) (lf 1153040261929697302) (lf 892973) (lf 892973))) (node (node (lf 10805797005) (lf 918828887084204039) (lf 10805797005) (lf 10805797005)) (node (lf 1515689) (lf 8855401024664405458996) (lf 1515689) (lf 1515689)) (node (lf 135804653084887) (lf 7010456380421731205134) (lf 135804653084887) (lf 135804653084887)) (node (lf 13651122103079349665842) (lf 7674638256163890004000) (lf 13651122103079349665842) (lf 13651122103079349665842)))) (node (node (node (lf 1335443) (lf 17249018081) (lf 122056931246118) (lf 1335443)) (node (lf 3288670247) (lf 1035930177802911802) (lf 3288670247) (lf 3288670247)) (node (lf 56630687899719) (lf 8855446081551400173658) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114587355) (lf 6051252713483388846100) (lf 17114587355) (lf 17114587355))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 972881979022753852) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1080990363466727526) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 127550328954940) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642313) (lf 999887088273063958) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147925139) (lf 3359083) (lf 140753059430504) (lf 12147925139)) (node (lf 33538930286643) (lf 9371756733043346669614) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709085556937) (lf 999895883695128588) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 1153009475872096282) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214813711) (lf 1144008871808172037) (lf 2214813711) (lf 2214813711)) (node (lf 105015911276715) (lf 9372026952319524274228) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002144061472918) (lf 7969714093854136991758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 990879885126238240) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 581639) (lf 3227913) (lf 855780690384879664) (lf 581639)) (node (lf 12416589993) (lf 1008918473160097797) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 9372026979807314968678) (lf 4899528773) (lf 4899528773)) (node (lf 141302345490649) (lf 6789194534027151147028) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1171471) (lf 3178821) (lf 140752253059132) (lf 1171471)) (node (lf 131403519221903) (lf 9150368781461153497132) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 140754334482524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016073) (lf 7010591492808599076886) (lf 16712016073) (lf 16712016073))) (node (node (lf 1677910037) (lf 3408249) (lf 1677910037) (lf 1677910037)) (node (lf 12416606375) (lf 9150548926545760272430) (lf 12416606375) (lf 12416606375)) (node (lf 1728659) (lf 1153029266142167052) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 1044919782925107226) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1297089471455625232) (lf 1080959575597105159) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 8486484160886587736122) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564384921) (lf 8117360104038119899150) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466033208) (lf 999907979665391648) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 598041) (lf 3326229) (lf 999913478297354288) (lf 598041)) (node (lf 11745452171) (lf 1035945571099918422) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 84669039607834) (lf 15638012101) (lf 15638012101)) (node (lf 9445746397716005126304) (lf 999907978860085268) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 3288604689) (lf 3260753) (lf 999920076306743358) (lf 3288604689)) (node (lf 62125695672361) (lf 8855274919476792344620) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966907023) (lf 6051207673089068548108) (lf 14966907023) (lf 14966907023)) (node (lf 1958125) (lf 7969849206241004863510) (lf 1958125) (lf 1958125))) (node (node (lf 14563877013) (lf 3441023) (lf 14563877013) (lf 14563877013)) (node (lf 1107989974287270054) (lf 7896044232040197341236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 120960776290500) (lf 6493929531958414721038) (lf 120960776290500) (lf 120960776290500)) (node (lf 9445818464107210014928) (lf 140752387784730) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 29140078370853) (lf 981883683739484212) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819243169) (lf 8486466156383682871372) (lf 12819243169) (lf 12819243169)) (node (lf 1558295504352788506) (lf 7674701296663068655630) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7852630109) (lf 6789194542823244169252) (lf 7852630109) (lf 7852630109))))) (node (node (node (node (lf 548899) (lf 9445881521099734106302) (lf 8117540260117842952228) (lf 548899)) (node (lf 10847144907794593103878) (lf 963872583764852794) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 9150566962934502342742) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 1044957168870948878) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3309863) (lf 1153035866164822072) (lf 1006739467)) (node (lf 130304007577741) (lf 1144034160575987719) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140427) (lf 140754334122032) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407277777063) (lf 999883789738131478) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013707411) (lf 3318163) (lf 8117540284307098763344) (lf 12013707411)) (node (lf 3959840803) (lf 9371954890327439704108) (lf 3959840803) (lf 3959840803)) (node (lf 12396716473473078755344) (lf 7010501415318493364236) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175177901) (lf 140752387751958) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832328845) (lf 981879285692973100) (lf 14832328845) (lf 14832328845)) (node (lf 12416622761) (lf 8486484157588052852788) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 7969687072256372719630) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 8560081971703559094304) (lf 2056403) (lf 2056403)))) (node (node (node (lf 106501) (lf 3195139) (lf 999906880556400678) (lf 106501)) (node (lf 3825541157) (lf 1080966172666970119) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 9150621008329054142554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555800657) (lf 7674566191972782178324) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9887797105876965343236) (lf 3227961) (lf 140750239547452) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 1117024657909678192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301381) (lf 138003609010238) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751488355205487591464) (lf 7010501420816051503126) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1253525) (lf 3285391) (lf 1253525) (lf 1253525)) (node (lf 33538661720085) (lf 8264979110216524578862) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353737) (lf 8117396131735627300876) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958119) (lf 1153012774407028762) (lf 1958119) (lf 1958119))) (node (node (lf 4228128783) (lf 837765197262700590) (lf 4228128783) (lf 4228128783)) (node (lf 1126004372998078634) (lf 8265060181606887161914) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769431) (lf 1153009475066789902) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 7674701306558673305632) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1630343) (lf 3178765) (lf 972874282441343024) (lf 1630343)) (node (lf 1400875) (lf 1080976069681348684) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 138003608600588) (lf 5436416069) (lf 5436416069)) (node (lf 141302345490593) (lf 7010591491709087449108) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9731956875) (lf 3293509) (lf 1153029269497610302) (lf 9731956875)) (node (lf 105015105872015) (lf 7896017206044386557996) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966989003) (lf 5903597691702104670220) (lf 14966989003) (lf 14966989003)) (node (lf 9150666052579047833768) (lf 8560117995003019984918) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214797333) (lf 3187075) (lf 2214797333) (lf 2214797333)) (node (lf 16577454265) (lf 8855419035764380090414) (lf 16577454265) (lf 16577454265)) (node (lf 14698569923) (lf 1153040261258608652) (lf 14698569923) (lf 14698569923)) (node (lf 141303419363505) (lf 8117423161029972967450) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 15100813457) (lf 1144009971319816197) (lf 15100813457) (lf 15100813457)) (node (lf 12819325103) (lf 8486511182484352008250) (lf 12819325103) (lf 12819325103)) (node (lf 15101272265) (lf 7010591488410552565774) (lf 15101272265) (lf 15101272265)) (node (lf 136905775325369) (lf 999913477223612448) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1187975) (lf 3277079) (lf 999920075367219248) (lf 1187975)) (node (lf 1417261) (lf 1117010364258517078) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 792721501991600160) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811043) (lf 1153040261795479572) (lf 811043) (lf 811043))) (node (node (lf 10805715087) (lf 3424599) (lf 1153049060707205182) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 8043699245025388494892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 999913480043151502) (lf 7674521151578461880332) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056431) (lf 1153025968278323222) (lf 2056431) (lf 2056431))) (node (node (lf 7969822190145161576596) (lf 98965106622469) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1107989973884518550) (lf 8855274923874838855732) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 120960373522580) (lf 7231799294908138962958) (lf 120960373522580) (lf 120960373522580)) (node (lf 9445818464106941382832) (lf 7010501426313609642016) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10773132750418941878276) (lf 1008905281503756340) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17248493745) (lf 8265123241897275113548) (lf 17248493745) (lf 17248493745)) (node (lf 9224371956933029675210) (lf 8560145012202737745934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 208914994659388) (lf 1153018272636338212) (lf 208914994659388) (lf 208914994659388)))))) (node (node (node (node (node (lf 155653) (lf 1720444884563640382) (lf 855774093315112996) (lf 155653)) (node (lf 99517413531813) (lf 1080962875541815348) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750240546976) (lf 8855446073854818779212) (lf 140750240546976) (lf 140750240546976)) (node (lf 1810525) (lf 1153030365788028942) (lf 1810525) (lf 1810525))) (node (node (lf 1253509) (lf 3277089) (lf 122058139205688) (lf 1253509)) (node (lf 26941055082509) (lf 1008926172224684122) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 1044923081460310048) (lf 6107521035) (lf 6107521035)) (node (lf 15839592644) (lf 1153049057888632852) (lf 15839592644) (lf 15839592644))) (node (node (lf 14026940557) (lf 3227993) (lf 1153042464039993412) (lf 14026940557)) (node (lf 16174686383) (lf 9371864818334892130348) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 6051252709085342334988) (lf 1712209) (lf 1712209)) (node (lf 1663147) (lf 999907978994302998) (lf 1663147) (lf 1663147))) (node (node (lf 12550627475) (lf 810742494416699397) (lf 12550627475) (lf 12550627475)) (node (lf 1405189058262892584) (lf 8265060178308352278580) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 12618104419557713788998) (lf 999881590177972238) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958515) (lf 999890387479085088) (lf 958515) (lf 958515)))) (node (node (node (lf 1138823) (lf 141304358969569) (lf 792724797909237798) (lf 1138823)) (node (lf 11745419427) (lf 981886979388424199) (lf 11745419427) (lf 11745419427)) (node (lf 13758931139) (lf 9371954913417183887446) (lf 13758931139) (lf 13758931139)) (node (lf 15101321435) (lf 675621311992741908) (lf 15101321435) (lf 15101321435))) (node (node (lf 11476770955) (lf 3359023) (lf 1153042463234687032) (lf 11476770955)) (node (lf 1062946280693907596) (lf 1080987064931844192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132727140365) (lf 107758783856700) (lf 51132727140365) (lf 51132727140365)) (node (lf 135805189808295) (lf 720658407778156566) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013756563) (lf 3514795) (lf 140752388227152) (lf 12013756563)) (node (lf 12148170899) (lf 9372062976718496792620) (lf 12148170899) (lf 12148170899)) (node (lf 16174948557) (lf 999890386136907788) (lf 16174948557) (lf 16174948557)) (node (lf 7584211047) (lf 7010483408616565243930) (lf 7584211047) (lf 7584211047))) (node (node (lf 87971266199692) (lf 1035922481221517356) (lf 87971266199692) (lf 87971266199692)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 6493974567954688507918) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 999900283083882528) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1220741) (lf 3416479) (lf 1153042462026727462) (lf 1220741)) (node (lf 11342766245) (lf 1144016568860000314) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 8855473106447699329120) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323098144) (lf 6493992585651732906004) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 11610988683) (lf 3391803) (lf 990906273405468732) (lf 11610988683)) (node (lf 97318524510375) (lf 1144050653720461432) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 138003609157712) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 6789194535126662774806) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5838659603) (lf 3482023) (lf 5838659603) (lf 5838659603)) (node (lf 101716973740197) (lf 7896125293534955274286) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151171) (lf 140746884087820) (lf 5839151171) (lf 5839151171)) (node (lf 1974385) (lf 828746997858500634) (lf 1974385) (lf 1974385))) (node (node (lf 1288063580436119574) (lf 981880382318559239) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 33539064504365) (lf 8043744288718243676218) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526963769369) (lf 1153011674090078222) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 1153025968949411872) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598023) (lf 3326221) (lf 8117423173124600873008) (lf 598023)) (node (lf 3154468875) (lf 1144026464464650316) (lf 3154468875) (lf 3154468875)) (node (lf 7047159881) (lf 81370504724500) (lf 7047159881) (lf 7047159881)) (node (lf 141302345474209) (lf 122055723286548) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1140973581) (lf 3260743) (lf 8117504245614475083838) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 9150395803058917769260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 7674485122781442850828) (lf 16040845521) (lf 16040845521)) (node (lf 909411) (lf 936831191234347030) (lf 909411) (lf 909411))) (node (node (lf 5973155865) (lf 3441021) (lf 5973155865) (lf 5973155865)) (node (lf 12819259543) (lf 9371954891426951331886) (lf 12819259543) (lf 12819259543)) (node (lf 14832787653) (lf 7674512145478718750734) (lf 14832787653) (lf 14832787653)) (node (lf 141303419347153) (lf 999913476820959258) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476967587) (lf 918833288956182580) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 9150620990736868098106) (lf 12819325103) (lf 12819325103)) (node (lf 9150593986187843141784) (lf 855761998687207438) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1153058410315186360) (lf 1153040262600785952) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 286727) (lf 141304358953183) (lf 8117423166527531106340) (lf 286727)) (node (lf 1368103) (lf 1144013270325116980) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 9371981929517390020684) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 1153035863346249742) (lf 6510321741) (lf 6510321741))) (node (node (lf 1384593) (lf 3227941) (lf 1153025970560024632) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 1080983766396960858) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 91266109374502) (lf 13758980235) (lf 13758980235)) (node (lf 15839297700) (lf 693636810013884438) (lf 15839297700) (lf 15839297700))) (node (node (lf 7674638256168252850316) (lf 3359067) (lf 999917877820325958) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 8265123224305089069100) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395921) (lf 7231844329804901122060) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194637) (lf 1153035863883120662) (lf 7584194637) (lf 7584194637))) (node (node (lf 14698373275) (lf 837764097616855084) (lf 14698373275) (lf 14698373275)) (node (lf 1515701) (lf 9371864822732938641460) (lf 1515701) (lf 1515701)) (node (lf 122610110882003) (lf 6493947546356924235790) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 792721499374354464) (lf 811091) (lf 811091)))) (node (node (node (lf 1204363) (lf 17249067233) (lf 999900283486535718) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1008908577555300359) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646789) (lf 9372026971011221946454) (lf 1646789) (lf 1646789)) (node (lf 17114603743) (lf 1153003977911222292) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624270987) (lf 3260721) (lf 882809985133166652) (lf 13624270987)) (node (lf 26941189349415) (lf 1144037459110920199) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 120952923586620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1108016365720617126) (lf 7674566193072293806102) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1243006692703223812) (lf 3211625) (lf 1044957174105440348) (lf 1243006692703223812)) (node (lf 12550824099) (lf 8264952088618760306734) (lf 12550824099) (lf 12550824099)) (node (lf 16175079633) (lf 7231916387398939181068) (lf 16175079633) (lf 16175079633)) (node (lf 7449927727) (lf 7969714100451206758426) (lf 7449927727) (lf 7449927727))) (node (node (lf 120956615032972) (lf 1080958476085460999) (lf 120956615032972) (lf 120956615032972)) (node (lf 11584834534455803985946) (lf 9150620987438333214772) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8191327264458147414166) (lf 7231844330904412749838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 891800691847692320) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 122887) (lf 3383707) (lf 999900284157624368) (lf 122887)) (node (lf 11879653541) (lf 963882479503720524) (lf 11879653541) (lf 11879653541)) (node (lf 15503909063) (lf 9372026976508780085344) (lf 15503909063) (lf 15503909063)) (node (lf 123710025212113) (lf 1153011674492731412) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 13758505101) (lf 3309885) (lf 122060286918716) (lf 13758505101)) (node (lf 97318524477583) (lf 8264925065921484406828) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 140754334449752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712081641) (lf 999895884366217238) (lf 16712081641) (lf 16712081641))) (node (node (lf 14429642899) (lf 3506547) (lf 14429642899) (lf 14429642899)) (node (lf 99517749035156) (lf 9371864819434403758126) (lf 99517749035156) (lf 99517749035156)) (node (lf 1761491) (lf 7674728317161321299980) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992432) (lf 936833390257602586) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1318945) (lf 1008901983103090734) (lf 1318945) (lf 1318945)) (node (lf 1423171021246464044) (lf 9150548933142830039098) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101272279) (lf 792711603769704462) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 1153029267484344352) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335889) (lf 3227925) (lf 1153030368069730352) (lf 335889)) (node (lf 11611234443) (lf 1008923973201428566) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 137998776107030) (lf 15638012103) (lf 15638012103)) (node (lf 141302345375905) (lf 1153025968144105492) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 2214731789) (lf 3457357) (lf 999917877283455038) (lf 2214731789)) (node (lf 62125695688749) (lf 8043618180232095678508) (lf 62125695688749) (lf 62125695688749)) (node (lf 13624729743) (lf 666609714691473420) (lf 13624729743) (lf 13624729743)) (node (lf 811051) (lf 1044917583901851670) (lf 811051) (lf 811051))) (node (node (lf 14563877015) (lf 3359103) (lf 14563877015) (lf 14563877015)) (node (lf 16577454231) (lf 9372026949020989390894) (lf 16577454231) (lf 16577454231)) (node (lf 14832836757) (lf 5903633721598635327502) (lf 14832836757) (lf 14832836757)) (node (lf 141303419314353) (lf 999920073890824218) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013887651) (lf 963869285229969460) (lf 12013887651) (lf 12013887651)) (node (lf 12819308721) (lf 9372062984415078187066) (lf 12819308721) (lf 12819308721)) (node (lf 1558296054712647706) (lf 122055320633358) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 2089211) (lf 140752387833888) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548875) (lf 140204310257855) (lf 1153029267752779812) (lf 548875)) (node (lf 88859811084653856798556166) (lf 918836583665713159) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 8265123247394833252438) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 1153040261392826382) (lf 14832853197) (lf 14832853197))) (node (node (lf 1646761) (lf 3162407) (lf 1153030368606601272) (lf 1646761)) (node (lf 95119232770189) (lf 1117012563415990362) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 138000520937520) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 7674539171474529533974) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 3490139) (lf 1044957172629045318) (lf 1812127763)) (node (lf 1466419) (lf 8486511174787770613804) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 8560009903114404757516) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7315497005) (lf 999920073622388758) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832378011) (lf 918828891043889196) (lf 14832378011) (lf 14832378011)) (node (lf 1515673) (lf 9150548929844295155764) (lf 1515673) (lf 1515673)) (node (lf 122610110881943) (lf 7231817309306648477710) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 7969786161343779700768) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 17248952545) (lf 140748628918310) (lf 1597587)) (node (lf 3825541159) (lf 1035930175722176519) (lf 3825541159) (lf 3825541159)) (node (lf 56630687883331) (lf 9150593986731289870426) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114587351) (lf 6493974571253223391252) (lf 17114587351) (lf 17114587351))) (node (node (lf 1155085) (lf 3522869) (lf 990896377800671292) (lf 1155085)) (node (lf 25841409253391) (lf 1117019160485757030) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 17180680252) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 8560009908611962896406) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220755) (lf 3391851) (lf 1220755) (lf 1220755)) (node (lf 33538930286629) (lf 7527109347266800336942) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 1153018271025725452) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974511) (lf 999889287564787738) (lf 1974511) (lf 1974511))) (node (node (lf 4228128795) (lf 1144008872278605868) (lf 4228128795) (lf 4228128795)) (node (lf 105015911276699) (lf 9372062981116543303732) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 8117288046444081840142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 122056528592928) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1171591) (lf 3260681) (lf 882802288551755824) (lf 1171591)) (node (lf 15637815465) (lf 1008918475643289676) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 9372063014101892137072) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179297) (lf 792714902304587796) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3154255887) (lf 3195205) (lf 127558247841852) (lf 3154255887)) (node (lf 105015105904807) (lf 9371729710346070769708) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 138004280361064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016041) (lf 7674674279463350894614) (lf 16712016041) (lf 16712016041))) (node (node (lf 2214797335) (lf 3424633) (lf 2214797335) (lf 2214797335)) (node (lf 12416606359) (lf 9371909855430677545006) (lf 12416606359) (lf 12416606359)) (node (lf 14698602707) (lf 999913475881435148) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074449) (lf 140747823611930) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1319065) (lf 1080959577141149742) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 8855419042361449857082) (lf 8523341883) (lf 8523341883)) (node (lf 136904298930391) (lf 999895883829346318) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643491687329514818043960) (lf 1153030366995988512) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 598057) (lf 3162391) (lf 1153035865627951152) (lf 598057)) (node (lf 12550758563) (lf 1080981567239487574) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 138003608715290) (lf 14564335817) (lf 14564335817)) (node (lf 9445746396616225063072) (lf 999913476418306068) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 5436088337) (lf 3342673) (lf 1153042463637340222) (lf 5436088337)) (node (lf 62125695672337) (lf 9150422824656682041388) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040648847) (lf 675616913946230796) (lf 16040648847) (lf 16040648847)) (node (lf 2056429) (lf 8117423158830949711894) (lf 2056429) (lf 2056429))) (node (node (lf 12416458905) (lf 3473791) (lf 12416458905) (lf 12416458905)) (node (lf 1107989974287270038) (lf 8043618184630142189620) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 990910679371776148) (lf 6789077437138304417806) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9445818464107210014896) (lf 1153049058291286042) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88253503491431971867082756) (lf 981883680853491719) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248542897) (lf 8855401037858544992332) (lf 17248542897) (lf 17248542897)) (node (lf 122610379350171) (lf 7969849201842958352398) (lf 122610379350171) (lf 122610379350171)) (node (lf 7315628093) (lf 792723698397610020) (lf 7315628093) (lf 7315628093))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099733975230) (lf 1153040262869221412) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 963872580610506759) (lf 11342766243) (lf 11342766243)) (node (lf 11953832472922519257092) (lf 9371927891819419615318) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843421) (lf 140752387686414) (lf 1843421) (lf 1843421))) (node (node (lf 1812045835) (lf 3326247) (lf 8117540271112959230008) (lf 1812045835)) (node (lf 130303739076749) (lf 1144034161180262490) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 101161714024504) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805324288199) (lf 8559982887014198624278) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161191059) (lf 3375457) (lf 999917878491414608) (lf 14161191059)) (node (lf 3959840787) (lf 8855473077860397006892) (lf 3959840787) (lf 3959840787)) (node (lf 12396716473473078722576) (lf 7305649320498383061004) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941709) (lf 1153049058022850582) (lf 1941709) (lf 1941709))) (node (node (lf 10805747853) (lf 981879285827190828) (lf 10805747853) (lf 10805747853)) (node (lf 12416622745) (lf 8855419039062914973748) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 999883789201260558) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 1153018272367902752) (lf 2056371) (lf 2056371)))) (node (node (node (lf 172037) (lf 3227907) (lf 999907980068044838) (lf 172037)) (node (lf 7046766629) (lf 1080966174210916410) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504451858438) (lf 9371981937213971415130) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332555800609) (lf 7969714097152671875092) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 122058944577596) (lf 81000834017446539126980612)) (node (lf 91277957880799342247591950) (lf 1117024658043895920) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 140750239850558) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 999889287296352278) (lf 16175145191) (lf 16175145191))) (node (node (lf 12147957909) (lf 3375473) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 8486340039101441851438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353681) (lf 999900281741705228) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 792718200839471130) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127759) (lf 918829990421299246) (lf 1812127759) (lf 1812127759)) (node (lf 1126004372998078618) (lf 8486421110491804434490) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287348761) (lf 6493992582353198022670) (lf 53332287348761) (lf 53332287348761)) (node (lf 2040055) (lf 7969849211738563002400) (lf 2040055) (lf 2040055)))) (node (node (node (lf 57349) (lf 3195149) (lf 990888681219260464) (lf 57349)) (node (lf 3154485291) (lf 1080976068271767559) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 140754333827084) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961617) (lf 999900282278576148) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11745239183) (lf 3342661) (lf 999907981678657598) (lf 11745239183)) (node (lf 131403384938639) (lf 8043591158634331406380) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415695) (lf 6051171644292049518604) (lf 14027415695) (lf 14027415695)) (node (lf 909421) (lf 1153022669743390742) (lf 909421) (lf 909421))) (node (node (lf 3825410069) (lf 3219847) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 9150566940944269787182) (lf 12416508055) (lf 12416508055)) (node (lf 14698569875) (lf 999920072951300108) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 999903581216161818) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1843361) (lf 1144009971790233646) (lf 1843361) (lf 1843361)) (node (lf 17114325179) (lf 8855446063959214129210) (lf 17114325179) (lf 17114325179)) (node (lf 16711950553) (lf 7674674275065304383502) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185305) (lf 8560226086891635212320) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1253511) (lf 3490079) (lf 1153042462697816112) (lf 1253511)) (node (lf 26941055131661) (lf 1117010364392734806) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1130500274231050272) (lf 1663051) (lf 1663051)) (node (lf 15906709701) (lf 999920073488171028) (lf 15906709701) (lf 15906709701))) (node (node (lf 11879456911) (lf 3473751) (lf 1153030369411907652) (lf 11879456911)) (node (lf 11879702701) (lf 8265060173910305767468) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074081079438) (lf 999881590043754508) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958091) (lf 7674728322658879438870) (lf 1958091) (lf 1958091))) (node (node (lf 1269787) (lf 112159246352389) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 9150422829054728552500) (lf 1515577) (lf 1515577)) (node (lf 120960776175764) (lf 7305586271203111387150) (lf 120960776175764) (lf 120960776175764)) (node (lf 9445818463007429755056) (lf 8117306070738196004896) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11342749859) (lf 1008905279020367879) (lf 11342749859) (lf 11342749859)) (node (lf 17248493729) (lf 8486484170782192386124) (lf 17248493729) (lf 17248493729)) (node (lf 9224371956933029675162) (lf 1153025967741452302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 208914457788476) (lf 828752495416639524) (lf 208914457788476) (lf 208914457788476)))))) (node (node (node (node (node (lf 548869) (lf 210015244697662) (lf 122056797028388) (lf 548869)) (node (lf 11611218085) (lf 1080962875676033076) (lf 11611218085) (lf 11611218085)) (node (lf 140750240481440) (lf 9150593979034708475980) (lf 140750240481440) (lf 140750240481440)) (node (lf 53332555817037) (lf 7969930266636251168782) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1384581) (lf 3293473) (lf 1044936275599523896) (lf 1384581)) (node (lf 33538393350157) (lf 1008926172358901850) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679563) (lf 140754333990944) (lf 1679563) (lf 1679563)) (node (lf 15839592612) (lf 5903651740395191353366) (lf 15839592612) (lf 15839592612))) (node (node (lf 11879587985) (lf 3277145) (lf 140752388128836) (lf 11879587985)) (node (lf 11879686313) (lf 8043744281021662281772) (lf 11879686313) (lf 11879686313)) (node (lf 53331750395977) (lf 6493974566855176880140) (lf 53331750395977) (lf 53331750395977)) (node (lf 1126030764565676202) (lf 1153030366324899862) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 14698111123) (lf 810742499852582956) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 8486421107193269551156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12618104419557713788950) (lf 8559964868217642598414) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974947) (lf 8560036935707285307424) (lf 974947) (lf 974947)))) (node (node (node (lf 1204359) (lf 17249067257) (lf 999895885439959078) (lf 1204359)) (node (lf 127005338427555) (lf 981886982408585274) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758931139) (lf 8855473100950141190230) (lf 13758931139) (lf 13758931139)) (node (lf 140202833862875) (lf 7674521155976508391444) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 13624254603) (lf 3457327) (lf 1044957171689521208) (lf 13624254603)) (node (lf 1062944631225090188) (lf 1117015861816655968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132458639373) (lf 108858295500860) (lf 51132458639373) (lf 51132458639373)) (node (lf 1108016365787996358) (lf 7010483406417541988374) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 14161240211) (lf 3359079) (lf 999920078051573848) (lf 14161240211)) (node (lf 1532083) (lf 6862999539014284247086) (lf 1532083) (lf 1532083)) (node (lf 14027432081) (lf 1153012773467504652) (lf 14027432081) (lf 14027432081)) (node (lf 8523751535) (lf 7231844337501482516506) (lf 8523751535) (lf 8523751535))) (node (node (lf 990879889287708812) (lf 1035922479140667399) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638710399003) (lf 9150593965840568942644) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653068439) (lf 6789122473134578204686) (lf 135804653068439) (lf 135804653068439)) (node (lf 958517) (lf 8560118000500578123808) (lf 958517) (lf 958517)))) (node (node (node (lf 1351813) (lf 3449251) (lf 140752387883046) (lf 1351813)) (node (lf 11879653543) (lf 1144016568389681159) (lf 11879653543) (lf 11879653543)) (node (lf 14430036163) (lf 9150621011627589025888) (lf 14430036163) (lf 14430036163)) (node (lf 1585320401323032608) (lf 738671706776043540) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 13758472331) (lf 3506491) (lf 122059749982268) (lf 13758472331)) (node (lf 105015240155307) (lf 1144050653854679160) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793800333) (lf 140751447810128) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404873) (lf 792716001816215574) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10256777027746147745798) (lf 3359091) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 8043699246124900122670) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 8117423153333391573004) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913457) (lf 999900282681229338) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1288063580436119566) (lf 981880385338818606) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 4094124085) (lf 8265105217603160948794) (lf 4094124085) (lf 4094124085)) (node (lf 12691792317210438467608) (lf 999890386271125518) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023655) (lf 7674728328156437577760) (lf 2023655) (lf 2023655)))) (node (node (node (lf 204805) (lf 3162383) (lf 999903582692556848) (lf 204805)) (node (lf 11745468587) (lf 1144026464598868044) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 138003608666132) (lf 13490512069) (lf 13490512069)) (node (lf 141302345441489) (lf 140747420958740) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 2214731791) (lf 3293511) (lf 999913479236878398) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 9371756731943835041836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 999877191997177868) (lf 14966988943) (lf 14966988943)) (node (lf 909387) (lf 972859988790181910) (lf 909387) (lf 909387))) (node (node (lf 10268893333) (lf 3473789) (lf 10268893333) (lf 10268893333)) (node (lf 12013854871) (lf 8855473078959908634670) (lf 12013854871) (lf 12013854871)) (node (lf 14832787605) (lf 999880490666328078) (lf 14832787605) (lf 14832787605)) (node (lf 141303419347121) (lf 1153035864151556122) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013838499) (lf 918833285130780679) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 9371981919621785370682) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 936826793187835918) (lf 1794139) (lf 1794139)) (node (lf 1153058410315055288) (lf 999920074293477408) (lf 1153058410315055288) (lf 1153058410315055288))))) (node (node (node (node (lf 548871) (lf 141304358953151) (lf 999903581887250468) (lf 548871)) (node (lf 56628003282983) (lf 1144013269854748679) (lf 56628003282983) (lf 56628003282983)) (node (lf 4765294659) (lf 9150666036628746534988) (lf 4765294659) (lf 4765294659)) (node (lf 1567305453124927564) (lf 8117540248023215046670) (lf 1567305453124927564) (lf 1567305453124927564))) (node (node (lf 1646737) (lf 3260709) (lf 7674728341350577111096) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 1117012562409111557) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663171) (lf 138003608813606) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 7010456384819777716246) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3391835) (lf 1153040265150922822) (lf 1204243)) (node (lf 16174686377) (lf 8855419034664868462636) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418129) (lf 7674566187574735667212) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194605) (lf 8117540252421261557782) (lf 7584194605) (lf 7584194605))) (node (node (lf 981886983751221386) (lf 837764092583575559) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 8043744285419708792884) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 6789095451536813932558) (lf 119311441748119) (lf 119311441748119)) (node (lf 811059) (lf 7010555469509138186272) (lf 811059) (lf 811059)))) (node (node (node (lf 1335435) (lf 141303956250849) (lf 8560118003799113007142) (lf 1335435)) (node (lf 1384489) (lf 1008908580172857402) (lf 1384489) (lf 1384489)) (node (lf 1679557) (lf 9372062999808240975958) (lf 1679557) (lf 1679557)) (node (lf 14967070935) (lf 999883789603913748) (lf 14967070935) (lf 14967070935))) (node (node (lf 11476885643) (lf 3309873) (lf 891817184522125372) (lf 11476885643)) (node (lf 26941189349391) (lf 1144037459715145824) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939107644646129676) (lf 14898978876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 7969714098252183502870) (lf 1908841) (lf 1908841))) (node (node (lf 10182836929063844724740) (lf 3309929) (lf 140752388325468) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 8855247898978539700270) (lf 12550824083) (lf 12550824083)) (node (lf 15101206673) (lf 7674638245168773726220) (lf 15101206673) (lf 15101206673)) (node (lf 8523735087) (lf 8117288053041151606810) (lf 8523735087) (lf 8523735087))) (node (node (lf 120957017686156) (lf 1080958477629521964) (lf 120957017686156) (lf 120957017686156)) (node (lf 11584825526706189451290) (lf 9371981916323250487348) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076798002144061571222) (lf 7305631307199385174030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 936836688792485920) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 188423) (lf 3178761) (lf 8560118009296671146032) (lf 188423)) (node (lf 12416524453) (lf 981896877879017548) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 9372063005305799114848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490653) (lf 999890386673778708) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 13758734477) (lf 3350935) (lf 140751984590908) (lf 13758734477)) (node (lf 131403519221927) (lf 8486285994806401679404) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 138003609256028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145161) (lf 1153018271696814102) (lf 16175145161) (lf 16175145161))) (node (node (lf 963853893275631750) (lf 3252619) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101167217803412) (lf 8043744282121173909550) (lf 101167217803412) (lf 101167217803412)) (node (lf 1794259) (lf 999906878811570188) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510795824) (lf 972862187813437466) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6509830169) (lf 1035923580867362862) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 9371909862027747311674) (lf 1564735) (lf 1564735)) (node (lf 14564384969) (lf 7010555459613533536270) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466164312) (lf 7674737335355692335136) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598033) (lf 3277077) (lf 7969930285327948841008) (lf 598033)) (node (lf 11745452195) (lf 1008923973335646294) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 138003608682518) (lf 14027399365) (lf 14027399365)) (node (lf 8302034753247350751392) (lf 999906879348441108) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 3288473613) (lf 3211601) (lf 8560262132181328658494) (lf 3288473613)) (node (lf 62125695688745) (lf 8264979109117012951084) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966939791) (lf 999880490532110348) (lf 14966939791) (lf 14966939791)) (node (lf 614443) (lf 140747555176470) (lf 614443) (lf 614443))) (node (node (lf 10805780629) (lf 3383707) (lf 10805780629) (lf 10805780629)) (node (lf 16577257623) (lf 9372062977818008420398) (lf 16577257623) (lf 16577257623)) (node (lf 14564237461) (lf 6051207674188580175886) (lf 14564237461) (lf 14564237461)) (node (lf 132506789224625) (lf 1153042461221421082) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 801734203301724323) (lf 963869285364187188) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819308705) (lf 8043744298613848326220) (lf 12819308705) (lf 12819308705)) (node (lf 1558296054712582170) (lf 1044913185855340558) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 2056411) (lf 1153049058693939232) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 286739) (lf 140203773386943) (lf 999907979933827108) (lf 286739)) (node (lf 10847144904496058220550) (lf 918836587625283642) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161633475) (lf 8486484176279750525014) (lf 14161633475) (lf 14161633475)) (node (lf 1810651) (lf 999920073085517838) (lf 1810651) (lf 1810651))) (node (node (lf 7379454317793767374980) (lf 3211559) (lf 8117504242315940200504) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1144034160575987717) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 122057602654256) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 7969687076654419230742) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10134659219) (lf 3539291) (lf 140752388145222) (lf 10134659219)) (node (lf 3959857203) (lf 8855446056262632734764) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 1153009474932572172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1974509) (lf 1153042460952985622) (lf 1974509) (lf 1974509))) (node (node (lf 10403094669) (lf 963864884028997637) (lf 10403094669) (lf 10403094669)) (node (lf 2039993) (lf 9371909858729212428340) (lf 2039993) (lf 2039993)) (node (lf 135804250415303) (lf 7305604285601620901902) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 8117360113933724549152) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597603) (lf 1157564758855909600) (lf 999903582021468198) (lf 1597603)) (node (lf 7046766631) (lf 1035930177937129530) (lf 7046766631) (lf 7046766631)) (node (lf 12027664485213765386246) (lf 9371954915616207143002) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1144037465621479638) (lf 6789122476433113088020) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 42334217707533) (lf 3178809) (lf 122058541875260) (lf 42334217707533)) (node (lf 34637770711055) (lf 1144040758115811430) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 17181925436) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960348811304) (lf 1153009475603660822) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12147925139) (lf 3441003) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286613) (lf 7896044228741662457902) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353741) (lf 7231952416195958210572) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194287) (lf 1153011674895384602) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214780943) (lf 1144008871808172039) (lf 2214780943) (lf 2214780943)) (node (lf 105015911211163) (lf 7896125300132025040954) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 999887087736193038) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 1044923081459990560) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1237127) (lf 3293449) (lf 891809487940714544) (lf 1237127)) (node (lf 15637881001) (lf 1008918475777507404) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 16845135932) (lf 5973286983) (lf 5973286983)) (node (lf 141302345490641) (lf 999895884231999508) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 3154239499) (lf 3227973) (lf 17181687868) (lf 3154239499)) (node (lf 96218744414351) (lf 6862999537914772619308) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 17181925598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803273) (lf 8117396137233185439766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3825410071) (lf 3449251) (lf 3825410071) (lf 3825410071)) (node (lf 12819308711) (lf 8265123225404600696878) (lf 12819308711) (lf 12819308711)) (node (lf 14430134467) (lf 1153035863212032012) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 7674701303260138422298) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15100813465) (lf 1116988374025961518) (lf 15100813465) (lf 15100813465)) (node (lf 8523341871) (lf 9150566947541339553850) (lf 8523341871) (lf 8523341871)) (node (lf 136903762043081) (lf 1153018271159943182) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956299993) (lf 7969930276531855818784) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 79791760605869320014184452) (lf 3211543) (lf 8117540266714912718896) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1080981565829988359) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 140754333941786) (lf 15638077641) (lf 15638077641)) (node (lf 843875) (lf 1153035863748902932) (lf 843875) (lf 843875))) (node (node (lf 5436219409) (lf 3359063) (lf 1044957172092174398) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 9371783753541599313964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040845455) (lf 7010438364923710062604) (lf 16040845455) (lf 16040845455)) (node (lf 1941707) (lf 999903580947726358) (lf 1941707) (lf 1941707))) (node (node (lf 14563942553) (lf 3506559) (lf 14563942553) (lf 14563942553)) (node (lf 1107986675349635222) (lf 8264979113515059462196) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 120960776290452) (lf 675618013457858574) (lf 120960776290452) (lf 120960776290452)) (node (lf 8892402629997261095088) (lf 6789140497428692369440) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10773096719422698307588) (lf 981883683873701940) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17248542881) (lf 9150548943038434689100) (lf 17248542881) (lf 17248542881)) (node (lf 122610245066907) (lf 8117423154432903200782) (lf 122610245066907) (lf 122610245066907)) (node (lf 208914994790492) (lf 7010555471708161441828) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1138821) (lf 9445881521099197104318) (lf 1153042461892509732) (lf 1138821)) (node (lf 11745435815) (lf 963872583899070522) (lf 11745435815) (lf 11745435815)) (node (lf 1459205866317692932) (lf 8486511197877514797142) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15101305037) (lf 1153049057485979662) (lf 15101305037) (lf 15101305037))) (node (node (lf 1812062219) (lf 3375405) (lf 999917876880801848) (lf 1812062219)) (node (lf 792728653582860428) (lf 1035951068658057312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 138003608961080) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805324288167) (lf 1153006177068728342) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403111059) (lf 3408225) (lf 1153040265822011472) (lf 10403111059)) (node (lf 1482931) (lf 9371981911925203976236) (lf 1482931) (lf 1482931)) (node (lf 101553901350691461164236816) (lf 7969732107153134878732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941677) (lf 6493974574551758274586) (lf 1941677) (lf 1941677))) (node (node (lf 14832378005) (lf 1008900880973791237) (lf 14832378005) (lf 14832378005)) (node (lf 16711622837) (lf 9150566944242804670516) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 8559982882616152113166) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 828750296393383968) (lf 1728691) (lf 1728691)))) (node (node (node (lf 303109) (lf 3260675) (lf 8117504232420335550502) (lf 303109)) (node (lf 3825606697) (lf 1116994971095728186) (lf 3825606697) (lf 3825606697)) (node (lf 12027736550504384708614) (lf 9150666044325327929434) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332555735073) (lf 999887088138846228) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9887797121270128132100) (lf 3309881) (lf 140750642249788) (lf 9887797121270128132100)) (node (lf 91277957943850287122169870) (lf 1144046255673950320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 140754334236734) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016103) (lf 1153011674626949142) (lf 16712016103) (lf 16712016103))) (node (node (lf 1482901) (lf 3408241) (lf 1482901) (lf 1482901)) (node (lf 93091568025198314593337364) (lf 8855274920576303972398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609772716176) (lf 1153022669072302092) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2089199) (lf 7010555466210603302938) (lf 2089199) (lf 2089199))) (node (node (lf 4228079639) (lf 918829990555516974) (lf 4228079639) (lf 4228079639)) (node (lf 1126004372998013082) (lf 8855355991966666555450) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426882121) (lf 738668408241160206) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783975) (lf 8117423164328507850784) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 139271) (lf 3244301) (lf 122057602334768) (lf 139271)) (node (lf 3959791659) (lf 1080976069815566412) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 78071969841166) (lf 7047028805) (lf 7047028805)) (node (lf 141302345474265) (lf 1153022669609173012) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11745222795) (lf 3162439) (lf 8560181067388035842110) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 8264952087519248678956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 6493893502061884063756) (lf 14966988999) (lf 14966988999)) (node (lf 893027) (lf 855766396733718550) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3375485) (lf 5972893717) (lf 5972893717)) (node (lf 16577405095) (lf 9371927869829187059758) (lf 16577405095) (lf 16577405095)) (node (lf 14832836819) (lf 1153042460281896972) (lf 14832836819) (lf 14832836819)) (node (lf 141303419347177) (lf 8560145018799807512602) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15100813465) (lf 1144009971319816199) (lf 15100813465) (lf 15100813465)) (node (lf 1564847) (lf 9150593969139103825978) (lf 1564847) (lf 1564847)) (node (lf 15101272217) (lf 999900281875922958) (lf 15101272217) (lf 15101272217)) (node (lf 141303956054201) (lf 1153035864554209312) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1384583) (lf 3178785) (lf 140752387964976) (lf 1384583)) (node (lf 33538124898341) (lf 1144031962022789206) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167996995) (lf 87967574491168) (lf 5167996995) (lf 5167996995)) (node (lf 15906709669) (lf 1153042460818767892) (lf 15906709669) (lf 15906709669))) (node (node (lf 14026940559) (lf 3490135) (lf 999913479639531588) (lf 14026940559)) (node (lf 132503030849709) (lf 8486421102795223040044) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159822) (lf 1153003977374351372) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958059) (lf 999906879482658838) (lf 1958059) (lf 1958059))) (node (node (lf 6107127827) (lf 117656804573189) (lf 6107127827) (lf 6107127827)) (node (lf 66524279119913) (lf 9371783757939645825076) (lf 66524279119913) (lf 66524279119913)) (node (lf 1761367) (lf 7674521152677973508110) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 999889287967440928) (lf 974965) (lf 974965))) (node (node (lf 99517413499043) (lf 1008905281637974068) (lf 99517413499043) (lf 99517413499043)) (node (lf 17248428193) (lf 8855419052257054507084) (lf 17248428193) (lf 17248428193)) (node (lf 9224371956933029609626) (lf 7674728318260832927758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711431637323710524) (lf 7010591500505180471332) (lf 1711431637323710524) (lf 1711431637323710524)))))) (node (node (node (node (node (lf 90119) (lf 210015244632126) (lf 140748494700580) (lf 90119)) (node (lf 12148121765) (lf 1116991672560844852) (lf 12148121765) (lf 12148121765)) (node (lf 1153025970560958624) (lf 9371954907919625748556) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 6510321755) (lf 8117504219226196017166) (lf 6510321755) (lf 6510321755))) (node (node (lf 1646725) (lf 3178789) (lf 140749836877880) (lf 1646725)) (node (lf 33538124849165) (lf 1035947770123173978) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 90166597746724) (lf 13758980291) (lf 13758980291)) (node (lf 129757942939812) (lf 6493947550754970746902) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 14027071633) (lf 3293529) (lf 1153049061109858372) (lf 14027071633)) (node (lf 11879686289) (lf 9150548925446248644652) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418185) (lf 720652910220017676) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 8117504223624242528278) (lf 1941613) (lf 1941613))) (node (node (lf 12550627467) (lf 810742494416699399) (lf 12550627467) (lf 12550627467)) (node (lf 1405189058262794264) (lf 8855355988668131672116) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12618104419557713690646) (lf 1153003977508569102) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 974931) (lf 1153012774809681952) (lf 974931) (lf 974931)))) (node (node (node (lf 1335431) (lf 141304358904033) (lf 8560081975002093977638) (lf 1335431)) (node (lf 15503515811) (lf 1008908577555300357) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 9150621006130030886998) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 7969669061156398088212) (lf 15101321431) (lf 15101321431))) (node (node (lf 10403045515) (lf 3211569) (lf 140752388030520) (lf 10403045515)) (node (lf 1062946280693858444) (lf 1117015861950873696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 114355853721660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1108016365787996326) (lf 7231844335302459260950) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 1153042465382170712) (lf 7748434236364146507923)) (node (lf 1466531) (lf 7527082325669036064814) (lf 1466531) (lf 1466531)) (node (lf 15101206729) (lf 792710504258076684) (lf 15101206729) (lf 15101206729)) (node (lf 7584210991) (lf 7305631313796454940698) (lf 7584210991) (lf 7584210991))) (node (node (lf 120957017735316) (lf 1035922481355735084) (lf 120957017735316) (lf 120957017735316)) (node (lf 11584834534455804051498) (lf 9371954894725486215220) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 135804116066455) (lf 720654009731645454) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1153022670414479392) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1613957) (lf 3482023) (lf 1153049059096592422) (lf 1613957)) (node (lf 12416524455) (lf 1144016568994218042) (lf 12416524455) (lf 12416524455)) (node (lf 15503777987) (lf 9371981940512506298464) (lf 15503777987) (lf 15503777987)) (node (lf 1585320401054597152) (lf 7010501419716539875348) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112711552835723) (lf 3522875) (lf 140751447654460) (lf 112711552835723)) (node (lf 97318524510351) (lf 6641611587432091074604) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 140754334384208) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404841) (lf 7010555464011580047382) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268893331) (lf 3391859) (lf 10268893331) (lf 10268893331)) (node (lf 101167217918116) (lf 8265060175009817395246) (lf 101167217918116) (lf 101167217918116)) (node (lf 6107586627) (lf 999903580276637708) (lf 6107586627) (lf 6107586627)) (node (lf 62129454063665) (lf 1153022670011826202) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1288063580436086798) (lf 1008901982968873006) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 4094124077) (lf 8486466146488078221370) (lf 4094124077) (lf 4094124077)) (node (lf 12691900403601495359512) (lf 1153012773601722382) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023639) (lf 8117450185926272122912) (lf 2023639) (lf 2023639)))) (node (node (node (lf 335877) (lf 3178773) (lf 1153025970023153712) (lf 335877)) (node (lf 11611234467) (lf 981902375437156438) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 140754333892628) (lf 14027399367) (lf 14027399367)) (node (lf 123709622460577) (lf 7969849205141493235732) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3288473615) (lf 3342663) (lf 1153035866567475262) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 7527109346167288709164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 1152999579327774732) (lf 16040730767) (lf 16040730767)) (node (lf 909355) (lf 990874387568099350) (lf 909355) (lf 909355))) (node (node (lf 10805780631) (lf 3506557) (lf 10805780631) (lf 10805780631)) (node (lf 12819161239) (lf 9371981913024715604014) (lf 12819161239) (lf 12819161239)) (node (lf 14161584277) (lf 1153002877996924942) (lf 14161584277) (lf 14161584277)) (node (lf 132507057660081) (lf 999917874867535898) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11476983971) (lf 918833289090400308) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 9150666026733141884986) (lf 140200551866543) (lf 140200551866543)) (node (lf 51133398212635) (lf 972855590743670798) (lf 51133398212635) (lf 51133398212635)) (node (lf 1121531562716496056) (lf 1153042461624074272) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 155659) (lf 141304358887647) (lf 1153025969217847332) (lf 155659)) (node (lf 56628003266595) (lf 1144013270459334708) (lf 56628003266595) (lf 56628003266595)) (node (lf 13356277955) (lf 9372026965513663807564) (lf 13356277955) (lf 13356277955)) (node (lf 15101305051) (lf 999917874062229518) (lf 15101305051) (lf 15101305051))) (node (node (lf 1384601) (lf 3309861) (lf 8117450199120411656248) (lf 1384601)) (node (lf 97318390292645) (lf 1117012563281772634) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794251) (lf 140754334040102) (lf 1794251) (lf 1794251)) (node (lf 57731273252903) (lf 7231817313704694988822) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 3440987) (lf 999920076843614278) (lf 1543675923)) (node (lf 16174686353) (lf 9150566939844758159404) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 8117288045344570212364) (lf 62128917192777) (lf 62128917192777)) (node (lf 893005) (lf 8560262110191096102934) (lf 893005) (lf 893005))) (node (node (lf 10805797013) (lf 918828890909671468) (lf 10805797013) (lf 10805797013)) (node (lf 16711622837) (lf 8265105214304626065460) (lf 16711622837) (lf 16711622837)) (node (lf 122610110881991) (lf 693632411967373326) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 7231916398394055458848) (lf 679987) (lf 679987)))) (node (node (node (lf 1597579) (lf 17249018097) (lf 1153022670817132582) (lf 1597579)) (node (lf 2751782949) (lf 1035930175722176517) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 8486511200076538052698) (lf 1630279) (lf 1630279)) (node (lf 140202699612375) (lf 1153006176934510612) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13624369291) (lf 3391797) (lf 936853181466918972) (lf 13624369291)) (node (lf 26941189316623) (lf 1080990363332509798) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 16846143548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642343) (lf 8117288050842128351254) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1243022086067363844) (lf 3342697) (lf 1153049062720471132) (lf 1243022086067363844)) (node (lf 1482805) (lf 9150395804158429397038) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 8117360102938608271372) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 999887088541499418) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214813719) (lf 1116987274514333740) (lf 2214813719) (lf 2214813719)) (node (lf 11584834533905444192282) (lf 9150666023434607001652) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076770979996205891734) (lf 7674566188674247294990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 972865486348320800) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 319495) (lf 3211529) (lf 1153022671488221232) (lf 319495)) (node (lf 15637749925) (lf 981896878013235276) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 9150666050922397696102) (lf 1646665) (lf 1646665)) (node (lf 123710025179345) (lf 1153012774004375572) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046280383705464964) (lf 3547567) (lf 122060555386940) (lf 7527046280383705464964)) (node (lf 105015240155279) (lf 8855220876281263800364) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 140752253116508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145129) (lf 828744798835245078) (lf 16175145129) (lf 16175145129))) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (node (lf 12819308723) (lf 8265105211006091182126) (lf 12819308723) (lf 12819308723)) (node (lf 1728707) (lf 8560172032700990390284) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 122056125939738) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6509830161) (lf 1080959577006932014) (lf 6509830161) (lf 6509830161)) (node (lf 4228341807) (lf 8265123232001670463546) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 7674638246268285353998) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164280) (lf 7969885240535582031904) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 335897) (lf 3293461) (lf 8117504237917893689392) (lf 335897)) (node (lf 12550791339) (lf 1035945570965700694) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 140754333909014) (lf 14564270277) (lf 14564270277)) (node (lf 9445746397716005191840) (lf 1153029266679037972) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 5435957261) (lf 3244369) (lf 1153040264614051902) (lf 5435957261)) (node (lf 62125695688721) (lf 8486340038001930223660) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040845511) (lf 1153002877862707212) (lf 16040845511) (lf 16040845511)) (node (lf 13355938164704931299370) (lf 7674701301061115166742) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12416393365) (lf 3408255) (lf 12416393365) (lf 12416393365)) (node (lf 855785096216887446) (lf 7527109350565335220276) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832672917) (lf 6124994650483552600078) (lf 14832672917) (lf 14832672917)) (node (lf 141303419117745) (lf 1044957169676255258) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1351717) (lf 981883680853491717) (lf 1351717) (lf 1351717)) (node (lf 17248542905) (lf 8265105227498765598796) (lf 17248542905) (lf 17248542905)) (node (lf 12765561280206010400794) (lf 140747018305550) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056379) (lf 1153012775078117412) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548883) (lf 9445881521099734106334) (lf 1153035864822644772) (lf 548883)) (node (lf 10847144907794660253702) (lf 963872580610506757) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 945866985711370435) (lf 8855419057754612645974) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 14832853197) (lf 1153042460416114702) (lf 14832853197) (lf 14832853197))) (node (node (lf 1138699) (lf 3260711) (lf 999913478834225208) (lf 1138699)) (node (lf 130304007577765) (lf 1144034161046044762) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 138003608895536) (lf 1679437) (lf 1679437)) (node (lf 131407277777095) (lf 8117261029244364079126) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403094675) (lf 3195229) (lf 1153049061244076102) (lf 10403094675)) (node (lf 3557187619) (lf 9150593961442522431532) (lf 3557187619) (lf 3557187619)) (node (lf 12396716465226405969936) (lf 738667308729532428) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177933) (lf 1044957169407819798) (lf 16175177933) (lf 16175177933))) (node (node (lf 14832328853) (lf 963864887183458348) (lf 14832328853) (lf 14832328853)) (node (lf 16711622825) (lf 8265123228703135580212) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 7674539167076483022862) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 999895885037305888) (lf 2023603) (lf 2023603)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 1153025969352065062) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1080966174076698682) (lf 3288670245) (lf 3288670245)) (node (lf 12027736542807803314182) (lf 8855473103149164445786) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843297) (lf 720657308266528788) (lf 1843297) (lf 1843297))) (node (node (lf 9887652990688889487364) (lf 3211577) (lf 1044939574134423612) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 1144040758250029158) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849485) (lf 122058542178366) (lf 121509793849485) (lf 121509793849485)) (node (lf 13282196222757367775272) (lf 738672806287671318) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12147957909) (lf 3457387) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 8043618181331607306286) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579089) (lf 7674674273965792755724) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718439) (lf 999890387076431898) (lf 17114718439) (lf 17114718439))) (node (node (lf 4228128791) (lf 1144008872412823596) (lf 4228128791) (lf 4228128791)) (node (lf 102816351084699) (lf 8043699252721969889338) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348809) (lf 8560009904213916385294) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 140748226265120) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1368199) (lf 3326217) (lf 936845484885508144) (lf 1368199)) (node (lf 8560118009301034123428) (lf 1035940073541779532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028807) (lf 76972458213388) (lf 7047028807) (lf 7047028807)) (node (lf 123710025113761) (lf 1153018271562596372) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9961448974183116652550) (lf 3260741) (lf 140753058463804) (lf 9961448974183116652550)) (node (lf 105015105904783) (lf 7527082324569524437036) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027415751) (lf 5534662810227242549260) (lf 14027415751) (lf 14027415751)) (node (lf 136905372803241) (lf 999900282412793878) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5972893719) (lf 3473785) (lf 5972893719) (lf 5972893719)) (node (lf 12819308695) (lf 8486484154289517969454) (lf 12819308695) (lf 12819308695)) (node (lf 14430134419) (lf 999917873928011788) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 7969849208440028119066) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1319057) (lf 1116988374160179246) (lf 1319057) (lf 1319057)) (node (lf 1564859) (lf 9371927876426256826426) (lf 1564859) (lf 1564859)) (node (lf 136903762043033) (lf 828740400788733966) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 8117504229121800667168) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1106053) (lf 3227927) (lf 1153040263674527792) (lf 1106053)) (node (lf 6862972516324592599178) (lf 1080981567373705302) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638143177) (lf 738678306463055904) (lf 15638143177) (lf 15638143177)) (node (lf 811075) (lf 999917874464882708) (lf 811075) (lf 811075))) (node (node (lf 9731956877) (lf 3408215) (lf 140752388079678) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 7896125292435443646508) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978771065159878) (lf 7231799293808627335180) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941675) (lf 8560145016600784257046) (lf 1941675) (lf 1941675))) (node (node (lf 14564139161) (lf 3539327) (lf 14564139161) (lf 14564139161)) (node (lf 1107989974287171734) (lf 8486340042399976734772) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 118761350267028) (lf 7010438366023221690382) (lf 118761350267028) (lf 118761350267028)) (node (lf 9445818464107209818288) (lf 738678303845810208) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10773132748219717271556) (lf 1008905279020367877) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12416589985) (lf 9371909871923351961676) (lf 12416589985) (lf 12416589985)) (node (lf 122610245001371) (lf 999903580410855438) (lf 122610245001371) (lf 122610245001371)) (node (lf 208914994790460) (lf 999895885305741348) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1204357) (lf 9408965512754617893054) (lf 140752387866660) (lf 1204357)) (node (lf 127005338443943) (lf 981886979388424197) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459208065340948484) (lf 8855446079352376918102) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1810637) (lf 5903633724897170210836) (lf 1810637) (lf 1810637))) (node (node (lf 9597722763) (lf 3457325) (lf 1153040264211398712) (lf 9597722763)) (node (lf 1062946280693907620) (lf 1080987063388209157) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132727140421) (lf 140754334187576) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608413863) (lf 6493974572352735019030) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3473761) (lf 999920077514702928) (lf 12013723795)) (node (lf 12550840499) (lf 9150666019036560490540) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 999889286625263628) (lf 14027432137) (lf 14027432137)) (node (lf 15906480301) (lf 6789122479731647971354) (lf 15906480301) (lf 15906480301))) (node (node (lf 14832377997) (lf 1008900883457245228) (lf 14832377997) (lf 14832377997)) (node (lf 16711622825) (lf 9371927873127721943092) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 1153006176531857422) (lf 118211661586583) (lf 118211661586583)) (node (lf 137455463973042) (lf 7010591498306157215776) (lf 137455463973042) (lf 137455463973042)))) (node (node (node (lf 565253) (lf 3293443) (lf 1153040263003439142) (lf 565253)) (node (lf 7046832169) (lf 1116994971229945914) (lf 7046832169) (lf 7046832169)) (node (lf 14430052551) (lf 9372026973210245202010) (lf 14430052551) (lf 14430052551)) (node (lf 53332287299617) (lf 8560009907512451268628) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797121270329483268) (lf 3326265) (lf 140750776483900) (lf 9887797121270329483268)) (node (lf 91277957943850287122137102) (lf 1144046255204073479) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960662733) (lf 138003609075782) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257865) (lf 999890386807996438) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237015) (lf 3441009) (lf 1237015) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 9150422825756193669166) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728595) (lf 855760899175579660) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 999895884634652698) (lf 17114718383) (lf 17114718383))) (node (node (lf 4228079631) (lf 963865986695086126) (lf 4228079631) (lf 4228079631)) (node (lf 1126002723126591642) (lf 9150503897146556252218) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526426882073) (lf 7010501416418004992014) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783959) (lf 999903581618815008) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204807) (lf 3260685) (lf 1044931877553012784) (lf 204807)) (node (lf 3154468899) (lf 1117004866700378188) (lf 3154468899) (lf 3154468899)) (node (lf 5973352521) (lf 138003608616974) (lf 5973352521) (lf 5973352521)) (node (lf 141302345474257) (lf 855765297222090772) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 783705509597364358) (lf 3211591) (lf 1153030369009254462) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 8486313016404165951532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 639588116927201292) (lf 16040730823) (lf 16040730823)) (node (lf 893003) (lf 882787994900594710) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 3391869) (lf 3825475609) (lf 3825475609)) (node (lf 16577405079) (lf 8855446057362144362542) (lf 16577405079) (lf 16577405079)) (node (lf 14564352197) (lf 140752387670028) (lf 14564352197) (lf 14564352197)) (node (lf 132507057856721) (lf 1153025968546758682) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2617548835) (lf 1144009971924451374) (lf 2617548835) (lf 2617548835)) (node (lf 2089151) (lf 9371954898024021098554) (lf 2089151) (lf 2089151)) (node (lf 16711885001) (lf 8560117990604973473806) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 999917875270189088) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646727) (lf 3211553) (lf 1153049059767681072) (lf 1646727)) (node (lf 24741897609229) (lf 1144031962157006934) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 882793494539173920) (lf 6107537483) (lf 6107537483)) (node (lf 15637979301) (lf 1044957169273602068) (lf 15637979301) (lf 15637979301))) (node (node (lf 10805715085) (lf 3178841) (lf 1153035866970128452) (lf 10805715085)) (node (lf 11879702697) (lf 8855355984270085161004) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065127054) (lf 999883789067042828) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056395) (lf 1153029266813255702) (lf 2056395) (lf 2056395))) (node (node (lf 6107127819) (lf 139647037456389) (lf 6107127819) (lf 6107127819)) (node (lf 66524279119897) (lf 7896125296833490157620) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106587207) (lf 7969669057857863204878) (lf 48934106587207) (lf 48934106587207)) (node (lf 958563) (lf 8560027928508030550048) (lf 958563) (lf 958563))) (node (node (lf 11611185315) (lf 1035926879268028468) (lf 11611185315) (lf 11611185315)) (node (lf 104465954111648) (lf 9150566957436944203852) (lf 104465954111648) (lf 104465954111648)) (node (lf 9224362949183415074970) (lf 999906878945787918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 8117396144929766834212) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p41030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a942258b92a3c3082c8f048a3965e0bac392820b0d5a0f5445151fb8e9647e64af8961127947de8a0893a91471c348f3874b114625b449d51f18e3e46ba8f7c47f124f25bc421890d12d6212c4ae86090fea1e042f448478f5e47c41e688a512e221144938846914b1c944014847a3e21ebc33a872504161a4c34a86ad085e47cc8eb91ed15c61c341e68725100625ac4b9884b108e24ec45291ef23eb0f6459751f38dea1a128f8c3250f5e1fbc10583b923c31c9412c826904de2b8c59782eb07aa47828f7d1d7041647b4571825b05d61d3415d850301a213ea8f6c71d235d476e8e9896aa3af475c121824923b547ae19291dea3d3255449351e784b60bac15c51e58dfa1be41dc5147a28e1bba8f1c5030e99478640491cd0571477e37e86f907ae0ee28ecc0cd0549475e8eb87391755475e8ec868d0e86475c0f086f1229d477639e8bb2a3b71bc434251d98e662eba8a7c685229e1a2a474c5e90956242c4b688e8a3af1d0450487390455475648591d392da25728e8c9431149473e13083d1058220248e6c8a5128625ca8e5c7bb072a1f9a8e4c38700ea22ec8e3c93910a54716194879f02420dca34cc0570d320b3411551c3808e029425a80cea38321a48dfc95b10fd046608d81190f3d019e0358067013602da8dec31f077146ee3e3814ca3730c741b951358f8a44d27e7c7970f3a16a22c5c58b0b221e7a7e6cfcd1f9e114c7ea4fcd88aa117c7e651b7808605bc04a51b58d421c128d9c3c722bd46c602b826504ce08aa169c2d3076a079c13b51af8fde09a438251ad82ee11dc8d451ab8e72121438251a980ae091c04a51a7847a0e02000c011000208e40f951a58bee1c128d1c4890e0916864ad88a68b3716842cd879ea3431da429e519f80b211ac04a519d9fda1d1c7ee519b87de0fac7cd51998fd61ef43cf519787de0fe47c6519587da0fdc1fd90669113256c444519387da0fdc828519187da0fec81b48dd92b223728c7c7eb0f6a462a8c6c8c1118a212c424895d122617ac2f687810dbe1ff28c5c73f07c220621d0c39f074202528c4c475012945a62a6860f0fda188c8b4518792da23028c2c3270722086c1b85183843a0bfc1725181876219028bec96d12354546421896ea26f44dc30050aba15634fc25090aea27f1fbc8a84c51891e17f2612c7c70f3d30262a687ed091217fa5d4c13d034d0f061ce834884070f04627820318a12c6e23787e0918706041d743b1a282246a101c3b117c20f4c89f884b12ba30944b788431186080c3c187a5175245f48af83a7230205ec12e86030c1604f40d58b1b019a30228bec13d22f946063fd917f8dc20e9a8bec3c71636081c8b7c39d0699080e5588aaf04061fe43fa83c7078a1c1c3878b1b17523024066839d040e0a941a3834d0d16099c1358119186f109401b420395622abc30186070c1630dc604848922de0f1c1e28b1b17521c7c066839d027a134c0d6834d0852075c0e982030129309640288070efa1ec436d8c250fea180c3038c3722f31fb42a9862d22d3123c2fc513f87a623044b58805100e1e243d886e7184a0ebc0bd8181186e2d963f685530c5a123c30043b1a2d245e41d8895d109625ac403872d07c62d921d8d179076244fa8b3c20722cb10b4345513fa27e459c0bd917d0efa1e04402896f0316210c61b890d0bd544fe3f783bf0e0609a458d913f0c06181c8b28c36a2fb05ec8b387f50db61b7c403896f0316210c61b890d0bd90ec618f83b307622ea43d2917b163645f43fa87070e1e302406682a307e2187c0d4517d8fde180c303860b186e3024244913aa2f71e94388917aa2f3456c137826916ca2c6c3968711100e25ac425895d22f20c7c5d487a522f70f243fb51798fde0eec8b3913ea2ef0c941dc51678c0e459a8b4c7ef22d145be3fc87f70c06182c383871118122c6c066842d0912134a8afd16f109625748af88c3108645d64b78805100e1df436d87f6a2bf0ea43c1915ea2e725bc8b8c961118545be460896b075245b63c48804a2d70c541d35169879a0f545b2832504de0ee28b3c18b186d45962a685fea2c70e2c1a443c198a21ea43d083c10c06181c3058c3718121fb4244854d0bfe05ec0c58be107a620144b5896f1096210c48d895d1186457c1e383c516362ea438f80cd027a13442ba81ad0a0616d48b0c1cb0c8d457e1d586e10fed0f0662887a907822574425896b1002201439683cd07a62d945f0915d84de456e19291598fde0ee21e0c7a10f921fd43fc87070e1e1c446048b1b07822f841e28ba9019a081c15386850d160c148a7c4710db10f063f783c104d230dc244818b0c2e44ea1e0c7a118a21ea48a786070782455e485890d1096210c4ae896f22ab1fd48a9c6db10010f063f783c112d6212c4ae87f50dbe1c442f68b1b02f6454613483bc87831fbc40083250dca1cb42f68b6502f609bc1e0514f98a20f343d4880512de210c461890d0c0e453c5b2914d07ae2f828a6c18104c245342f5514f98a21ea41e6880512de210c48688c307b22f840c085ed0bd61bb48a6c78f075d452e1348325077d4526377896f228f258449951458f421c3c3fb514383020eaa8a0c96d12d544fe38887f50f4a1e845d48c4f073a44f609e8348a27717fc3ce83bea27317fc89bc5590ab600da89ac73b04521aaa899c7c1103d) (q (ReplayFast.packedGroup 6 0x1fdc3be8783074e231c38a88cf175e25dc452484384ba0f1c460896b10862ecc1e9916d074d210e20a86f30de21f041ef8818882b10545d9857316f6488c5ce8843175e1c5c38c8b8915c60f1c12e860924a225744b688c107a6450a421c41517661c942b98b7b10860f4c40348439086488c5ce870723dd488e92c8415176615cc5bd86f50de649449118ae30e322ebc41a872524c22e4c2a986210c2217e2933c44b0d49488e20a8bb30ae62dec92c925112ba25b41e3825d24460f4c932c96b1182200c931c789074d488e4b5841517661ca45d5872d165e488c2b98b7b07a62012930c95d12da25ac20a8bb324bf1ec440052598a9a1bd430186f30bf2188c5d29259175e1c5c92ec60b1711496620a92578e8620d220ac415173a18c420a8b9d0dea1bcc2a686150bf149568c3895ca2ef1d2c17482de882b10545bd917724a225744b6890b1182495457183c704ba495c92c86331726060492dc5410bd5496637986f12265495e1e69142a4ab10545bd917724a225744b6890b0e3e2e24929c47f2495494638387fb078e493e38e8ae2a49b15042f4524b830217b28bbc82b0c0e2e9220ac6f7082a20443799176a493258448e5227831648e2911c7b124522e4a90bc7af0e522002903c48f0e0947f690f91fca3eb0cac61b857092671d0438245738ae62cbc13787ef22ee15cc8fa45b1885a134a2b9d2210ae616c244ec52309f515ce2b9922102f6212e1ea872d243e201a2b9c5730c12210e38d8b888ae70f549109223174a18245c485210ae605ec39687ef100e25ac4b7884b1086227449d890d1266489c5d79249019a2b8c12d8711240e11ec90b5207a40e17c2924c6091712180c92352278c122e243019227248f10b426a52278e1202cc0668ae304b60bac3a5828b0d5a07bc34245738c0648849138a09140e1bdc381827304ea488c3048ba5171248640c180370846134c26581950c9e15ca922c4850995490e2388094a3af12242a686130bfd44e63f79139077e44ec195832d23ad49068e38074a2731fbc381827304ea44e291fc8811173253445c523d849e1b62913c3d7082a489a483c907117b246445e523b8a82161291bc5cb0cdd48be392884487731e5c1dc51dd8e4a20028aec7350eed24de49b86eea2971c6465bc48f242d314639a82de908f1fbc3ce832b065a211c3004415882a2e740c58415173a47743078415173a1fbc62845e79086257a20ac41502f61fbc8a585e6924f11fc38789268bcf47742f38b890c12186c1eb915d21e1179e20a817b23ba282430e85e70de21bd40ed92390352148427e80c50196037a64ac84b12ba1fda2f3d1dd0c3a2b8c20a817b0bce20cc5d79239165e0bac8ae907907e643c22f3c4150bce48bc5d9923702f647743888833175e48e459782eb04b64574403896f108624cc3778cb707e6325291cc7ef04de0f641de52378fde1c843968b2f090a48d61378704a45f20ac8ee48a3885a132a20ad1dd105620cc5d98baf0e121c9442286030829211690f922f23f910568ee8833175e20ac5d9841503961fbc5048a070c122e2491a884515c609a406682a3035a0fcc183830502720ee404a879d0bb210a42b84845a3ba20ac5d98833175e1c9438484150396228c1378b2f05d64574403896b108a212c336893b23c5228e8ee882b176620cc5d787250fde228c8ee8609171210540e5884524671484336484592e2211447c896f1086243420a81cb23ba20ac5d98833175e182491a8b89141216d42e5866524662e4c06280cb0f6215042c185f1085e11ec27b84f90e82037a91acb890e4a477437886f50a4213dc336842f0b6a172c5c992158f6215042c18801242a23e2919c1ad0ada135220ad1dd10561052918c79d0ae9212638f8848882b10545d94849819a0a8a20ad1dd10662ebc392841503b63e0c8ae8fbf100e0f641f98975165e3e5c42482af10f60712917c90b1002212c3be922d92ba1fd2915c96d121547f62f685eb0dca47f2914c44b2269489e8ae90f6a3bb47748ae83d721ed4896398881ca4430f5c8ef515d879a45728eec3d723ba477e3f78325077547760bd8ba52446062c5ce921f23be4884390880723b9487e4b5896f1096210c4ae890d243d48868ef8ba52446488487881991a8e42d43f78a07064a44cc1dc883504d209cc5718285050e4194806830d0411477e5d2922324424572490c849124145763f7915d165e0f545d9832523be44ca911c6070b6148861e6817b07b62ecc1ec8b2f0e5a201c4b5896f1096210c4ae890d03162e7490fc5ed243b17ac36f87810fe9486e1bd82e907fd48263889209100148662a78551006d16c60c58b9c8b5716c43ca85aaa42f1ccc382521592aa25c2909c491091a00da908c7f523b6483e3d7872910051a5633a8694a41b1ce422587c30d55482e2e5866ca413476c3fd51f38492090c8f95149a2922002903c78b0ddd24c642589310ddd244e4248912a40b177404a520192c224328ebc495108f124c01b4415908e078450382430412475c8f682691412480420a52038916121c01b52018fde12442468037065a0f641dc5151a2a2243220ac7ef04561f1419283bf0f3e02bc20a8125006d47fe8f48970a3fb1e1c40051e192ca23ae4a188ea9147201c1e69176908f0f5c4238bab23ae456c134826f15c6228c8f087a70f62) (ReplayFast.packedGroup 6 0x6d47e9529b84a61b62942c7b523dd466e069919a89f31bec27c5259a14e1f2c89451f5881e11328f7c73d102d479e159892ea3b3057c8e451cf8282050c8cdc8371081465e19691f4a29b014494d513b80724ae289bc3cf22993df612e92f892db014c978496180464a124adcea724b125663f6913687731fac1dc49558e1247ba4a9c72d239d25363f7913a929719d497149458fda3df24a1c6752539250638c92bc92730c9495a49378e4e479a49ac71f23b124961fd919692470fb48cd46918cea1a420fac03d03e907de01e81f683e700f40f9441f807e107a20dc03f0835107601f841c817700e405d40bd807202f205bc039016d02e601c80b8817f00e405f4145809a0512096c03b0259035e02580d68427013c1094215809e0852108c04f042108660278218825f00ec0974421807e10820fcc03d03f1085e0278216825700ec095443780a210da21cc051087110d60288434887b014421e443b80a210ea349c6750d2521564b6885491eb25b449248f192da23d241ec9391079235e49c88d6912f24e444b488d9272223242fc93910bd22ae49c88aa91c724e447848e19272238a41dc94d107523564a688d490ef253443b486b929a21aa467c94d11c122ce46788b29143233c45048fd924623f243dc92310f524be4a18936925b250c4a048db92aa254a458c9551161233646688da923323344974909919a2422479c8cd11e5239e46688e6922f246449648cb9232232a456c9191159226648c8898911f2464447483992b620e2469c95b122d224e4ad88d2906f256441b485792b2224a3c8c94b0f2121564a287908ddf24d4377407590ae01d2427c85500e9213642780749083213403a401b9082006a41ec83d003520fe41f801a907720ec00d48399072006a463c8c7119e25dc401490d87a606041d4878f07561bb43c486e7100625bc4b0890d0be1460e1ee918286171c6418552b38fd64aca96ac52325a94b3e38b92cea58b1c5c96252258fd648928ddc05523751a661228698a37b1fbc8de42d3815a0b4a8c5c7eb231508ae02b822a889b0164226481b8fd6206a40cc7eb103120763f5881c902f1fac40b481f8fd6207a899c7eb226517f63f685fc8bf71fb42fd46018fda18022fcc7ed0bf117fe3f685fe829b01540a640df80a6037a067c041019d0826022820887771fbc1dd43bd8fde0ef21dfc7ef077d475e3f691d6a54b1c5495242a18e320a828c7c825231d4be61e38181231a450a97bc8bd070d4bd614282811a414bce1ea8808906f20dc00d529b88a64a6a978c0df015202ae05587049e733ce47c381b11b8d4bbe70e81b11ee54bb622684130f3d4bae13a82730f3e4ba62aa8557006d4b9e7db90c70c7e4332972c1ad034e028406752e38e521a4a970c05300ae0b8296fc2290d854b7636587e0a5b701642d548098e561ebc404430b861649ca58dcb1b0d054b663dc85cf0fc94a16017849125094b5e2a58576a5ab1ccc969c48509f93df62a6879e872f1eec36b83970fc53c967be8e3d066e3e8a753c05500ae0de26d5cdab1d4e06ec79252d19e5a3abc0dd8db2a59f1ccc2918776a59b177c3f052738e6649ca924c26107a24b324afd24912bd4b3639691d2a597056c8e452c78086011c963489f9286227a964d0071cca0cdc84352c78bb615ea962c041008e14d426a516b84c245aa361c6c30f6e4aba961c2e905714996399852b0eed474e3fb91d324c94b060218041003e00740d681a3192b17cc0c648c1992a230295fc70309a54af618482a6a2df010c022916e8543010402282fd04ca0a8295dc45f251f4a3c03a52b980ea4a3c05f52b78e6a09bc1f182e6a56b0e541eb8370a5671cc440c52b18e6614ac3b852af8e5e1a9a956c043008e15dc2bc85b50c061902955c54d0c2a15e2954c73506061dca953c3950f761f8a952c6cb0d054a8e302924aa543173c2d4529f8bb615da94ec7290d2121464a6885100e94a6e28d926fa4de01d2481c94d1206172294cc169012921ce4ac8872928f25844a38790940328d41e28a0090a7214c03a5297999632643cc87930e021be402a805300ae01646378c61191e0b8466085af055e16044e05295920221a64ad886890b71824603433d862a0cf22d0c85b0b420be2949c3c515d94a4657283c515e94a3e93e884ea51b240c4a6928b91020742944c6090c0e2952943c8b9115146fe8df885aa50b1134280453b8a7602524a4c95512921e42457c961115d4a0e4a6890290cb2564432527f8f5e1ca493f85aea5031ebc39484fb24ff10bc40491ff0d2149f64ad885aa4f705d40828094a4f30f1c1e28984a4ef041c04a52758bc21f92939c52f0eed214e429812b127221b28e3c075238e2412937d26f10a149c6481926f929a23ba445c94d111549b607e8094a4d705dc04a5269861e0c3404a52618e6a0b8a485c3ab121617c292cc37906e204740b4814ca4a3104c2078570a2fb0cb419592029217231c46789148c4b1fac3de8737103115ce322917d121510563128b7b0ae62ecc20a86f70de61bc41ed83b98772206247cc95511f1493e0bb82512447042404a516d919e231a4b5c2fb05bd24a617d82e28c4b18949274843928624a2312c6f50de6210c4b6895d12d62ecc928871b0c062e24304860b173a2e942a686250bf125ae1e9884312da257412e83c70e0e))) (q (ReplayFast.packedGroup 6 0x1c12a33c72d100536a60dd8da8a8c718ac3189462a8cb0c941b95463a4a630c430183db064a1f049cb8b0d0e2218cc8f28c17101e209461e87a10b721eb43fa896312ce23e446d89210fa21f34321837b0d5a072c1b88373027e514c2c3934d07fe10bc13982450d4a08aa9f4c60315122a2c31a93e9064a0f5c5cd939727d62c32a30c7a10ff1517e19283e50775517642f886ca8af4904a2b545b8e421c12a2cc7a910094efe1f393bea8af24142e354558f764fd2a29c325270151461148378a89f1c3c3fd544d823a0532a25c78728931b942f4544592ea259ca20c807100a1b6c3be87f4a87b10642da93e0a28709848a15415a7b647f2a00c7a928154f6e48a891322da25d4a20534d864a0f5c8ac52678e721f0c9335253a69a1794a0a944527b618d43019252a7b7180c31394010a822f2430c818127b5500630185eb0bd2060423f9400a4a7187c92991fd03022ef4493943ca4a72fa49298c0ea88f4bac8ac544587ae0c9430194450c4e18741dd817b27b551162f2832507ae1fbc30186350f8e3a9c8ac83bb02f647f455e92eaa82f0f5440254158bca4d3448a891322da259c4ba9417282a193431a943d03025104625861f181e4c5c3d29443a8562ec2a20c3d3100e20143738789075d50f65f48bdb242e080c2259135167a50e61ea9438a82b186ca0b891312ce180ca1e861f282a2f6c5f393c5177950fe1c59436a87b1794a138634a8770f148b554398e5a201aa1bc31d0691505e2f2832507ae505c32688350c6a1eec1ca83730b3a50d63dd9433864a1fbc3cf54178c36505aa18c3d728330e2c20154138f76504aa0bc5e50c6a244c4b383d7064a1f1c75387ef0c06509ca0c9416a85f0e54201542d8f82462aa07c7ab12914ffe193822aa69b4d34a10882527fe0604301861f281e244c4b39415a82a50ae1c5831d22795056a0a87f50ff21c3c1e28b8691870f3c13088c2a7ff2f9c3198bc926264ffaa14c3cf04c224548b688c2a84f0e5496c542584ca0a8aa11c26505c550863e0941f87be4f22a0ec1810759506e3e093c8a69b479419287c107ca3a9c3f58603104a5064a0b895d2456187c9a6940ea8330c943d287a1175e0e2c1a485650f3d505e3fa871122b209a41398275135248643cf51e587ca0c943e091e4a82b1e943d08baea7db1c3c9f65413872a1f92a08c2070695503e31993da903b1cf440e540da4261c12a05c7f523b62012a04c7c30f3d4e1639c9384a80f1ba42f453eb8f4a1c449f5481b8f6a206a9d4c73f2751501638887f4a80716e43e854018c3a2ef29ffc61f17794ff64129284a7f71edc35553d987b24f629fcc2fb08094fde3da93f4a67b1c3c99e53f5873a1f929f9d15723f94fc618f83bea7df081c34253ed8e222bfa9f5c3c90ff94fa63f787b9073a0c7c9758349032e0efa9f3c31f07754f9690f8804a7c71bb42f653e1827a15da9efc27507794f7635686a6a7b717b42f5847f0a822fca9ecc26f23794f5e3d287f8a7ab033438f93d384ca0bec15153d1835e06cc77853cf92ce45ea9e6c85512b94f2e3c5892ea7931cf440c53c783ae02529e2c7a1262d4f0e38182a2a78346341d451e5a3ca20629dfc73f04de0ee29dec13d0ae94eee2118570a77309cc8ac53b78a9a4eba9dac73d103d4a1e94382f8a767022429e53b1863e0d229d7c48f0bf14eb639e84fca75719ac3328fdea7530f8440f53a790d221329d2c20727471c7434553a189124dfa9cfc18b27294e7612e831507594e6e2bc817508de178a9ccc42706460c8401b9213031217fa9cbc26922b14e5624486170bfd4e4e18f879ea7231184120926fa4de145a9c7c7a90f424df29c6c273271709d490c53898fb604f42bd53878f86112c2a585cb0b514e1622584f6a7071af497c538187b24ce29bfc71f019a13429bed1570bd21b7c37287f523b620029bdc1b30c854de648e891b0bce45048aa537789121c6c21693330c9e132a9bac5b50f994dce2a68570a6e3476c3fb536f83ca08229b6c18b22714dae309854d26664be421684770bc605c42bc5369a612259a9b3c1af0b0930de09e8321186e15e29b2c7f724aa0ea29b1c7370f7a11a423b86a4a6c3152c2b8535f835e3be29aec9670fe94d6e08e91baa6b348042f453578836233403a535592da13ea9a9c8f5129d4d4630f84caa69f3f8c7e985811d692c6e3688b1aa69b05ec1dd494787a60c54401894712dd1e464898790a697029c06f53498bbe1f929a3c5e712a14d16456884ea6874cf42f648c787a6231c4864fe19fc23c3c0db90eca6833fb47f187cb1f4d4cfe42788ad05ed496692c9130a67b47543fe533b8c3a19ca99cc26f22b14cde247854d0c2a17e299ac2410466252a999c54d0c264cc62168570a65f0514996c87310814cae30c842d0a96172c2b853298a42121438d861911454c9e38d88a2a64b0c0417f8094a647181423f924ca643184c98fc54d0bf14c763029304a6370f8498cc73f10394c5e30593158e1e1fd297cc71b25f14c4e3d093118e1e1824983930fa3aa1fd2986c5b922514c2e2c785e2a613248432053078a821824982c47f0bd14c0e39e862b102d4c066dc81b71b0d4bfe3df863323dd4bf6183830501294bee23f85eca5f310b434152f1909e22b417c52e38e1e182c90852bd8aa617e295cc5b90f994ad613083aea53b) (q (ReplayFast.packedGroup 6 0x213c44c8214ab97044494ac15d02564a542e255c98b3a04840a655c7891e17faae2c22b005a037aae1c22f03be07daae0c255049a1a12adfc54b0b9e15da002c8e12482001421a518982124622adec03f08b64902addc68f188556e646e8436ab6f128407780beab6b0cd40ad812cab670ce4a3a55b190da04aaad7c0f72b5b027c06f55ab808a010415255a9a4821f2c45d8388ab4f03acad2c09b016d568ead1884ca9632144426885d10d252c2ad1c869025d568646b8878922f245c427559fa4fa02daacec075119a1082acdc46d020612f429e54d5820653529a2d34505e95666122822aab2b06240c28036ab271c943d48802917f013445f8d86a38f471c2e24907870e241c2e3558d8de21bdc17148bf98c2013c6e380511c065654351869f2b1a22fc7098365044252e4ac948bf809e371c1ad8de100a2380caca869f1c3a1a3402f806300c21f2c35b8919117e0e1aacbc3331bdd5656ac6804f1b8e0144701805518c20db41b285a700a2380c8fa804f1b8e3184976809308d6564e34495892b231c74341558f866e359aac6c04f1b8e01447018c612b1a0d942d3558d809e371c0288e0318c25634ac9816902d6563c6f08e130d3e1f2c70e558d865e002402f9593027656346b395911201564e0278dc718c20d9c1b6835b238a0532ac6c05f00c6059c0b58db91c2656342e445a78b3e169c3cf559190d204b2ac7c091089a104ca55c36d295556360288e030c7e382c26e8e1aab1746eca55558983c208222c1c5410b05561e19287c506e54ee619593b8ab0b1a2c1278682ab071c6c212868aab031c7c15255638f6a558aabfc10702121012abecd41200a0a0c82e557b88061dbc1ff51398316185c89c557981f24d2aabbc7670eb61c12423c79d108d2566381827304ea2562abac5410be155ce1848772aae3152c3cf556f8f6215043bd533da60e182499e556da6e220023bdc60726f91de63bd86f10ef155ae38b85350ee155a60e08da6aacf059c0a65565a3aa17baab1c3db2ac3209440c555f8f5a181c2dc93478fea4d1c3e6555d8d221f3421785b50b51207e317881e91eb23d44ae555b92ca24b43a448478c021254423528b90a24a2aaacc5032aaf1ab43a4555592e2236c3e65553a282485aa4ac26704d65252aa8c207068d229e07682f5016e49f4453554f90061b9c1d3554d8f9e236c49f554b8d761cbc3b855498d7a1f9aaa3c7eb0f82551618e879eaa871c9438585090e91550612e83a6aa7f1ab4174874aaa7b1f143cf538b8f3a540c9c583beaa77148492251678e3e459aa9cc2070e3a0a7aa40d48112e154de30f842d25f215ec2bc84772a6b152c2f15533827a15e2a98c72512aa2002a97c32302620d22a96c71b0996134c34181030da61b4404a552b8a9a18549de5529827a0d32a93c6ad125a1d2aa92c5712a471e543f355218f760e3c8dc551f8f4a0f143fb551da3ee2002a8dc18b23ad5466347912eaa2f14243058640aa2b30dc1a451618a064582a89c42d0af14fbe38e93ee9887080c6215511823e0484a87c7d70f3d543619b81f2aa1746ac22655098242047c3cf55078e760b7aa82c02d01f2088c06f54af82d652ba26ac10f0259133626a86f5099912de26484b70e09540e1958273077d5406096838129ff22f443754fd88a2103409594cd083553ee0ff94f98e3a1a12a7bc0f311de1452a7ac007017153ce34782130876239c44d54f18d36165422654ef81d600e4026810f10a553b637b870309a153ae23a853d0ebe1d4c38254e980e601bc035928da51a171227fc715298d13e627c84fe9e0701440268f02a9cf1cdc40f54e58c7e44a2a71c41b29c3233443154df8db2537604785e2a9b7117489d54d9821214f2a6bc0890bc55356260853ca9a7533409553a18c2e4e82990c48926414b4e39e92d2a9a31e542ba54cf8de21bec26854cd919a21c2a65c1750bc553263a39130a98f1f7c36c548d8e125232a62c45710a1530e3e2873b04521a9aa60c6f50e060a7aa5fc4b309861c121bbc239007a01340aa924086df0ddc3cb836ea97b05740878581028952ee2f187b70f3d52e62af879ea90b03dca4254b784f20822a5ac1230f3d52ce087812a90c301c4036807303e6223c4378861296304b400780b6a94701c40368011002a528aa57c5970299526ea4d81f2a95b0d7c1a9879ea9570d943cf54a9911e2182a53c88b294b217405b54a3816e5286a2e812aa93f0444095549d90d204aa443c21510ae221aa4dc88f10dd52660ef8214a92f033c38e870505261a12a4ac323006d524e04c80d6a923200ca47d173074d52368fd87f4a8d3484ca34548b8f760dc2a44c60727c9490e0239242a90f490403a887911ce051400b8434a90b027c0675483890a18749bf4e459ca639141418ceaa903236c3e745838f5a16e42c1547f81ce03947c8451981e603a46d145138a2601b428c547d8db61fd2a3dd2e90b5951e63d7920f23fe250a8fac46523e951de46d8970a8eb077c0f954738c3e15d2a38c80707621912929c61524a551ae38887faa8c71fbc1928c2486830a0c1a053e98e72089c3555253a8d619349299463187e20d49f4946fa8a625745ac9141287151b6096886910e951ae9299463187e180c192945324420f5c9cb8b590326100c58683d528620e543888b9b187a1e94a0054698e72) (ReplayFast.packedGroup 6 0x59f214ec4552d01051e14e86f7054d02ee72980bb1d8a59ecb3c81471f16059cad0835d021a009400f867f10a6414c0708095233e11d482a90572d1f53f4077968d893e349cb45c19f20b559ee649815d02b659b682c90492a2254242cc966cacf300cc028804f20aa408c0a5846b0d3e1132b32c05110a5051e05d8ec5004a007cb32967920ae11d40a38094acf35684729966381e605641ae810d2cc5599672981592b420d7408680e12cc7214c028804b2cca4152b0ecdcb0096214aad0c0bb1d8a047c09080331926113cb3190550cfe414c22d845920b2415c0b585972c32113429694ba8177568482a867f20a602ec22c961cac8b05d408396188177568482a867f20a611ac7298151009a00ec1ae802500625914b45808901c2214442e96792d0a3e2caf7810701f2349c82b8dcb017609e4b3d8208ad17007c8cf81752d133e2cb42d05d09e25982b22d5a120aa19fc7298151009a04fc1ae810d003e5a14b44919f02f2214cb22819f0af5591669380ef01c65912b44c151009a0d74086968781c2214ab42c151009a0d740868853003e03848cf81731f1603ccb41c0e52c895a062c0886711ba10d2ad0d5a12cc71144b3155a19ca60544026803b06ba568482c84770cfe414c206905d2d0201d4466841cad03009400f80e1012a05d47c5967f81e60394b199056acf311dc026835d021a05dc3ef96192cda03842be932eab435684b31c67f20a50d761ae90490466408cb318ec5192659e408b81191e760da40de9050ab431034a5e95a1083959f60ba95eeacf30d74b3c967b86460d22b3cc025003e00c4015921906ba4124120905f04723fcc11990232cc608b464982090cfa19fc2bc869d05460ca40cc8126acef00c4115953d865254f234ed1b10d3a59d6194879e9027204c82c56718b8e5274480566b8c7e5876b0e905686bb59c47f9822f20460d74b355673881a10d2b38d6631d8a01bc08680332cd61f141ae87bb0f8e408c11a905f2cda4164b3790550b02051443a889300e619fc829840d083959be235844cacdb05dc23b9631ac62178ab35cc93065215443cf5669ab220822b33c1bb2ccb41742788dcaacc7324cb31904906be5422b31cc930466408c1b69508ac8f591c7c556619b96597e0da81b11d8a047479d565d83223ceab2dc0ef094202e2b28c7cb2ca1596625180b8acaf128cb2ac09b0171594e3df863327695946b239048ac4b114c21a560f84aa0252409c8132c4a3cecb078ec5037a5922b27c6152c9b15342ff564b8946128482d856920a5592682883f520c1591e1fd9060ac8b415cb21c4e11b95583e40981752c56589440981752c1e349c0cf814d02424174ae38175029a047c0909631192618d43e0879eac1f589479d8e530222204c05981ab0ad2414c0ba963119260534a84960f06be11cc234904920ae41540ad9641894253f2b12c81302ea06440c9818f1a4e5894a268ec4ac4b394c82d8175009a043c0a8812b10da217cb12905701de128c05c80991b96014c07c905d09e2415422994fd10a6414c116963f808e11bc04a562582ea587c3e4810708e6394c0a8810f025621bc45e9625008e58fc6e58053012a0e841168387209158feb18810708e60544087812b10da217c0e0809901c6417482880b907ea125c29e84e32c771b2c38a8772ac4b394c0a8810f20b6414c25294fd20aa587626e905c90273e2cb12905d1026394c2b5856d0266574476281af036a3cec6e581952c3a139482b561da0a6416c69380eb0c7a1164a7bd61d2c5d204e7c5905d2c4a324c094881320b606b40d380a12bf63b1402681b5036e043c6e5905101ee13c406f84ed20aa13d427282d905ae415c81187050c7a114c079812b10d603dca7b8853092e08bc067829b1fe5204e7c5905d2c4a58c42b4861520a618d44098f3b2bf658ec7629057036a58ca409d05d192606bc0d98ec520a2204c0b5963daa120532b1dc1992bf6349c76284a1036a043ca7e8dcb2c7313c482a563786c658d61b5879eac4b324cb12563389ca372ab18d05d0ca24182b17c87f03a158b624f841aac5704540a6434f86b20d3c3cf5629849e467ab13c4e120a9587693e88932c3958960ac815f02a6394c8248ec52c471584a5656218a9a17eab0fc4730cce178ab0ec4a50836586e00980b8a98b0144a62561581da5852b0cc01f004a0252b0bc01d00460252b0ac15b047a0a1419a959f870e540445b800f2b3d584e0ad8335234e5846a7f812eac1f1eec3e394caac1b005c00784a529c602e2b05c4a501715826a8495d0ac0f1ee43db844cac0b01442069356a34311d432f91a0a94701cc14194a303ea222c446885d10da02dc007812aac0747d4b00c7390d4d57fe0ac949eabfb028c0528704abf7164caf955f98076074443f888110d22144004812aab13090cac448538076214aafbc03b02ba117c42955f5881a1a3c21b40bb8132128405d55f382d65132af8c54b0b6557be02080ff012957b626d84e70e0957ae23986650a7957a6228840d086a579e20d95e59126237aaf1c4f9090a13dca6795ad8e8256b2af0c7a10fed577e38a92b0abbb13ac279870485a30b1c1688704abb70444a7e54a9817a52a4a3a55d98222575e19b812cabab00d4223822aaba7023c048869f0db157460b585930299573e42788bd0701573602784570d1e)))) (q (q (ReplayFast.packedGroup 6 0x394c01d811d1e7602ec1ae8813087610d4347840d20be414c12782551fe6412419b9057248221b4aec5057854e0a7476281151ca602ec045835d021a00ac07480e320ae349c25e80cf025a09e4a4d4813853a3b1415381151ca604342cdd49d11bd0a9e14e8ec5022a394c05d808f0126324c0ae815b20b2166c824429d8176023c0498c93054e15f4409815102aa055c729904920b20a74b184813854e15f48c98812a96b58042264125824a52d28c9c2a7009a0d742c0905520ba568427884dd1b96415c22f91931e76045c729803b10a22174b2f95f51f15575e25188e1813223828c9c2a720ba160482a84f10376372a8b2c0e31a4d225e38d9164854f0a9c7c59649112e07046e54897ac8a225a470c0e30171225e1538f8b20ae225c0a881551ca6412408b8f3b037a464a44bc8970266394a149c2930e09225e01d804d01760d740869639112e57e4920887508c221a482f824f04aa3fccaeb9048912f0a9c7c580ef1a4e5974b1c88e1112e03a46e580bb01160d7401581bd2cce037c828905505520b64b12902300320842b1cc10d2b6157e60868144abeb064c82d81911a4e128c04c80b8854f01341ae810d0066054c0d78f3b024a048c08b8e53007657d482b80f3054e4cba43cc8790289576e0ef82108fb300fc22c9240817704cc05d469b88d20252153c44f08c2114c82f90551926117c82c94f10f3d0a763ec811881770d740868025003e394c05d905f054e1a6c82c84632c720a74aed81672bf2415c083809508ce599482a55f9ac72576c0b3829d0176417c34d905908c60a9c729835d021a009400f8853025601440258007001a21b482a8dcb10be235c07c809508ca414cb2d968d0835576e14e80bb20be1a6c82c8463054e394c1ae8f8b2bb6415c31f95f8ac8723cc28a55db9ca60a7405d905f0d36416423182a706ba043442980510096590c82a429d81c258e4012801f053a02540b38f8b01e60394aed9056ac8b139482e429d8176417c34d905908c60a9c729810d053a415c07980ef1f16349c0cf905b0c7204ac43889092ca2172214ec46d20a6394c153869b20b202ec82f829d20aa1034086812b08c621b446b841c853b0a9c729810d02560384b1c80bb20be1a6c82c8463054e009400f887112120a748298465012a05a40b390491f161f2cb3585c8853b02ec82f869b20b2118c729829d1f16598cb41429d90da235cb1c80e10176417c34d905908c6059cb0c846720ae03bc693829d084158e605d905f0d36416423182a71ca60d740868ec5009a214cb1c858120ba568482a5639825621c448484632ce217143e581cf2c8e4122b19c84111ba10eaad0c4dd09e2415c0748dca8d371a6c7c595a12d0a4152b13c4f120b9568634d8f8b2b42415cafad65f2bb758cc82e55a1854e02ec82f8e5306ba1a6c7c580f308ae0144ad054bda0c252ee3ea95088d370a9c05d905f1ca6009400f8175297a415c34d8ec5009a52ec82a93c7021a11bc829968f08c20d74ad0c10d10a552ee34d8ec502ea009400f8033192611a404a80f91b9606ec79d81250246417434ec46902ea163c32994bb08991a6e0ba8025003e00cc6498121023e1a6c82a84690b2e025422681d929751a6e05d905f297a415c2308175054e394c1ae810d004a007c028869b20a611bcb4380948d37014408e8f3b08c200ec1ae869b1a4e026c077928f2cb51a6e08e8f3b053a576a153ce53029e01c40ac815102ba056c7c58ec520b2412408e8f3b054e349c04d869b20a61a7482a840d098a415ca5ec4732c891a7664984690b37166ca84469b823e324c23794b90b371f642cc9630898b1284a71965a854f394c0a88ec502b641240ae905902b23e2c038814f0176417c01295ef08d211bc239905520a6415c206829d2bce57d41ad9022853b127cb4540bb9ca6009414e80bb02b205747c582a720b102ee14e80bb1fe6394c012801f098a416423b82a71f16166c04a80f72cc1166e0bb9049066e0434824835d2a01131614e8e53021a04ac43688d70b36125c262905308b610822cdce532b420a7434d810d025621b444685b506ba1a7482b95f701e63e2c14e802b033e033c05d859b0af51a7605d829d1ca6568434d802b019e5304086812b10da22342da835d0b36414cade802b019e324c2bd819f0c363e2ca7580e504ca037c6e5459b8056009400f8031243219ec2cd469b86ba043407081032bee415a2cdcff306ba324c13c829f03ea1a740ef9022898b04340958871121256841ae8025098a12f482d90572bee117c074863901c203cc6e585c524863e2c0b38ec50b0258e482e429d9ca6324c14e815102ba056cb368ec4853b349c729810d004a007c095829d01c203ac07780e31f16415c6e584752c8a025482c81672c4e3b14433887329790a760868e532b420d740158025003e00c40198c9310a6113c14e845520aa4864b3a8c930f2e1a6c226859b20b90a7672980bb1fe6349c14e95a1021a0d74429844f20b259ec829964b0ad2415cb2281acacf7113c228845920aa415cb229688853b5684086835d10a6113c095886d111a217c012801f0066324c05c80110026026c04c8f3b1b96047409281231d8a1e7c14e905929e24154229905701fa02540bb90492cf30cdc0fb429d821a0d7409595f7053a589c82b55a1809a59e476242a788ee) (q (ReplayFast.packedGroup 6 0x5aa6b51809308e2082434256a78f561c8c357869326a61f3ab52c4cd09a2011c90156a38d16561410456a190861a529acd25f0a824d644b74931926224eab4fc3092d3b1c643bb569ba01e0a1c6a4569982d20532b4bc2290f8a530c1b886ad06f61f3ab4ac73b05be54fc35356938d5a1d2a0f6c26d044607b2b48d68b2b2a17ec2fe855b2d1f125401b568d844e07b2b45c559092617e2b44c489019a1c7c26943afa2e20ebaa40d4812b2545de39d94c304521ab48bb558392ba1b9cac1568784d2456a485c181100e201437386e50f0e242aa41c52129055a16308936cad0745ec8ed9438a68711fc3049342aa9b55343a548a1914225a29b8d371100514ee29c853aad03547c92a943aaa830c541e19540a39f01348e7566384a6598a483c163120d511e3f79446a4ff19d493f52818cea4a028cbc79d232d000e22a8002ac0b1144b0254a9845e52a2ae6c2352b9954060ad9500a5d71fbc97552ed80b24bb2474c47f11d1538622c94e0800b058c0024c938f52324aa77c15329dd537e23b94dea6ef18649bb548782ae521aa71c25329c558c6231963099e7056c679527780aa49daa6bc25129ad56ce11795b2aa1b08e4a8644ff88ee13faa63c255298d4eae32a93aaac3f05d4b0f562b82ca58aaa3ac22f28e9552e38a954aa7d31f149f4549381c6524aa3fc0e928fd146607a8518a66b1ebc99a53ed8e124fb29fbc82527ed252e3d7894a92871ebc4a149398f7624e2ad6c0f72b5922fe02588bea9cf1ef4a73567f836a3772190c323064145f6901917d03060efab3dd16d12d21fe2ac1d187074d04c610389352b0609ac1338037064604c41a55675a2a2200ab38c6db0dc25242aa8c31d07165542b36c6cb105e4a9ab35c7c50d5549ae128926aaccf092c104566588be03d44205663a4d21b62a70c0ef09421084a7080beacc3159c3cf54878b02044c0a248798e824d2a002c7cb070d000e0288581290e00140018878acbf01340ab8850acbb077c0fa54e38ec20a5c188406b80e601aca7180be85b709c416d80aaacaf1d0427d565182220574095564b82c62142b24c7190ee958c60b187cb0b91003601f88d510a2003420d4ee181f64d2a76fc6fd0e06140275bc76d112e5362679c337025d31ae8df81d089bf31ac76f84511dc2116426f8ee298d731ac77084531dc611547728eb719e53b1637886fd053d3ade3328eec99e731ac77084551dca15b471196311d6e115c77584531dc610b467987691dd933ce6358ee108a63b8c038806d089e566ca6c8ec519e5591e4558882ac8b07ac13b563198d63b8422b9630ac7305d408392428b37040c2cd518984a64622a78c0af015a1c12a51c10904a61db41885497820e14f2258c4b109761c12762d4a31d8931ae26f8c6b1dc6117c772840f089e118477594f1297258e4091867b00b2011c1938037015e02b4a4b8704ac733b8c22f8ee50ad23b9c2b68e2300e201b47458111025621b442f96392cae33cab1ccee308be3b942308eeb18d6103c22794f129720c9c33d8059008e0ca401b95fd292f1a5c8fa858f1dd10c86190803689bf137477444d7820612f433f868109be135cafe9496ac6319fc77556278e66121438b8704ac4b1c3c23f8609094d49de0b39276ac3b1efc95953938fde4e4aafcc2d12beb03ec4b655d9a3f21d32a6bc24d028d0b9604694d685bb0b9437e82dcab431c9c15e550f8cea1c8c49854f38d7a530aa5ec32507ae4e5aa4ec167293a05342ad85f8a96707fc0f65023864a0f5c81143b1a3ba0ec4323549d82ce5724a2685fe8c5f154c31785f8a93721ec4ba5261860649828c9c38b2371417e1fe8774a0ab1c5c129876d2486132a811c39506e53cee384951e99271e84ab6481382a252ca153d1bb2b921e7a14ec5a3029902ee41492b28033324c05d8093011e0a7476280190afa0a9c82c94bd2c610d76079928a854f0a9c22a881320a90a9e153829d1d8a045472980bb06ba043479d905500a24174095885310de59fc45e8f8b072241241c395012ca20cdc82f824f1fe53cee153829d1d8a0454729835d021a464cb13961c80330a9c14e8ec5022a394c01d80bb06ba043400c905510263cec82f8249049e09548118ff32092013c19b812d293621b279dcf3b20b2006482a8813054e0a7476281151ca600ec05d835d021a04acb38886d0f9641241239023009e526e9209193ab42417282bc7150d093cee00c9055053a3b1405d808f012600cc64985972c62581ca844813853a3b1408f80bb011e024c0198c931026417c231845d20b2414c2cb96312c0e52e2409c29d1d8a0a9c08a8e5301760434124824f04aa408c7f99049066e04b4436888d2b85166e25e80ce80330a74762811f024202ec04780931926006422a845720b2417ca8796310b32542200cc29d1d8a045472982a70176166c81182431fe6091c824811d1e76576414e8ec5022a394c1ae886d111a219c46e80bb0b36408c123904904863fcc19b8435003207da2cdd05720920a9c14e8ec5022a394c08e8f3b0176204c1278ff32bb202ec409824f1fe6077c2cd8dcb011600ac06f82a906ba219c42b82109027417c34788130875415e2cd8dcb005602ec04580df05520d7412682551fe6417c0ef94f28b370a7476282a7022a394c08690570032166c21a505780a20a9c14e8ec5022a) (ReplayFast.packedGroup 6 0x5c8aa04c7ed28115d561ee97548d2b1ebc34a568d864e5a32a63c477298d600e8cf809500a613e21ccc3993005081e38e813d274a081c1529411084e030c19057bd85f65ef2c06c47f0c0a12aac05c6bb25f160260ac8852b00f1bdc17347918f224932b8ac7bd2e295e5618497948dd7243c48a894922da1bac1d658058e2e1dc482a8776b007093c1a658018a4219c2be2c9212f894ebe31893aeafff20a491256f381e25bcabfed20124995e5642486fd2f295fee0ff94c0aff3247432057f78e461d22bfacfbb036a37cabf9c3e12ca55fc641592fea467189c91957ef84c20e9abd8c7c32f615fb623191c6afd70bf4b2457e990d6204abf3c73309f55f963c5931cafc71424385874cafc31c943a457df89c61c12beec71f085a121426957238e5e5c8ab64c02f2d915f6e303860b15f15a262169688afb34be421686ad26ea15c295fd2bf10915f5e0bd81a8a81b1ccca0657d58c2a5882903c7ed240d5f4e30d8ba8a40b15e42ba842b240954fe9f7953f2a7115162a28836afa3187c0d35377a6ee4c82be7c8332f495ebe41981db2f5d4a8e23f92a2af9b1bec26957cb8e5a098449757c984ba1c3449757c7883216d42b857c58a121902be1c46f0af15f062368570af7f176433944ff84aa13fa91bc61b246d5ebe29597aeaf7b099414f57bb8b721902bdbc46310a1242e485890c92ef186cbdb490ba2da25dc48557b984ca1cd417e82deaf6f152c2e593bcaf6b1b942f857b38e060b82bd7c6112f5d5ec622585b2af5f188c33857ad89da1c12bd5c1db08095ea614782970e095e9e0ed8408af4b0c24bd1c71924c95e8636287c30e5e110c352579f8a6a19c2bcec0c5091613422fec18b0bf95d663919758af371abc4a156c3ace24dc2145c25b05d60a2a8f7c631091e5b0c8f75799878a2caabcac71706125e543b95255874e49543fe579790524bfabcac617019a5a2433f8940af272bb48bd8b74ad6b5ad435549298e7e24a2bc8c7090fe95e3e0448310af1b111420b578b808e010426956a185f65e2aa04c5532811501e4b1895d129248aca0348fbad4223ea112c26d04495c6e30b971aa63718c498d578b84ca54e2bc4c6af0d215e1e3d491dcaf0b0c0c967516b879e45aab82c7c52e095e0e1e89592af030f4caa0515d86064572a48c3150f520f44396826129215dfe175874aaefb238c28a481f863a0e2c1b8462f903e1bec317577b8726074c203577986060b72bbbd17903262d92bbac61722f15dce37e82a2aee31cb4649576f8e2a1a0abb6c22306e118063ce96df09261802b47c425082d5a2eb45968f0bf15dae0c484950c015da61209500aecf1c6415157658c0645e234ac7290d295d8e17d83feaec30f44a33575fa8a64ee4115575d83164882b81c08f07225c0abadc7c12e6d5d6635796ed24361d2ababc6172d1159ee1e2967aa79b0c549e6951eaeab099417d9506aea70444a8056b1834e06b4050818cad530824b5496b0aea31c44ba7c3cf2d015d36082974b848a0c42ba4c3df2ca55d1e3e083df0175450e1e79142ae8b07943cf56df864e5b7aba1d0cd21ae1f2c843574181fa4d2aad5c70309261254ad58036ae7f1efc3cf573d83de0ceab9dc7030bfd5ce6022804306955cde31893b4903f1efc40f57359f1a3b1c0da8dccae67259c98a57318d76499ab97c18127b617aab96c7330a461dd2b95d1412b255ca63e292aeae4f090c115567bacf645aa91ac7eb0e7e48d2b92cfe31c2606d478851ef8c6247bab91c6bb0ee95b9e30b92470c625b3496a455b89124e542ac855b2dce1c12923c7170a46491ab90cdf51de606d47de571f890a133ab8ec2fd04ca2122b8dc523090a4dfa836c63d20d95c66104832706f137260da8dc8ae2f0f9c99c438d863a04dc1c68348ae2b1cdc35257138a0613e2b88c047008a1a2ab87c0f912d9155e0a58557024d5c363e28370ae1752140d157098d76530aa07c675281d4bae3e392eaae0f21ac47745fd8c2217f2b82c7390d495a563a390f4844b0894b4a5703829a0dcab80c46110a15bfe3a084fc857f013c02582beadfb1e5c3f356fb80ae016435549598e462562b7cc1e106e95bde0f0822aadeb1c8c35787ab0d255bce28680eb0e9a1b9425556f18e361a0ab77c11102595bb635787ab0f9d5bae38d8686add32cd49338b3aa7bb19d49ee41ed864e07b22fec48f0c4617f2b73c27104da00daa87d50f12755b963d58690a9db0334a768848adc7154c3cf56e1806a1094b5156df865200da354c7c50d515b762f786ed0755481e3a092069a6f08a41b84d359a6e127c69a53dd8f66252215cd1d1125a0ae43a5820b27b95b6e39b87bd0d4d5b66105837b2d4d5b5e06181a8adab18ac9da56d3808a01040a356d1831a045c0d656cf8e7e0fa489956cd8196031406f56cb89361d32b64c03303195b1e092818ca12b032c2664d39a12a128469c51a38e2e468ab62c101019d37ae77481b51bd559fe7d1967f1dad187630e80cd03592566357874a908f09bc1de43bf92b2211c1df56c38f2a1802b60c4b5098e1c12b5fc7270e955af63db86a6ad7706b408092e4ad7337a47d881b51dcd5adeb218074ad6b01642248036848f091c11553558dfa1c0c9aa56b382d60532a83c2292a0d51463e29450ad631b6434256af84460b72b56d5850db21a0ab55c17706dd))) (q (ReplayFast.packedGroup 6 0x5d9a21dcb3b287225bc2f393c52cda2f8a1cbc34117a218a45ec8a31146a14145dd860b08760f741cb45058e6a18542a691d709121c5c8d1826d2b2a108c26981950af110ee1a08bd1105e2f8c3d0882917ca1ea430a854d304e10ec5dd9825271110ee3d087a90c522f641a08bd1146628bc38793c52816258c47c88db22f22f1c2dc86430c821f343e881cd039e06dc28282410b0e161442085432b710e5e3148bd906065e145dd860b072e2f8c9e2896712420d045e8861521e615343148bd9225a5dec316848f178e17fc2dc944d0c8606dc78a4397946a28c418187bb072a0e5a1a0c62917b228cc517843b177618149278be5278e2f8c3d48927278a1e84989938f2a6250e4400880512c64de48ab8bc70a7e2f8459d8721079a236c8fe87c7060606cc0de86450c86140c28585050b86416c1a0977b1d9a457464c95090dee562c16f43418c522f649278be5278e2f8c21d8bbb0c0a1ea43d09379124e20148ab91fd0366190c2da86450a0654c45f0943916760c0c4008721271e14fc1a08aef0e320994b2482a3053e19fc2b881a10aed0d065178a33278e2f8c3148bd9249e2f943d487a108762eeca98892728724f144b188db0c0a4de4402915723fa06cc322850b0a0a190c2e1905b037a2f8459d830326262f1c3e383cd271e14fc1a08c7b1d3e1e7c1a983fea0b74cfc11e823f0f9d0d069e38be30c522f649278be508762eec30287a90f424de4493880522ae47f40d986430b8616d432285050a1654c45f0943916760c0c9e2896311622594475938f0a921e3c29f870f08fe28cc51783fb288a10642568341287e2ddc1e4905b2092394c1be8852a0b70a0c99f837d06750d0621d8bbb0e1e18a45ec860508fe4f1c5f193c512ca23ac20c84ad249e2f943d487a12a622f84493943916760c0c4b188b1271e1e3c094856f027a2ddc1e4834120b551162b8819d0aed4f1e9278be508762eec3148bd9146228d4493943916760e541ee930f0f7654c45f0882f06060e5e1cb934924ea4f1c203530f8e1e18143c3877d261e4c7296ec605124e511440289130f0e4c72927d421249e20945f1524f88762eec3148bd9249e4c8cba48bc6a49f244c4b393c496371c54365963b25ba2c6c3b8924f0fc552264af8644a84f53c4b635183a8ba204a21dd801284260043148bd90c0e187c8c18fe7225a125c2f28be50c6a509c21d8e1703624d7690f91fd2912201c489877d0db64d7221dc57d09e21394888912108a657a431f843b2206449c46f85930ada21a478a88131cf9509e3148bd90c0e44b42f2863517ca06cc0db81b907aa487c78a8e171676139406d8149284d460ec00862917b2187c303912d0bca074c0eb95151c2e5b345f28635300a43cc0df81c107aa3db478a8b3b031e57ec08e8741230615ec0c684292c2d60161e683ed07e24b649678be317c21e843d4870928155b360e983df0c3e43cc0df81c11eda3c54319944caa2b075c0e998010c522f6430f8607225a1794a8a90f309ca601490f8f6d284e50b49a5551583ae13b430f8cd107da0fc4868907b2a2a0f8440a896d2d9a1c7cc1a55158c3e18a431a84e50a964dfca8a983595de0a146ae5805b00218a45ec861f0c0e44b40eb84ed03a617941e681bd1e2a5724272937f15de601431a94270b2625bc9de85e722f62ddac02d42d01be594c015814ca84f13b431485e5146a2f9431a84f5300a509c5f0978717c5545630f8a31146a0314066819b15de43441e48b772a5e5452c19c11d305f029c0c658018c522f64303938912ce248430f8a31146a4be438d842d112e093c24284cb0a06149428f8641012a16d4be9c1390af54e2630f92f9085a4e243fa94050e122bbc5f080cd0ed213329c4c7a10f4a2f8c9c48b768c5328cc51786370c5220ac418883317ca2f8c5f087090e4a1ea43d0978712e625c449688db22d22f444938bbb30561d243e687cf0e96117c11e816301ea5ada314d82f2fa62f9430d81db30662cecc008bc70f6218a48ee880517c20f3429583030ce645743bc84ff080d60063139800b0675f4c5f294390c5360044938bbb0c5205ecc1a895d29062bbc8bd942b16ed5f4e31598008c53076cc00983712ba4504c19922b3072186cbe98bbb0c124c1c7f385e9178e06cc3c38629100a2f92be9d7d33072186cc008b7729062bbc1e481a71f6e06bc77686272c5560de30d81db306e182498a87a52fa62ddac1cc1db300260d44ae861b1eda1824c1bcbbb2fa62ddc8bd8aef019a06a2c1ad22b228260cc2f885410c4e2f1ac19c6e50c4e18ac5e3925f17c960c61ef881cac1f11d4b0758018c366004c17d16917a160b670d81b51e31600689686091776076cc00582b8d5a4be2b89c641085e5c4ac14c7b123b9609e48d937922821e844008be30e421cb4417963b06062ceac12c96311b65f62c11c5db0ce5608630f97d8b03f1c54242842d0a464d42c0ec43f09f1606ea3b925eb033121429184cab02f4c849b5858b266524d638f8269126a033421681ff22fa134ac0ac13d0695604e09e93b0926709bc49944ab8dda12aab99c9132e65604622d845f2c49525645682f4a82304f49d282072822109ca4a580f821e214aa9cc26505fa54e2b70c47f125d242e1e9890aa6ef1c6cb7051a38fda468a002c24100094dae9bb936aa70f189c9c357238e2a) (q (ReplayFast.packedGroup 6 0x1c24954954f90061df48e95539989a1c2405a8bdd28562e9479d83c50f4a257492491412f6a2d82312c62504550e6ebad8b17073631244b380b517ba3cecaa88ba4a79f5d5462252a9816a0f4c5ee524f8e121fda3c4c3152a9d0eaea9c8ba48737259c05a8bdd0f120e6c61983ab162e0994b508ba5062a0f143d2924f0dc21ff430485871809493e46280b5283a2f721d5c8c52fde0e6c6198789060602d45ee825d078e4f3c5d28181016a2f741d583cd249d49ce3fe92078f060eb28aec6090ff90e6e38a97ef0f120c0c9038b17118a2a9c552915d255249cc2949835174a0e6c3678094b06b02d45ee825d062a55041e183ad02f647bc1e98c4c87371e2418197ef0736074c20452078f12308638c8b6584ca481a3c4cb6112ea231405a8bdd2e8e313439683d116ca30cc3c4937725692d9605a8bdd2e8e31341e8872d12ea2d943c4c78910052d9605a8bdd2e8e31341e8872d118a4ad40bd9747189a25d45b28c21300b1ec440157ef92ea231405a8bdd10523134c028b6107a2519c3c498012fdd6016bad8b17105231344ba80b517ba5ed6baa8c4507a6483abadc96722f65f2aaa3c7c10fd61bdc13282712432551c3cf96a3084e5b7aa99d65307160c743e091932c560d229bbc0b503022f728b1c0b517ba5d1c6248709174a1e9418a83c526ca5d6c0c08c32a0171c24b40496b84ca25aa05ad221016a062c6194d459bc63ea40da8edc86873bb40da8dee816b02d46029533189a0f6c5538aa50306061c9dc8037240635141a1861f01666014a5e8b1721660f245d291bd0dee10942694d45a77252f45538aa50c0648642118579027a4dda1a1c3db300a52f458b834307922e9418f861f1a8a06548b14343a166066469f40b5aa6631341ed9805297a2c5c3f784970c12060c0c380b5306e5b140c88199019e52141ff90631f7a42cc0448df5050206d41e4900b21e23bcc5d28343054d02d6a998c4d07b618249dc8aa5154e060c0c39805297a2c5c05a90b3079260d45d240b5a97a2c5c05a9533189a0f6c30493b9154a2a9c0c3847f02f660140c9819724325ed47d48e5f02b2074443f8869025e04ac9f585492ac95ed6a5e8b1707925ed2c1bc3db27726014a5e8b17154e2a9469f83c924325ed6aa38ba4aa6705ecc0294bd162e54cc30181972f6a25749f58ba5063e458aa99c3d72a6560d609e80372432609e2138578aa6752f458b8711030e060c0bd8aa7154a4ee401b9533063e2e941e487a526ee4d0c6025533954e2a940c18187277200dca5e91590dee486421395332d455ed691591410bda17ac37287871005497e8a0922b0a825ed492f5805879a2a9c5529805174a0c7c8de93d916c20f5462687c107164bac8c9962b27616016c0287a5297a2c5c1e4832f079a594c61083250f825cdc619933d180a0eec4ad9589112d60962a098158f624df2c02cc4d28a60f545b056e3884e5a8a4b5c73f12d5479e1ed93b90e3a09a43f79468856f0adc8f356718fda5b8aac1d6712d86560c3fb5801878a5f2ea158ba4af8f44d411484f105b95e9e1ef9192af0b36c40e08eac9153378476d81b51f4d222e11b82f51152222c428800b03e5221e0ef888728e95dee0c0941d0f1e17aabb3c541030217c295cc7ad25715d5e0f18276aabb1eacaae55738e3255cab9dc3d3078e4dc2b73d7cb12e55b361e88802ad735ae432280f101d60a32b5cc0f501de0a32b3ad6750cca199c7f55675a24619a47ec55b9888a13daad5c18b2e764fc291fc15f03a248fc1c055a190660c241c597a6aa2b499c103546da3b6201aa2dc3d1100d4fa6bd8844b270a4fa40a59212a4c7201c40286e724c54f1e1ed80baa67714d499d5399821e0544a365389911a22ea47dc8fb0b114cfe177850d0e99493e1c58400a3170f4c8d94be58e4a201a5f1c25b05d656825f0d22b230e44da5ecc82b23152eee1ed8bba97a31d843824bc790564c0a5ddc82b10312dde3ba86f509ed2cee39a83030ee92c6e3d587090d5e4d1a47ac7092dea23d43fa4aef82aa573a51ac0f901bd28ceb3a925a9463076c1ff4a2f8bb61f9248bc7310f6a2c6a35cc9170d7118a628491808a1706e470b443b89ee0e5e234844c8683088c13682de840f0d045e886150a9a18a45ec8a31146a0e5c5f0843b15de081c13387030bfe56542538bbb0a12182c21385710af216d409e864116ee24743d285e7262d129e2119756840f10ec577834117a21fb41038bbb264212249d0871f2fbd081e1cb8be108762bbc3148bd90c161424384834117a218543f68a31146a1c741038b770f4a4c5c4b2850b094e24b40998195054a0a8c0ff82e92b56516c3a6443b872e2f843148bd908762eec284870d06822f4430a854d146228d43058a2f16ee04f42bc850b278a2f8c9cc83c0945f182c30a854d22f60f2428584a7031e430c24791790bf258ac27296b8894f259c490896511d615342ff847b0c825f1c253450b92ce24842a685750b6a190221dc34117a2475c24486150a9a10b42bc81950e36134a1cbc34117a21fb41cb843b1776142cb13458786122122285c34117a20e5c21d8bbb23ae28c451a850b2eae099c21195948a170d045e8850b17ca0e5c21d8bbb23ae062459d8aef04ee5a0c0f181eb302a2dda285c34117a20e5c21d96e7177510ee3148bd908765d1c5f245058612) (ReplayFast.packedGroup 6 0x1b5436b809480ef176c516807700b2014c02a84f90a061994c16967496371e8458d46c38d5a5dba2edc07700b201542ed8a250d86154c3e385b28d87176c5128c33148e18dc03b807b00fe16d450e85e30f624c8424786c2986701dc02c80531147123c61946298e7a121428045db8bb62854303807700b2014c2da84f9090a140c28086410e7a1ce448d8f7d148d176e03b805900a613e42da85030b23181c8be97f880ef16d42ed8a2d114628943039137142a4c3c03b873d0c52291a03bc5b50bb628b44518a25226e2854303805900ae00940118077004e014c493917d123a1904281850909f628ec8f3895d24564c1c50e86330b225ad45239249a42e081a8f3d3c5147e1b2c4178c4ea2fb48042f3931d0f02459a89bc60700b2014c242889d14761c248be84fb0a06190448f891d125a48042f387f50f02512489b517d890a1bc4271842d26a1228e2ed807b00fe16d4316848f0c6228742f18a470f621b0c309889d14761c248ee872512e624b489b86f109c6228a89bc89d1476016402984fb0a0660ac3a446c3945a01e402c805700a601fc50a860b0c5213ec281853d0c821b0c48d8f7daaa6081a314c7210e6620043148a3a913b1ccc02c8053090a2272629c7370f7a5bea2edcc530ca2194c01280230c4628940c685db226e081c029807d00fe28fc7be873314761b6435792ef1fd93df602c80531ef944de02c80530e723df69f186091429314e32986490b6a189c311862b143a2894523854118a6081c39c96fb0f6e4e3c51f4c538f660094011805300aa188c315818d144a291c968872918a6200c519897111f24d9a629c1b703663a5a627c7330dea13643b84c3d88d211cc27b4c298e66123c3f687752bea13ea606c3e10c564c62602d32317a660a45eb4be7808a58a2096c12d002a07da5eec05500b216ca5d7c52109992da63e383270f3d2d86168896c962f0f4ca0b9173256917c624085f095771eec4a24ab98b023c6234dc0590d350efe38186f72f150c7e58b8be7063e30f455d8ab9077e494c9b643bf962e2f9c18f8c3d15762ae40c583be962f0c7c61e8b17163f18548bc4b1795762ae45b0896f0bce2c5c1e283c7175e504458f4b17863e30f458b8c050c164dac6064b6196d2314c1e98b6096d30c7c1cd8c3c954b1cf4486c3df226510960b4944c863f0c7c5d7890d163e10946298aa52a722f9a552cabb15722f745b08927181a187c49a44258f4a2c5c3038aa5078a2f9c13483db077a05ecaa785ed1226259c55c83db04d20ef48ac8123030e2aec9dc80370f3a2c5c30387f522ce1c1c60691e7084a03348be8417099e119cb564aa5962e181c5528be704d20f6c1de817b2a9e4aa42f64aa58f4a2c5c303831503024f048c683cf283a2da437093d526863032486c31f175e2c5c30393eb12ba461c1e48aa518a657945ee890d17cd2a9658b860727d625748c3922b07922a945f3825d2ef52a966148b6907c22c5c30393eb12ba48ac552923898532c5c30393eb12ba461c91583c90e221e947be8c4f226e30a45f34f7d98a657949248bdd17cd313e8c3922b2ca60f6c89b8be6985330a42a085eb077705ec910431f962e18dc55d8ab9189e2f9c7be831f07b60eec0c18187277200dc8de86f7271a109c9c991990d064f843df94de9efb2c5c3038c5317ba2d8490f892702f6303430f93e6989f523c58f8f7d079a0f1c12e8b170c0e0f3c0c08b69231a313cbbd4f7d962e181c7be55e598a62d848ed8c04aa9f11ec23f8c0d0e7a47c2a47cabb157250425d2c61f03592c5e5d2948f17ce2c5c05a9169187a54e61e2890aa91f2c5ca298b69297a5a0c58f53e7b02604f49f383ed034d4f8e242852109f52c5e05a8c5307be2c5a9efc3db103b18ac40e53cf878e09741e893778e5a474a954d1d5180949ce1288310a2cf182498a5163893224ba58bc7ff0f822c5a627c91312ce24548b68c4f180a456c5f383c7078a2c7cb508bae980b1fec60287f8989f0964132826f163e2f9c38883c724e53136af284389893037c9a593de988b06c46fb4c338e7a1402602c7a5175e1c443878b1f22ce30325eed45307aa2da25d2d42b175d2d864038805241e1cb43d88c4f16d248a4614481d9056207258bd6d518a52a960bd818b187a181c2f585412ca630a24a5c4852dfd230690791ff1295205e3c187f6873718542a693ae816b0eac05a8c33073618549d745878f2a17d440b439b816a15346194131844e59aa05ac0b517ba23040988ba50736182460293d516c20f3c2c3439b816a2f744608131174a0f1418a839b12260604552895d230e4f8ca0e4aa5816a2f744608131174a0f149eb48c1962e1c4405a8bdd078e0974a158ba5062a1e949bb85b191820eb2098c39b122602d45ee813103023014257c47f0c1217b2254c4af0dbe12a22c3c32f07560f7c8b143ab87561c4458b870f180a1c1ca478c49189a02d45ee8131174a1e94b8e8587019a2d8438183d12cf6180c2d84131954e2a9409843ab875602d4c008bdc875731349548c4d07561ca4622872d16c2523cb848c488757523c6248c4d016a2f748e9826104ba2d8458b83ab12ba450490793ce875702d45ee825d162e09845b0951f0755523e62695392eb62c5a8e9d1d32a9e1e0ca47575b816a2f74bad896f0bce3cecbe5575b816a2f741e3825d0e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1349974cc58c0615ea4cfd239064a48a411487c512b524c61e3890a84ff4d0c51489d10ffe02040208045008e021c49880b514be1a2c7fb88350e0e1c7418f853d04fe26ba498c9d1008a011c662868b1fee29f438e8aa10f42180c498899e998b27449a18a29008a011c3458ff714fa1c7430192ad131e29643d08931a80a25748a0978684ff1c942848d55202e43fc6628749093a09fc49852ad8f52010c02387a1278a258c4ae88db24561f3495c85b50aee14fc2a6854b263a299a75dc5092ab528a6022889693a3011451489d1112e298a561c041008e2a5e30c8bae94fb020c0218047010e4ab24e8ca2914fa2b0c3d093431d762a5c23f860922ce258c4ae88db245627429a1c045008e4b16356868893a328a453e8ac30f42010c02385e90a7e1e1c4e84ebb94523fdc55e8a7d15861e8402180470a9a4b14bc88967124215e43078ebb15514b16305916915514ab62bd95350af13fde02280470e2a1a2a53eca390f763a945148047008656fc554801f0106053454b8607134a29f44d94ab5850a3fda53eca29008e010cadf8a7d0a820f748c9839506de282c1b982290f4a45ec1898ab50f66501a903c5b90f5a1f422b9c57326453c0e38487fa97b3178c2bb4a2994523c0c02180470af6020c043918f17b2481a514c0430082007c00e80470c2a186c51481a3031a0f9c99c879d0aee020c043918f240d4aae2848590a40f5fcc2f14ebb8a124ab2514c6150c36187c8c789a5032648e475d8a29133e0f1c9554ebb8c06185430f918f134a064c91c92071d76259c490895d230e48ac0e586430b724b149a186ed285649e29a1d7f314314b16bf98a668ddb492c376977aa40f28f44d78a8f14be060412e8711078e463490393429d771e8475d52ab816a2a0c5148a5303021e8492ac70f268548460dd8eb09f3b3dd419c8f9ca3631e742bc4f038086011c75fc7950af13a960238043255536a67918da91d493aee9e29405131d2afe3d0955e94eb076c0d64a5b8e22495251cc61b258d27469ba857693571f1c18e9670934b0becb6949918c36254e02180470b9615ea456c7092421222e1e98315078a5b0a442c7a1228a1fe49278a4d0c064b1454446a3863a5ce2350c05700a61c0c37d82e685eb1f1caf8405b8d461c6c02d406381f65d2a02dc6a30e2a012c6c18f0312a6016c78b86a11109016e17a806319f6016c351804b1b06013c75f82490cf619f477e8ebb094226441418ecb01f60c42442c2f500c633ec35189ab14b6128477e86811d760a1c77442f58e3a1a8a031c04b1b0656bc02dc04f1d7e012c6c182cb1d960aa400380611dd2221402d88a719f5016e17a8eb1009e3afc0258d8305963b2c44282a90d46016c02e805f00c622b4a42829b03363aec7148339111522b60278ebf04525b3c35180510e3e26d434a89a485eb013c75f804b1b060b2c76582f5110b1a8c0258d8304f20a1467d871b29090bd60258d83009e3afc16c8ef505963b2c1548f03000e017402f806105ea22b444288a703a233ec0d98e9909c20664784863d1e25254e2708f088d47012c6c191b101b6012c6c18f0318da57740258d83236203ec0278ebf0d4603f4784808b1e061bf40f3822b0d3e3c5c3ba86a113a20f5c1ef8a39157e112c4a987b114e91a8e8d8808b009e3afc781985303ce529c351822ab0a7012c6c18f0318da5772a53c04b1b0646c407d8ecb1dea03f478480f719f6022c0278ebf1e061bf438181e7226608ac34f8f170eea1a844e88abf07a2464c51c91af135656241418ebaa363012c6c18f0318da46c4279896c8d431a843a38ecaa363012c6c1804f1d7e3c0c63682d52bb91a863a1804b1b06013c75f8f0318da03ec12282cb0622529caee91b1009e3afc0258d8301f60b2c6368f03294e1a844b654a78e86013c75f804b1b060b2c12280fb0622529c76b83f91e31529e14c8cfb0096360c13c800700ba0184a538f03001631b413c98552bba0a3cc29585584f20a5cc29cee91d760ccc0f9573b8e225ceac28c24507e20dbac27c5610f3d049e1948126b09b1f0498152a9847a4aa2483c7cb120d23fe47f85c4b09703c40e85849a8ba5952c23d62f102561162299240b087115c9205841859e037ac1fc12f2c5f21a4b1755e581f65792c1ec255248560ee2c085c4b073117c28a92710b89591e0e8964705e960de22a928ab06b16048e35813847a5402c07c231050a0abc453580182a2603ab25c4552c955fe61e387fcafdf059ca2657cb80aa01642d757b5afb62beabc5c76f29b146868d087e6aeb705c4b8ec4730bc55bfe08a95d0ad5b49f4ad256a1850658a604d80ed016d5796167934aaaa7128c05f554f821e05440a24011802202da108c233042154e63a591f9249d495612e9254a46718640cd9232a9bf186c3395291a5220f241e38b7ca91f180c09481aca8930924115541188a6214a9f5c76d08114f9e387860b0ff54f063e591c8a72758441c05367862a550412e81b307594d4619b9500a63320c451752ef807a08e4945485ba5de181c42d52ef986a182c60052a981e248fa19dc315078a0cea936c3dd080d47fe239926c8d2b485c8ff86949ef73dec7ca82831a1d479e7f391270c7e448289bd21f242d44762a59462986718f431d911c984b5b7c61246d78a824e3a36ac70f0f421abcaad93148bb7) (q (ReplayFast.packedGroup 6 0x3fdc00e8abd0e12278c3d2827f13b61c9c010801f155202044d989a514c64c5c28495d881030eac384827f13b61c9c8bd8965125a1d343a585090d5a28645314021875609fc4ed82e905d65b4c4d9401f875600740208047003e2a5c531401f803a52f41d58ff7157a1c2413f89db0e4e278c0408041008e021418889b30792096c8bd8c9120a6349c4e88964803b09fc00e801f1406275200fc01d010e008417489e305d6280c384873d003e5d3c51e401faac65b4c4d7401d803a278c3d1802105d209fc041801f077e0f6cb699653130205344df917b0f5a258c46d87c1064a2f1c1b989c706f6500a1dfc087003a008417482eb2da60f6cb2989970f825cdc4cc9313269a263c30f83be93531c24ba7401d8e7a010c020801f003a1f041ef8bc72ca62064b9b89f1031a0fec0d1408793523fdc501831f13c6020c0218045010e1f041ef96d52ca62a842f18a730b72399c8048339216126a65018ff704fe273c010873d13c6020c040801d010e0f34158965301be0f3c51b87c122662eeca5e92530bc626a44ff83c91bd1280e39e83df13d500861ef802093ff010c0238cc48043594c39e89e30f8244ccb6a881913e227ac1fd83f900425b4c04180870bc609fc4ea89c7137e26042dc83c920b1008600f8083029a278c3d28ff7258209fc021804100420214192934d06f20964105822b035a180c92997910e4e25948e882bb13f21c2415c49f98372070474f49f18f82206400f8083029a0dcc3ce88250106010c023808717b127ae3da956090471ed4411930293c7278c1d583df1415278e1d58a0b14a620ac4fc88251586281c7fb8a030e12020c00f80872ca627ac2f1814d0b7227fc3de973713e24c4caaf89e30d5a28624ffc01d04fe020406f83ab1416294c4128a071fee280c042808713fe1b6435790ed1c2207047874a5394a60eaca0f8a0a94a70eac3e08a0a949b0c941bc4a499ff234cc1439060899f1c7c2674a39808a011cb8886890e0e5a4a50cc045008e5baa4ddc3c513212696020804504d256024c8c3d124c50eae4d2827f0086011c1d58a1912ba45044c889bb30522924adf8e7714bd264630f899094330eac4c88603134a1c2439297910f4a28644b9892d0c3e09fc02280471376278c34493a50d5a5dfc4c74a19934a2644301860faf221df48ee43ab9322180c30789a50e121d0c3ff8081008201140238087092e14f41d58509143220d480b8d55147225949e293170ff62b0c14393a5135d28e64d283ab0a12011c02287250e1228e250cc3ab134a1c944c88603149a60a4284870904fe010c02395bf137e45bc4f587a52f2225944ae892d230e1d3455782eb143252f44cb4a4d8a121c24022804712e628e649692c50e910eae30789a50e4a1ffc021804714720eacadf8a6b26b23a945414a398c1e09fc4e389910c0626943d487a12f2228a68ed895c9323183c53e89910086011c2bd85b50c1e2694adf85790a9a28a4c148a6b2556299a514c975124e2484a8b8a829323183c02180471452294c4c895bf0af229243ce854d149a55bc3d2973913c5264653e860f8082011c30d8baf008e186c30792c7134a1c940228a5f0f424b149ba460f9512269439280430082183c4c8935914725e4453ac60314e928e63d08a39151d264630789910086011c53391670f421e9453c89eb253e5ce2544ca3912ba45044d287251322183c54493592f0e29e2544c95d22822694bc38a8e934b09fc7fb89cf0e5a269495689910c1e29cc9ac8a88a55b3fdc98c831f134a01140238aa1258a4ab298cc27f1fee273c39689a50086011cadf8a7326b23a94544529f8f3a4a7a96fc7a90fa149e63d8956ca4c709849bb51d3878e474a8edd141282d39de3d4941695871e843d28a06934b3fdc4d24aaf87a250ea537d1dd14b3476cbc849d1893a24ba4d2ca2914b1268e8c3914107a6498a4c5ce3d1ce618fc73b498592e624b4bf046938e4a1d2a150c3d9080909fe13f8047008656fc8b7869315861c24150898b0a9a15e430187f50f4a26944c2498b8d262b0c384804704fe010cadf8693054245bc3dd83952632262c3fb87fb0f4a27e430389f09317514c4d2927913150a864e8896512ba24b48a092170542268c392982917ca265c1e6826522ed268e13f92df2eaa26a2150c9d1134629bc1509829155d1a4e13f8047008656fc4e893430d26485c5379829254a2aba349c04704fe010cadf93430e2245bc4e8804512e625bc421892d0bce45ec4f589ff0f621ca434492a50d161ab450186f10dee1a4c3a5820b05d20f7416f5343a9e609fa561c27f008a011c952868b0e3a26a2510c45112a70134c0048858e4a1c24ab6427fa68609fc307953512a62b0ca5395f122f622144f883c727b22882af8c27f0c1e27444a9895d22825e1c7fb8a88a94f27443d087a90086011c8b3896311b6529c3e655359fee2b0c13f89d1008a011c04280870d121a2c36c871d13521c94307899926b24e1c4cb460f8086011c2a6860f0af1529e2da861b0af5254e13f861b158609fc4e88043008e254c53c8ff70af20c7c2a68725151e4d6623f860926b12b0e13f8041008e2b0c54b8a5e958709fc4e88045008e02140438ac30d123fdc35686d914b21e8439293750c06183c52686d7270e29229bac7a90086011c2bd89530b6a2924c0d87cca65f) (ReplayFast.packedGroup 6 0x5a1229dc01d0a75466e00e9276864300741905197803a49aa8c4c01d2cc545fe00e936ca2df0074aca515f803a4622884c01d271943b600e952ca0c70074a345059803a51ea829c01d288d40f600e92e8986f007461b5017803a4c92804c01d25c93fde00e92fc9faf007493d4fc7803a49a27c2c01d232d3c3e00e92129df700749014ec9803a486275bc01d23513a9600e91ac9cef00748cf4037803a00da04ac01d0129399e0ab983494671cb45194cdb850a0a0466d4e119a860a0c8034dd18fd65cfa195c01d0f360cb419582692819349e00e938d0f3a4e2c8ac817b079a4f9267bc2e52bd53316a36924e98d71cfc39b822a8c4b50b43124c0d803a11cc9114bd9a60207040dc8eb497771c2cb79480980a22022042c0eb01092ebe028964a94671ec45194a638e02298a499c7ef12650cee3d2833a95871c44bfc4887845e221a47ac7a111e913560a884d4957b0444ada4aa988a259ca041c4910105267e07d984080c70b2c03143e387c6267a553c22f2bb517c62a385f0954320ac6064a978f825e9a547c5552f19228e31888a292d70f844b5492987c224a22abc3290aad016e026805a95130f7417f821d05b9298e37b935494871e94b3d4a3d8f525202001c1570005281623a8eb693e300fcb0249a78c2e5a22494c2651251268600e847704a649ea043c11702ca05340cb808692ab1a7c976494dab92562a404c0f33089200e7f590f70372386a159c5e722e20c548bf951e818f007421685512432480c06384d282870de41b881212d310356029805909f203541598635091e13ecb2b87330e72050c55189d318860f54404896f0bce200c3d087a5063e27c45024803a62e4c9c52e414381aa0acc02c805309f218d424784fb0e721c8437e96570286200c53689cb153a1ec49798973125a1c244a68a2d2e765d3c4d0953f13f9200e029805901aa13e41598635091e595c0a18803242e25bc2f38709262e290c4de964d03162854ba7942b13cd25360c5894c900703540a182b300b2014c27c8635091e13ec39c872114e21ec4c14896f0bce4c5c52b91d72742062c4d3973b040d050e159805900a613e431a81430f421e9455389f113f9050e02c805309f203541598635091e595c0a1877d23ba25d449087830f4a200c4de89e70a9a5934ad5817b162e2852401c5090c16298a0a1c05900a613e40a182b38566083c8bc80d51006293c2a58a3d1526182c3d4805700a61c3c3d093792816298c1ea83d30a12271451292b71515200e159820f01aa200c3038955122625d490b943915121d0439c89cc9513016402984fb0e064d32541cf151c2e06d47f3495581aa083c159880323fa1fbc029805914e601e402a817b12aa4b4491c9355077a0fd453ecf150376385a4aac05300aa06bc0d88d80900701642a580550c0e200c23f895500ee29e63e385ae92ab06049ed924a900728540c094148567083c8bc80d500a601645428a5505662a8c39984fb14f22a7440189cb07aa249c40448038e060c0c97042b3a2f22a1402980590e4a0acc3a096570d420f3453c8a9d0f5e25544014a798f865bea159d179150a015c4e582b3241a2a72159c3d512aa2022107c485264d0356556820f22f22a6c30380d514ca29e43998ac10e82277c37d805300f2015403e937f136e0c441758dd11d9241ec0e081b520c60fd47ca420f80a6016406a8a6509f2050e521863481ab29e439c8ab70e662b043a089df12fe2ab428482b322f229fc305805900ae012402980551e0e40f48848e070282050c107820d086210cc06a919a856729e43998ac10e162ab42848739156e1d044ef872100a6016402b8a9b0c0a11fc81e91091c0e1a3c159950f0e9129e6556805300b213e427d847b090a123c53286351536181453a8ac5278a2574915854b2496518c5234a7580b201543dc85cf0a9616ba539c6f10dea13ea535c1b903823aaa533c10f02a253f2531c05300aa3c1c70381b50c89297e6878fd709423f1a529c3d3078a457a521c489264d28f602c80550b9e1ee42d74a3982c2057c3e84a3799ee128c77d4a19837206dc6c14a0b80ae014c02a83dd06de0fe416e4a078c723f624ffc19b0af527c618e8aba93c713d4bd649db82d25724a5649d5850a58a21d0c01d0741274600e960e939f1f1cab849c79a7a35843e58d58937f056c19b838093671034228841c935f116401f80f302be21324d2c40d2c59266601c80e31081265e07580f31aa9263ea0d863493031eec3f349618a961ee495046a3811a022c36c468786de4ffc1b944cf88e65e2a1dfc28729510eae0538960854b1c3412d82eb051109fe0ab8155213502c60c9811d2fde55e40538087a8a645e40c6408598d6569a041c27101ba02c2040c8c522da244c4b485ef0dbe1fea023c3ef272d011600e80552531010e00e861f027a0d24a97879d186d0076351801c80831bc437e82a4804336dc1578f84803f1e94bc8401d93c63fdc1d5801d157a007c5218f3b075600747fb8abd04fe276c01089b305d61c9c4b2892d1471008601082e92da500861d5801d003e290c4f18ff7157a1c741d58709078a008455480450f4a010c0208a750ff901164b2892d07561c2413f89db0e4e0114023874b0d5a1a1a010c3ab0e1209fc4ed87270082011ca8f8965125a1d34281850914c61214267401f8756))) (q (ReplayFast.packedGroup 6 0x1ce427d544180aa015c1b7543ba2e62f92124c0570492025268fd18117c92ad6abe8ab505020a1c6984ab5956a347aa1ad4e522453dce0468093062136f67a08f650e8e3dca66dccdb1b7a0a0c66f542f8a122fa2a0fd343040d503674c81b51b35501e1ea8ac8a8070f5459253ff879e2cc23f8c6df0f021fc42f453ef82f64fa630a93e5891e59329eed00321020cdc72f53b3884654ea9bec831285d4d761e9818126b94cf62498495006d308eac78dc2972308f49454b5782f65932478c64512be1fea348c1931f3515fe3d691e911b6503c348857f0f991ff65328ac10a122ab23a7c70b0a121d3a371c47f0c0a17b236ec09127651a9e78584a119f9161653987768acb308c2b28b570b0a18542b187950a7e187c30d86030dba30d46008bd70e1e50ac5cf87a5078a0c543fe896512c624b49ee894918761b8c4788c3f0a121d2435686830d121bc435346dd984615945ab85850aba14fc30f8603267a1b743c8870f26462444489892d12ce4f14a158bb32826472c41786ad1762142435e87490e462eb23c8d42b17151b763d2937d17822e4418a86dd0dbe1e429bec7a526214cf661185650b0a187c30d8c0717be50ac5d387a5078a4cf2962c70b0a125fda611c7950f3a4b141eb8ea68acb161430a854b0a7e187c30d8bf71836308c2b28b950f4a4c74489896722cd2e463d28315078a501c3fe45658a96161430a8c1b0c3e2fdc30d8c230aca14fc5c8895d24564c72609c45b08392e462a5879d278a0f0461646a78d4e1c74ac44b578b0a152c30f861b0c2a2d5c5fb8c1b261e308a5abc5850c3e186c30a87ad16ae02d4620930f18212d5e3be85850c3e186c30a8b57180e4c4461a4b578b0a157430f86150f662d5c9f48c3a96af1ecc98793e9181516162a5861f0c2a50ac6098b570b0a1ec45bf930f171916165ab8c13285616142ae85630a961e543ce861f0c2a180c9be8b91171a2e0438792a5173660a4284897312de24b42f397e10ff61ab43f087e70d060fbc37b871d22b2349e56d83c716e52e4630a861f0a96158c2c2942b16ae4df4693953127ca4a945c84d278a7e180c30f89e71a4e5cbc5b753e59826185430f854b0ac61614a158b5726fa4d64a9887290e5a4a9459694f304054df65c98b9d17124d64a988729063e23c45d54b579826161430a854b0f3a14fc30f86030f4a2d5c9f2937d17fe1c3c98b940b12c625741e6914110021b8c396894916b60c5499c8bd496af304c30a855d0ac6152c29f861f16ae1ebc3d893ef261e4fa45f853ef982a4fa635e91ca96af1e94301877b27d229649f7931712c625748a0921710021b8c3968949062a2d5c95294f316b14fbe9528bfc94b32964c1453e98f4a1dec5f69317254a257460b914123b92d5e5ab9453040d304ea1585850c2a158c2a5879d0a7e187c30d80b50c06304c9f48b9717064d6439292a517454fa63d887a5302a2fe498a895d2282461ca0b8b5527d24e045e753e98f620f141e9878898272fbc6098b8f0e1e11fc3d287f512ba48ac2f453e58efa1ec460c937da6fa55bc9878bf4a74b5bec55948f18d765dba361c5b925721abc99245858c2a152c3ce853f0c3e186c9d2858528564f922c2c7a90ac61e7429f861f0c36185430186c30b0a505c5aa88f126720f3440245858f421ea42c246c38f4225c44b788db0bce4c54bc88bf917fa1b0c95c48f18f421ea429f860311e216162c2880112ba51f2478c7a10f52187c30d86150c062f3c5fc931512c6201446d861b0c2a1ea43ce853f079a5a5c617942b281e0c545cb458591e21e843d485b90b0a4de440281b70c854f963d087a9171a304c5f693c512c6257446d9141230e4f945e18aaf062a0f143c48b4d281e0f34b4b8c14a7cb505ca298b4ca74b180c29f938ea7235f0c2ba538d8b9e172c05a538b84ce52ca9bfc2832b4d4dde0889350a6eb043cada532d809a521c22a932ca6db055c22a983aa6ab1c2c49696cb125d0ace1e282b2a687154c316801ca64b03cc3e887cd14724e4298cd65302994c069808805100e244ca2553038f6e1af43f1530192ea259c3039440a5fb1e3c1d452f3967a48a45e452ed8f822f1a975c82525fd4ba622f92e582c6573a96ad2d52b5e491a968c47f22ce1824ab2526784865bda931d5fd019d1b1e11086c72e51345e23a853c88971f1439c96fb241a112c9338227003a1e6481e8491270a140407e80a912da1c6ca75401da4ce4834124822708961f1439c96fb24c616a4bd8814b02d63c3c00e850099e31cf489949e9a3ea13ea4cac2eb2d7d0f0e01e803919e2345c4ca8a17078627a2963d435258b44249a64a2793ee0f1451352c183ae074c2ed52b78d961dc2145c70d05154a6601c803f25313476304944e8fcb1ed43f24d1b8d964fba678c039007a346c68e858119e14ab61968f0ea557040418852a1af66595a94fc6cb2bbd28be41883950f7628ba94cc509095149ee30a917e851700e401e828aa4ef03b4118928f2c5149aead98339111a21b426a51ff866a540200ec01d23fd49a600e95468bb700742ed469b803a1a6a612c01d1849498e00e93e8922f007448b4935803a24d2902c01d2409488e00e9802a4330074b5a5213803a5b7a901c01d2d15180600e8600a3b70074975455b803a156a89cc01d227146b600e96baa3530074b48519f803a) (q (ReplayFast.packedGroup 6 0x11bc2af85690ada1fac94d83f30f7a1cdc8cc81a72012539c09282910532109ca968e2509d251ea6a7c29505321a12006c00d29ea004a6a5cd4f0e8e352a9abc04b2ddd004e01f885110ba1294b05801326ad5bbe04c803910a2266442e82eb016d53d642e94f4add753c401b56df88b24a2a71fce330e8e38fab6acf890e8e3e92b69c239066e0e22acec23d1f3b0cd41c443e987d20dba6bbc03d08ba56724cccd7713310b163f58705058a0dba6b7c04f009635ba7bacf9d1f4a08ec7ba56cb836e06d4670881119c93e7611c82411efd369e12597452cd136866d083331b4d3dde02b824501293b667ce8335066e3dda6efced9036a377a6eccdd9036e35ca763c4f120d50f061e0879727e93a1e7638f3d03823a1ab61cdd51e8206ec7664ec7837e06ec76356bf9f3606bc7664bd997b237ec7e181b51df15aee07780e31c15568e01d95a2a0bf090482f56b59d2a06dc7ab564b88ee1f6cb258834ad33594c2f15693805a5a46018818cad17386c0df90f6a0df03cc83744c588b21312b44c15b02b205447505685ac2e0632a49c4590839518e02994629f23585c0674d7790ca524a108c1df042135a66b58d77037206dc6b44d2d9f2203ac0798d2c9f2334140778f9099bb33746d180e31a0951fea3f8daea9773cc46dc81bb1d6951fe5358fb89ba706d46e953939c1606d47854e2182be054c710507580a603dc04a480d8fd6053440687c1238941be0728e0a9b9f52ec7204519a8fe14646e7506da0de41b483a506f8c7e18ec83751e188da4e4a66ec0eb01ca33720ecd1e12c4907560ea81d9012959ee23b85e29c4b314c39b8e25006d59ce31e9072aa731c243d09538abfb37547cd81b51d994e4e0819392a7930fb49e44e25abfa53c40d24d639c7238940da8d62ac53036c08556119eca58a47ee558b881205d4ac5558f82b2563a1c4c15b2c220e22055c27101560b82b31c0e71b5d592e36c8c530129580eb0184f8ac5b01642328094ac5306bc785560f836a3a4a406c7eb029a2034a8440bf850a02fab02c581252957c60258d7a99b3039c0768cd8abb7115c4a955bf882615e2733c04d1ccd56ce31985e2ab573c6c0da8e1cab5306d478b5595836a38a267dc1b519f5563e0ae81511d59389e0a981611c4d52ee71581b51acd4e4eb0b859aa3830144c21412f82b204bc8e0984aa70b0564c1f52e181fa551a82fc4632b51334ea5d814c999b040c29e4cc3a9aa566c239857698b3056c9c94acf8e2e6062465cacf1196330c632863f0c7a33242b58ccc959f232c8168cd50c6e3164661863f19921f7456783ef18da06dc65c4c59993a232c8168cd50c6e330c31f8cc9195e0cd462c8c6d159e52bc3ed810d2ed2334a62cccaf066a05649ba81b7036a06bc4378cb918be31cc45e95e5234e325a465c8cb19012b3e234859702d6178a465cacf19aa330c1fe83f507f633246578639199a064c0cf819d11952b3e66a9385198618dc1fe905f29961f6c66981750e021be43798c970eea1d1c1fa8cb918b22b3c970958f043a0b7aac7c7eb0fde2dac1e98b3ca5c3022c65c879b0f260aa41588c5f01be00acb814c598e021be43f7807725c20f3c4e94acf995e32e464b87010df21bccaf7809518b20a8c07c828518be0b8c1588acea0bf1fac37c86f30bbe11dc82f8834ab17075c04a48cb98b2325c64e8c7318ca32e4142833502b6232a9c2d38507ea33529c2d3850dfe1be427e80f909ee10fc66187eb0f361e4c37986372b1633541fd8c9d07fa563c41a877506e60dc40b38248ab1f33541fe8c97047a03d43f587ef148a29043e4882f17d2143c3a38cd30fb633240b191c8ab1733541fd8cb90f361e4c65783a518e602c41b953858dfe1be427b842f270a32e41e987ef040e1e6c3c98cd50d2a0fec1058370ab031fac3f68634a09b116420684c4a05b1be437f84f6a04f0a54b624fff846e3ffa810d027204208fc118902ca043409c81082352099409e1198241047a409aabed02f0462413a7fec33506723ff2ab8d4bf019d559638285f7284d5336a6689b2a5df057c977556382d61a6a956c2412e01192e32584bf0db9232eb7783a510de232c1e551db864a476a908d04b212e1d1c8524f238f8616ba499c3d9270224cc746d3b9255936466d38f2103763a8a6bbce8d1e4606d46c84d6b9aee06fc0d981bd1ad535de6d481b1035e35da6c1cdbb242206bc6c14dbb9e5e48446da4cdb99b6372c66e82871b75460e8c180b6aac3056c42952f5a5ea55846ae849f1aa1558625084a322054bd687f8d55094a4482708c239047a3fe2524ca4925ea3842aafcd671c5e06ec715555d884600daaa3c46d0a7954fe3cb87e30da21b4c04a4817820249ca1d3c3c704ba1c4440b83a6922f1abcaae48219042245a971c7a525c554ee0b9810713a154d6132952d8e3a1c128e9c25d23a54f3e38893ceaa2f152c2e68576a28f142423f874d127a4804bf29146aa1f11b4a6c54eb83c60822a72c6f90dfe13eaa59c02b01bd52c605380ad05c504b60ad8337025952a601d94b0a94f5424ab3521183624842a40c08f2f1d3c766c58f1d036a3a1a8ecc50723b112ae47584aa9f8b3f142528d0ca8fb3d1471683371e6551ee0f486aaa8db18fc7b254698c7e39d2a31c0fb0129512e31a89eb8e7a27aa84ccfa7213e18fc84c5447890a) (ReplayFast.packedGroup 6 0x39d603f807b0bc536ae6d58e5696c313b45b04dab9d061d1c73a4d79836237ea5eecdab17ba06c40d78d789e4f11cc29e4ea9849e4dba6d6cdad1d5206ec7934f29a9763ca46cf81b51d393ca60d881af1b0d3c7678e8f29036206bc6b84f299b4606ec74f4eab9d5636bc0dd8f28ac1b3c2c73a91831aa957c6b5f8f409be306f46f855b3a33a3e6aad4cf6b035e3c4aa7ac70309ed53760db81b91ae951ee3918206a8cb3abc0e08db2a7873ee475581bd1e514eb601d928a9c3356a470c53a984da45ba7dac0a1019d27c607a815b13e12fee3578bfa9e0301347804f8b9f163ed29d1cefb2aba38fa173c36505cd0c861908348a6c72dbc2848b749fe3157419c83351fe107f60fe8036a5a70134af84d2b807e00e46954f179e2e4b4c94dcecb035e3cfa91ec09329b9466612994629e5b3abc7de81bd1e59418eb0684a529f93e2e7c587471f59412637a93c29fe71bc4bb94f219d923c826c2cd852b650b1624f89f0824f0b141fd8127058a0fd4b294f21b04e00da729c3732426108c8d8480dac325a12093c825024d19a678784fa8abb3fcc82483371ca5049e1628669101a532c03f809308d211bc9b183f520c6049c09987c106e63c84193923d2751049e83182c50cd20fd4a65936308de11a4049807f101a46642ae81930e7a1f04093913306e63c84193923d89da037471f519987ea3b62831c2c50cd20fd41fe880d29964d8c23480932c3e1cf427d870305c63c8276cd1b11d7e0dca718cb9726262e3a6d3cb810c0e2e0a14dc3e528c90a4e14d8292901b209416281750cd220342c98e312856532c6d3846f0d113a16171870309f520361628669104a0fd4b29880c9ba30f145794c6b866a3162406d4cb2ace024c3e091330062047c6358370858b203416287eb06a61f04c278dd1034e1574a564dd186a610942a58dd09c7f00dc76484169c6b181c3058bfe9c631f6cb3d4da782d659ec2f1809308de59a4018814c901b0f7c162816b2ca620326b5ced91c6238d41998e369a9708e462c4d2d9fee0ffa345d62f2bfd133e384955b06a31e9492742c5a8561d0c41282c506a21a2c3e0882b07be34b440784cf28f534b61ef84cf2266539c37894c70d051a2e1a882c50fd650ac3a18d2d0ca2204440584cf0d1615840b883ff0496369c3cf964b060e4dba345c74328561fac41282c506a234b4408880b099e1a2c2ae81a307fe092c6d3879f024a11dc33e86d903ca4dbc629828f20c534b61ef83ff1a5a0f7ca7a8133285635ac1a88743104a539c686824b2cd200b49dc839b031934b61ef94e71ad60d44162882529ea0ffc3a1942b1a1a092cb3481ad005a00c49dc86150319343623b923c8d170b140d64351904a1a2c5528651101e202c3f587431a1a15a41a84d0d904a1a2c5528651101e202c16287eb0e8634341a8c1770d124eb41a891989a1b15b40d64cf79a5a3432345caa51022194416288250e861a2c67b861f1d091aae0db81b51be11a2e3458825154a19440b8856d1a961a22345caa5101e202c4088651058a20940d6856907fe1d0c355858f261613c434495d327461a2cc038e3e8d571d0c344847725361aac9d1868b00c629caaf8c0512be133de328863319ed56ceb448e1f02aa38d26a5c6332cf534ae6a58d2a801b12940064d2d81e234b2686cd2d01ea03b46864ce9807600f401c8ce89d0b3a140d64aef809a2bbaa7ac2c529ea15ac0d154f5858a06a278bcf6f035e3c5a969c7471b2535ae16284cf8ada15a40d642c5904a50ac3a182c51056133c408880b101e35ac969947b82ee0934a3d967b2332152c1a88dd0a8f756446c497189f8336dc7e08eb2a61711a498552d3904a20ac2678d6b02ee0b143f592d306a24eb27e0c1c11f814eb6344858b2cf54b4e6b584cf101e202c41582c5104a1d0c344919982ee531cb3d858f0d5535ae267880b10220b146b58195033246c41b94f09ab5e35a26b5c4cf10220ffc2678d6b2b5e2044165836e9ad7133c4088d699ad235aa267c2c5099e06540cc8ebf07be4ed2747d69104ed330e7ec8e09036a3c2261ec5510a9a5ac2267c4cf07de33c2267ce8f198605c4415882507e6133c74292d300a656b4ad79017090a30f2742d6532eb5133e080882b099e3a1418282fb0d3656bc27c4f218f821a1a661ce8f1e421d0c0d3882b0aba330c1f982fb29ce56bc39e84fd09f2594c20883969e431d0c0d3882b0aba330c30f8e851d1f0f7c1ff4e85a90a5b1405293ac9c7f3dcca4085e29b5306f47904d939ec606bc7844d89ab2256226b7c04d1add2f766c981b51d1d29ae6be8a6b1ddd16ce0798461251512d601f80f32dbd0b16412846f17ba194416281772b650b162d980cd018a1fac5ee880f2d82157c405879f03d615b42b48d8904ee204426384b507fe0b0c162451981e214625eec5b30846031425e855f0ad22f741ef94e723ea032caf14d89876e069a6b5cda91ad636240e08e849c7338fc71c4e2580fa484a5eec7bf1ba22f749094e218f7a14622d9c82b0b65353e0d781b71eb51cde07896468b6711bc41283df2d3216cc3a1882507be03240bb83ff0e6e353a6c2c1591c4118be6be87471b0916ce2af85690ada20943f58e2500f2030417287bf034e04942d9862f286606322d9c7bf1ba220442d9840f242538962b4856d20111ef607a96628e6f)))) (q (q (ReplayFast.packedGroup 6 0xffc1e687070e0a1dd4c0a82770d5a00d40f597230aea1e7cb3781952c561e9c27d8f01078634bc13f880501a225bc4ba85e710f65e7410381c5039251e48368fff0006406484d9119066660ee22995ceaf3b0f141e3979d278a2b8a383c70728025bdc20a54018f4250029d4c733091e1fb438a8a0727521c12860d81b2a56095c86098358c165e745b7982d87922b9abcec3c5078e2b5a12bc48f0fda1da4294852f2f3a402409c8095302a0e441ff82d304ad60560f19814b03760648a58267302b45bc503c42726e514de5038536a77b0974b7051e7a182430a1a5c34b219d3b567df90eb0c7643c21d4c315075130ce61991e69d5f605489643a7a2e2179c1d3427f9daa09fc7574347adfa0d1a861d0c91f6218fc8614537b0363f92299c5370a660252860d3bd0c7618f4860582784ce00dac0dd11f0c7e4492c0cc54d27ca17ea88dd213157530ce6198fe30c723f72503d11b140e3f7a8a5c7ed2295446e31d863d2235605e0819262b02b3fac31d9128a77b3ebc31c8fac86973ecc31d90ca83fb4ef409e8ba90f3a15442a781ad069602840fe58079cd2422419b900cb00736d40e08eb0af3b1d5cbce57a787a65e9ac00c4d10eae1c12bfccc310c12300aa8ed51d17715fde2728f289fff08f47ff579d8ec61c12ab8c1032ae15baeb4996c9023a5baa78fc60b0c0e2d12744c7172f3a30da6c6ce891b1a06d478f4f2d974e3cb458c4e978e223a5a7acc80512de45c42f3979305660e9c56e4f2d8f423bce38883151d2f09742d84df59d2e3cb26c0cd81036e06d46fa4d819de606e46c04e979d2e06dc0d78f589d2f3a5c0d98ef2a14b1ccc2804d3181e203ac6984f95847e08f48524d2f9a5e3e540768d0e9a5f03c40758d2eafcb11dc23987789c8711bc72155e9a20657a48884a43879e290abe6c21d06dd5f0e029805909f15ece1138036aa334444a8c9042af6309744db47f18ff61fc43fc4b778e662ddabd6c927242d5cb638b972caf4f0f5459e578f8c0e1902b22cbe9079e2daa4a5c48505a2252ab14c1b321ed576689691230c7a3faa8fdc70923f63c0a917c709245d50367f28f13036a385274ec7092bb23c0a743ce871d233a440de81bf1b0d3a466cf81c11d393a1e6fd8ef903763d7a6b8ce871ae136b622c96b69b2b06cc87340d993c658a406c96449af736b46bd8d95036a3a426bdc1b1035e35ea6ddcd83281a36eabc6cc8118e606c462f576b98ea06bc6374601aed61802761cec319015e2ec168feaaeff1e849b8577ba1e63c540e08e16aee7484c1b94f179e2e3f12662c7251989050e3ce8142a4d309b493449358c3e24d2bb4cdeb1f65389618e8e24aaa703bcaa94d8382f6360abadc60726b926563868994937f08e44df573588a22692b47c39130a152661179498acbb1fb4c0b529f8a9e609a14dc7c105351ef607887bc9c4f05647135233845e5972243c4872d1d20b6416929ea4331b4ca7c4a8f891a2a3a15cc727057137362e59232986f1e7461b488b8f4a222a36ac7230da9156e3f6855a8f871f0c90c4d8b9c2e3f9c0d88f6c9ae337346b881bd1b153b0e65c81b318e537266e48ec2a8773e1c76081b51b8d27e6b9a89f91ae206dc6d143a987a60ea2710ce2121cd0ea6a1d83a8ae9722e41c357459f12056c7194f0180a23c02b9fc6f30dfe134ab9dc7a1249d5ce66428c6f036a3182883ca6720d107a60f481e504ad43fe88390ff20d15a560779848a993448ca64907ca7cb4f9431a4e858e823a128fbc4610d6d43f602c80371d92103c2bc4d4d9a9a447c6ad84a122013896712936e914b2294846d1f70d25354e0af81531dad342e872969520c9297e6858a5e9a6b34d425184a52119353687e8d4d093e354a87ec4a3094a43f2378c6f10dee0b7a7f4d58926de0dc27e2cfe91f2e1d1c7ec4d0b9a163f12b86d2132e195cbeb9780f301e241c2b97cf9701ea3f62b6ad6d51f415ca607980e51c1139fe72a8e7f0e8e39cab8cd05d21a61d1c8624ed582be054c76a5711831618d2681c281050a340a99ed33d2c9953e610294f8a59700ec965551d8c122f3aa67d51d0e9927a624294cf13d21332ad4d5a91fc95c067f596fb9ee206bc78c56f787923742b79d5910d12033c0169668addf065479456df81d203d46ea4e199c323fa27f7c0ed01de41ca6e9c23904663fba66ecdd31f2d336666c8cdcad7f0c1c182880c9ba7374c765569982b2057c72e529ba5363e5a721c47309992b361038adf2d022b32685c4a3093e342a1a1c3431f6d1576721855cad2353ac3825689a9f207fc7904ce399f206d467155abab563fb2a13c71d284d5a1676681b720cd598e68a8fe709463f72b2bc0e501d6339ab25cb550c122d1a9c9d3931fb958367058d550132583287fc74721fd3fc60a8815b1db53aae24296569ca33aac83f4e439fe239441998e4299b303c466c564782a6057c76d560f9e363b343a38f0a9d5740a4347906a9c431d1c87c4d978de25f3228cc5191c4135f67558d7d0362583a6becd97035e35f26f8cdf11d26365c0e08f549be3591c6f88d7cac8f06fc0dd8eee824f049ca10561994aa18245424815902a1c127b2ce0b1eca06ec7854a7d94fa3db2a5dd5b31b7a06bcb0895f10e8e3c6a9afd35f1e623ad40de8fc29ac334cc6b087471aa94d7e9af8f5f036e3a729afc1b326bd) (q (ReplayFast.packedGroup 6 0x60c3f780d90af648c42cd93810976032c21484c7084600dc139950b2bc512eead781870af6166c0c1917f1f6a5b14044814d198613e466e91f522325fe419e87470d7a38621d4d4bd03f90cf641a978a83fb036419e8fb303fa3d3c39b81a6867b0ea40fe800306790ea60fe81a701b212ec1d48f4f1f661cdeb1581af1dd112ee0fe8ba8875307f406c83a9034e58acad443a9800603640fe96210352033439b41fd83fa04f461e41fd800607f486180d91f6612ec61e81172c5660bc6f541fd83fa12ec0bd80d9000630cca6c88af219e5fe442d951d0752438a619d693019a1c7c0d6811702723bec92896a528065afa457c737115e30f2503c835225922be08b982f1aad1cdea8e83c521c517de11e8736897703649db43479b025194b90433d9752430a06cc0d927c9095e1ff87650805036606c8634826f12ecbef40d9a03206b4b1581890bea5c44503817b000654ac06c924720da430c41a834721863cb206cc003140e5c44a959019035a58ac2fa85f701b204dc12b90c3067a0fe485c83479dda06dc7db433d8272100c1b7883500c60914a9291cb068e0c046194257835a04e42fb873306063f1c770852909f611949b94137800657941f990c30685036606c90e101b206242fa87ed1e02426c41a40d9a032281c9b9800302f65c44a9581ad04ae101441783ff275202d41bd8733218617d42fb87ed02522b743d08391026e446427d934b0e2a1dd406c86ad0f3e1e9c3e789510bce22bc19e9792826f11b409b42578e6654ac00183cd1eb2095c949c7150eed3d66861882f1e5b02d47ac8f2c940f18d480c81ad0272281c7fb842b26e5281e0a38a0703fe45ba811c7bb20453cb67968bde95bb430c5ba8ba715ba2cac3888990a1c72e5c3048da6a187430c1e49292a1872dd41e38adc9eb31ea47ac45b18f4a0c542d85019832a5c4461e41c3a936070a76ad74f040d05be12094c4800705bc0018d2fac56069a664c30f2671011e0238e0c8a6f449c78a8581222105be00181a703525574757853702de1dbc1fc959b106a04e4a90416f800606a4aae853702063abc0d38d2f013e139c66483ff21c6037c0b7948504ca0b7c75b8529218536ce79781bd1d613326aae8003035234bc29b84db09ce027c08180df05ae56a429b8cc927d655c2697c0032aba36ea619c139248615c2567c7930f360dca1d5cacf307a5cb21a5c7670612605a1a3cc3306de472c39c869f09f504de29791b6808f381c31f8db280070d1c0d6962b068e55746978047000606b429b85250a3e438c75783f90a4620d409b811706960eac0c393b91b2f00dc76493ba87573b5494890190272405a001c347035a557469780031d5e14dc29188350a3e149424283ef07560f649a58139012a10b46cb85710a02153ca9186c908990eae75785370a4620d428f8525022e063409c9617085a365c2b883ab0d92548a664ccc90c7632021a3d55d1a5e14dc0ca84bd0af504de09b915f012a092c1a35339890a1ccc567830d2c5a13ea871c52307fe1014a0388349a5f011caae8eaf0a6e438c0d681171a5e581c0c38d5701fa136c06f83d9267224cc9dc879d0ec600dc24a853cac0f5574023853721c606b408b8003305e5574023853721c634bc0d68d57ac565032697c0472aba14dc87181ad022e0d2c75780032fb604f4c1a81872c56355c1429607277234bc01b8ec901fa136c24a80df0a7a1d8c499560787e60f64ba08cdc9aaf344431d8d56aabb000c31a55498e820b8a88cd72323e934be76a9119300509a60879808808f000c1348d2f072a011a8f6c7950ae10cae1e892b4808f011c0018835065534be0238d2f035a04e408b8003065620d48f6925122be3fdca9197c0a4a31c7c824884909a609ac133955ca3db011c001832b106a34bc0d68139022e54948248ff323da18d47f99049305e140423392512c0e55242265525aa1e54868af9524865718d475740478006011c134c6350a6d011e00182690e325364b888eaf0656011a134c003061209fc38c94d90306061c13482a3032a5a22a6cc3090e32536461ecc3d0ae953660ca8117054609ac0c654078a4a147c1d0540388da134a9f5c7412a6949862a68574930b26145f24003800660628d6c3d322372bc41e48b78a0db4eec88d5019aa4207aa619c7bb0d0d0f0ebd3964483930f0c0e486390c763ee2001d019000630ca170d4eb05c130ce61988350a6e17d40c487ed0f7641b43cf5019a666406288ccd810c7643a60db81b91afd129e13384a722dd406680c9818a0bf058c82f50e382063ed280cc00320324dcca8790e1880a0ffc861c395106943067b994d8a033000c0c4901921372aec836ca07242540662a687ed106a4dcc1a7950f08113ffe1ca83fe9f7b19fc0a34f01869e1022697d59b032a15ea001d17f00051c1e13783d924c112562368467082d0f0e0e490e10c7a3eea13fc76927d5033e1c983910129000e999800330360c3c13f964d03521254067427f861a0c3cc0d91ad0272025418187ed031258ac2948c330a6e0fe41f987650eb217dc382827703ce0dba001d8193036000c6198257881214a42979009072246da001d3a9218254acc0d825721864a4400183ef039207ae1e994030792501a0e4d0e921c618fc7de4003b03654ac860825721864a44399848f105e06240bd854d0fda) (ReplayFast.packedGroup 6 0x474a1c2c233070904b611c812ca6ef08e49bb45a181da1682b22c61f2ba558a601596c4ac4304242399196ac33056c88056178afa471ab03d6192512182c5274a5b878e296aaf3c61f0a794a863a092a0aba701fc03c853cab7f03a493755a9afca178a8dcd1b92a520dbc3e29726ab2b0e2ca94558f88c6597a9cdc54d27364982ac3c4ed0e661394afc8776aafb1c3ca005571a1ce18fc8774bd18eaa2f42299c30d0a6555760aa815f1d6932deac08cb69b1b057c6c655599d9215d2a9cc05309e24e8a8d2c7ed234943a6874957c940f281c0dc81b31b3d20563f783b510294bc601f92f0aa4b3e94122836ea13704141884ead8e2a5a8a6c6c15502c63ab265bccb70c6935ce6c68d731b4a06ec7504d73836206bc6b94247848e0dca7d2c36f2b0e08aa6efcddf1f4936a6a9295391b523a8a7b4d09b1ed13a2e86890cd0c72431a6c7ce8b036a363aa9cc1b703663a2aa92cfa91dba06bc7a44d9b9b3643baa91cde31dba06ec7a44ffb8ba205e211bc23d046e3feaa90c7c706e95476a9a9588aa2f08d48e0550b807600fc7375271acae438c68a50fb88da545a862c5cd087e11e2836cb0f05d62d6a15ec72d057935668368d58a16f115422d90faa10b1ee42e787e69aef1a7ca24423b847635da82cc54b0af13ff620684512bce10e27edc63b2fd93f562e292710a353e663ce85ae9cc3058c0ad8e609f17056c7c54e27a18a432a70fce271c3d3e2e0aa8e228b5716ac02c90589c773e2cb6a83351c71387eac78e3b02ae387a7c9c10f265d1a8e842869f0d4539667ea87cb1fb536de7c987cb1f31368e85890810f9642da2ebcda30e8e36da2eac5d70baa02526bac04d009635d2723cffd1c8e0ccc72c54d9849e0822a62c45f238d526e127871b2d2151b623394968ae714242b95465a42e080a862d0c50c7e3ecaa2ed2b9157e254436f97fca86b19043e685030d5a2ceaa03d73d0d09500e1758e9ca7a316e458d53cd8d5e4b128a4c72d04b645229e1c7a90f4229ba937c45324dd4eee97c9559041d4ade38a92b693030e542da89808da31b44ac8846f0fcd4296029805921491cae33a872b2dc14ede01a844ca6a71e843d28b928f6f1f14b829601088e5eca29ac7a12f21134629a871709a109be13791768eff1e843d28bb28d931c34175825b05191b169a996ec8bdf1dfc2f742218f6e1b24110421f843e1b24b5e432b82f60caa220c6c508811e363d087cc8dd71ea43d88bca8bdf1e2c3c2878d0dd617ba063c8972fb207fc06353b183fe415a063c71f018d4bf697e96dc86f31c6c1bc45438cee150c4a453a99226259ca2752558f4a49521bcc42d2d45091e12383789287109c20b976f085e1ab44a153a78d5a07bc82b536d8d5e54e299cc7090f421c94ab646fb8f4a4f32220c4412e09132e37d84caa51f05c498551f581d25ada876c42d21d945ce8b9832a9c7f17842ef90169333012c4cc42218442580237dc6f50df61dc2710cf0f1c7d313e62797e69b6738848334397872e47d4adf47379b661cdc7df501981320abc80c5247a8825dca312c7c107be10041b882450c49446604c980e9c77389cac78e3aa20300ec9d38abca1d308cc11e9028a1c7595c0718db8a1bb08f40739560a10b11acae982489e973d2c85781bd1dc533ae01d803919d53cae11e823f21093a3ea7c962c9be7093410440ad815a3a3a457c8af2785211e4238c4887530ea47958fbb037a3ab26ccd3b12d920c826bfcd991afe3bc40dd8df29aff06f40df8d7ea13751b4798506d9a2a18fc6aa42e18e8253ac33e89e305c1406611e88a69eb350d47f54f5781da08f42d04eef8d9e1b3404a433d867a3bbc7dd4f2dac523faa777c33d1e5606fc6d84e95813602746734e939d263dc26cccd991eae070474a4e999ee243546af907d1d02445489889d5007203b40ae805108aa08fc9474e93a0fa357c74090d51d26429a2d0c2850b422752661c11119853a4e55e945d13a937de75b94b49bd71bd437d87749b8b027cad78223006d0b86ac482e09b671cdc6d94d9ba1ce18e48794d8188e209226abc45508c643726a7d0e92f0933ee027804b1b89330e19a9812988b330c0d98c4499873d6c0dc8d9a8e6f1cdc6614ce586063b82661cd4f1d3130f6084876d1a2d30ce7f996489753409c14a802d2ccd281e7988db9037e3f0a457c8af036606bc77748af9eaa06dc749434b8eb60d2a39bc1b3035e3bd225dc1b1035e35d21d4d3d12d690cf619e8f57036237ca19ec1b3037236620fed0f7036e3c6206cd5951ac9000e0fe922103fa0364001833d224a3f940b083a9032a58ac6ad8f1301d6074443f888124fa4a0c9b6910f0976408c50344bbac563c4c6ad8fe5219e355c0db90f107b23b8427090792232447c14295b722010ea67f283a903590a8618182a0875339ec8928161219e48c49c095af1c2a03949c281d1066a21fc8508869084a204c789433d897604f40fe84bb2c56061c8bf80d900060ea439b833d1f0a4e0219ec8af000603640fe917f09760654b1583a90e6e0cf421684cc867b07f40c3833c95f7344467d8ce4867b58ac29280df03fa0364811833c915f000c06c81fd22fe12ec0ca962b0752491c39bc85b21c61cdc1e48fb31dd206dc85a83d92d06592a39bcb0b0c122bea263cdf71dea06d47df44bb800607f41d481ad030e))) (q (ReplayFast.packedGroup 6 0x654699440b805e3b3483e81cb2bfa57c405397c12f0a074443e88dd209e13948398e11009a4bbc7fc888100a65a1464c928b255a08b4874907f03c20b641158d7706d21a348358125086e102c01b4e1188a63b1a017c02f20f921e6b309068805f558483b81cb005e18fc83984e51baa06e48338357081100beab09077005e15f42d1906b10f23d047088e570076453422a80512f0a399c945514d81e6039483984e51ba9399eab0802f0afa53a483b4e1180a25e140ca81971a6641ec01c80eb0c7653a47334879805e167464c81b32c6e419a1a0c36721d100be017907309ca558483b802f20e6085cb159509029a05a48278e5700765e1445f8dd501ca06e4833836721d2573c19a9060842f115426e906a805f58aca84814d02d2558483b97850c7e117c1a0802f006a085c45f8dd50372419c1b390e92759085e83b845f0c7e03cc0b4904f2c56395c01d80892f0a326427680df0e8213c48358051042e0b544f193ad0482384433e907e842f41ac0289135055241dc22f808f0122326481490e9109e453444c8743042e2a9c7288ff90db219fc33e953528aa5a8a1a0d509029a022402a97af20ce06cc0dc8f411baa029c43c934b068200dabd7d56120ee117c31f9509029a05a4b15978506ce40a4874804f275b03cc9d68e56aa1304747a081b320ce0dac64c9508aac35ebcbd9907d20ce413cafd95d11e82043408a83670362395c81490e91baa013cbe084e509e241cc83584532ac15f0607984e520e55efe83f867f20d15ecebd7835720cd5ebe0d98f412bf641f2bc2cc9902c2057c0a9815920ee413c76696231cad440683e81cb09ca13c4839967320d641ec0288453033206847a095f11cae41840d9906706ae0d9c82790e922015dfe38a9262aebf095473b4e6788aa399c8e38ecd0afa58aab9fc61b03b65efc7fb57359c2e3804b9a8e0aa4b31fa492c80b48b5b05243e385d10b595c0e2b581a8ab4318e48945469a8d239e284ec63f213955ae11982352151549e21484cca863187c7fb9250a7ef11dc1cc8094a75f04e47fd51ef8bba17647e345878e7a47bc2c393aea6fb05ec794536d878a0f1c5635349a8562b8a96dc62b2587049c93a52af8a5618ac33852758c3619ba693c4e92f512fde93a93491f8d2fd63d492b10a561ab433985b50f19228669383c9078a2baa144c71109a222841444bf3880610241e692c297e3015496d4bef8732093c0cd814697db049c9fb4bb5ac5650fa5bfc42d0c3e4d82245c6bb255e562482b44878a96544c216871b25f2561409c936108ee02542c780cb090e5cfc269848b18492d0e391936c8f6f5c1402c87b695ef50ac5f68bf30e122bdc5da8b7f05422fdc5f7974f15422d0a5f6c2a117ee2fbc413984c95ef0a845fb93df17dd0a861508bf30e4a1c245f781db17da50c45da83d323a6264457b8b4307ba5d549be8bf117ea1ebcbbf543197da2fbc0ed82a117e61c94384978519262fd25f6cbed176a52f457b83c92a4d2fb61508bf30e4a0f4c8e983c515ee55445bf42a197de0a845da8bed078a0f1c5bf95a115ed2fb61508bb52862242c5f65431af5e2fba150c2a117de20cc0ed94bd28622bdc1e48b7e85432fbc41981db07ae0a8485c83d5168519b630d866caa4f50ac5bf4befa8562dfc5f78bf728be2ed4a5e8af728a65a0c5a1545f87a645d61e289a3056625748ba4befa8562dfc5f797470f820f7c5f9945f176a0f1479d895d2456461c376973717d91bb630386eca8bf2fbcba38bf30e120f7c3e0942b16fe1e94525975d297a517c1928bed15ee514c0c1818712b6181ca028b432e065d7c4b2872705d6549c3db4c43a42e310a47ec913124223f492d8643035e48ea8dcc38b237141561fc83f717b1134638887f683bb186424284d11066186424287170e662274932956b020241542ee81dd26755e9ea158ac6894f129c8eb579d84d6609a173d63705cd4d1e3d093469e5b3cb47b85773aee65c028d7c719235d5e4e38a8eef0ee1577e78795b9006d462641987152bbe1aec93286cd23112be6388870f15f15e260bd85b0af0b0f5c9be54038e4e500aa8ac6ad0d5e5452b95d72b12755dce9a5978aa50f08f49438386ae7b5d04bc557338d5e5f82b93c7092fc15c86388870f160545263889148a9eb28e494545ab829616aa8fdc72523f54566192915923d653d2ac3c7330dee1c0cac357118dee1bf43b8570d8e6a5faa780cf010809561eac384faade74d6cb1e56dda71226fa768c1b91da15afeb158d68ad7b0f4c1ea8b3ea4db0c0c93656b7863a0dd258dc7a12f22258c46d8965125a1c2458d88f50daa2564b76804f04621434b5b53cb88fe1c24bc892d127962592362c6c52d4b1eacb524917922e081ab5bc16329895ad60b081571d694236846921681b3036471e56a58e465e22b48d4c3040d438e5b683cf17d53cbe3d487ce988b438c6228f2f037e36d2871cc451f7d281e1e68a068ae718142b945b1878a16c2627cc4f09f137160298dc48c031e743004c378c3e30da3c3c0b321c50e160aa838482871e540a1421f8e76087a2f4c609124e47743be847f0f0e5ccc2f453c987f64f228a3c70b228d49de01c9276acbf4be4b79532d82ae4cb247dc7b311f5255623589549ccf11547334c37864630dab25d4412e193c7e78f964a8bef057c2fb51d38e22) (q (ReplayFast.packedGroup 6 0x37ea4bcc07d065e009cacb8dc304120094162805506f6008c0e58def03522f64bc5840906120f7ca5e818d134e25e431083c5143925e603c807f0a7a03523a9c1af1b3d1a7e19a8dee870b1f241c342c580aa361c02c8e031c36160470980571b8e08cc0aa88bf0d3e382c22983850c92194c70b8db920de09a46b3856d058a38021c2c69f070a01546c380591c061604709857d06f639d43e487bb0fc61d4c700856d0cfe308a34fc0551b0e01647018e1b0b02384c2be807b0d3d0e1602a8d8700b2380c70d85811c2615f403d869f12f2380402a8d8700b2380c70d85811c2615f402b8dc7046601ec03f88bf1c160e142f186490ca65cd46dc8893135d25e602a8d8700b2380c70d85811c2615f403d89790d3f193c34f971c92f301546c380591c06386c2c08e130afa015c6e3823300f601fc45f8e0b08a60e142f1856d0ca6359c6dc810f20de60221c2c0591c06114c02a805706f60dbc6c38dc70466055445f87c90f760e141ba88bb063a25e464c92408ea7382c02a805706f60dbc6c380591c06371c1198155117e00fc3a9838511761f6464cc8092dbe0fc46dc4753807e01647018e0b08a601546c3837b00ae0dd46e3823302aa008c01488bf1bde0ccc6e191c91c4a5aecb6f829519cd1a7e02a8d8700b2380c2c08e1306f61eec3f18e1b00f2193c34f8f27187a1d4cb1d469f80b2380c02a8d870b02384c03d857d1c36193cb8e87c900ae371c24b869f1bc20554119842d1c021144206841b25ee236243cc8b7070121be9cc954e8d3f15f42c08e130fbe5c72348c22d0d2208c46f0802f08ea042402283eb17b11a4622a8233117e1e1c6dc815900722134449924110da33cc1bbcdc30cfe26cc70042d784664cba10bc33909a9035e22f8163109d02e6399959a805f00bc7cd80d7042e5b0c83e84e505ae217443b80b885af085c7a0802f1f360ddc0cd8d330136067483d82d720e502e610b8f41005e3e6c1bb819b1a66026c01c819d20f6035cb6180f902da3b340de906707da413c0aa907d00a6013427284f120e63fbc8358e110946521c05c907710ba2144956822d0d3d0dde72b802f1f36035c10b8ecd1e8206f483383ed209e044c830833503a654040178f9b01ae085cb618ecd1e8206f483383ed209e03e4029822d21d2090404a82d920fe1afcae24217a0fa00bc7cd80d71d9a0ddc83582170d2241ec4378dd500a603e40c884e51a6641cc7f7818f08a6128c72b81510a2a53f44a9863920d208b483b81752c7d21be0178f9b1b3200bc7cd80d71d9a07048ca904f02aa1a4483d821706ee41ac095886d0322217c01d802f1f36035c76681551a66026407191832c163b1cbdf8a48842f00bc10b8f9a86ef00bc7cd8691042e0dda348c02f0d210dde0178f9b06ee41ec0178f9b09e237540c78e57005e3e6c06b8ecd02a2102c26e907290cb0d8cc27469f812a11dc83f446788d635dc34f93b686830584bdb421781ae3b34089810f1b323d0206bc0d720e6041c10b8e5702ce0d040c880b1032634cc6ea907b01c62194227847308da119c83b906920d605748314865a0c2015404a80cf045a31ac827434181ae41cc10b8e57068205740ad9077209e11cc4374341842e395c7a0811101ae41cc1a0904f10ca21be06b9073020e015406748659cae11b4233906920d61316a66812a86833d04262886f117a085c72b834120c1131610b949f1cad035e26282171cae072c491904f20c2035c7a08abd10de22f41a044c5880232644ed907c81af064469982171cae02c40c98dd520f64184aeb885d1172035c827834182b60d0206bc0b11baa0644699819320f6575c42c8865013203bc1ad80d723290d061bd833508020d041c040d7a0520ad406b42939fe64124a9a4217898a085c1b18400842f13148278c99022a059c72895672376066cc27819d06ce34cc83b907b205243a402782171baa0a4c43c8fef09c213942a585a88527117c22a829320e5085e0b1907b01c63ff48398879042e41f243cc1631932004c43c4ffd81c600e495d95d69ca31004262c11502ce32640c78f41033a41ec1a9907d053a41ac0cd8d33013658ac2be835b237601540eb966120d212942068ffd098a39444e89072a20305ac2e5944c9ff311d4124490391020df44814ec784824702733c6b306fa55326ccc18f1cad145625185152e0e04aa205d4a12bad0dde0c88d3285af3fbcb2c429389c241aa017c1cb005e57f483e84e520e63844be0978505ae41ecb39829303a234cc44184a32ef90b5e0e5802f2be20b5c0cc8d3285af00bc76681cb2be257f483e81971cae043cb42837709ca41cc70897c1009a102c83f82d73011102e01781cb2be2065c72b8377039600bcafe8ecd20fa139483997c12f0a043c409886910fe074431b863f20ee05dc3ef930b0ad241acb20906885af08d41aa9028852700bc766907d039657f4b4295f1193203dcad695af032a13b427882d905ae395c8359029081608bc7fc82931f6a125cb609106881700bc76681cb2be257f40ca8e57021e41f427290731c225f04026980886ef072c01795f11cce102c82781cb005e57c4afe8e671d9a41f427290731c22029cbe08053009a5e1488096731a6641ec0cb85f31cae3664830937510da217c1bb92411ff243a4120958920fe19fc13c95b720d1399e01d80391cae) (ReplayFast.packedGroup 6 0x76c066861d027204cc92894310a625cfa0eed221065a0ebc504919f173a0f9c5d983e3124e2e240c381830c6e076c53581dd271a57cc1eb93b921ee54e45ec41dd865a0ebc1f38bb31412467c5ce83e3124e2e240ee831f0e4a076c49a8ae30e2225cc4968187118a19cc7c2850327021d341758b2e918b186c1d743e7a7be0eba1ddd3070c124ea21d7c32d075e2cbc1dd93bf17650eee05a83af165e489c91c8b9d02f6181c90f83e2875f28241d7927b17390ebe05a832d075e47945d943af8e5a29ac4038a090c0e4b7490f8b8902f624d4a818378865b28241dd8ae3118a2dec49a8b8907ce2ecc41583bb15c623145bd83af173a105450480b510520f6c4f1831f272e44fc9dc8b2f0e120cb43938935030e2e2401b917d0a1224f43a486ad1267109c34143e7918a2dec1d78b9d124e0f8a1ddc3e7063e23145bd83af173a10545048833105202d45d987110c0e24cc597872d077621121f3c743144220d44628b7b082a28245d5923507ce3a34b8b4bab965e0bac393825b144202d413c88c516f60ebc5ce914717120f6c9dc8378944320ac5108bb3118a2dec1d78b9d077648ba510c3af173a181c4628b7b17560bac5104bab918a2dec05a882b17660ebc5ce860917121c341f18a7992e624b4c15869294d70f54510d453165d23161d78b9d14420f1c5718a7914d623148b6891312d2060490e924a94f30ebc5ce86070c1202d4a418b8894d70ebc5ce818114d650545d94a6b94420f1c57183af173a1054414831f0e12278c59788c317c21e0c91649e38fd624a413289e32d9d28861d78b9d1442242c0c08bb314d60ebc5ce80b50c0e1d0c781883512ba48ac8c3925b25fa2e4c1e6965294430ebc5ce882b12162eca1d7c3af22d202d21d7c415141218dc5108b890c161c3c99b86150c6218b45d9883527ca2e4c93d8cb702f61ec45bd825907a62014a05896f0f060eba535c829063d28869908a090c6e44e45bd8a210c6220d2510c61709121fb420a8a0910522ecc1e9854d23ae28840bd98012366129c57143e3a872485c59783e317552886066939f272a2b8c5bd817b231526be7e48dff036a3bf2432c36b10c925e60af80f117211aaea3f86ab14d522be30a964d031e15ea43ac13323751d2e11e82410e951f0e3e397cb18491e1e77b81bb1bf11d4eab88fc28e773f0c6bc8f5e8d23035433445af8c7222ba225c54b14f10efe77481af1f650dde914844a844b1f1c8bb8229226a1cec112827108921f0c909814b28a10b1601b84271d59085e22a929480d737bc0358db9042e06441628de100aa0fb4743421780d636e402c8e0300ae371c02a8d87004e01f445f8ce70072085c0c7819d1b3e385c74a811306ee3804228840d094a0efc20d88d111aa20dc42e81df017a52dc6e143bf99ce01ac6dc8217033a385c1bb8e01094a063c6cf8e95058a378402b8dc7065e0d141df8dc286ef01546c3806b1b72085c0c78d9f19ce0b146f080591c06015c6e388bf0f0e15b4709815707ee00bc1429276842f339c0358db9058a378402b8dc700aa361c6b383771b86085c2d780ed07ee00ba1bbc28724d5085e70080551b0e05440878059098a380a035c0591c06015c6e3802700fa072c1bb82171b86082413c875319ce595c43a8d67035a16bc700840d12f208d4118806b1c3a00bc24b84a11c161a4461e865b1c2525e602c8e031c02114402a94ef1b0d16be02b8dc70cfe387411a85ae90eb00e403e8027041209e402a8d8702a6016470180571b8e22fc43a8e010cfe15bc2b68e1d1c2e384c11a85811fb521d602c8e030f0e00e445f840d1366224c46a884d10ba019c0358d9f094a21be0cb8e168ea70ddc10b8dc300fa009c10480571b8e01546c38295005e08c4078886f0ea6359a437c0551b0e016470185af144238022d7c0591c0601546c3867f2bb6387210bc0551b0e054c02c8e0300ae371c03d807d007a08bc2d78e0110de21d46b3926b042e09e443691e11012382a43ac0551b0e1d4e0ca875290df16bc70080571b8e08bc01e80551b0e054c02c8e03117e339cb2b828724d6359c2b787870ada385c70985810c76471a2d7c0571b8e08bc01e80551b0e054c02c8e03117e11442d78ce72cae0a1c89d884d24d6129493e8d671c2e569c0cb8d9e8b5f16bc6b381950396015479445af80ae371c02a8d8700b2380c03d807900fa01fc93582791f22125c533437780b2380c02b8dc700aa361c03d807900fa01fc09e8d6706ee595c078906f005e21bc6e1926b04f247842d78f9090df016470180551b0e01ec011807d052a409c8f085af892e299c7004377865e01546c3813d1ace135443688d70076054c02c8e0300ae371ca8b8e1d0b5e0dda34fc67f1c0116be19780551b0e04f46b384d510da223402b95c31b8d0b1602a8d87058a1a7c2d7886f1acd1e1e22884551c0215b470945af827a1a7c162805700aa371c1198d8702aa0dec02c8e0313da0dbc3e3854b0b5e15b42b58e011c2e114443a8ce7001a03b43c383f1005d21d602a819b2ddd1a7e1bd802700fa0cbcacb8dc304121a7c14a8def066a359c0cd84088d3f21d434f8d6690eb339c01c805700aa371c11980591c06361c43a856b033a065c7098787265a367a43acce7058a01546c3815512f236e40c78def1b3e044c0a2887524fa27540de802f07e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc28b813d1cd5145e117832f0a2605f4873805921be114c029806b01d2015c81b80551df21d0c024803b02a2135487b886d11c6545c92081bb0a36145c87c82311ebe182c24b870f005e43cca0087550be64adc2b9422f8a2605f4873805921be114c029806b01d2015c81b80551df21d0c024802700fa552c4bd8e6b00760544477851724de23b4118822f24fa00bc80788e104120a546a448ef80b2437c02a8ef908a6014c03580e921ee1d0c4be88ef0376146c7af860b25ba43cc2f98a8725c627d24bec0552fd23be24bdc51302fa439c02c90df08a6014c03580e900aa3be43a1897d12f643642b6856f21de366c2c081571fa925f6074851711da49f40dd88e11ebe06546a4497b893e128487981a11a91203e1e983cf13bd0e3e02b8055071d1e9e30d98228b0b096c39545138f4e05f402c80530e665f9c2c2847b091e144c1ef889d00a601545628a6515361e8430483f122ce2574915937d0bd91e9e0be8513079a227402980592fce123c399858514e615cca2c87a112de179c40787a72c0e501418489928f4f014c02c8a73079a51644b888db0c361e9a407c96f0bce25c446d87a1278a249c98a8a850c061e9e0ed8bf48ae72a4c5308927242e20143d393a48a2701640be80530d96313a27dc3251d4d0c5e31c8d4e82fb05f4be1805900a60154289897d12f60c5c408880f104a02d44d68a930c6613ec53d848514c214242b981cb0d5526b602c805311450c5ebe1817d12fa0c5c41a89ad01aa014c02a86170be61ff46be83f51be10c5e0be897d106a5f0c289897b062e187c06a49c19e7650ac4fa4317862e1c9453a942b138225bcc14880114da0a849878a689383581c90085e72f22007c3c089fd13ce4c744fa49ad94ea18d24bec51302fa20a44178ac5016a0164029889d2fce29842478a93124e4c3c96e8801079a1cb43de89d692f70c7c412883b95822a8c06a925314765d6c30a8a8a8a2705f4be185130f9220d440787a100b2014c318863309f61214b0387972f22259c490883b14aa2a149898a6c9077314c41d8a5727a22bda41dc5090daa5eec538479794ba2a2c9898a768a2705f4be185130f7a20a406a879700f20164531934c8f2f19643cb47bd80ae014cbbc479780a60154362cd6907f6510232cc02500463252289c17d2f860fbc1f983f5079a20a43a187a100f601e402c8057004600a4029805500fa01fc06a860307ae282ca728a732fce298c2478cb70aca54843e183130ad201dc2b58a5b1b0a20340298519009201545048d731e3a35f45ee8453047a4bc2219d15723fa2be4a05443180b201543cb8f98862f185406a417daf8628042188831242e25c446d8973125a210c3d7868d0cb21944326863700b2015c024805300aa01f403f817d0e861c2436c86230c4e0c5c3d0979b2dda1abc4ac8d8d0f9a0ba43de92a1086611544e0897d17220082219c7a111b61ebc35787cd2dda1ca499c857f066216049548eb2862f1c2490b8973125a1ca454985e9277629820bed7c3140210c490b817d0c46189c53b8a69113a249c525417daf862804218872902fa4d643118833151505f6be186232f8619340be847b00b2014cbf3820f14b905f6be18a01086220c490b896f240225c43d786750cb218dc02c80530d8a297453097e70f421c0c527897b0092014c02a85412aea05ec504817f030205f46be84330a2623bc50a940f10760c5c9f889e68d8b0164029889d29063aac4d6914913a510c6418882b2f8610c42dfc62714fd10c6a1597c3140220cc56287a115821abc3d587090e4625fc03e868d00fe1b6432c86510c6e01240298055141e2c5c1bd83ef07f25a9c362954d1fc23f0428c8231086216fc9454b17941651044ef83cd07ae5a045234a01906620c4be18a0100b2015c558c7392cd528063158623150e2acc55b87a915621c9402c80530f421c242f4956d14ae50ac9f191eb14012b8e02c8055156e29fc2a58f22871f0e3cb5b4a6ba41a18d2510c5cb17e11cbe397966a9413016402980551af5268e9b487fa92631ea4aaa9592921f3e8c76b81af1e8923162a5801c8c532cd459b8619a6262cca2c1c5b926461814487922b11f2246cb8985828b0f23f44b3455b8d5a42121f3c48507cd1056242942b065a1052253c05300b25f0c31495d2882b4be4a4d889687cf1c7c38243e38006063c93043afad7e069a196c0cd0c3e5f720eec1dd075e45a45ce41dd87ce2cbc1f1831f075e2e740ee8b7b082a0cb45d9872507a6474c5b28ae2865b0cb498d43e7875e2e741f38b89094e0e6c5d944a7816a0ebc5ce81dd16f60f44a1c896f22e2179c98b87830c2a4ad42478b5687cf0f8c18f8727075e2e740ee8b7b065a185c1f38ae30b0e5dd45d98b930f625b341d78b9d2742140c18f8709141225cc496874d05d2129c42443e7875e2e7430b81dd16f60cb49e7858717650f8e1d78b9d2e8e2ecc05a81dd16f6105450483d307c62cbc39a8c2115c60f1c8d989a302f625742ad925d28d50f8e05a81dd16f60ebc5ce974717660cb49e7943915c625bcbca85e717124c5c3be87830c2a2c5c8bc933702f64f921d7c3af17660cb4a1043af83ba2dec1d7975b01690ebe1d78b2f03ba2dec19681db07ba4fe44988ae2875f07745bd832d14124f3c3968ae303b60ebc5c493591726189c91b43af8c32) (q (ReplayFast.packedGroup 6 0x105403e807b00fe035403c853d2eea203402a83b6826f04dc91043b78c3e29f209bc7ef01aa01e403f83b303b6136429e818f0326152c2ba90590b160edc09b44158766076c20a43b38766189c219841580921ffc53a88348767105428980232eea00940c687ef00a6015425f8bd90766162a25fc43301aa01e427184d9082a144c0119775004a06348f887ef00fa10c49c08311080a0ed43828137097e4d82219c0d50a461056313851302f6012406a8057004a008c02995d3082a18b490684d9031a581c38391af14ea10cc5499137156510ce3d487a108664fcc1ea89c48a27035402980550a6e144c794453781aa18b426c84e314ea014c02a8d69079a01243ff80d51e5220d429185732c0e1ea43d0940122ae1b7c388870f149e264c92591af1429145e02980551b75144e332865517e113ee02c805522522ae488a44a7a30220021ecc73907b1105639995d287b3016402b93fa856f581c0c58a150c1628b2150c04901aa14841508a2122d229a2150c60914420a820bec05900aa3c4c88785812249012606a805300aa012415b86550cbe19ac1ec817d28190f6615b852101a905f60be8a6507b2182454d43d9a2d20ade20a80d507b2148c15b43d980b20f64029817d082a2b1455680d500aa574c53290a5091e2a6c2c182f514fd105620a804887b301241ec8415905e035403c807f0a7a0f6e013942b065a0de21ecc17d158a2ab402480d50a060adc3b187690f42227453293170c1625944b388eb124219042dc8a7f0c5a2a6cb1284190d050ade0be8835009105f60248059004a008c0298055056e20ac41484a7114620440c686c4809305f402481db00b20094011805300aa18ac40e88a307b606346dd438f9526150453d406b8f760e3a024c04902fa0354029805500d60f6420a864f1e2206d47f1441580920f6402980552f150f660be80d50cae199c894404982fa0354295817d0c3616d402a81db07b25ad402443d98cde014c035805900aa03949a785be809303542818ac102fa50ac50787a50c6e076c1ec8ac5082a1c242da897f00b2015c024805509f61eb49a7928b0d660df43e78957125a1d2439087232cd62ada27dcac102fa18dc0ed83d9158a10542da897f009201f403f8ae3238e1a3435794e90db23fb220ac05300d6016402a8455253a3c121ecca2f02f90ee60c7964c82fb05f4ba383b925fe0f643f580d500b2014c39e88a3150a13ec20a928889f7016402988a30e7a29b46298a9d00f6015c012802300aa0764a8c971d024e1f5c8968aa3103213643af8a7d102a06321ecd2ff07b211ec57b860b0e1e08ba23dc7eb0e7a10521ecc0d500b2014c1ec88a300aa3c5402c91110a061604320891d240215f403d81d92e3a049c629805300d6015c27d847b150e1b2ca8c447b8c822474900847a89f72a2c23dc1bb24b50f662be80d500f6181c1ec971d024e4a143189607113a2a2a1ecc60700b2015423d8f051e2218ec55c85b907b23ad223dc60708f6160489487eb0e7a18c420a960688f7016402a910d0c7616e488a934f07b318c454987b527921f920ecc05900aa14da0becaad02fa2a6c30381d919a20354281802300520f6453f854b08f616d43e1447b8c0e01642c88a65085a57a21ecc0d502fa2a6c0ec8aad0c0e016488880551e2a33442818581225a164453283c189c610520ecc47b141e04f41dc817d153607643d08ac5254a15a41e041d98c3e29943878565155a181c06a8503262e0f640ec8965156e1ab436588eb158a58943d5943d268d11ee06a807900fe579c3d2817d15362ab423d81d981aa140c30f976f14ca10640ec931688f705f454d83d9156e2ab430380d5004600a4356876d0d962b143d5861f0aca29943878abf268e29fc1f3c5b5252e1f0a1ecc05900ae1cbc1dcd64501a90b5e0aa82d682fb03540be852314ca2ab4305870f0c2a08be029806b01aa140c02b805520863c54bbd8a8314fa06d41f8819111e200bc88c8d5c82fb4cdc06a84e3091e1fb403c807f0a7a2b040be82592a360f9cbd88a4682fb185c384942b2a3659345079789148d0356117817d01aa0ee40ed807900b2015c029805500fa5f0c31186270f4e0c7c3cb806b28763aaca4189d306220abc01743b9845e0ee406a883b2f8503561dc817d00a6015423d80d507b213ecbc543d982fa0ee4117847b07b20354029806b00b2015c02a8193033a067c7488e871eca0fb41f880e921d2557c0178ff10e8e144c28384530a1e2954a3c94471539144e029806b00aa4d5c67e81bb1a010f6606a805900ae014c02a851307b2064c74383f125410f6602980552f162f6479483d90cb1144e06a97c30a26016403c805313be298c06a805503263a1c7b283f10ffa00bc42482eb136d144e029805509f72f6479483d70cb111ee02a805302fa076cbc5862300a605f402a81db17b201f403d807f1e5201e41eb880c877305f4a1042b78f820f9427d422f82fa144c11782b7244a0ee431880250046063402980551d0d0ee639892250fd60164ac383b8856f016402997e70e064d3402980592fce1a8415b8a4707aa26e215bc05300b25f9c350880e845f05f4289822f0f824aca117c51302fa016402b8053045e2274bf38a6508f6123c350870f1536277c28b8ac50f42459c0358cbb206e0adc4b245178e664ada117c51302fa) (ReplayFast.packedGroup 6 0x45ec00f93171592181c59989a7166d13eeb368b3e88f74bac41284fb08f62cca27dc7b509f62cf409389c1166e208c59c8b350e161814991891312ce4fd459287a50fe9270631893fc843707fc9c5968d0436453a4dec1ff006d26e68b986628bff051ca6081910bfd26deb6881a8935b0f4c5f249a1845e12524cdd4d7028e090c1b749938c6a168cbf3405380a63e8a4bfd57308ea5a7a4bec7c72a8925ee5da8a96928f1ebc445420d8f5e0f44a338973125a210c38489bb0f421abcb5296f512b224c451e820d05de1154972493b83a60eda49cc3c704ba0a2249ac7ef269a48841eb911d071a09ccb7991b891df4ae4a3b921691db1e9493c47d38f52505ca3b87d2914734c47cb80ed1a2122760b58582909305ac66946638e5a516a32fd1352d2e111c219465d8c9a197c331865d0cd920ee17497e29043109c01b41d59066075499d48198c0e1e84a2e43e384c216c2011c02307c508960118224902b008c9fb44878046121a407c02317ed203601191ee818f008c06342c580460b123fec02312691f9601194308faf008cbce47c38046577a3dec0232f251e9e01191888f2f008cb104533804614ca3b6c0232a7519a601186688ec7008caac45d5804617523afc0231c7d1cc60118e208e5f008c876472180463bba383c0231b2d0eae01183aa8007008c00140cf8046033a372c02324a11b7e01196ea8db7008c744460180461802365c02326791b1601196888643008c19046a18046394a335c0231e41196601193a28c8f008c69641d580460752315c0232a7d185e011958a8bfb008c96045db80464b1a2dfc0233079160e0118c0c8087008c0214573804659f229dc023134114de01189d08a57008c93445178046176a289c023184913ee0118820897f008c90244338046484a218c0232405105601191da87cf008c8d443db804614ea1ecc0232c710f060119196876f008caf743b3804645fa1d0c02322dd0e3e011915e85eb008c88442b78046490a150c02320a508be011903c8317008c61b417d8046405a09bc0231fed03560118fd6812b008c7e3407d80463e1203dc0231e1d01e60118efa80ef008c764406b804646da01bc023006d0166011809480af008c1d040558c7618e46d74053a13a425a024d0eb0c7e4392014cf111d6a18fc7854025aab65782011c0250045009e39294ce804b514c0248029004e03542818521004a014c02a87250e1217a492f89bd127650ac3a689e705d626a44c994bd142901560298025004e0354290852b005201244e98a5d07aa1824519405382f6009c0ed80d500a601540358d82804b016438480d50a06012439280290f6247744b9892d0e9a009c01185fd138a0baca5e899a8047035401381db004a008c029805500ae06346dd806b8caa3ca202cc02701aa14ac8b48a8a8053009c0ed80d500a60154014865f0caa0a84a064029804e076c02980552f1600a4013804901aa14ac290862315ee29dc2f48a6880af45a4013c0270092015cbad806a804f012402b802700b20f64543921712de179c4e0966d1515015e035802700b200a402487ff01aa01e431a807b00ae289403b860709f605f43dd83950c3e468202bc05900ae24e203dc02900ae24e450e406b805229b40248027150a150402c83d9153a1ca433a87b100aa408c0358a2d13fa1e944a3402780b20f640248027153a123cb27818b145a0f4c907896f22e20e54035944113fa0f7455789ca804f123c03d86152c9e01f4a158027026d07663ff9829188504de4d3837880fb05ec02c804901aa574c417807d0c160adc1e9945f2366279c68d899280fb01243d880d50a06076411785b50db6129a03dc48f00b2593c024802903162874a2f806b13d90166014804901aa01ecb8e805900fa4cdc30a854d2a5613644f685ff0316517c50e407d809200a402c8a7b0f521e8453687ff01aa140c534860726f24fcc322817b039618d428b40598092016405a807d150a1b5c1ed960680fb01243ff802900f60354b8e93370c2a54ac9f289fd02f6062c5298a2c80b3016409b861500f904de02c80490f6200a41c78a930ef61e9403fd42b03b901f6014807b01aa5c7402487ff266e54ac9f281dd0316517c51f405980921ec4014807b01aa5c7403c807f0b7201f430a813705ea016429e42f580921ffc01493370c2a4f9403d80d52e3a54ac29182b705ea51644b7860b0566279a17ac3d3009104de02480d50a06014c02a86411c1a3c3448d91410382201203ec5b900921ec406a850300fa1904253891d12361b943968725240245049268805138a2a2c1e687bc80fb0354b03852300b316e4024802900f60354b8e87ff106a332c1e0930c8053016402a82f500921ffc06a850300ae0ecc0e581db005201f42da862d14d62274b0381370c8a246c8a09217150e164452b407d8c5a015c02487ff0766076c218807d0052072c06a8503113a581c09b86451236450490b9439139a1f1c1ee8ea6826f2a1452a97ad153901f6a048a6a8053035403c83b303b601fc29e9775009201ec029805500fa04dc40684151d220edc2198be5285625bc0148a2d056627f2014c0530766076c024807d00f601fc06a80790a7a5dd409b880d00aa105474883b708662f944ba89210a963a1c1f881cb0a06008c01483e70c8d10ce551860715150ede1d981db00a6))) (q (ReplayFast.packedGroup 6 0x11c42b78cab136631f40c7819b18e2315c01c80d704a6093c64896a1190d035e33c8675025a322c11982151132013c0378ca900b2466c07080d7194d26ce032863b3096074464880e112ab094c15b488f8cf219d40968c8b042a2254449806f10b332a42b1c677182504b662a836506da04b40b2879f0a9658f2096c35b19360db41b2806f1952318c2b188b7125604b465186b7196219fc4df8c868d6f19d43e5824108c61ada096c06f06b60d941b694370ac6237c6318c9b1952315433b86750832116c20e88d9119a223c438812d190e362496b89550cb710dc652456398c6326c6548c550cee21a44448893025a321c0f0879f00ee158c6098ca28ac7152c6318ca90ac6594463897ef014206b22afc677083907de21e8ca480df01bc6318c5503ee31f432d855f295a326c4f38c59066e321c42c89fd112319fc6584859912a21a4aff8c712bf632b232dc1f718fa01bc63186790cea328c32d835b19162164448465b8cb6326a448c215112a21a444995ff136631c465285972be5196e651889113ce01bc62a86790cea15e44fa816b00ca19dc44a8857112622d44d99493083a0e1c6528ca708ba1f242cb865b2cf632c24f3cc55046627b2448c1210b1a5aca42cc231083f32441fc8cb283ef01bc631806518aa19e442c8cb10a76324444888cd083e328c2af867f295a321c11b8c9b066e07dc9c491a691232164658806f18c631544388891140231c4bf7858d13ce328c33f94ad190e04b464d49e7823a52bc65297ef0afa19dc33a841f08a2313242cc9e700de318c4fe8ca3083e234446688711402237463888592fdd2806032949e93fb315433c86750abe52b464d824113eb08544f6d4ab1915279e0378c6300ca315444a889b10d2222444988e7083e328c2af94ad193604b4643867f19622164bf789d1a93e31c242cc6770cea15f42cb8ca508ae10e220fc16b0cee107420f94931366113c22e8497194e32946588667020e525c2cb8517299501be4e8806f1936315411988591915274608a8c550cf219d42b68ca310b2322c10a8895112626cca578ca490b30d941b6984e80df3154b11406598aa019463e815902c2057c0a98c631952326cb118c6880cb01a403786790cea0194654815d02ae058c6318c691936063c1a9835b06be31c46458215112a49f462a819d033632ac62b809b2c165984651406593a231a40a88c6300d2019402f86790cee06740c7819b195631c462b8113013620dc42c960b0ada328a4efc19b18ad274e0c78c7093a3019402f806f0cf219dc33a89d118ba274c086811d022a31c4631809d02b620e464d889506b6275e10a8c8a93a701c4037814f18aa19e433b86752ace52bc8dd857d194a10e44728899042a275a4e8c07100de053c62a86770cea03e44e99567295e46ec2be8ca50872239444c89d113af322c1ad83651936613c0ad8c6293a701c4037814f0cf219dc33a8033029652cc08a82a918c6056c64d835b06be322c109889b11ce10dc65284692ebe37da4e8c6790cea08524e6ce691c5a06f471449cbab8e512a4e2c9db25b127069ec89348c1f25944b9860e8b3316643dd971c922f33f467381b51a2920f612782b69047541c138865e8fe30f4c8e944818902120c41b47b5907a56c202ac0551c0a18f46d846d586de4d6c1b8462384ea061c1de42f5a69a1f1417a94328bdb2a8431185ed2fe62f122f6d42d1052182c311870f0f6a1424bf983e1231e2f2c3d093c50daa25944b1895d040e23ac46d922b29ce18c45e1847f261e60342f680b302f6020c32f47b58c465fcc5e446238f6a463c2be839b0c52188a3dad42d10522a84989839b179e2f4c30cc5b9278a182c30c475389ca1d4a314c7a50f4201fa311cbcb26222f5230cd7c512cd1816a15847b88f62cdc302839b168111ee00e8b3508f6031c59c85e5103260ac314460588f62c943d1801d166a031c59c86052ade2cda302c623167a186430282068c33031c59c801d08f61f2430c92168c47031c59c801d166a11ec3e498290c3325bc2f393c526d62cca302c0c71672007459a847b164a1e8c247964f030a06243db86ad257225442f386048b17181c3f843778bb20162063d42b08f62c943d1801d166a0ddc4158833168245a459b9311018e2cca1bbc3770c462cdc00e8b3508f64ca430c4377964a0ddc8b48b3686ef11ec00e8b350b162ccc30486d706ed162e23d801d166a162c3da8b410dae180c0ed979e8f6b0f7cbff458b818e0ddec188b40818f2cf4384847b0f46007459a87ad0dae5e1c392860312e2324c46d80c707922b220c5c63306ed00762c58b3903162cf4384847b0f42152c3da8b370c0e1fd44b2896312ba210c46d91412f0e2d043198823003a51ea411c7bf0c66007448b47b58f6a5dd459947b58b162ce423d818b167a182c28486d5283d1af658d9387040d162e2c5818b167a45a459b85e926562cca2c5d7f1168113ee30d920a8317062c59c862703162ce40ed8833246d062e0c597971681062e23d87a10f52062c59b877b0a7e13ec4b8892711b6608459944fbae6249220c5c47b0fda13ec4b785e7278a2ccc99091d703121814a95818b0b15181623d93c516662c948bd971b159113ee9a1924888f72cfc5178b3f09f62cf423d8b41167218144ae91413052485c10386bd2dd11816a158b250f4a) (q (ReplayFast.packedGroup 6 0x114420d411388ea149402c40d58e3610b4ac292f9090a187cc0f84d3248a040c23a86d900b21784be940858506021204ed27d1255025e3a186dc80df092c06a4065812e084c6318113195202742df8c7d00ca315c0c8845d18e101960898ca90426318c04b809d00de31a408781f5009a019433c86770cea204c3da88670132237462e84e103ed044e04b82b504d232940898c5700de31a41098c63021e07d404b812d1946013433c86770cea026441f88391132237c20f84370b7e32c40398c7d042a05d40838d81191509a604b84dd1959044e0378c690426318c087812d1946025c236806518aa12f40818113199a02e4bbf80c30e3204ac13488671962237420f8ca509ae1a12089c0970cce044a20fc4570d6d09a604b812d1946166c13c81030426318c0378c690cfe321c134888d10da135419b8c9b02ee14da134c21318c619e4919950d19163a9464d4213812e044c4e9809700de31a40dd82b4813b025c037809d18d107d604b803b0072318c62b819b022716fc63e409d8b0232b426e8ca4812f04b465181f51952025c01d841e812f32cc0378c69012e31f4656809d042632ac2f981f5195219240db8ca10226329c33b8675102218d4278857d194a114c21e88e70d69084e0fa8ca9025a328c109841f012e523a109c09d0226029c653809718fa03cc0378c69009a065407b8c63036e037c6508cad05b20b3c2788c8b19223294118845304d1044e04b8c7d00de226c634409d812e31f40378c69035e31c204bc12d194607d4654846f00de31a402680650cf219dc0ba821318e2044c04b8c570072026c41b88670a2a317407c8059013a527c631451580de06ec634409d8cee19e40378c69042631c4089809718ae00e4026809b1072225465380ef025a328c0fa8ca908de0194045822d109a22442308cb0812f025c0cd8c62812f07d4654806f18d2084c6388113009a019433c867700761ed404b809d18ba11742be8cad025a328c0cf846f0ae603fc329923d27ca463c06f445d80de31a402680650cf2044c01d86770f6a027462e812b10ce237433a8cad09e207da109c65b03ea32a40968ca30ad232ac0378c69031e318c087817508de329c02680650cf219d4077840b0256317443380f92af2215c02c82a9045a084c4298c8b08c2360465841f580de31a40fa8c7d08ba043c08989d318c5117665381f518fa11742b18c710abe318c032819118ae14540c98caa8a2b03bc22f86390a29158e0378c69037a32841fa8cb28abf157c42c845f00ca18e42b188fe90b300ec01c89df18c511760fa8c7d194e01bc634845d18ba06ec6388193195601940c78c630816196e0c88c5688bb216465641f5994e117c22e8c63195a00ec0378c69036a1ad462e88e703ea196a22ecca700de31a40d78c71032e32ac0ca845d18ad21660378c690b02196e2788ca488bb18fc079845f0072128cb2186b483eb19dc33a8581087104b60968859025a19dc20e888f194e11cc4688c7d02ea041c02c822d03ea318c22e84510cb632c465288950eda2f9c4448c9b1366321a468c88f0b7e329a447c12d0cee524a0fac12d0cee07d4658845d083907d60968677083a05c433c807308b211446538ca5071e32442df8c7d0cb6041c44a8be71112321c0fa828313bd16fe0378c69036a0ad615a8c5c825b16fc63e888f08b21144653812d1949226e0da8c5c825b01bc63481b50259224633c867502e209244eb488f8b7e31f4466803f0d691ade33b8675086d1ad60378c69009a01940d781b5036e31c462e8ca12bca32440788075047a08c464d83551915196e33a845b08b211742288ca9194e32c46528175020e3fe45f38c8b2932321a2dfc8cd10e201bc63485bf1026318a2dfc8d1007e158e0378c69009a19e433b819b031e315c638809b022620da2afc19d1955107e2b68c62856b139465642198c3606b2096c4e118b9035e04f899e80df04b464580d702d20d5c6508219194601bc1168235046232c464882b7020a03ec2af8c7c80df0ad4631803b0432328c06b8169025a322c027806f1952019433c86770cea085444d889911ce107c1268563192216fc653845f109e0384b16865a8b7f11b408480448ac7035c20f824d0cf219d40968c8b042a215c15a8c630076086465183571942013c0378ca900ca5994653846d2336011463e80fd0abf06e462e441f8cf219d40968c8b042a225444482191946035c0b4806f1952321c9198279083e117c2318ca719620e3c12a8c9123c20a0c62b441f8cf219d40968c8b042a22544448c872466035c15a889b12322264631803b0432328c0b4804f00ca213c07085bf19621ad4179841e856b086465180d706be0d4c62a96608433035c1ab8ca102d204b4645806f195219e433b867508b6157c6318115111e08d41188cb11922107446c88d11132237410c82b518ba46642358ca5087215f40a6455f80de32a422d80d706ae32840968c8b00ca19e433a855f11b2233444c8871042a086411882a9056a324462e80fb2696274206bc12d191601bc65486790cea326c1198215112a224c06b85631945035e64d812d191608cc33c8675042a225444480d718c626cc643806f1952226c48c86b7112126ce33c967881af01bc6548c9b0cf219d40968c8b0466085444d89190d6e32c442b887d112a49f40b2888f1946) (ReplayFast.packedGroup 6 0x8841cb4075869e15cc03a90c7025b004c77681bb056a435203ac34f00ea03e46f785991ea6004c0dd8eec80eb04b42cc8f530a0601d41a7819d033615b46a190bd099a4bd404d80ef08b2596c57b927d069e066c6a1803902da004c776804d028206f442690b9045a0fc41f68059005e11dc795412d869e0674866845f00263bb40ab85991ea6140c1a7816d009a434474585211a8600e425180ef2caa2174431928310a223cc116851d00b217142e485810d6642fc23590d680eb04b403a834f033a4d82096c075217a0d3c2b590d121aa163c85f818f03363d4c6a1809b094a106c096960a80eb15b486a85211a8615f486680131dda12e42cc8f53037606f46f78075217116660c7834e89730d3c25c8573831e3d4a25cc34f00263bb40dd8def033a12e203ac34f0ace00e40098eed02ae01342e283f107da24242728fef08ba01d22b3c45f0841157e0c88f528a43066c1a7c521069d104e2788342869f0d3c0098eed1f6e065c209434f9a8643442af90cd03523edc31d803921aa004c7768153009a32d40db834321721394af290c7005e117c4bc90870ae642f42b3834e8ae703aca7b455fa1a243547db80130abe18f486384e50685157e6a1856d217a158486a81a90072004c7768fb7009a32d40db834321721394af290c7005e11644bc834f210d14ee2728013068514867db80131dda0654209c1af1ea50b26a29934a853303cc86380f101d603948308d431bde148414c411f8256219c46e8aa88237064c8684013a1aa32d420981672b9215cc84385bf0026194c2c996ff2ba239940198031021a047c0ad869d217e014416490c708a6046c29d8d43033e18949f2411ba10e08cc11e824104721174819906121ae401c08d90bc8a7703bc42942c98b265c742cc95110fc5004e00982c90836350a164c0130a760b2485f453b89e237bc28ac0e90a6d0b2616490bd082615cc84385bf03363d4c7328111219a058c26242c9882615cc84385bf0026067c0cd8f531cca044486682c920c25944438890901c2059c65a8515218e3a2c07496311bde435c23891988a2b195c25e834b2a8d0b26732805d00da437407a82c8884313948634013a19a104c0098d43033616fc7a98e65022215cc8438163084242fc028845510a6117426290bc884316fc7a98111082603fc2b9908702c6059c278853b117e214c11682411cee435a009c573210e43340b185bf1ea6104c0b38013217e168c29d829d2c56043473284dd218e07dc25090bd0842117442940138ae6421c866816308aa00e40288515248221b42df8f530826059ca4f8e652c5606742be80128a2b16fc7a9809b0ae6421c2098167047a090422e906121ae157c1c790c680274344866845500a202cc01c908702c62ebc8e3801328ae217474590bd2e8656940838515056e093c52445bf8ae6421c20981672fde57ec0c7857d0b4643347308e65217e00ec02884550322350c05881931bde434407185bf020e198496592e500265d0c964883d21791986116824100b211d486b45bfa1a243348638e8b094660e22d2c3f720c1157e82690bc8973139474544139f6e12e42af90cd0c76434431b84130b4a17cc4c783df0c6916967db84b90abe4b9c7a981b10569157e7db8cb50b7d12e62098fb70abe169485f84f10b4a42fc33090cd0a763edc209840d117e58ac25c46618b4a42fcafd8f531f6e06c432dc4f11bdd16967db8cb50b4a16fe0b595fb1ea606ccae895c92172047cb1a45a5882658ac86684551f6e0144209840d0972157e2128f5303660d5c85c44b99cca12e4866445da10e08e422e44b99f6e00ec0b0928b210e3edc0b081d112064e12209cfb7081a15f42c985a3219a42fc0b0805108aa157c732803b0ae616946a1841329d2471a22ec45d200d104e866845500a23edc0b0863725ce18ec868841309ca16fc6f784970972238485e812d90ba23540964413a5ce139420945bfa10e399401d90cd187a435cba1824128ad16962c990cd0b4642fc7db840d0b4a4b9c31d84e521a237bc0cc81b11ea5169686684551f6e05842be928c8ae732d44ed4563871e435a2afc5a51f6e103465a856313b6157a2b1ccb5007e00e485e8d432cc206547a981b306c642e22afd0870b2643342d190bf08aa01447db81610b3a15f465a855f238e4b9c2b196372171158e7db81b90569157e0b28115196a08cc4a690328a77117c29bc4dd218d104e6f78fb7210e00bc65a80b3037242e40d8834321aa3d4c08e95d1219a14dc819901904f229241b5853b217e0a742d1808f02ca104c04884e9286e1134a5a94eb0d2e19f43824413806a104caa282088a770abc11e815f08aa266229bcfb703720d9c85c451583a60e3a1ecd087111a350c01c8107005e03b411e8ec72482435c2288455217a43340ba83d91b02093c8199007149251d42b692c88533521465a829185220a64af644d789ca435222ed087048210f633f90d68843014445f841f89e242fa20dc0ef01c60b22206c0f301ca0b2686382b589ca37ba134d0d10427064c7a9411b8236084c1fb90868237092c65a8115022e046cb3b82cb05923a1a109c53b219a058c1bd845b021a00ac0198e650642562414a8d430426431c1348497094a30f433090d084d3534c21042139a86562413c94e083ef5a54a4f41f5ab3653542b8412d881a)))) (q (q (ReplayFast.packedGroup 6 0x76c0b383fd00260a641fb83f105d24a4405881eb07a60bfc181817d235a070c01881152cce084c01386ad1cee44d4384908d040d009e09092910296530c31a8207272a1ebc38480270a1260b49b141c382ce46ecab38fe903da04140ab85cd02e62554a2240b182ce422c87b80b1022a58acb7f829d0afa43bc0e1819d071e366a0e1d0f91aae090448340b19ebe422c735822102220cd4a809589046640da033d42b02ce04dc18482fb017a01041fe801305320fdc1f882e900ce070c134860302ce04dc1fe801307ee0fc484580b1066a39acb1585cd02ae366c23694448163180c14c83f107fa32f40b383f7016243dcb158593138a366c0ee838f03ed070e301822b03863d7c1e281810c162e7c6048b8a83870f140e1422b8c16181c5e091d717ad019e13c80670586070c1e183c508f61c9c384801f12ca24b4bf1874d1782140c38f80cd08525c7a05ec04103b60ff4009829907ee0fc4a1590c304f20bec18480bd04560b0e1348067a11643cc7af819d033e39ac6a48abd066a5d4c436885f00cd02f60ed829900820bec18480bd285608aa05ec167026e0bec13c860303b604141fe829907ee0fc4058819b2c5604f42be844f04d2173496c908b1ebe352487780b50136058c2e281f712020e3c4aa927d25ea02f2058c2fb07ee0fc41fe81ab287e0a5413482208083059c14c83f707e2063ca1f80b105f60c14020813684572d8c5d38c4b13522f7a020c16726b60b0c0b3935b2fde0104bbb9692808304140c98191031e08ac22185cd028215ec02089550d490b0e0c9818f06e21e749c841c3a7fe2df2058c167031e50fc0c9819101624d6c1fe801305320fdc1f8929103860dc43ce83272cce0b340f582c31cd604b481b900f1a925a6c0ef8860859b4e440be41c387fa004c14c810503b6059c0c7943f2522064c0c880b1023a05ec09f83f707e2072c174820b1eee562422782c3060607b411482cd03865a6c8d683d30e1a0b3a0e1d291038604b48d683d30e120b3e10387af0d2a009c21785030d21070e56f8ad5242e0f4c0e142c399d222fc0f58e6b211604b4807969b1bf6056c11c8ac701a6573a14cc167020a0fdc1f893b92442514cb4383252fde4d6c1b882451eee5d34bd0822a84d30f4c1ea847a844339ac845900f26ee3d7a109cf711d02429c9bb901e83ef422c87787cb21f105ce21596690d11055e3cc879d0f2a152ca5383728283499c0f0842b0d7e59a2096ce4727b9047eb5e90e2823703343f240ef88ee093c91140e388ee092203ac11f00263edc20690d48027046c86680131dda01d486a8581217e196c08d90cd00263bb403a8581217e435428a811e80eb047c0098eed00ea37bc07181bb0abe350a03ac11f00ea06446a180ef09ae431a03ac11f00da046c86680751cca3d4c86a812d033e139474595ca825b047c6a180ef0841047e08d812d023e3a2c97381411bde004c77681bb0425047e0a08013023643347768173217e160403a8e6503ee0d0c083810f02a201344298157023e42f20fbc11b219a115485f817389ba43520a0c14121a9055e23681728283046c8668567025a046c27890bf09ca431c9738e8b032603e408d90cd00263bb42c080751cca054401d8f53033e350c0a081f708e2435c7c9815708b907de0a080751cca004c776895302e708b422e817300b105060098eed00ea39940a890bd094207da096c221023643340098eed00ea3994087804d21aa160485f812d2bee14da096c0131dda01d4732810f02a204ac4388909023643342c090bf21aa15f465a80730b921f240968fb70282421cba1823d0466418481984e908ce1a8c1618bd0828308b40a090d702af08fc2d2414182e6004c77680751cca043c0a8876d08d6431c27883b71bde350c0dd840b04d104b60e5811b219a004c7768581217e104c86a411b80de046c7db82990c6e004c77680751cca054401d804d068606bc0db8f532172579401782cf2516046c0098157218e43541a18453083d046e0ed806fa1aa04b486380131dda01d4732810f02a201bc0a082f72af206446f78d430816046a17bc14100de04b486380131dda01d4732810f02a200ec7db8343036e3b8485c802f09e204ac85f886d10120b3e118823d20660d54843414180263bb47a98141035e3eda15ad5af034505067a9806f025a431c0098eed00ea39940878151009a06ec0de8def217256bc1f883ed1a8613c4017908701de42fc11e941080df04b486380131dda01d4732810f02a201340a082b51ea606ec0de8def21720fc41f682d9005e421c87480f510a604ac62c844f00de21b215ac1410322350c0c990d100263bb403a8e65021e0544095886d11ae04b486380ef02ea01342058def01f213c485f8453134a214c85e822d08de01620a0c12d218e004c1a180131dda01d47328fb701e60aa40878151009a04ac4368869036e22ac43f90b903a20b3c16c802f206608c4c04850f05ed01be0098eed00ea39940a8803b009a421c964806f005e03d411e92410fb2118421e90bc825b05040968f52828305042be822180263bb403a8e65021e0544095886710e6553a0abc01309ae0d0a0a0c47300263bb403a8e65021e054401d804d21aa14ec0ba94cb020e06440c980591a86050402b822d0256106c85f886d2382158c1ec414188e605d4a65810700b2) (q (ReplayFast.packedGroup 6 0x44f4021879b03ee03143ab94f1035514de41994de88931124791451b832a166c2bd443bad6658f401986ff0875135e2b684d6896705c42c143bf809647d21d5c47702ee016217ecdf11ae21d1c17e83531b3a06f43174353838206fc74d42fd9ae237c43a387870a6d0b461df8f4e858f004c2ff42519dc642bc0e08de48387062436541699f5218fc857409fab5e087407b8059044656b404f814d1b8a01ec4d087c28153146c7618c450e6e48840549419080a0b0c07d83532b5e56b412886e5058e12cc0e140a999e23b0c622873702d206a40d1865d02ca58ac1a983ff01f60b4406f80a9034658ac0b281a90dc215ac7e795dd087e1d948cc96fd10690b4618182ff28c620d421f896082d333c47618c450e6e56bcad680f70dca52140b481a702ca58ac1d582fd05fe518c168843f2bc50eae1ff83950756373441a4169890a197426084c9129613dc87083ff0eea05a4baf46e584ca0bec28784b786b60ffa163d3f9080a521416384b686a705a41a986e08a37146c85a46e1939e100228dcf4f03663eca17cc0f511c622ac28d807305f11b7619396f88db717742ec81368cdf19bc2c1867084df1fdc4ae9141305225944968cc52872485c1e68b5104de309a36cc7590eca53c2361c82b25b5161e30387a10f5a16e42c397908d6f1adc3618d2905023462361c287050a3fd235bd00320a20a0c69f46b5a25a568489144138e4a104c3a446a592162e5a34ed42f17811a5e39f80aa8b0b1c4c2c246678fc64b3402b4411882200da309c16b0ccd11d60e98bef08e9100e3878c0f0c26100a348c61515760ca419386ca885f225c97c842f134e3aa22f5c60703022f844ae97910f021e0ca1485ea8d03096c44f93550d9119e6a7f8386862f10cc55d41c98d56072418b8346897b12f47508da503823e7a33bd12d2246127c88246678f7658f2330c7252e561d2232dcd351a72423a063c6ad0d5e031a280c6ad0d5e530c56f40c7ad22031a1ded515132902f61de88470dfa02f225cd77526d51116a29934d244247ac9dc870304ea060c25c8037088a140232bc3dd27f1189654780368a770e2c29d45ef87160c743e283dd1a6d10c614a92aa82471e74193812308611726bb391513009084e06681a90356004c09982128b8b1ab40b9437780ee12fc09c813306ed086e133821a86ef00dc03b84270ae256141bb421b864e086a0fec1fd1fd516fe0be8ee081031fe43fd87810f061b8404083ac8b5b04142ba45ab827a4f842b2857a88eb11d408380588b4b382431f8e0e8b331f1cb3845939cb23e822c7d083102242022b9c5ed0c09159e91585412ece1ba442a45238e4e4cfa012c70900490cde0dc83368987108c26644bd9bb206d476842fdab5e0b1c17e856689670fe4338434b82e204da148c29504964aac1a58767097a1a0a128c09f04a2148c16882912d890b4626184b3019a0b4418845238a460d2a2b3d6272909158eb948fd901d236d22afc1770fbe59ea007c00f294915663db82068a770f7416145379eba3d543a38f3c866f37746b283371b81044e08993268a670f1c03a45219056076c96d451d8ea21d743824517926600da22dc5170ef10d16503873a817300ec01e83452a16392c33f92f9007600f41a28e4b2a1619fc340942b007233bc5d4845b0ef202e43b9445b807600f41a28e4b007233bca858a9f2b3619fc6d54345807a00e422d8d21007e35441a2867f0ada1fa44e380b488b704f422d4345827a0d1422dc9f7007e06840ca813300ea116c8818a270792540c4ce8427018600da1a2c039007e35442b78d5d007a34841a2845b93ee01d451383c90766267454087fd0c122942171c1b51b85003622d800c85b7258c4b89154815709c405582db05c51456193976c8a1f0b74ad682de89fb0fec03a44e984ca0a8c379829289af065c00144cb847a08cc81244b9814e5d04adc803689433c547f38a83036e579487944918e2e11bc23b84ca88f72db45ae8b4b26262d4a235c171012a11dc1868583061e1a6c627846708d605c404a8477061a160c187869b060620a43b284f9185218d2235c171012a11dc1868583061e1a6c4198c4e88cf17442e68094809301247df445da1663b9c0e08de888a75fd4778444399c233d40da8d08888300ac01887c70b5510f607a80ed1aa9015641a8074808f0154023442f88065972210c7ad0b7223f220fc18128c2106e8c6895d24561bb2209c503250110369c180d488171e844b8896f11b6179c9e293248807122439785e126651006b15944d03450ff61e2807487ef1ccc4b640e787ee039c8b243f79b9603b466f43f18ab2105a1ecc10f23fd0ede1e682c286470fac82a4213819a084a0fbc32303ed07ae27a81ea82e7024c0b94141848605021a7c827255d0d0e41687a685ef1ba42f742cf8a9616b2166c3290062047412342c38802004c201429d8f561b0a14cd7f72e0108ae2a78942844314cc66442138c3e1b920fbc61f0db507ae07d8b608387576486141058bbe178402c40bd8e0613f2058c395105e1eec40740678da25622009c3fd28420fdc00983f12d1e04140e9805902ae019c1f883f707fa004cb4781d3020a01641b78acf020a3a1c16595c501be1ce42208491015254b484d4067831e064c9c84041a772514c7d2402788561c84bb74013a856019c05e8041020a) (ReplayFast.packedGroup 6 0x2d421f2d2010bce162a19fc61f04250a765e9831517350a6ea2983e5064a4e5c3f591e5244247ac4868183053a0fe4a4082a705350a7619f922103060f9414e839326310a76910818307ca0a7219fc7c1064a0f949dc82f5048d0a761ff81672631089e7f3850b21e5078eb9e9700811f023c5de966d177e0cfc57b81e3044e081c35d829c844f1b5c5e087a1043a23bc113429d8dae2f043d087a9043a530c302941712e2236c95c8227a2d22ee20f1c08f177a0874356848f03c6081c36387c529865804b8282272baa0e84b2741e3811e2ef4399821d091e1ab436b8bc1067e2bdcb368bbf0f421ea43f68a111426485c4b8897511b6248438a86f10e0a2ee42dc87d106f612fc30283d503c6140c14e87710eea190c184830f002657d41f98603201211ac7dd41e395ee2ee42dc86d71782485c4b988430e521ea410e808f177a129c301854d20ae08ac2fc93e503c60e8225fc3dd06062cec8b083fe867f0874316833e88170e8419486ca867f4cdc10ec6d7178208745df84bf0f421ea40478bbd28562dbc19f8ae70e2245ecb41956d12c6181439488db07ba0c0c4118206867f2edc36b8bc1043a2efc25f87a10f52023c5de827900ea20cc5dc86072ade1dec9f982db15ee1e3c45888db067e102a25fc6d717822edc10e8bbf0f42023c5de84bf15ee55bc5dc942b0aad12fe25f8bb7011e2ef43038bb912ee155e5b783c910665e9457344bf8dae2f045db821d177e1ea43d082db11b622c49f9938f0f1e152c0478bbd28562dbc1e48ae706120cfc205861b1066076c6688f00867f50ac5b7817b0dae2f043d087a9011e2ef41e6830908560ffc1bd87cf274e0cfa205c08f177a2b9c5db821d177e1b5c5e0842b177250ac5b78a111426102a215c1d303ae009c39094f900b1102ea1587a90f420b6c46d854b0f8e10ac20586ad0d761b34367878d040e16d493f81492c6e0164380841381921412205c7a90f420b6c46d88b127e605ec9c7878f20ae5dbc9d881ef084e0cfc205878d0b6a104c099856f2dae00da205d4590f421ea49bc87cb2f1e102c321433f8fa20cfc2da8129082510ae184871907fe0dec39987cf0d5a4ec40b987750a5e033a209c3090e32155c96b84270fae141414f80c313790876047966d1779023e36b8bc12856023c5b784130c0618543d28bb92f222edc52c895d0de62bdc8a087af17ca081c9148268811f023c36b8bc128562dbc3d2841317720e5421583c915ce08745f2896f0bce5e443038bb7157645e434883270742008c2ef85e1026e12fc2ac84090fb64a7c2b695908ab315341fa80df058e4a9c33f8578897f17842ef854d072a191c0eb82c7040a041207fc5e10bbe04dc1ca83dd2f9a13a432380ff020908761ca83cd04d21d0413282fb05be0ffc274821d03ae055c0cd85ac88571b5c5e08b6f0f4a1c9438487f724f255b4662896515ee1ebc1e68269125a12fa209ca2f011f1b5c5e087250e121d0c5df87a90f4215645db86f317725e1cab689732856186c4968b6f0792076c573871d043617144db8077019210ac1bb86ad0126023c36095c1060a0814103864729825ef476283cd2b5e104a2e2c71d285600ac061826b2d620a8c09c82e9026e17143494559977e1e8436b8bc10f52123c8b48bb92f0e29bc4b8860311b645e4b268af7030a062495c86ad0d5e1562379c60714dd1bc641992b08daf5d1c5de86d70a422ee236bca03177e5d2457b839b176e5d1c2c38bbc8d7b532c00997e4897f089410341fb8da607ec342442bab2253e425f842b027201622fdc83310562fa42fd916917a518769b98427074117ee41888330c1217a418f87a10dae459c5e4895d270e3df2298d329106220cc4158beb17d21dfc5e0916917ae4c44415916917ae182452086370d7a2f3208dc1db019a187409c8133023614c4a9343998c360692158c2b1027a074c0eb881507310ac615886f117ad0ac61588b9f07f601d41e485fa8abb0fd403a42b183ae2e7c009922107ae52f41929381277231240c8818f16222d74a6c855d025a0ac466d46f183b6075c0e98b9f078a1c8402a4399827a074c2d581d707320ada374c07528562e7c1e283c917ae17eea5e8b10829700cc015814b248d15868968d5f2246128c14297b4870b0f3456740df83ae076c06f416da0ca3d6c8448f571a8d037e1c2819d031e037c0b68825103615844e5416d81be0e140b682c30bbe015a0b6c0df0ada1f6cb7880df0fb620bc1fd962b0336063c0ce8013070a15b47938561139617ec6a6816d10b61a0c68582fd07a6211c5dc8607176d1a0e601860717f905b6850912b223e433c7b58d5b20f21d1c7ab40df870a15b40b685e32cf604f4234961f0026564434481730d0656240168a730de2037a372cb0d0c0e2c521c2c3df031e06740cd962b07da0fd4009856d02da4f94bea86e50bc65f941c280548dcb58ac2b687c90bbe016411686e5070b0e1401746e59a823d3c867908320ba42ec77480ed094a59540aa974b10b90e1631a805b214e3dc478c9105225a357c11e815501da0a1425289d52276217422788b9070a178a11dc23b203d116e22d95a88c5f051c97a8a4915fd17fe0a385b5024e4bd45248b0116061e84498458386de36042bb41f78de61c0414f407380e60cd47ce85c1270902ae39a87150155010e30f8717027a))) (q (ReplayFast.packedGroup 6 0x5644a1f87c11fd101be1ef806e8283393419a903080df0dd43e4814107ea076c009802f00de10f40cf841501be4f94ace8e80882b10f40cf814107ea076c0838414887b076c1fa80130282037c08381ab0c2a10f21bac14107ea037c0ed8013020e0dd40cf861507be10f631a8e9286eb0f7c1ba81db299611a423781752e3a05041fa80df00264f94017823d1d02448c33b910513e244521bac1db02820fd408383df06ea10569f290a686eb076c30a819f00260fd40a081752e3a59ec1ba81070c6a00bc7ca841486eb049c2b0861506e91056037802f1a7a16847a34375824e60642b0414181be076c08381932fde050420a94cb08de46c475f8374882b0fd4083814103ae5fbc0ba87bb0c560dd21cfcae9078a2b620a0c3dd03ae05d407183f506d2199c06f81db07ea064c0ba943f2af25fbc0c883cd0026532cb8e86bd08de390c0a0802f149218bc21e960d0e8e17fa1bbd04b1caa3b2c82e84cb07b10b1e417845a82a305540a88e5a84e743dc70d81c11e31041e0ed8273020e11cc067427387da05d41bb83fb00261de420a80df005e1734326839f05ca532c91e869b089e0e2c13990e721f236cc73590df01ea08fc4a98ef906b61aa4add919084e705d4037923d05ca1a6c13994cb08de037c00987790b6a13ec2ab85610a9a18541638ebf2362571c0a0895a8ac318d4a644273802609cc01744fb802600bc1e18273a3be5a1cbae82730322064c31a8560873f0e7c27d464d87da0feca0d45cd87f650b40ba801307f600bc20a80df06ee0fb42da806f072a0b94a65923d0d36113c237853b28a656442ab90f721ce43e4735898f01ea08fc2478615293a254c77c4557a1864a4401787790396155c1e98dab21fe5324375898f0762123c30a949d0e8e1424b078a67222d155e8d6929089f7075c08244c384d24a4220ac1d70b9a033a1d9c41522b50dde12a81d707550aee51b84a5093e33e2151ccf709ca33620c3d42b0aae01f6419831f00fa2faca1581dd030e26a45b6418780fa2faca1581dd078a0c54314820516463a5c8b48186840b0bec132871d2f7a0a8c0ff82050c3603240618376830f0604620407da8a601f4419829303b60c7c38483b318822db403282bb0e4e2c8c3fe8c110c1218a4bc8931112ca084c49691e309f501f6261864d07663104419831f0ca218a49888c1102362c8c03292392702061c03e43db87b619ca380c3c71d2d008e30a80232b8d1bfe0ed94de890f187c24346f3812a5e8a329d6750ca2193c3298fdc8977364425d8d8e8d931b24bda46f187424e5236bc6153031162e48a89690b151b26bed860916151b1e6d386090c162e5a340c52930390e3656d860915ad0c7609e86150a9a4e44a95831d071a26ac55d85e28cc3384c31f8e0a8b6728e42d94659846648fa323caab13920f44515464381f60b2c12288c52b89129e39295430a121ab44c084a68b8b3aec98b457f8e121eac35787230f46564c46088ad114a198451e893112e208c431c80f506fe0cc42bf94c4857752f415d44c38c4e084a15dc06515a21c9c261906d05762bcc2ac8b2307aa201c2f4896f16024d242f3801f0c0e4ca405a4273a69a488413a8273030619622acc7430535130e0328ad12eba2bcc15dc9a926910a4e32e8834851308cc577426f9ef23ae40da8dbe83e3076c41a4065852609bc12d872705d61c343a181f1285607741e483512e9e25945f5889f125a4d3491086c90e9a09d4139806500aa01d40c180b326aa140c01b865d098630420f8d68300fd027612d872705d61c348bd87a512ca4dc4144889f23a224b43c287af03e21b2415e89950e9a1a0404e426f85261c343a18b6d0e4a0aec30283d7126a07741e487a500aa09bc25fc62708890aee149855916d90a4e3a183df103a02d43e082932a6607741e4835112ba48ac8c3829b0c0a1bb4b9b8b5a85271f041ef87eb05260a941c59193287e47140b29318854b0f240ee429387be2074149942b03ba0a940f880b50576265449e85e722f50aee0ee868d04b61c9c175870d0d5a5b6c105835112ca227c8e8892d0d920aec3a697e3013b238404e91f6854b50ac0ee82a5113e25948bd4293852612fc39382eb07be207405a874303ba0d444b2892d2fc60a6c06a808e897f0a4c4d481dc85271f041ef881f24ce5652109c4bf1796084c616829307c60c7c2acc7250fe10f8e1498213185a12fc5e593cf16a25c2461387290fe10a4e5838213185a171425f8bcb28560774149831f0e123cec4c8895d16a24504baa9217184d0a4e0ee9353097e2f2c1098c2d0b8a0a4c57b870f13222d44b848c270e52251a149c213185a12fc5e5829307a24f545a84293897e2f2c1098c2d062a1714ac187af3016309a109c4bf1796084c0bd855910520c7c384864328560a4c0ee83e316a1190e2ac8829063e1c24109817b097e2f2c12e85b1095725ec0ee42938ab220a418f8709105602d4109817b0fd612fc5e58b0728564f5417d81dd05262bdc79d85b10166182c28484ab12c9171625f8bcb0b5b0f1403f4213897e2f2c1cd8c1904265084414831f0e1250ac0ee83c52a3e257491591870dd9156625f8bcb2856155e1fe81dc84270e6c60c84bf179602d4415861b0a6606045838f6d0426182457b44bf938212fc616850b8f824f1c14d44bf83ba52f4a298b072d06) (q (ReplayFast.packedGroup 6 0xf5c07c83eb07e6327c0b28363002602cc37040f9a86e430cb3381a3035a1844b49409f993e0584b4c964710ca427a046d5a5016e3d1c04c95e51bc1021e1258430810b057426240678cc236e2030c61f2e15017e0af81631fbd017602e80a9014e3124a5e80fd2772456c8ac89c10dee060c01b840f2d450176054934b01120234ad78ee12e825cbc02e805f00ce3bd48328d471f7e43940a9828507fe10141ca806119e2045c04281ad0cba0a4c2f187430092074417c8882810b0ca401887c7118a091a033c05f19e23b84ba095af07fe10141c5839509863fcc82484f700c200cc08b81ad05265924b91966f059a16542204061a66e60ba02fcee9216a06dc7d9405dab5e02a49a59833011210042478615257900263a18292800f013c02893370012021c003903b1e6e13cc02e805f07ba40d202fc04f079a017c51181b31f0640c400981db204a0b7c51582650c0e26348208285033e348a02fc04f074a40c202ec051009e001c81d84f300123cdc043933700ba40d402f83cf0302270a02fc60507aa44cc522405d809e001c028903b00123cdc646805b06c60d5c815805d00c2013c72681412ea501762d3962a800f016c1b3808700124cdc02d835b06da4ed4003962b00ba0d34033822900be0212033c05b2c56027c54c8a0d00ce291204fc04d009e014404f82071436288c394854111f5027e1e98f5b300e06044f9408580b6001cb15835b00ba0d341b693b5010e002404281ab037e51f40d98f24810b021c02d80072c560d6c02e834d06da4ed40049337045207dc0d583d315322834033c18128f9017602d80072c560174a1f958880bb021406e80db00b60024003805d048658ac1b693b506b60ffc0b3956700b200cc1908067058607c439085292e19021602d8009000e58acad781a300bf03e4a59956680bb58ac07d82cb296656bcab381a2800f002402d88c5023e13cc275859f010a31cc4be80072a3a499a003c009010a016c1ad8f450c863cfc08f85971ece0db40a58149013e33fc2708f63087e017402f8f330506001c07c82491ede1f2c3a39286800f002432180851e7e016c1ad836d0296052404f8cff1e660a0c7ad811f09c24ed41b28087000e01840fd82a9114d021602d811f0b2e1384279835b06da052c0a4809f0c8623149da8087010a1f0c06e9267289207dc11683a500ba017c8418ab521964174b8c821f21a508b602e805f20ca42248758d47201a43d46858283043f1f2c943408580b6047c2cb84e106b60db40a58149013e190c9da8365010e017ca8281e10a2a07ec83280491f7e40340428d4683f7016c2cb866d0c8e232c2d3411f801201447b090db023e54140fd411f80a2016c1ad836d0296424486d80091ec223149da808700f6087c117858d01ba442ca2491cb22261f2c08f421f80a2016c1ad9091197e23141b683650b5225f4c278e7126ee405493387412a3907ee0d98fd083ef013c02882070d2a2912043d22100134cdc02d983307ae002402d93373066021c27981e9814e04749dc87c3289a0224164408780b64cdc08e9833010e4ee403d408780b64cdc004983323d613da004c05b266e029cc1987ef00120184027805109c2139c26d974120760b5404382d906b646f473890912a3a4d4480a41bf84d228320d5c00900c239a484498072a0105d64ae8967230e24849bd83ac82db13449eb93e70c0610bc57f415197b257ec1a241479f4e3f8c82f8fec81c7004c0fe40df9e3e1b2442d83d50d6d02f63038bd680df02f40ed84152996075c1ba806f01be041c16187d5105e57ac30f80e32b02512c9f2960903121a82071c1db02ea1054a65810700de0b0c0eb8059045a1f2406f801301c6184c0a38e6321063ba47c586791025051e0ed80df082a532c0ba81d700b202f441795eb092e08b43e4806f0026041c0a38e5b1caa38a40a88387116e49f405f8ced032227320a3c1db082a532c0ba81d700b202f441795eb092e08b43e4806f0026041c7ce90891dae412c409886d10be02fc69d8191037a3d1205fc0ed017d038e64b8c65195e567464e40bd83ae05d420a8059045a076ca6587c906ea01bc06f8013020e0b1c0718193033e1854161944b0faa1f6c1cb8147017a0f0c10f843b2f99051e0b690b481c706ac0ed80df082a532c0ba81d700b207a400982c7045a1f24083838501c6090c1a68397028e184c3f788cb195e07dc861414783b6037c20a94cb02ea075c02c81fb045a1f240378013020e06fc0c88ab5087a051c37241bf837e2734b698f9d200906fe8448ddd037e3d121cbd71924223e7473f43858356076c06f8415299607a40378107072e0b0c3ea87db070a0f9cb0191b087cf1e7c2a783e6870b0e1465c4397820e184c3cd948a8357037c1cb95792b5e06aa1cbc06f082a075c0ba805903b6532c06f81e90026087c1cb874109ee1c0c8f982de87cf52d427c41fb87ce4c7c37a81fa83d3076c0ba841506ea4f9403794cb2896062406f8185020e004c0eb805905861f6c3ea894503d219aa21ecd5b20f2428473d9615219d10ee30986f92b0210ea20ac37500de076c08385df082a20d4161441588d211cc23b837503b6004c6f584152c9e18d45bb441588de01bc06f810708290dd61ba806f03b6041ca658825058510560c997ef1db10dd6083806f01be11bc23b80930d12) (ReplayFast.packedGroup 6 0x234aae806304820e0491f88bb0c6e3b1c7828087117e5e2c82f928f1e21021e07d84f12ee5018e78d80870d76018a034c00100d250acac4408783c256acbc58f292e7219f434c82d32ac901a6046806904660fcc009943b07e60234034823307ba090482380010496004c07d831129c603a2034c069009a0f74005801307e60234aae8001049601d404394811ee60c44a3180e102120f640da89171e524e4c6e780390232074431e886e823355744408883255a1f6434f95aa810f1c5404340e9991e0fdca1d408780d201341ee800b00260fcc046955d00ea0f64043927101d248fc0da89171b9e00e423595cf1c26019c23194a32b5503a618783dd0002092c1f983df07d6004c197966729d656249b783d72a425dcc7948dcf196e5a4c23581970ce61d6c8d24087861e0fccaf281af18ea0fda034c3dd0016004c1f9808d2aba00041258c8500d201b607d83110e2a0fda034c01307e6345401c8c85000202341f5927100d201b412082331fda3e1c0f0958906d235dc34c9437023219a2036c01307e6345401c927100d23f746dc8099009a0004046807507b239040368fed010e117c22c8fe30ada3f2a043c039109a49f4b2d867f1f9501b600983f31fba34546dc9271007202341f586ad08c24ab48e4885d268223842b5966280d30134000824b011a0fcc03a83eb00260424a5183111fda09041ec8e4108d63f8c9a08463239100f623084592b56005633f8efe80170f7406b8001010e002c04683f300ea00540cc80a1032a00f4a51859b2edd00f6009906f2a96499c2508dcf272650ec31e83350cb100560098f28801b528c148400b80260fcc75a83dd01ae5bbc0008087011a0fcc03a80131c82043c8ff824104663fb47c386bb24cd000604683f300ea004c0058f81066600046a58e408003004c00583f3011a0034036807100023454642819501ae3ca41b1836b2c56613c7f58fe32cc2168c85b40019f0208e403a8333000221e2006c00d011a004c1f9800b1f0208e403a8333007a00541ef83eb07ba0f5c948811f050e345406b88bf1b7203a403495cf01a64db43024069990a01a40ad955d028e219472040e98202004c642825329464aac7ee87610eaa03a493195cf25ca05040a78fe30922016208fc3d700ea0f747c0823906660f345638ad504c206ac7c3811f28ea221c35688890f5e483c45b897107020e0c46d81630f1906ae396820b17e647444b99438823f3fb47c0823900ea0ccc7c3811f28ea221c444868f116e3f4c1c083832aba4d042cb962a828306640d08f312c32390204fc7a10b82181c3fa934712ce1184984400d87d654a2005c08d001a08e41f980750666057c00a83df00260f741eb959507024a4445b8869013e038403680f301d60394005977302823ca448b8d87032a13546e74141abca1394b08400b82be08e41998381116a215c1e682e906ce002c13e81ab03be2a9c10a82bd239a485a04fc08d02be08e41f9807506660e0445b888907ba004c91f8001013e0d9c0a081bf03e2570c79c41f182020f5c08e80a103323ed40c6848903e257ecaf9858d0bf107c631b83df002645e400141bfab8634920a0c36301f6579406b94b30346357c62d80f982ca0a9a04fc08d07e6027caf280d70281027e0098f29122e065462c8dce8003222493e8333050e000405b400d87e603e41f980750026027c644808d06ce0d8c1b58dd3001a370caf280d702cf059c0d1400d9912057c0d8901f1e6a57ec80d8c6b1c9606540cb8d21203a59840069012836737440ee416782ca1b8204fc0e5013e035c6e140f99d7a06d40d78dc32bca3cd204fcf8101d6348200ac01501ae02341f9807505f6059c07c80152bca057c13c80132df6139404f97030569050667e81af1a01005607c808d02ce0c1c18283f300ea004c00a8141117e057c01e833304720e0445e813900b2113c42796ef2cad005607c808d02ce09e41f980750026005207cc367011a059c0af827907e601d46e981b301f231ac72541b3811a0fcc6e98167060e0c1413c807502ca0164227800b191258ac1b189ce8017057c01e8333070222dc44481f328ea002cae780e501d606ae6e380d71a49059e13c808d07e601d41f58013190a3e04199823902ce0d8c1b3836b1f0e047cc2794751fc622240b1887882cf02341f980131d6a05547c0823900ea0ccc13c8381116e22240fc401582be05041998239070222dc44481f3002a54046e7414185c63af207cc333070222dc434888901f1047e7c08f871c8235acb6e9474813f265c04f833304720e0491f88b71ab25ab47b440f983e651d400a95b51c9d027e75e81af1e6902361f583f3011a34f40098fa701f2429c06b8de103623d1cafd83f307d6427c0098fa7013e03e40468d3d00ea5794050811d1bc2066407290a30c76074443f88d307ae06340ca85e51cba18349c284970672409c800408d87d60fcc0098fa7007202cc075808d01f2429c08f801307e60fac1ef8fa701f2027c1b38141205d047eafd811f0345050602786371f4e426484f863b2146429c27284dd1bc2424c0d884551e8e17cc31a857d02920e3c854956b0d1e58ca08fc363193e059408a82a7214d02361f583f30026023407ccedb1f4e22a40d795e51e8d02361f983eb00ea004c7d380eb013e074443f927d011a0a1c80082790166))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c1fc83ab0f2e5c449a6401786120c3c009801707f21d943b587592a5e04f489e8043069a1e6c0f2851724c61b640d1401780020e2c1614015a5f6496c57b40119bb63b4c0da8fa0801f0a940d9400daed259fc19a80d88017174c313927480030034005899f01ae57940008367049602341f9807500260d8c0078011190a323c63a8cd518b6332c0af804f046600ec272803901d6319c663962b0c7e117cb0b40118026002c00695e501ae0d8c0b3400f805603ec44e816b2ac6574481686e0801b00040058367049602341f9807507d6004c45f800d0022003c44e836310ca0d2400a811d2bf652bc27c401580160004125889d002e599c00a80312ba213e200bc00100260a540d1400f811a004c1f9800f00160d9c03a88bf001a00447f5800b06c60234009836707e63e1c119807500523cc401d80171c8100ee19a97528053002c1b5836300260f7c014803b0be600f201dc11d00060524153402980160dac1eb808d002600041b383f31f0e08cc12580750c3619cc0848c6b1c8258ac0b2859d0c4201641c795452d2611b4b34400f80260fcc03a808d00160d9c45f800d00220f7c0af80e5005204a401d800f04663ce4822811d07ae0d8c1b580472d62186c01e40478bea58da01ec6350b3a1e7a01dc08d00160d9c1f9903f046631ac03a4029801a023400983f300ea002c1b388bf002200f401d8e79005244a201ec01307e601d4046800b06ce22fc006801104663ce47279045023a05941b182a6807700340d880e5011a004c1f9807500160d9c45f8011007638bc74083d700160474046815f00020fcc1f59437007a074431d94691cfa17ccb49818d2cce09ac05784e32a5900f64408883117256f40028e6f0cfe3a0a01dc00d036202340af801307e601d4005800106ce22fc008824b07d6059401d8f71032a065c6af912d1d5e19bc7fe9259071e448a01dc00b00530d8c00bc11501f100463f787ed190a323c0af80e5036208cc63a8cd5023a0634afd80a11996316c007803918ce58ac0cb85a319a2330431d9836801f0cd403995a2801b0f7400983f3000236e4630800f002e023400583671b8e08cc0af88bf049601d40068865113a00546b38e0b1c0600ec19a983a801b004c6dc8c61002e08cc0af88bf0496384c6358d6702ca0034673803900520424a51831100b2004470e8743089e380c34780868053384c6dc88bf1c16019c22f928a801b004c6dc8c61002e22fc1258101001a068402c80470ce6113c05c928a802f49c4006906e802b165ca578bb50062599a007c08d07e6004c6dc815f117e002c000824b00ea09e4183829524e2339c1b38dc70466003c70195631c2600446b3833500e652a2008d62b0b46386a007c08d07e6000400583671b8e08cc14a8ce7002649c413c8db902be01d40078d67066a22fca54845708a21a7c70e400f87e6000414a8ce70072004c9388279011a36e40af8c61117e002c432816506ce384c6e38455046600449458e1d071e019a005c001049602341f9807500265574005827905f60c1c14a8297051e00540269773002e06d401481eb001e49c479489172b5600e4120803d03c2499c1b0836907b2373c08b80631c06115c8e487cb309e384a031d1b5015e104201ec24100720134aae943b07b2373c0088e03007a384c23193c0807b05c434d4011807205bcae6885d002100a663095e52ed5003e00a8017036a0fcc009800b060e0becbb98001051e0a5c14a8279011a557403a81eb24e23ca448b8029287608cc1ec8dcf007a018c7098e03046600e402684550b020b5c428800e805307841b4869907ae559200bc3f30026002c18382fb2ee600540008297052a09e4046955d049601d46428d1503d600e49388db9013202dc42e88cf10d621dc9ba8e4100523fb401e8fe300d2051400b80631fa611545d7843904661a349338f8680d332149a7806389de349a01ec477069500a60268241255a563c7ee84b31fc500561f980131d6a0004005829519fa03ac01c8c6f052e0c1c17d8279011a557403a977303d622fc6c38099016e217493e88b910fe074400a81e11d8208cc014401587e601d404680130002002c14b8c6f060e0becbb981eb1e520a5467e82791d6a03ac6c38099016e21744358063007a005401b848d2f51018e08681172b6a38aa00ac01307e60234aae8eb50002002c14a8cfd01d609e414b8c6f060e0becbb981eb1b0e026405b927d10fe074442e88b9117e00e400a8074807b004c1f9808d2aba3ad4000800b052a33f40758279052e31bc18382fb2ee607ac6c38099016e49f443f81d110ba22e479488bf007201d401694f1002b0054014c851089e04dc1c08387066a170471581711e21005612082331e361a64760400b8002092c1f983dd00d231bc036808d07e601a40318ec10466013c0098eb5001633f4075803918de0f74aae80011b0e5e2c7948015109a4a2c93e863711c2125c01e8028810f1f2c35c40299d6a4e4c01486a70c7a3bfc2b48f14807b43043b3875b09b253c4abb83b52ead005603483dd00020fcc1f58013002a3c2ca518f1b007a118c788403d802a3c2c12584b3007a50dca75401588c2116400a8f1a807b0424bc58c6f04960c4401e8f0b09b255da031c00107e60fac1ee92672606562419783d7002650fc1b480691d6a002c67e80eb0072) (q (ReplayFast.packedGroup 6 0x10ba03dc7eb0d2d01ce385852280d71f1c0a540698aaa1122031c1230c01009e048802680a709541d5405189260fc2026c00719f5012612782e0808718249e5403d80a256fa00ec043009a00f400e85db00a90076021803d003a01341d1805300c60eec0248c2a809b0a6c01ec043003a014c01e808717d225740c0922b095e0074031403d809a4bb402980690c12179401e868280d3014c0c0804301022574915918724b64bf437683cd103a594c60f404380d64bb403483c528562e8c03980530c0e01a41d1804300d60f1438792a3122a244c8b689670e3a1fd44f1878311862cb2035c069078a0074a21406980d20a6c026c01d07be27ac18f806b2ca60132035c053262601ea034c01d17d250ac00e94bd17620f24590401d80a6007491094530bb605ec18f86290f524fcc303860900d22d7c9948b4880d3014c00e922102f6176c314831f0f524fcc30486070c0652f4035942b2ee201a45c3968315fd01a61eb93b92442060c9a68275006e1bdca1593b30129007604c942b00a617945bc87a500d22f6c303956f1792028c052801d04d250e496e921f043a02be0bd833e814b028c04c806917b6014c3ff93d52eaa023cbd682028147014c04c942b16f21e940348bdb2ade1ffc57880432d060f94979896f28c901a604c942b16f21e940298a2f063e1ea4034806b15e2010cab696830e52081c979931100f501a60ed861b013250ac5bc87a500a6046c0478069124e4c4432b9439003a2f2204cd42b00a60e8c48583d32eb606048ba93db00862e8c8fe861b0c12046c5c3409597461ff41e48b14811b076c37f852d0a4e015c023408780a63474031407b807a023a031c03d181d014e0298b1f00a6018c03d911d17a501eea158c3f28be2e6a031d74900a7018ca158b9b0f4a014ca5e8b0d079201ec61f946f010d01ee14d8053812a2e6c60b8bd3053a0f1404c83df103a30c4046895d230e014c8b58b5880a720746188b9b0f4a0c7c1e2808d12c6236c903837b12ba461c2dc87c10fd61cfc28a803d0a5647145fe860b00f654b4029409997362f4c1e2829d182e025418f87ad0f4a30fc1e99582812b2e6c5018c3f0bb6517c5e940878fee1c3c043408da7ce021e01e8bfc80e700f45c3406d82f61a42031d16900c501ae01e93ec80d317ec047406783b60e2c023406380c650ac5d1975d17b60e6ca2f8c4a80c750ac1cd806900c65d740348067078601ac5f48b6b14865a0430584030972303a035c7a528be1ec430288052d0625bc57885e7262e269c5de406980ce2ec4596975d0dae1cb4a1c8b7902f61fc44b789b915c2179c3c19317134e2e1a033c06717625d7436b8b7902f600ac1e991b315c1019e03380639856517c0314067aeba1e941ee86d702f60624015804300ce2fa47798b2080cf010c3d287b102da258c4ae88db2282076489a865f088e0c5c18f4063aeba2f22029cb0d04ba05d4aa0404d98560a6c5e4404980762fa2023c40900020b0a01ec047007a225c97c824f085a1c6c242861f01aa0cb499384d32a261ce4a758799297d011e242889725f2093c30f81390225010e88d83c5078e2b8201ec61f112e080497c824f085a1c6c01e95130af61e642a8807700f24c9c2698103014604148d58d0c807b225c10092f9049e04d409d8079022500ee1eb84be80570f7417d802b09d100e628784e88057064487040298f521ec41f14017802e00a423380430075005e009802908ce00ec0228039000200ac00b8309060600f41fc922100ea430c1a28f2d09861d4a022c5390a6d00f600082c310661dac3ac801304ae55ec01d8039005200ac233830906060c3c01e8045035256bc62285a308f2470cb278992808b15bc862403d8a96068c0d395af0c3e1854b629263014a15dc3c9899308ca16a201dc039002e0c3418780010026025401d804502ca0b0c3b581a3034e187c5d4905680770254186830f007601ac01c80010606004c78481a2807700a400993ae807300a4672873306060c341878001002600ec316803d023a168c02380452af6095c33494e50071011e399852914e65394531934d0dbd00f6014846719ca00f4021c43f089500f60148013012a04e41918ffa807700a46728681059e025201cd3b90dbd00ae414961c8053000400b802b2e8e20341848303061e004c014803900763b84235803d0c6a18540c487332012468c110827703ce5aaa01ed7690986131a01dc01300560004ba3880d0dae18d4054403982d657ccb1597d1007900a6186800100520104af9922080575d1c01c86150c36005c18480010076025409c80432772599c058830f000218d401580b5008e033c161404786060004009805d07f21dbc3b58563008e43ac87a87cb2111011e0238e3d03723592023c0471e4a3dd462c8fa2808f0cdc9c2402b86060004009805d008e0fe43b7876b00a6389c4c58049066a31640158f74808f0c0c000801300ba0c3418782c3008a0c8a021c03b012a04e401c86150c36005c186830f0002004c31a80432af61dbc02280e280870c0c000801300ba0c241c982c304ae05e43ac8043008e130c7134047a186311465786de8087012486190b4807b0534b14840080770244187802680730c24186830f0002004c01c81392e8e000c41983da807340242bd94d1085202ec0ea8002805706e42d24029861a) (ReplayFast.packedGroup 6 0x28d488e863504e501061eb836f048a0102044c0170202101a01dc03b223a5fba01dd45307ae52f41d98150803b4d3413a9221079a4ee4192803b003a514c28587ef011204240af975d030618d401b80698f8e01a45474109835e0f349dc934d04ea488408e8037081e04220d7c3cd28a600eca5e922102a24ee408e934d04ea18920a8c151084a06ba084d34d0112042476f41af802e0ffa044d1eb24420f3419294530fde4d2cba08089035e047415381e8835f4d34a2987ef007600741e6850b24424ee413a8703064a06bc278975d030618d401b87c7045e105c034d4b900d107562eb8dae81bf37ccb3383fe80772704a5e803b24420644a299579064a0fec009801d079a142cbae81d30306064c08481d524ae1b54ac48291088a037cab382f883ab04240e99221079a408c222944c82130f34bae801d0a160ecc31a403b803a514c1e6850b00760edc9dc9221269a1c0c13a975d03ae060c31a80cf006e10fc117849514c500eea2983cd076e188c51a8273064a48841af82a12fdd00760ed801d0212514c1e680a903aa19b4ba0815f297a00ec0a841d583aa0f34084815f28a601720eac3cd02124404054401d879a00720d7c3cd00b9042601d810880d31f1c034824682130bd40ed83cd28a604240808831297a48840a881d507224d3437b93b9138206ba0eac3cd2772514ca9283fe82a31094a2681d507fd04261e6801d297a076ca2983cd24425eac770804702a2042415e415182a2537a19cc747005d0cde3d18e66858b0e4c162432181d21fda18fc139056d0c4641592c2861f2f3c04783bb17890c367678f43037a163a184c10705850016ba480050a4202d4184860704261c242ac942b01d20c14988895d2456496c0bd8181067e023a184c7090ab22f541848b5b2e9e01fa184c00527aa5b3c29080b517fe142471a855917aa0014093870906120c3447881cb05f624a427284e90332479a186c3c509550c262ac8bd50b5a148405a8bff0a1238d4002870911e2072c1f0896b05f60ffc1ad8da8800b1564002830d15e60c240c08607061609ba186c005061e1564032830d0bda023c1888143040d0c4634680d4861f50b4032430d8e12060412e85b100fd00165878065000a30e40a1942c800b2c3c00282130f6619d42ac8bd5024e1c244bd81dd0df614fc30f9330800b15645ea8213061a001405a430d95420192002cbff0e4619d412e83c715222a343848e350a12268ca3588f11d3a16dc2dd896512c6073c1788851109a4904475892d125e22c442e889311764b1423e942b000a10740ee833b09524dfc2d8430b878e0f149a44309a5da02d2183c0e90ff109f60ed861b04f90abe1578db8860b03a43fa412bac5e04aa181cd4f08a50b9e3ea879e82bf057c26341e39bbe1d1c6e4405f80be354c7d1415f9432600a012c7230d5e00920adc3ef07da0f740f141559a8a5374173405f82be055402f815b19023ac44328e3c85f343c470a81c11e250b9eab48ea285c73fcca9641bb9d9e3d0c0dd8dd685c3204403a426f88363c0a10bc26f037206dc6b6410f821e160431c82168577338c15d81b51bfa129470342bb85763c1a16fc83103b6002a16bc017056a0ffa0a1c3df2ca633c439e87c10fd644d4be3822909e2111c1fc83e902860dc417382712c950b5638f80cd0c3e3ef495f42d3a7de1c02167d2190e3a1b4417d83ff12765092166c3dd10450b2e0be96af230a036c02c420384ca080a164c0c30a2500ae01586908047153401142c78ec601dc09988210ae100e6132803881771c3c8ae401d81760072015c74300550116022801c805300a400e4017802e0072162c6f3003902ae055801c857b1d0c93942b588560072152c41300390a763a1869c8537147400e40558e86015214bd7cf003907d63a181f4852b59b400e4027804e0072149c97f003902563a1809485234b5400e428f89160072141d797003909fe162801c84fb0d3c00e4277a4da007212bcc510039094e3de801c849f0d0c00e424ba5260072124ccb70039090e3a1946c84832cec00e4239a86a0072115c22b003908ce3a186a2845b1c8400e42218e864b8210fd57300390876619801c84371d0c860421584fe0072101d14b00390806282801c83f71d0c87041f9afca00720fbd69d003907ceb96801c83e31d0ca4b41e78e863c9a0f2c7432a8d07863a1864a83bf1d0c40b41d98e86543a0eac743290106fe2fe801c83671d0c68b41af8e865aa20d5d76f003906863a18c0482f3607c00e4175ae6200720b7d7b9003905b6ba3801c82cf5c2400e4165ad3e00720acd6490039054e3a195ea82971d0cacd41478e86531a0a2c30b00390506932801c827b250400e413ba59e007209bc6cf003904d6366801c825320bc00e41238ed2007208fc7350039046e399801c82331c5400e41158e8614f2089c52f00390416294801c820320cc00e40f98eee0072078c775003903ae3bc801c81d31e843d281dc817f186c31b86732b6617742e5802f01e202fc6d5815901d2056407140bf805e56cc2b6962b2c1e054ca5d819500ea358497a80bf237e612a074d60f289a1a2c6de40e381e2611a05dc0170175035e3039300817720ccbd540b996aa2d3c9898b46816337d42d783a8814b063c26b40a387a6172204cc607083d025638e821a808b176402240878c3e))) (q (ReplayFast.packedGroup 6 0x6948b4806f00221f6c2af804680230694008875f00de3ffc1ee8010808b01bc0234011824e45a436b8189030a1fb40d286130c2a15343e4806f035e4a9c1738317064e018c3db804500020d8481080110ada065402882a309ba13c44f48d2b1ade00ac52f865b23b20aea008cd850af206b487e8423029656bc969802b002214641c388b7117221a444081bd1c72358c28481d0837b0e2419a92cb1026137a0d7c395034b049c8b4861524ae01bc023942b024e495c91e82e50abe05dcb8e85e308de597c0a440118022078cb6a41839a9a00aa0a4c4cd029105be8b48bd482b356ac9c983230671052697a802a828b520c0154137834a15b475741358e0e04cc3b140ff8c3e00aa040c1810c0e106c0404099aeb64922013c027019d023e1c983dd04ca05bc15280271d6d02260bc802a808b1eec4a283271ffe0dbc3af9598807b000430b402b806e00ac0ed803d0d8609f201ec045007a1e42022c08f013200f408081db008a03fcb908135011209dc1e69681169504d61c9824e81ff04040ed82c5008d02660478709062a1e941e281db007a45a46008181145e3044b9d89a90e024d944b2896316962c0c1e6892d11b65d54bac8c0a805700dc047803d01fe0264015942b17160f1402a402b811e026401e802b16061e4412e813500db1c2403685b08057023c04c8135005604da09ac03d180e300442d8181026a09ba09bc099007a023c5a583cf20161e4204cc03d011e0264094942b07fa2e2a04cc03d013230040478c110f4204dca158b8b062a05141698b02828b00f40a282031695051601e942b1716180c60887a1180e0f3c1598951056a5d9457b86d700060b9491e92b9030a062401380590d5a04e43624137807a0264600808f007a304418e8b8b14862d2c09b8203160504de3d083c50ff225748c393ef2739026601e8c07011e0a546088099026b0f143c840ff806e023c1cd80ff026a05b457b8137028a463c5f68b4713522e0a0a2c005037a18a43d683151e76159c4ae41378e12060430385eb04de496c1e289132856259c593918f060904d604780ff03020a0c09a86070bd609bc1e2942b2fe62c9a09ac1bd13525fcc5a340ff8736023c09a828301fe26a4bf98b44826b0e6c5fc808f15ee05b409a8825000a1e843d685b912f62e0479d89a912c62d1446d814317f61f3209ad42b07fa2e02051c129028901c62b796a2807b00dca15803d145e023ca2f803d035e077409b8af701d260940478135164e198c4b79171240225c447c8973279e2b5c1e882610e5a27844f2803d1216060446180a30fe617c418c831b0906120400d8297116a239c1068b850f8a1ce415c82ed05de052421b80710b7a1ac48d387d2829315043d492150b1216f48e74137811e04d459393cf15ae27844f2803d270e0a5c1068b84826b023c09a818107a646cca2f803d2856081456b4135811e0f4c01e945f026a1c945f287f112e625c449688db145e1c241ee803d03b604dc2f7838b14620ba417d869316021abc57e41378e120f740748ad703ba5d54bac8b84826b45a40c18b8081ff50ac5c0403d811e0f4ca15808f22ea2e0c01e80ff15ee07ac070c5530fda2da42e786150c3a1a4201ec08f22ea06fca1581dd170a51644b9892d007a0384384973281c350ac04780ff15ee45d40ee9459037e2e1439491d315ae2e0c0748973108624b44b888db0a9607a401e80e12b22109c09a832908661f5c0fb4135a856023c8ba80ff15ee2e0c2cc81ea81c317042da87a913c227943e386ad0f9e5c9c93f9335026e04d40a4805901c24b9201ec08f22ea50ac0ee8b8303d2170c2da80ff15ee152c0df8b850e52474c56b945912ea21ec4b785e712e2236c4b988430f5203a44f087c70a0618fc31c8535002e056435687cf2dca49fc99a803d027e071a0acc54b2b22056410e84270df20b220f4c0ff15ee152ca15808f22ea06fc5c2872923a62b5c0ee945912ea24844b888db0f5203a45c187cd0d5a1abca7d9591084e07a428181590df21bf428981f7818608020f4c7c72f1e19045c08603081659c20acc01702b106fea1580ff15ee023c8ba8b83268607aa07fd42b037e023c8ba87b1100a25bc1d381bd15ae03fc3c181e903d71b1c9ae8b8083d3023c3f6848f0d224fac0bd89b9164d03fe04791750f6220144b783a715ae06fc3dd87ff0afa06f4ab78b810fda25143489337062605ec0119609137203fc59341bf811e45d43d8880512de0e9c0de897111b625cc421942b15ae077407492b92ade1ab45c0848f27d206140c487b7170a1abc11594fb074106f6a158b82828b005c08d81f7028a0a4c10f8057037e08520d7d1691701060e080853a82131f841f787e681e3368c7a881bd1dd501a67a68ee5037a42c2020c01701e100ee4f989e50bd2283201bd2210fde00ec9a691eb0dee1c0c01b95f90646010201bc03b07ae01a49dc81db0306188c01b91eb064a4e0420283ff0cba0e440d786550ca2042433495d5081e47b452641098306188c9dc803709e2109c3984069aeba00ec81183d7003a142c0849257002e01a40c7911d07f618d485a8e6920ca584c84440698a1600ec0c183d70c464ee401b832527025d743f78069035f01740af406980d218d2084d34d0dee00ec1eb87ef021207f420281eb17b1042601d83d7064a4e04311975d0a16) (q (ReplayFast.packedGroup 6 0xb6018801909da13c42728063285600544f580750c66049c31880050e7a13f400981d703b61facabc95af146a5c3c531830d1e9601a401687cb01e20b8c33d8379005642ac28480928033018ca158031002a27ac03a880b0c6618c4002873d09fa075c0e981db0ab21fac00c8035284e0112031c031002a01d4405863303a61facb1e405d830209ba018c0150aba33c200ad42b073600545018004802b1484ba480310ab21e8400a81cb0026017403c83c5171e018c5cb40798f422f145e78063a62200fa02ec7c900ba017e305803e80bb1c2418289671242191428185090056187ca7640158a421cf4ba480310ab21fac02e805f078a1f2438485590fd600545c68619007f0cb401540158c0e0604182895d245600fc00a405f8f921cf4384805f0c0e0c144b2895d12ce23ac496922b1242108430385590f421c2413c8a1b142e018c01580150a1215cc2c8980d013619143938073016e171442e86b30681018e39e87eb007d017e2ac87eb1786186401f802a80bb00fc015805d078a38c202ecbc526262f3a01fc0cd0e3e187c4db94f1035100cebcc860480635d242ac805b00be280c007803f0b7201740319567006600c409085870de22282031c55900b6017c501800f0b72017409f87ad2c560e6c45094212476018c47b817b023a4804b58860324b501762ac812700ba430c41581db0622537c272972480bb156402e8a03001d01761ef942100ba0fec01f855900b6187c09387eb0f820dcc0ab8587238a51cc19388a100f20ee202ec55900b6049c181805d0b0e18c4450405dad9e0172031c5591056430c093803f07be02a4031861f034e1394b1580b080c7187c1d7405f8ab2018a01fc55900be016c01f80638a42430a02fc559073622843df805f178e430a02fc02b0ab21e848b3895d245625944968637279a4a8c0c58206807f00fc4b389210056182c28497ba80b70e7c1e483c716e100fe9e2802a803300fc00981d703a618d4002873d0ab256040038d7500b6170c2e0806305525634aa482dd00f61c0ca8e801900be3fe41198e84803306440c7818d01ce33ac0868019046e214c722934480c7001c02d803503ae074c0228193031e02b422e86390af6094425881e4808b001c02d805f06de47141198ff90cd100fe01f8035806a00b4923403f800e00fc0228d7e80b742c477281c11bcd00fea15801303ae074c31a80050e7a156402d8063007e430ca6c9523112e06cc0498e85151239da049c55901720f3c187403fa8561564a1182d5005602e401f9313172e26a45e7403f807e2e3a031d42b002618d439e8559000e0bf426e971500be430ca11868702ae024c0fa899a80bf548c0dd87cb06a637b202dc007008b064c0c7923106e5003631a88110e7a15646b4815510165604a15800d284e430a01fc9a917890036003863510221cf441280050ab235a4b49805b10165604a13800d060616e4a1581551ad2037c1cf805f007e27e468180a10089017e31d8217068e0a0430f821b13f1016e0aa8d6906061564494942b2186037c2dc839f001a016c31d8217068e0a1c0cc84432d9606e466b405b9ad20c0c01f89f92962340c022c1990a3500fe1fc8a05097a1f2c7e0400d8d560724004c50901fd001e0938011008a001c3288634800f0034004804500de001c01f800107de0044093925700be016c6408c6d036a317a006c06f000e011401f83ef001259fc0008cdd047a36ec3328063001a316406c4009808a01bc00381272be658acbc681a71092002201fc15f2be63112003c06f000e05acaf98401007e02a2003c045002201bc0938007000203ec01b8737269660bc3af82ff022e495c00481ad0bb2177483a4007808a00440378127000e1f741f79257001200dc39b85d9014e26dc07b80ce807f0f74ad74007808a049c003866501fa136c0a992570c3e1784397400780de0ffcb97800720963e5c838905d2536018c1bb8e5505b20cd4ad79385174a1424015400780de0ffc02f8045024e001c9088fa3121e3b5c3ed806324ae396c31b80e2800f01bcb978007008a049c11e80db24ae002431b80c10ca63f94077856d1f9200fc24f8dac81df3eccb098e3c81b7011403787c90fb65c6478b959d00c639fa060c23d000e01140378127309621f442b80c102e215ac2b6806303523c5c6c995af01ee12d415482d901de40e410890108183612c43f886901823ba44098e628183030419a812e80c7065c0ca856d00c5030611e80071ce639fc25a87db1cda495c33f82191c9256bc14082a90bed018e266818280b701bcb3f8cdd047a36ec3e488310faa1f6c0928e1900c6016c05fc0a1006e063202dd40d2ed233746dd805b11462bec0d68285014a26bc25294da80c759fc66e823d2ed236ec0cc819711462bec00680d9050a567a022c06300de011405f95f306ae3cb205fc0c1008a05dc031806f03fa000405f861b02b619c2060c395008902fe00881272cf65c742b04063802201bc09386350c92018caf98d2e80c7004409386350c9e192403785dd0bb2011406084f509e2036c9af8063000241d412a80be81b7176406085dd014e16fc05f814700a6095409880db01ee00dc558820f00ee60bc1aa802b2cee598c65e81b718dd030619181591e522f64b9c805306b2042c06080372d8d018e1cc856d0291014636e82088023) (ReplayFast.packedGroup 6 0x1fb42a6861500c616d48b49787004e04ac4b98509076224b43a681cb05d23c02051c011014500ee30f8134800b001401d4131800a0682097c005053901560028054825b00140fd412b800a495a03ec00500f9049e00286d6824b00140c340bd800a02f2090c0050561029600280a4823f00143744117800a16aa087c00508f504360029720821700143bf40ff800a0922001c005000503ee002885a81ef00142b240f3800a4a42078c005153103be0028a9481cf00144d840e5800a2bd2071c00516cd038600289dc81bf00144ec40db800a2f3206cc00516a5030e0028b94818300145b640b9800a2faa05bc005188102d600286348163001459840ad800a2f5a055c005148902a60028a40814f00145cf40a1800a2d7204ec0051835026e0028c3a812b00145d64093800a2df2048c00515c9023e0028b2280f700145694079800a2c4203bc005161101b60028b1c80d300144da4061800a0f740fd4045800a001c0014033963e00460028010804f00dc01382950e1200cc022832f0f4a018486187f712ba45040348aed00da53cc924406d852a0cbc3e480370c0a09a404e4069804e0a5438480450f4a00cc197803700c2430c3fb895d230e26ec0349781159501a60138295008a00cc030872529e601a44a38b1280d3009c02282950e121e94019832f006e018486187f712ba461cbc04061808a009c14a80330e1200dc030804900d22f3c4dd8b5480d3009c01982950bd200fa030c005004e0a54070801080931eec1ca8048808b009c022942b172e0384002942b004e0a540228011172d011601b942b16ea50ac0138295006600dc48585e9007e430a019c00500c20014013803717be0a5479d8965065e011461a87090f760e540198b6307ba53cc28a82cf188e0de458c86750e464ef40154033800a009c01b803317bd0116002804500c350ac5d34045800a009c14a803717be011458c825d00d9011600280270f760e540228b6300930f741674045800a00dc5ef9551174e009c019c9a90529009e002942b004e2e9c01b8bdf062a0f1405a87a100662d8c0118b1922f60974380895d02f6461ca0e93e9186900ce0028037004e2f7ca158ba700662c64196802b0e1e5d3a019c005006e009c5ef942b2ea22e9a013c005016a1e84a1580370f52009c13c871121861fdc4ae9141230e00cc56e9781282e1812019d42b006e009c13c90c3016a1ea43d08033110a00d2019c005004e1c4405a87a1285600dc13c90c30fee25748a08045006601540b34045804e1c4405a87a1285600dc13c90c30fee25748c397810d4900ce01b9248804f02d43d487a1285600dc0228049065a00ac38780330c0a00f4013860314521fd201ec71d012a07fc1338017053d009e01b80450066181439680b528560124196802b0f521e840138bcf1452459a013c0050f5250ac03185b5100225c446d802725be1f3492b837b0d5a0b0ca7c8173007900ce01b80b528560114024832d00561c3c3d487a100c20f14513803313f65d844b8896f11b645c42f383050c061b1c3f6854d004e083404a8ba10f8a54f43cf86cb06260caa013c7ed002e0ad4013804700d253ecbfd8267053501a603185b50f9a1ab40d584270ada0e840d34063a4c20b1c09981c2804f0dec01387d1054a16d4133826b058d01860028037016a50ac0228049065a00ac38787a900aa45144c8896312ba2cac4589141230e1e241e682d706f6009c19d80c903de04f2024c00515ba2bb4861949115950116002942b006e008c57690c300aa00d40b38b0b16261ca40224023800a0f7438e82fb09d25ef406181ff00ee008c92b81fb03360c240cf857480470f7402440118022008a024c08f05ad011614a80b50f5200dc86188c6806b1fb408c801707ba02ac01a870304ca09b4b2796e3074100d6002811f0a9a1fb438282570926088c28983a10dad00c6a2791d5260900b63059489278900663c7941c801b1c3c00640158c16268a006c60b268d00160b6801500ea20ac4128127003200542ac87eb0e7a2a9431988110c620014006962b006200d40168de2806b58ac72f90b11f5203940d88f49289a047421286df2d62368c0f0867d02d204b49c24031954a18cc2ac80150032049c41588110c620034b15873d0fd600c401a944d023a5b2436f80912d620784539844d02861c740a8403580622a943198559002a0064093882b102218c44128005001a58ac5da83af03460cf4059861f005645144b2895d11d6461c01a80930e1616e4284980d169a2f0c8b58b8c806b00544128aa50c6200142ac80310032204431983af1056049c19e861f005645144b188db12ca24b43d08603001a2ed449487090bda5d6401a8143183a0eec6174035a28a25748c385b90a1202044788b8d26ce2c12018c015024e006455286330ab220ac4088631001a58ac016d8330346069cad7806100320bec25b896a801b00346d484e509e260bc08681171c3e00b40188ea31c463b8c77280f30c7e04aa018c1b71c6e3eb47d58faf1f9a043c2c08fb110264a540cc886710da14242888d0711ba217cb0d8434805b3b7485790b1215a397c0b4845f2c09006600a803105c2006401680dd006213b4031942b002a27ac03a880b024e18c400284fd0026075c0e985590fd64facb63830d00d21f2c078804903da0b1c03b819d0b05)))) (q (q (ReplayFast.packedGroup 6 0x56bc689400985da0bbc31b86b10e8e53d4329805500d20024bd5406983b60fbc1aa919d24ea3e1c27282ae80ab076c02385930caa4eac3e58fa2805f1ea439281db0c6e2294017874d066e1ab428185b31f1a248c02a406780320f54012896f0bce493c0328973125a019c00c83d5004a25bc2f39791000650acc1591690719019e1ea87090d265f8451e893105de0bb40b1845f2856261c4c195ce80cb0194021c019006e021402185e900560cb41858af2808716b45ea402597ca00663848003006e009400c80b9018201f4ba7806703b90066a1587a1004a00dc001804301e6493c4b2895d125a4504045802b22d201a4988801901ca18141de80da803311fc304924f12ba461c4b2818122860bdc00c807b0dce5f22034c025006e1c2405381352e9e02b2021c003028a009401b87090006125c03680690122010c8b49387021d010e3d087090e4e010a048c7a1006e45a49c380ec80db09e401280370e12000c33a87230d5e01b40488605012a255c4a8892d0bce25643a483050556458a04ac7a103b65bb41bd8531008d024602786af0e461e8404880df01620f141a884cf1686258c286850704624d1446d837f2dd9024639187a10e12010eba78261008645a405340438302010a036c6af0e4619d401280370e12000cb7a88f523d2182449f8749093245a437780ad04c20282034c0e31daa0252012c0370006076c1ee80a50f420094baa93d505f600e401583ff04160dec1c5835b2d4e025410383c51b5205ec8b49255013500960018037014a1e84154808b005650ac079924f12ca258c4ae884311b6461c06580bf01ce01a404880e100da1eac357802516865bb43c6850d0a0e058c1be934481c345a49068079262201da05fc02b28561e8401b80f3249e2594421895d230e032c4b188db01c202fca6186bf01ee097400c91690f420f7490680070c3602743d682cd2d2e05f409c92308033060400c92d081ef45a490680ed815a4c4406d40e180561e8401b80f3249e2594421895d230e032c4b188db07ba076c31b86750f561c8c357802516865bb43c6850305d20bc42da94df05ba186ca4285310a1a5f2424c849b1a1e4d9c91f40cb806e03cc10582292dea01b405fc095040e4e740c091690135029609280b881174ca40014085a2d2000a02cd42b01c101567e296d50ca236da026cfbb0f963e7a004c6b303b618dc177874729ea3ee432a8fbe8007000c301804d025600dc04280090e120c14074895d228201543928845278626b452c8bd50c5a084a02ac6030e120c144ae922b0c3e00ac97d8615023d00260958003010a180c02680090c3e00ac3858305025601540bd8603004e259c490864503960162042d43f071606740234059808e04b41ab82992c2101560bd800100260d142728d951fb900260018009004d000e0268003090e0154001c0070116000a02ac059004e00ac284804d025618b402a91210206052c26e84e503ce440c8889127010a2a0c6c5811d017d02160c8819b1eda39f4088808480b3009c01585090e16013409580590396075c009802f014a15f402a9121199e357432284dd09ca06cc0f280ed123e444470b912f220608fc3a2849d155224bc47282ad04f65252052c0590117013405a848f000e22bc9cd80a5024d016602a802700561424095912102560134272822715060d5c02340558056182c013404d8256009c0268d5f00b244b402a802b0a121294891910503b2079423682210116075c401978b1d5e0d5c30b405580aa04ac02c804d19aa032c0c781d32a6d032e0138eaf2bb2390c29281ad008e0f04b11815b0809015602c812b009a015406588c501a9032e8968d5f004e00ac28484a52246441409b81d703c901560958059225a009c0039129006e50ac02a860b00550156013832d00aa016c2dc800e80b3187c065804d0256009c01585092246025c07b8193289a016402340f7804e00ac2849123012e001c89480f703ae004c0ce824303663a6207bcf711fd63cb4b8081b1029a386c1ee80fd2965032e0958cd5009a009c30f80f700561424891813d022a032c0834115827a187c0cb804721f6045407e957f06ae5e2a09ec61f033a43ec0f841079ee2009c01585092246025c7f597010362386c07e84e1022a16a443a90fa81975c040d19623008d01660ad81fc80a750ac053404d8256009c026802b0a12448c081814b03ce014c0cf89fe80a704ac013804d00561424891810303ce3fac757804703323cb41ab96fa809b04ac01381071fd607340e78047009a3d642608eae809b0334065812b19aa009c029804d2bb25324264894b03bd013609580cb00a644c40bb84970296147c88280591d6e0934026823a820f125c09580130322066c01780551ee23a040838cc3214d041e0c88f7103363a04088819f004e0fb4083968b22521ad4270815d02964454a7e9104826b2d6c05082692b25038609a91690c36076c31b803702661814196802b0c52050c09e80a10162037c070847f0c12459c1e28fb112ca2574475892d24562eec0a390c930220584945976729d1051e2e58006828703042f48b5a827b1c94196802b006e04cc302803d027a17a4594413d8f52222a09ac03702661814196802b00aa0f1405881dd0f5200f4a988b28826708140114063adce5e0a01ec32d00561c2c01e87a90e4a) (q (ReplayFast.packedGroup 6 0x24384800300864214356806105d20c0417f8055005603ec3fd91f90e9d00260048037000a0004a1580f309fa075c0e98003210a173c2a594450da60ada004c037000a0004a1580f303b6009c27e801303961c240378011016a417484190cb001202f447890cf0c3e04ba004c23d02c6076c01380050002000c3e48081013a01e407880ef0b6e0bcc8e44005800601240028b1f00161ab4a158003145e009c02f80370e1200243d2801f12ca24b400e86050e4e1714a46874900560ba4281804c803b00044d483c501020282005c00300b20016a158037000a000406d80d91352030a004c003145e009c01b8001012602c42f580a6800b001402f800a800b0014196802b001215f4384800100061fd44ae922b228200dc51780490146009c991813114860282002c32d0056002438487f512ba48ac00e857d004e00449918004803b15f40104009800600043d2942b0afa00240538a2f002100262be80090042009a004d42b0f4a0004196802b0e3a1e04384917d0a124c8c49e88e9122202cc47593d32c4a02c420c87272aae5642002c0530003000c005803b00be00043d8982912e624b419684a70055000600e800500020024a158b8c803b002c01d805f000a000400487a5003e29644ae9141007a00744d68bc2807b1e94005803b00be296400280010e1200244568c15006e5d545e189bb169900ee00280090e4a00ec5f2896f2856179c01b88a1007a0d443f88ada807b00ec5f2896f0bce0024002942b11420d445b9403b800a000438480090e4a00741e98bc3285622844768b72800b002c01e8001800a00041e680030f721c240058be512e624b458f85cf02121ab4aa197e10056140c30f94ed2856002c0048003006e504c45083f523cd00162be804f0076012c005802b0a12182c384872500061f2401794710c1e347c4c28be5039a073c475892d08c6171c4b792992fc624142f3942b047e490400f80048097000c2e78b7e8077013c00187b90e82014402585cf0a96187ca398571027210a4165803b018a52c4041404b801600ac305860f125a012caa140598b9e472a028c00b000600dc00482e905fe0bec18080512856421402a88a10d5a00ac30591fa80ab17542a5861f28e64d8418f908480a30024001839d07f2228403a404f80165dd4015860b0e4a000c3079777125a20ec7ff402f87aa00ba026c0cd0e3e3ef4b8f404b8086156c0014043872a000a01ec637002100e610392290c0900962e780068017000c01381db1062002c010c0031062001c046401985be000a004c5e900561034001c0030032002401b802127aa00ac2f4803902de00e400c83d3004a25bc159807e80730064004802127aa00ac2f486290e4a1c2400187a900720f4c445802512e625c449688db2856076c1ee97552eb245a45cc403985f600dc0ed83dd2eaa5d8c01c96d9040d0086a15801900421ea431480090e4a1c24bc3897312e224b446d803d0fe20f4c445804f1306261c28087490d263cbc3c680f525d100f6314800300320024010978712e2236c4b9892d0e1200dc15481db018e0f74349921b1e5d00863148009006e0064392870900421fc4a15800f249e25944ae892d228260a40128213079a08949244021806e006457983d3004a25bc1599348801318a400c802107aa00944b785e7249e0024174870912e624b434987250e9a474415f897111b6000c00081db0c6e012c13c80430f52013c01e85b30db63f0c492804c809750ac00c802107aa00944b785e7249e000c01b804b00d200aa025c70900420024174801907aa29e40124021803200bc012896f0bce493c01b8020805f00741e986048043006439286050fe20f1402c97a680130064392870900060f54012897312e225bc8e8892d11b6179c92780650f5200bc01094bd065a00ac2f480512e4e1d34356803d00960022028c70900320f540128973125a25bc2f3924f00ca013c392802f00420cb401585e9297a4744001803d00960142027c7250e961acc51e404b809e012c160826122d2288a01ec019065a00ac2f4942b297a000c02a83c5007a27ba02ad169143d014600c83d5004a25bc2f39791005e0084196802b0a0e1264251849f0a0625cc4968073297a493c03287a90c0625d443d897111b61c94384800303b618dca7a805110a2210446480630e8e28f449891c700aa4b94198833300ce01b463b867f18fd01b62a1892f1292098c12f854480cf320c0ea82ad125d018e00c87a907aa1c2400181db114a3e3c7c68c7912461ab40318f89079636dc2b68e3a80a30f5403387471a0a03240284067947a058c4984051829e1ea41ea88a512b23e3c63c86ad1d1e018cb828206805f00641ea802512de179c92780650f5225c446d8973125a474444f87250e12000c0ed863722f60a2c175893717c6265415f874d046a034c35686b10b663e3463d89231f12573c6db82892e8a219474f402180320f54012896f0bce493cbc880650c0625d443d897111b625cc49687090006076c31b803700ce0cbcba7898d131215fc566802f05da008435686c12fc228f4498837f08be1f141ae805500a20efc034c5e922d22282028c37b065e071c6d0813f00a1015606895af2fae0712010c3d5005e0bb4177832f0f52076c31b80092fc228f4498837f0666117c1ae88511efe2174ac495530042) (ReplayFast.packedGroup 5 0x4a40138607285600dc00d80f3060e25941f28951123a162c459801d01ca024c00787a10f8e005c98780310f1e046414782070b0a18141ee8239003e1f3c1bd851500d609fc13880dd2a91007e00081190d5a1f2ca03401b803a00dc0138607001e1e8400c8605065a00ac387930f262e027c4b2895d24564c7437185490a8e05fc00088eb08fe1c3c05580a902ea081c395825904be080400d80b3119a1074256401d804e181c00787a1006e001404083c5285603cc00c80b117c2257498b8011802600aa007c001000a04a401b942b03ba001c007945f17a9003e0008037000a04a4013942b03ba001ca2f86070022003c00c802f0c0a4b7442580af0055006600080050252008a008c027006e00441f2802f12de48a404c4007800200140948027016e02e400380808027000430f8b7f25f210b42e88123212a08b2008c02701ae002e1f2896e8013021c5874007878a0f2405c94bd011d00160008005002e009c08d813b0056182c38780070396074c0eb803700120044005860b005a1914579808f123a246c1e985e722824c5c3be8804802300040e58017043e059428184750c8a257c18240098a6600040048007006e075c0e981cb002e04ec015870f004e182c08d80050c0a00440179683280201fa008c001017200b4005c50304a50026000800704f2046c00480750002140c00380370396005c09d802b000a009c29d802d001d002600081d703a6094a003c001002e04ec015870f004e182c08d8005080a0f340048007020a0a4c07592e708e2045c01b800f280203ca003c001008e001c00080170236092a004c001008e005c202811b000a07e40bb85e3001203ac07c84ff06aa4832004c001002e07e402380078226033a002c001002e001c07594130b9e01bc0fc8005008d001ea0985cf00de1f7c02340058226015a001c179000300dca158009000a000400180f3000e28bc013860700b9001ea158005000203cc0048007000603940498605145e1e94013800b0c0e500c06a812e8017096c39380090e12000c9c1802b0c1202ec4b2895d2dc248ac3c59304801300dc00180091062001c000942b0066028405689a9014d002600180252826000a003c037000a0004a1580f300060024005800700ea20c430f8044800f002c0048037000a0004a1580f30e1200ac00980270c1614243fd895d12ce48ac8c38921000e025c00c801d02f61b8c3228011014e02b49b38078803b0b4427284ba80330534200962900c1001e0098027006e0014000942b01e6002c00380091c4e004405a4013806e0014000942b01e6000c418807480172c7c01b8005000250ac0798019004e))) (q (q (ReplayFast.packedGroup 4 0x517c5c640118002003c0028129005250ac4a8894f0bce45048a9832080131ab40f9802a800f00440008007004e50ac002812901d2003c109956f0e1e1c44015832d00110046000942b000a04a4074800f004e001c014801100be0064017940a8023000400380272856001409480e9001e084cab7802903ba00dcb7b956d0e5a0044302803517a90046000942b000a04a4003945f03b9001e000942b000a04a40ee803701720c54085800f004e001c093817b0e02023c02f801914860302007cb1f003e003c009801b002200743d4802707a620144b785e728561e845619317007e2b6a00fc01328be006e008801d001e004c01b801f00362bac1968019005600bcabe401f806e50ac5b940118002007400787a100261ea4002802705b6236c9ae8037002e0044a1c8099059a1812008c9270021006e00e800f00261ea401b83c92d06006c904401d800a009c305801080371ca401c4013800a006c00980fa80370004007801b2856029c0028037015a290c050922901361eac09483c5060e259c490895d230e258c46d88b112ca227c1ee831501de03c43d087c7002e009c08c8013026600ac08680790e0209749b382392d7200b42e185c1003e416c28187cf12720a34120837b03de4ddc05981210a2a3dec0388e32803700140088001000a) (ReplayFast.packedGroup 3 0x102009c0072626004c015401b801600dc007802701b602741e280808027001c013982b10310046000800f024e06240c2942b006e046401a8685035603fc21387d72ead002e0008027001e00140948029000e50ac01b801701d2002cab78013100a485c1e683d3005e081cbe39755059a4cdc450801080270004a158005025203a40038017004e25c44b788db0bce4ae49e28008801700040028129004e003c0148007001600bc402896f0bce4f14044400b800250ac00d800b006a004a00dd42b006e003c00c805a80170004a158005025203a4013800f0052001c01b801700220b340058098802750ac01b800f1786)) (q (ReplayFast.packedGroup 2 0xdca15800b021600249f4817b0006036c06183150e0201dc02f801914860362001c0070f5a009c2dc8009266e000c015800d0d5a0042004c0010016001ca15800f002e009c00980c3014e4c4c00488188027000408d800b000e00dc013801b0b721eb400980ad078a000c015870f001a005435685030232) (ReplayFast.packedGroup 0 0x400b80030002001408c8140800b000408080038002009c0028129001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41030 : (runProg 6 (evenMask 217) (s41030,get4 s41030 0) p41030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h91 h94 h96 h103 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s41030 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7521 u64 64),(R u1 Z4 1)⟩,⟨(R u114 Z899 114),Z4296,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5686,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2347,(R Z7015 u64 64),Z2347,Z2347⟩⟩,⟨⟨(R u68 Z164 68),Z3471,(R Z7688 u94 94),(R u68 Z164 68)⟩,⟨Z1087,Z4621,Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R Z6340 u47 47),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u114 Z2605 114),(R (R Z7171 u47 47) u64 64),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u68 Z372 68),Z3726,(R Z7812 u47 47),(R u68 Z372 68)⟩,⟨(R u96 Z1216 96),Z5135,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2029 103),(R Z6778 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2750 117),Z7274,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4122,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5355,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2198,Z6913,Z2198,Z2198⟩,⟨(R u57 Z2917 57),(R Z7410 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3295,Z7567,(R u65 Z22 65)⟩,⟨(R u91 Z952 91),Z4390,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R Z1738 u42 42) u50 50),Z5799,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2428,Z7042,Z2428,Z2428⟩⟩,⟨⟨(R u65 Z206 65),Z3534,(R Z7727 u47 47),(R u65 Z206 65)⟩,⟨Z1125,Z4658,Z1125,Z1125⟩,⟨Z1937,(R Z6533 u94 94),Z1937,Z1937⟩,⟨Z2658,Z7191,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z428 65),Z3762,(R Z7839 u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5189,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2058 103),(R Z6805 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2806,(R Z7297 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z696 78),Z4164,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1439 96),Z5398,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2232,Z6932,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7438,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3327,(R Z7627 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z4417,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1797 103),Z5836,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7081 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z256 78),Z3589,(R Z7754 u94 94),(R u78 Z256 78)⟩,⟨Z1155,Z4720,Z1155,Z1155⟩,⟨Z1965,(R Z6652 u64 64),Z1965,Z1965⟩,⟨(R u114 Z2696 114),(R Z7226 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u15 Z500 15),Z3829,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1313,Z5234,Z1313,Z1313⟩,⟨(R u57 Z2095 57),(R (R Z6845 u47 47) u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7342 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z722 15),Z4220,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1499,Z5531,Z1499,Z1499⟩,⟨Z2259,(R Z6956 u47 47),Z2259,Z2259⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7459,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3378,(R (R Z7651 u64 64) u94 94),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),Z4504,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R Z6100 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2495,(R Z7132 u94 94),Z2495,Z2495⟩⟩,⟨⟨Z334,Z3645,Z7782,Z334⟩,⟨Z1178,Z5084,Z1178,Z1178⟩,⟨(R u103 Z2010 103),Z6722,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2725 53),(R Z7250 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3875,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1378 91),Z5295,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2166 106),(R Z6883 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2898,(R Z7380 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z840 65),Z4265,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1588 96),Z5577,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u106 Z2284 106),(R Z6991 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3099 u122 122),Z7481,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3237 u47 47) u61 61),Z7534,(R u1 Z9 1)⟩,⟨Z911,Z4304,Z911,Z911⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5698,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u62 Z2356 62),(R Z7024 u47 47),(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u68 Z168 68),Z3489,(R Z7702 u47 47),(R u68 Z168 68)⟩,⟨Z1098,Z4634,Z1098,Z1098⟩,⟨(R u117 Z1905 117),(R Z6400 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7177,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z379 68),Z3732,Z7819,(R u68 Z379 68)⟩,⟨(R u96 Z1223 96),Z5164,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2044,Z6784,Z2044,Z2044⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7280 u47 47),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u78 Z634 78),Z4133,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1420 u32 32),Z5360,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2215 u47 47),Z6917,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2922 57),Z7423,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z3299 96),(R Z7577 u64 64),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),Z4394,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1749 106),Z5811,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2433,(R Z7050 u47 47),Z2433,Z2433⟩⟩,⟨⟨(R u65 Z213 65),Z3547,(R Z7732 u64 64),(R u65 Z213 65)⟩,⟨Z1129,Z4670,Z1129,Z1129⟩,⟨Z1946,(R Z6549 u94 94),Z1946,Z1946⟩,⟨(R Z2663 u113 113),Z7195,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z440,Z3789,(R (R Z7847 u47 47) u64 64),Z440⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5200,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u103 Z2062 103),Z6820,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2817 53),Z7301,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4174,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1470 u61 61),Z5408,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2236,Z6937,Z2236,Z2236⟩,⟨(R u57 Z3000 57),(R Z7444 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨Z88,Z3337,(R Z7633 u94 94),Z88⟩,⟨(R u68 Z1006 68),Z4478,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,Z5847,Z1805,Z1805⟩,⟨Z2481,(R Z7092 u47 47),Z2481,Z2481⟩⟩,⟨⟨(R u78 Z268 78),Z3601,(R Z7759 u94 94),(R u78 Z268 78)⟩,⟨Z1160,Z5059,Z1160,Z1160⟩,⟨Z1970,(R Z6680 u47 47),Z1970,Z1970⟩,⟨Z2701,Z7234,Z2701,Z2701⟩⟩,⟨⟨(R u91 Z529 91),Z3837,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5254,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u57 Z2102 57),(R Z6855 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2880 u64 64),(R Z7353 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4227,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u62 Z1518 62),Z5555,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2268 u42 42),Z6971,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3052,(R Z7465 u47 47),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3413,(R Z7666 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),Z4592,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R Z6193 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2499,(R Z7142 u47 47),Z2499,Z2499⟩⟩,⟨⟨(R u4 Z341 4),Z3671,Z7787,(R u4 Z341 4)⟩,⟨Z1182,Z5106,Z1182,Z1182⟩,⟨(R u103 Z2014 103),Z6734,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2731 53),(R (R Z7254 u47 47) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3879,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1385 91),Z5307,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2173 106),Z6901,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2902,(R Z7391 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z851 65),Z4277,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u91 Z1597 91),Z5583,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6997 u94 94),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R Z3104 u122 122),(R Z7486 u47 47),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3247,(R Z7543 u47 47),(R u1 Z13 1)⟩,⟨(R Z938 u27 27),Z4373,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),Z5706,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2378 78),Z7029,(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨(R u68 Z172 68),Z3496,(R Z7715 u47 47),(R u68 Z172 68)⟩,⟨Z1105,Z4639,Z1105,Z1105⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6453 u94 94),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2634,Z7181,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3738,(R Z7829 u64 64),(R u1 Z392 1)⟩,⟨Z1231,Z5171,Z1231,Z1231⟩,⟨Z2050,(R Z6790 u47 47),Z2050,Z2050⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7286 u64 64),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z680 78),Z4143,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5386,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2221,Z6923,Z2221,Z2221⟩,⟨(R (R u57 Z2929 57) u61 61),Z7428,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z3309 96),(R (R Z7594 u47 47) u94 94),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z4402,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1773,Z5819,Z1773,Z1773⟩,⟨(R u103 Z2441 103),Z7068,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨Z225,Z3566,(R Z7736 u94 94),Z225⟩,⟨Z1137,Z4696,Z1137,Z1137⟩,⟨Z1951,(R Z6561 u94 94),Z1951,Z1951⟩,⟨Z2683,(R Z7199 u47 47),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z472 78),Z3801,(R (R Z7852 u47 47) u64 64),(R u78 Z472 78)⟩,⟨Z1289,Z5207,Z1289,Z1289⟩,⟨Z2067,(R Z6826 u47 47),Z2067,Z2067⟩,⟨(R u117 Z2834 117),(R Z7306 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z707 15),Z4185,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1484,Z5414,Z1484,Z1484⟩,⟨Z2240,Z6941,Z2240,Z2240⟩,⟨(R u57 Z3011 57),(R Z7449 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3353,(R Z7643 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z4485,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z5865,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2486,Z7107,Z2486,Z2486⟩⟩,⟨⟨Z281,Z3632,(R (R Z7765 u64 64) u94 94),Z281⟩,⟨Z1165,Z5070,Z1165,Z1165⟩,⟨Z1974,(R Z6700 u64 64),Z1974,Z1974⟩,⟨(R u114 Z2706 114),Z7239,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u4 Z548 4),Z3859,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1369 91),Z5282,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6862 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2890,(R Z7360 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4239,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1568,Z5561,Z1568,Z1568⟩,⟨(R u106 Z2272 106),Z6978,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3075 u64 64),(R Z7471 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3420,(R Z7675 u47 47),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),Z4604,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z6253 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2504,(R Z7155 u47 47),Z2504,Z2504⟩⟩,⟨⟨(R u4 Z351 4),Z3692,(R Z7791 u47 47),(R u4 Z351 4)⟩,⟨Z1195,Z5111,Z1195,Z1195⟩,⟨(R u103 Z2021 103),Z6750,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2737 117),Z7260,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3883,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1389 91),Z5331,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6905,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z2906,(R (R Z7396 u47 47) u64 64),Z2906,Z2906⟩⟩,⟨⟨Z875,Z4282,Z875,Z875⟩,⟨(R u96 Z1640 96),Z5675,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2321 u47 47) u61 61),Z7003,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u62 Z3175 62),Z7501,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3259,Z7557,(R u1 Z17 1)⟩,⟨(R Z943 u27 27),Z4386,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1712,Z5793,Z1712,Z1712⟩,⟨(R u106 Z2385 106),(R Z7034 u47 47),(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨(R u1 Z176 1),Z3505,(R Z7722 u64 64),(R u1 Z176 1)⟩,⟨Z1118,Z4647,Z1118,Z1118⟩,⟨Z1926,(R Z6492 u64 64),Z1926,Z1926⟩,⟨Z2646,(R Z7185 u47 47),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z421 65),Z3756,Z7833,(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),Z5177,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2054 u39 39),Z6797,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2783 117),(R (R Z7291 u47 47) u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z687 78),Z4158,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1431 96),Z5392,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2225,Z6927,Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z7432,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3319,(R Z7609 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z4407,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z5829,Z1789,Z1789⟩,⟨Z2465,Z7076,Z2465,Z2465⟩⟩,⟨⟨(R Z250 u14 14),Z3583,(R (R Z7740 u64 64) u94 94),(R Z250 u14 14)⟩,⟨Z1151,Z4710,Z1151,Z1151⟩,⟨Z1961,(R Z6592 u47 47),Z1961,Z1961⟩,⟨Z2691,Z7206,Z2691,Z2691⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3823,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1305,Z5228,Z1305,Z1305⟩,⟨Z2073,Z6835,Z2073,Z2073⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7331 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z713 15),Z4200,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1495 u94 94),Z5525,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2248,(R Z6945 u64 64),Z2248,Z2248⟩,⟨(R u121 Z3028 121),Z7455,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3372,(R Z7647 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4498,Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z6020 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2490,Z7119,Z2490,Z2490⟩⟩,⟨⟨(R u103 Z311 103),Z3639,(R Z7775 u64 64),(R u103 Z311 103)⟩,⟨Z1172,Z5079,Z1172,Z1172⟩,⟨(R u103 Z2005 103),Z6716,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2717,Z7246,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z557 4),Z3866,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1374 91),Z5288,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2126 121),(R Z6877 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2894,Z7366,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z799 78),Z4249,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1581 96),Z5567,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u106 Z2279 106),Z6983,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3088,(R Z7476 u47 47),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3427,(R Z7682 u47 47),(R u68 Z160 68)⟩,⟨Z1076,Z4610,Z1076,Z1076⟩,⟨Z1865,Z6301,Z1865,Z1865⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3719,(R Z7796 u64 64),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),Z5130,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2025 103),Z6758,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2743 117),(R Z7264 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z595,Z3910,Z595,Z595⟩,⟨(R u91 Z1393 91),Z5336,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6909,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z2910,Z7402,Z2910,Z2910⟩⟩,⟨⟨(R Z890 u50 50),Z4286,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u96 Z1650 96),Z5680,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,Z7007,Z2342,Z2342⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7511 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3233 u61 61) u64 64),(R Z7522 u94 94),(R u1 Z5 1)⟩,⟨Z901,Z4298,Z901,Z901⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5689,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2348,(R Z7021 u64 64),Z2348,Z2348⟩⟩,⟨⟨(R u68 Z165 68),Z3472,(R (R Z7694 u47 47) u94 94),(R u68 Z165 68)⟩,⟨Z1088,Z4622,Z1088,Z1088⟩,⟨(R u53 Z1891 53),Z6341,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7172 u64 64),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z373 68),Z3727,(R Z7814 u64 64),(R u68 Z373 68)⟩,⟨(R u96 Z1217 96),Z5137,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2030,Z6779,Z2030,Z2030⟩,⟨(R u117 Z2751 117),(R Z7275 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4125,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5356,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R Z2210 u47 47),(R Z6914 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2918 57),(R Z7420 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3296,(R Z7568 u94 94),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),Z4391,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1743 106),Z5801,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u103 Z2429 103),(R Z7043 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3536,(R Z7729 u64 64),(R u65 Z207 65)⟩,⟨(R Z1126 u94 94),Z4660,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1939,(R Z6537 u94 94),Z1939,Z1939⟩,⟨Z2659,(R Z7192 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z430 65),Z3763,(R (R Z7841 u47 47) u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5191,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2059 103),(R Z6815 u47 47),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2807 53),Z7298,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4170,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1447,Z5399,Z1447,Z1447⟩,⟨Z2233,Z6934,Z2233,Z2233⟩,⟨(R u57 Z2950 57),(R Z7441 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3331,(R Z7629 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4418,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1799,Z5843,Z1799,Z1799⟩,⟨(R (R Z2477 u47 47) u64 64),Z7083,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z262 78),Z3591,(R Z7755 u94 94),(R u78 Z262 78)⟩,⟨Z1156,Z4726,Z1156,Z1156⟩,⟨Z1966,(R Z6664 u47 47),Z1966,Z1966⟩,⟨Z2697,Z7227,Z2697,Z2697⟩⟩,⟨⟨(R u15 Z506 15),Z3830,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1316,Z5249,Z1316,Z1316⟩,⟨(R u57 Z2097 57),(R (R Z6847 u64 64) u94 94),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2859,(R Z7343 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4223,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1505,Z5551,Z1505,Z1505⟩,⟨Z2261,(R Z6958 u64 64),Z2261,Z2261⟩,⟨(R u121 Z3039 121),(R Z7460 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3380,Z7656,(R u4 Z147 4)⟩,⟨(R u53 Z1039 53),Z4510,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1838 4),(R Z6129 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2496,(R (R Z7134 u47 47) u94 94),Z2496,Z2496⟩⟩,⟨⟨(R u4 Z335 4),Z3647,Z7783,(R u4 Z335 4)⟩,⟨Z1179,Z5085,Z1179,Z1179⟩,⟨(R u103 Z2011 103),Z6725,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2726 53),(R Z7251 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3876,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1379 91),Z5297,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2167 106),Z6895,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2899,(R Z7385 u47 47),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z843 65),Z4266,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1590 91),Z5578,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2293,(R Z6992 u94 94),Z2293,Z2293⟩,⟨(R Z3100 u122 122),(R Z7482 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3243,Z7535,(R u1 Z10 1)⟩,⟨Z917,Z4310,Z917,Z917⟩,⟨Z1659,Z5701,Z1659,Z1659⟩,⟨(R u62 Z2362 62),(R Z7026 u64 64),(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u68 Z169 68),Z3491,(R Z7704 u64 64),(R u68 Z169 68)⟩,⟨Z1099,Z4636,Z1099,Z1099⟩,⟨(R u117 Z1907 117),(R Z6409 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7178 u94 94),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨Z384,Z3733,(R Z7824 u47 47),Z384⟩,⟨Z1224,Z5165,Z1224,Z1224⟩,⟨Z2045,Z6785,Z2045,Z2045⟩,⟨(R u53 Z2756 53),(R Z7282 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4134,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5362,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2216,Z6920,Z2216,Z2216⟩,⟨(R u57 Z2926 57),(R Z7424 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z3300 96),(R Z7585 u47 47),(R u65 Z28 65)⟩,⟨Z966,Z4395,Z966,Z966⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5813,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u103 Z2435 103),(R Z7052 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u65 Z214 65),Z3548,(R Z7733 u94 94),(R u65 Z214 65)⟩,⟨Z1130,Z4671,Z1130,Z1130⟩,⟨Z1948,(R Z6553 u94 94),Z1948,Z1948⟩,⟨(R Z2665 u113 113),Z7196,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3794,(R Z7849 u47 47),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),Z5201,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2064 103),Z6821,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2819 53),Z7302,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4175,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1471 u61 61),Z5409,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2237,Z6938,Z2237,Z2237⟩,⟨(R u57 Z3001 57),(R Z7446 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3341,(R Z7640 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4480,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1808 103),Z5849,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2482,(R Z7094 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u78 Z269 78),Z3603,(R (R Z7760 u47 47) u94 94),(R u78 Z269 78)⟩,⟨Z1161,Z5066,Z1161,Z1161⟩,⟨Z1971,(R Z6688 u64 64),Z1971,Z1971⟩,⟨(R u114 Z2703 114),(R Z7235 u47 47),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u91 Z535 91),Z3840,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5257,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6857,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2881 u64 64),(R Z7356 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z758,Z4228,Z758,Z758⟩,⟨(R (R Z1521 u14 14) u32 32),Z5556,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u106 Z2269 106),(R Z6972 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3072,(R Z7467 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3415,(R Z7672 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z4594,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),(R Z6196 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2500,(R Z7144 u64 64),Z2500,Z2500⟩⟩,⟨⟨(R u4 Z345 4),Z3675,(R Z7788 u47 47),(R u4 Z345 4)⟩,⟨Z1186,Z5107,Z1186,Z1186⟩,⟨(R u103 Z2016 103),(R Z6738 u94 94),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2732 53),(R Z7255 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3880,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1386 91),Z5309,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2175 106),Z6902,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2903,(R Z7392 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z854 65),Z4278,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1637 96),Z5585,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2318 u47 47) u61 61),(R (R Z6998 u47 47) u94 94),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7487 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3256,(R Z7545 u64 64),(R u1 Z14 1)⟩,⟨Z940,Z4375,Z940,Z940⟩,⟨(R u65 Z1700 65),Z5789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u106 Z2379 106),(R Z7030 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u68 Z173 68),Z3498,(R Z7717 u64 64),(R u68 Z173 68)⟩,⟨Z1108,Z4640,Z1108,Z1108⟩,⟨(R u117 Z1914 117),(R Z6456 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z7182,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3739,(R Z7830 u47 47),(R u1 Z398 1)⟩,⟨Z1235,Z5173,Z1235,Z1235⟩,⟨(R Z2051 u39 39),Z6791,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2763 53),(R Z7287 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4144,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5387,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2222,Z6924,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z7429,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z3310 96),(R (R Z7596 u64 64) u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z4403,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1779,Z5820,Z1779,Z1779⟩,⟨(R u103 Z2444 103),Z7070,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨Z228,Z3570,(R Z7737 u94 94),Z228⟩,⟨Z1141,Z4700,Z1141,Z1141⟩,⟨Z1954,(R (R Z6565 u64 64) u94 94),Z1954,Z1954⟩,⟨Z2684,Z7200,Z2684,Z2684⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3803,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1299,Z5223,Z1299,Z1299⟩,⟨Z2068,(R Z6828 u64 64),Z2068,Z2068⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7317 u47 47),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u15 Z708 15),Z4186,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1485,Z5416,Z1485,Z1485⟩,⟨Z2241,Z6942,Z2241,Z2241⟩,⟨(R u57 Z3013 57),(R (R Z7450 u47 47) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3355,(R Z7644 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z4486,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z5870,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2487,(R Z7108 u94 94),Z2487,Z2487⟩⟩,⟨⟨(R u15 Z289 15),Z3633,(R (R Z7766 u47 47) u94 94),(R u15 Z289 15)⟩,⟨Z1166,Z5072,Z1166,Z1166⟩,⟨Z1975,(R Z6704 u47 47),Z1975,Z1975⟩,⟨(R u114 Z2707 114),Z7242,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u4 Z551 4),Z3860,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1370 91),Z5284,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2121 121),(R Z6871 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2891,(R (R Z7361 u64 64) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4240,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u15 Z1569 15),Z5562,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2274,(R Z6979 u47 47),Z2274,Z2274⟩,⟨Z3076,(R Z7473 u64 64),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3422,(R Z7677 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z4606,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z6284 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2506,(R Z7160 u47 47),Z2506,Z2506⟩⟩,⟨⟨(R u4 Z352 4),Z3696,(R Z7793 u64 64),(R u4 Z352 4)⟩,⟨Z1198,Z5112,Z1198,Z1198⟩,⟨(R u103 Z2022 103),(R Z6754 u94 94),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2739 117),Z7261,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3884,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1390 91),Z5332,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2184 106),Z6906,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2907,(R Z7397 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z885,Z4283,Z885,Z885⟩,⟨(R u96 Z1641 96),Z5676,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2325,Z7004,Z2325,Z2325⟩,⟨(R u62 Z3178 62),(R Z7502 u94 94),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3260,(R Z7560 u64 64),(R u1 Z18 1)⟩,⟨(R u91 Z945 91),Z4387,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1734 u42 42),Z5795,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R (R Z7035 u47 47) u64 64),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩⟩,⟨⟨(R u1 Z180 1),Z3506,Z7723,(R u1 Z180 1)⟩,⟨Z1121,Z4648,Z1121,Z1121⟩,⟨Z1928,(R Z6493 u94 94),Z1928,Z1928⟩,⟨Z2647,Z7186,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z422 65),Z3758,(R Z7834 u47 47),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5183,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2055 u39 39),Z6799,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7292 u64 64),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4160,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1432 96),Z5393,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2226,(R Z6929 u47 47),Z2226,Z2226⟩,⟨(R u121 Z2941 121),(R Z7433 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3321,(R Z7615 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z4408,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1790 u39 39),Z5831,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2467,Z7077,Z2467,Z2467⟩⟩,⟨⟨Z251,Z3585,(R (R Z7745 u47 47) u94 94),Z251⟩,⟨Z1152,Z4712,Z1152,Z1152⟩,⟨Z1962,(R Z6597 u64 64),Z1962,Z1962⟩,⟨(R u114 Z2693 114),(R Z7212 u47 47),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u106 Z482 106),Z3826,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1310,Z5230,Z1310,Z1310⟩,⟨Z2076,(R Z6836 u47 47),Z2076,Z2076⟩,⟨(R u117 Z2845 117),(R Z7333 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z716 15),Z4206,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1496 u94 94),Z5527,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2249,Z6947,Z2249,Z2249⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7456,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3373,(R Z7648 u94 94),(R u4 Z143 4)⟩,⟨(R u53 Z1027 53),Z4499,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R Z6028 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2491,(R Z7125 u47 47),Z2491,Z2491⟩⟩,⟨⟨(R u103 Z317 103),Z3641,(R Z7779 u47 47),(R u103 Z317 103)⟩,⟨Z1174,Z5080,Z1174,Z1174⟩,⟨(R u103 Z2007 103),Z6717,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2721 53),(R Z7247 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3868,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),Z5289,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2128 121),(R Z6878 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2895,(R Z7367 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4250,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1583 96),Z5568,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u106 Z2280 106),Z6986,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3095,Z7477,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3465,(R Z7684 u64 64),(R u68 Z161 68)⟩,⟨Z1079,Z4612,Z1079,Z1079⟩,⟨Z1871,Z6304,Z1871,Z1871⟩,⟨(R u114 Z2598 114),(R Z7167 u47 47),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z366 68),Z3721,(R Z7802 u64 64),(R u68 Z366 68)⟩,⟨(R u96 Z1210 96),Z5131,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2026 103),(R Z6761 u47 47),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2744 117),Z7266,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z599,Z3926,Z599,Z599⟩,⟨Z1394,Z5337,Z1394,Z1394⟩,⟨(R (R u106 Z2188 106) u122 122),Z6910,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z2911,Z7407,Z2911,Z2911⟩⟩,⟨⟨(R u114 Z894 114),Z4287,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u96 Z1651 96),Z5682,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2344,(R Z7008 u64 64),Z2344,Z2344⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7512 u94 94),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7528 u47 47) u94 94),(R u1 Z7 1)⟩,⟨(R u114 Z903 114),Z4300,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5690,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2350,Z7022,Z2350,Z2350⟩⟩,⟨⟨(R u68 Z166 68),Z3473,(R Z7695 u94 94),(R u68 Z166 68)⟩,⟨Z1090,Z4624,Z1090,Z1090⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6348 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7173,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z377 68),Z3729,(R (R Z7816 u47 47) u64 64),(R u68 Z377 68)⟩,⟨(R u96 Z1219 96),Z5157,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2041,Z6781,Z2041,Z2041⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7277 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4126,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1418 u27 27),Z5358,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2212 u47 47),Z6915,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2920 57),Z7421,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z3297 96),(R Z7575 u47 47),(R u65 Z25 65)⟩,⟨Z956,Z4392,Z956,Z956⟩,⟨(R u114 Z1744 114),Z5807,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2430,Z7047,Z2430,Z2430⟩⟩,⟨⟨(R u65 Z208 65),Z3540,(R Z7730 u47 47),(R u65 Z208 65)⟩,⟨(R Z1127 u94 94),Z4662,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1942,(R Z6541 u94 94),Z1942,Z1942⟩,⟨(R Z2660 u113 113),Z7193,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z431 65),Z3784,(R Z7843 u47 47),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5194,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u103 Z2060 103),(R Z6817 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2808 53),Z7299,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z700 78),Z4171,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1450,Z5400,Z1450,Z1450⟩,⟨Z2234,Z6935,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7442,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3333,(R (R Z7631 u47 47) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4419,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1802 103),Z5844,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7085 u94 94),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z3595,(R (R Z7756 u47 47) u94 94),(R u78 Z263 78)⟩,⟨Z1157,Z4728,Z1157,Z1157⟩,⟨Z1968,(R Z6669 u64 64),Z1968,Z1968⟩,⟨Z2698,(R Z7228 u94 94),Z2698,Z2698⟩⟩,⟨⟨(R Z517 u27 27),Z3833,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1328,Z5250,Z1328,Z1328⟩,⟨(R u57 Z2099 57),Z6852,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2866,(R Z7350 u47 47),Z2866,Z2866⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4224,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u62 Z1507 62),Z5552,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2264 u42 42),(R Z6968 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7462,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3382,(R Z7657 u47 47),(R u4 Z149 4)⟩,⟨(R u117 Z1053 117),Z4512,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R Z6160 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2497,(R (R Z7136 u64 64) u94 94),Z2497,Z2497⟩⟩,⟨⟨(R u4 Z339 4),Z3649,(R Z7784 u47 47),(R u4 Z339 4)⟩,⟨Z1180,Z5087,Z1180,Z1180⟩,⟨(R u103 Z2012 103),(R Z6728 u47 47),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2728 53),(R Z7252 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3877,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1381 91),Z5303,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2169 106),(R Z6898 u47 47),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2900,(R Z7387 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z845 65),Z4267,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1592 91),Z5580,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2295,(R Z6995 u94 94),Z2295,Z2295⟩,⟨(R Z3101 u122 122),(R Z7483 u47 47),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3244,(R Z7536 u47 47),(R u1 Z11 1)⟩,⟨Z924,Z4311,Z924,Z924⟩,⟨(R u1 Z1663 1),Z5702,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2370 u14 14) u42 42),Z7027,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩⟩,⟨⟨(R u68 Z170 68),Z3493,Z7706,(R u68 Z170 68)⟩,⟨Z1100,Z4637,Z1100,Z1100⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6440 u47 47),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2613,Z7179,Z2613,Z2613⟩⟩,⟨⟨Z387,Z3735,(R Z7826 u64 64),Z387⟩,⟨(R u96 Z1226 96),Z5168,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2046,Z6787,Z2046,Z2046⟩,⟨(R u53 Z2757 53),Z7283,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z651 u79 79),Z4135,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u91 Z1423 91),Z5382,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2219,Z6921,Z2219,Z2219⟩,⟨(R u57 Z2927 57),Z7425,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3307,Z7586,(R u65 Z29 65)⟩,⟨Z970,Z4396,Z970,Z970⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5815,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u103 Z2438 103),(R Z7065 u47 47),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u65 Z218 65),Z3550,(R Z7734 u94 94),(R u65 Z218 65)⟩,⟨Z1132,Z4672,Z1132,Z1132⟩,⟨Z1949,(R (R Z6557 u47 47) u94 94),Z1949,Z1949⟩,⟨Z2666,Z7197,Z2666,Z2666⟩⟩,⟨⟨(R Z464 u42 42),Z3799,(R (R Z7850 u47 47) u64 64),(R Z464 u42 42)⟩,⟨(R u121 Z1280 121),Z5204,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2065 103),Z6823,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2821 53),Z7303,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4176,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1472 u61 61),Z5411,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2238,Z6939,Z2238,Z2238⟩,⟨(R u57 Z3002 57),(R Z7447 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3351,Z7641,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4482,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,Z5851,Z1815,Z1815⟩,⟨Z2483,(R Z7104 u47 47),Z2483,Z2483⟩⟩,⟨⟨(R u78 Z274 78),Z3613,(R (R Z7762 u64 64) u94 94),(R u78 Z274 78)⟩,⟨Z1162,Z5068,Z1162,Z1162⟩,⟨Z1972,(R Z6692 u47 47),Z1972,Z1972⟩,⟨(R u114 Z2704 114),(R Z7237 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R Z541 u79 79),Z3854,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5277,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6860 u47 47),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2883 u64 64),(R Z7357 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4236,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1553,Z5558,Z1553,Z1553⟩,⟨(R u106 Z2270 106),Z6973,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3073 u64 64),Z7468,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3417,Z7673,(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),Z4596,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R Z6224 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2502,(R Z7149 u47 47),Z2502,Z2502⟩⟩,⟨⟨(R u4 Z346 4),Z3690,Z7789,(R u4 Z346 4)⟩,⟨Z1189,Z5108,Z1189,Z1189⟩,⟨(R u103 Z2018 103),(R Z6745 u47 47),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2735 53),(R (R Z7256 u64 64) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3881,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1387 91),Z5311,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2177 106),Z6903,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2904,(R Z7394 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z859 u113 113),Z4280,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1638 96),Z5672,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6999 u94 94),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7488 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3257,(R Z7549 u47 47),(R u1 Z15 1)⟩,⟨(R Z941 u27 27),Z4376,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1703 65),Z5791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7031 u47 47),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩⟩,⟨⟨(R u68 Z174 68),Z3500,Z7719,(R u68 Z174 68)⟩,⟨Z1114,Z4645,Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R Z6481 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z7183,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z415 65),Z3741,(R (R Z7831 u47 47) u64 64),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5174,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u39 39),(R Z6792 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7289 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4153,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5389,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2223,Z6925,Z2223,Z2223⟩,⟨(R u121 Z2937 121),Z7430,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3311 u126 126),(R Z7602 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z4404,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1787 u39 39),Z5822,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2450 u79 79),Z7071,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨Z244,Z3581,(R (R Z7738 u47 47) u94 94),Z244⟩,⟨Z1146,Z4706,Z1146,Z1146⟩,⟨Z1957,(R (R Z6568 u64 64) u94 94),Z1957,Z1957⟩,⟨(R Z2689 u50 50),(R Z7201 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u106 Z476 106),Z3805,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1300,Z5226,Z1300,Z1300⟩,⟨Z2070,Z6831,Z2070,Z2070⟩,⟨(R u117 Z2836 117),(R Z7319 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z710 15),Z4187,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1487,Z5523,Z1487,Z1487⟩,⟨Z2242,(R Z6943 u47 47),Z2242,Z2242⟩,⟨(R u121 Z3026 121),(R Z7451 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3357,(R Z7645 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z4488,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R Z5914 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2488,(R Z7115 u47 47),Z2488,Z2488⟩⟩,⟨⟨(R u15 Z295 15),Z3635,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u15 Z295 15)⟩,⟨Z1167,Z5074,Z1167,Z1167⟩,⟨Z1976,(R (R Z6708 u47 47) u64 64),Z1976,Z1976⟩,⟨Z2709,Z7244,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z554 4),Z3861,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1372 91),Z5285,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2123 121),(R Z6873 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,Z7364,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z797 78),Z4242,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u15 Z1573 15),Z5563,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2276,(R Z6981 u64 64),Z2276,Z2276⟩,⟨Z3084,Z7474,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3424,Z7678,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z4607,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R Z6292 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3716,(R Z7794 u47 47),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),Z5114,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2023 103),Z6755,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2740 117),(R Z7262 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3885,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1391 91),Z5333,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6907 u94 94),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z2908,Z7400,Z2908,Z2908⟩⟩,⟨⟨(R Z887 u50 50),Z4284,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1642 96),Z5677,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2334,Z7005,Z2334,Z2334⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7503,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3261,(R Z7563 u64 64),(R u65 Z20 65)⟩,⟨(R u91 Z948 91),Z4388,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5797,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u78 Z2389 78),(R Z7036 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R u1 Z186 1),Z3527,(R Z7724 u47 47),(R u1 Z186 1)⟩,⟨(R Z1123 u94 94),Z4656,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1931,(R Z6524 u47 47),Z1931,Z1931⟩,⟨Z2648,(R Z7187 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z424 65),Z3759,(R Z7836 u64 64),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5186,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2056,Z6801,Z2056,Z2056⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7295,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4161,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1433 96),Z5394,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2228,Z6930,Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R Z7434 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3323,Z7619,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z4410,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1791 u39 39),Z5832,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2469,(R Z7079 u47 47),Z2469,Z2469⟩⟩,⟨⟨(R Z253 u14 14),Z3586,(R (R Z7747 u64 64) u94 94),(R Z253 u14 14)⟩,⟨Z1153,Z4718,Z1153,Z1153⟩,⟨Z1963,(R Z6600 u64 64),Z1963,Z1963⟩,⟨(R u114 Z2694 114),(R Z7214 u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3827,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1311,Z5231,Z1311,Z1311⟩,⟨Z2082,(R Z6838 u64 64),Z2082,Z2082⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7334,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4208,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1497 u94 94),Z5528,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2250,(R Z6949 u94 94),Z2250,Z2250⟩,⟨(R u121 Z3036 121),Z7457,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3375,(R (R Z7649 u47 47) u94 94),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z4500,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R Z6061 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2492,(R Z7127 u64 64),Z2492,Z2492⟩⟩,⟨⟨(R u103 Z323 103),Z3642,Z7780,(R u103 Z323 103)⟩,⟨Z1176,Z5081,Z1176,Z1176⟩,⟨(R u103 Z2008 103),Z6719,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2722 53),(R Z7248 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3873,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1376 91),Z5291,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2163 106),(R Z6880 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2896,Z7368,Z2896,Z2896⟩⟩,⟨⟨(R u96 Z803 96),Z4251,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5569,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u106 Z2281 106),(R Z6989 u47 47),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3097,(R Z7478 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3469,(R (R Z7686 u47 47) u64 64),(R u68 Z162 68)⟩,⟨Z1081,Z4618,Z1081,Z1081⟩,⟨(R u53 Z1877 53),(R Z6309 u94 94),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u114 Z2599 114),(R Z7169 u64 64),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z367 68),Z3722,(R Z7805 u47 47),(R u68 Z367 68)⟩,⟨Z1212,Z5133,Z1212,Z1212⟩,⟨(R u103 Z2027 103),(R Z6763 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2745 117),(R Z7269 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z612 15),Z3938,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1409,Z5339,Z1409,Z1409⟩,⟨Z2189,Z6911,Z2189,Z2189⟩,⟨(R u57 Z2914 57),(R Z7408 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z895,Z4288,Z895,Z895⟩,⟨(R u96 Z1652 96),Z5683,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2345,Z7010,Z2345,Z2345⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7513,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7530 u64 64) u94 94),(R u1 Z8 1)⟩,⟨(R u114 Z908 114),Z4302,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u96 Z1657 96),Z5692,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u62 Z2351 62),Z7023,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u68 Z167 68),Z3488,(R (R Z7696 u64 64) u94 94),(R u68 Z167 68)⟩,⟨Z1093,Z4632,Z1093,Z1093⟩,⟨(R u117 Z1903 117),(R Z6361 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7176,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u68 Z378 68),Z3730,(R Z7817 u64 64),(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),Z5162,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2042,(R Z6783 u94 94),Z2042,Z2042⟩,⟨Z2753,Z7279,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z633 78),Z4127,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5359,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2214 u47 47),(R Z6916 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2921 57),(R Z7422 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3298,Z7576,(R u65 Z26 65)⟩,⟨(R u91 Z958 91),Z4393,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5808,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u103 Z2432 103),Z7048,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u65 Z212 65),Z3546,(R (R Z7731 u47 47) u64 64),(R u65 Z212 65)⟩,⟨(R Z1128 u94 94),Z4664,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1945,(R Z6545 u94 94),Z1945,Z1945⟩,⟨(R Z2661 u113 113),Z7194,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z436,Z3787,(R Z7845 u64 64),Z436⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5196,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u103 Z2061 103),(R Z6819 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2810 53),Z7300,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4172,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1469 u61 61),Z5402,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2235,(R Z6936 u94 94),Z2235,Z2235⟩,⟨Z2999,(R Z7443 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3335,(R Z7632 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4420,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1803 103),Z5846,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7086,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨Z264,Z3596,(R (R Z7758 u64 64) u94 94),Z264⟩,⟨Z1158,Z5057,Z1158,Z1158⟩,⟨Z1969,(R Z6672 u64 64),Z1969,Z1969⟩,⟨Z2699,Z7229,Z2699,Z2699⟩⟩,⟨⟨(R u91 Z522 91),Z3835,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5251,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u57 Z2100 57),(R Z6853 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2878,(R Z7352 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4226,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u62 Z1509 62),Z5554,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2266 u42 42),(R Z6970 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7464,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3412,(R Z7659 u64 64),(R u4 Z150 4)⟩,⟨(R u117 Z1056 117),Z4590,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),(R Z6168 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2498,Z7140,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z340 4),Z3651,(R Z7786 u64 64),(R u4 Z340 4)⟩,⟨Z1181,Z5103,Z1181,Z1181⟩,⟨(R u103 Z2013 103),(R Z6730 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2729 53),(R Z7253 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3878,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1384 91),Z5306,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2171 106),(R Z6900 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2901,(R Z7389 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z849 65),Z4268,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,Z5581,Z1594,Z1594⟩,⟨Z2304,(R Z6996 u94 94),Z2304,Z2304⟩,⟨(R Z3102 u122 122),(R Z7485 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3245,(R Z7538 u64 64),(R u1 Z12 1)⟩,⟨Z930,Z4312,Z930,Z930⟩,⟨(R u65 Z1689 65),Z5704,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u106 Z2375 106),(R Z7028 u47 47),(R u106 Z2375 106),(R u106 Z2375 106)⟩⟩,⟨⟨(R u68 Z171 68),Z3495,Z7708,(R u68 Z171 68)⟩,⟨Z1103,Z4638,Z1103,Z1103⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6448 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2623,Z7180,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),Z3737,(R Z7827 u47 47),(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),Z5169,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2047,Z6789,Z2047,Z2047⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7285,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z679 78),Z4142,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1424 91),Z5383,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2220,(R Z6922 u94 94),Z2220,Z2220⟩,⟨(R u57 Z2928 57),Z7426,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z3308 96),(R Z7587 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z4401,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z5818,Z1765,Z1765⟩,⟨Z2439,(R Z7067 u64 64),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z219 65),Z3564,(R Z7735 u94 94),(R u65 Z219 65)⟩,⟨Z1135,Z4694,Z1135,Z1135⟩,⟨Z1950,(R (R Z6560 u47 47) u94 94),Z1950,Z1950⟩,⟨Z2671,Z7198,Z2671,Z2671⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3800,(R Z7851 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1288,Z5205,Z1288,Z1288⟩,⟨(R u103 Z2066 103),Z6825,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2833 117),(R Z7304 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z706 15),Z4178,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1473 u61 61),Z5412,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2239,Z6940,Z2239,Z2239⟩,⟨(R u57 Z3010 57),(R Z7448 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3352,(R Z7642 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4484,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,Z5863,Z1818,Z1818⟩,⟨Z2485,(R Z7106 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z277,Z3620,(R (R Z7763 u47 47) u94 94),Z277⟩,⟨Z1163,Z5069,Z1163,Z1163⟩,⟨Z1973,(R Z6697 u64 64),Z1973,Z1973⟩,⟨(R u114 Z2705 114),(R Z7238 u94 94),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z546,Z3858,Z546,Z546⟩,⟨(R u91 Z1368 91),Z5278,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6861,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2885 u64 64),(R (R Z7359 u47 47) u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4238,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1567 15),Z5559,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u106 Z2271 106),Z6976,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3074 u64 64),Z7469,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3418,Z7674,(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),Z4602,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R Z6232 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2503,(R Z7151 u64 64),Z2503,Z2503⟩⟩,⟨⟨(R u4 Z347 4),Z3691,(R Z7790 u64 64),(R u4 Z347 4)⟩,⟨Z1192,Z5110,Z1192,Z1192⟩,⟨(R u103 Z2020 103),(R Z6747 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7259,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z586 68),Z3882,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1388 91),Z5328,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2180 106),Z6904,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2905,(R Z7395 u47 47),Z2905,Z2905⟩⟩,⟨⟨Z864,Z4281,Z864,Z864⟩,⟨(R u96 Z1639 96),Z5673,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2320 u61 61),(R (R Z7000 u64 64) u94 94),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7500 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3258,(R Z7556 u64 64),(R u1 Z16 1)⟩,⟨(R Z942 u27 27),Z4385,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1706 u113 113),Z5792,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u78 Z2383 78),(R Z7033 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z175,Z3503,(R Z7720 u47 47),Z175⟩,⟨Z1115,Z4646,Z1115,Z1115⟩,⟨Z1924,(R Z6484 u47 47),Z1924,Z1924⟩,⟨Z2645,Z7184,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z418 65),Z3743,(R Z7832 u64 64),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5175,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2053 u39 39),(R Z6796 u94 94),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2782 117),(R Z7290 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4154,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u91 Z1429 91),Z5390,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2224,Z6926,Z2224,Z2224⟩,⟨(R u121 Z2938 121),(R Z7431 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7604 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4406,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1788 u39 39),Z5828,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2454,(R Z7072 u94 94),Z2454,Z2454⟩⟩,⟨⟨(R Z249 u14 14),Z3582,(R Z7739 u94 94),(R Z249 u14 14)⟩,⟨Z1148,Z4708,Z1148,Z1148⟩,⟨Z1959,(R Z6589 u47 47),Z1959,Z1959⟩,⟨(R Z2690 u50 50),(R Z7205 u94 94),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u78 Z478 78),Z3806,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1302,Z5227,Z1302,Z1302⟩,⟨Z2072,Z6833,Z2072,Z2072⟩,⟨(R u117 Z2843 117),(R Z7329 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z711 15),Z4188,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1490,Z5524,Z1490,Z1490⟩,⟨Z2247,Z6944,Z2247,Z2247⟩,⟨(R u121 Z3027 121),(R (R Z7452 u64 64) u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3359,(R Z7646 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,Z4496,Z1018,Z1018⟩,⟨(R u4 Z1828 4),(R Z5989 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2489,(R Z7117 u64 64),Z2489,Z2489⟩⟩,⟨⟨(R Z304 u39 39),Z3637,(R (R Z7768 u64 64) u94 94),(R Z304 u39 39)⟩,⟨Z1169,Z5076,Z1169,Z1169⟩,⟨(R u103 Z2004 103),Z6714,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2710,(R Z7245 u47 47),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z555 4),Z3862,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1373 91),Z5287,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2125 121),(R Z6875 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2893,Z7365,Z2893,Z2893⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4244,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5565,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2278,(R Z6982 u94 94),Z2278,Z2278⟩,⟨Z3086,Z7475,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3425,(R Z7681 u64 64),(R u68 Z159 68)⟩,⟨Z1070,Z4608,Z1070,Z1070⟩,⟨(R u68 Z1864 68),Z6293,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7164 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3718,(R (R Z7795 u47 47) u64 64),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),Z5129,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2024 103),Z6756,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2741 117),Z7263,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3886,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1392 91),Z5335,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6908,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z2909,(R Z7401 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R Z888 u50 50),Z4285,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1649 96),Z5679,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,(R Z7006 u47 47),Z2336,Z2336⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7509 u47 47),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3263,(R (R Z7565 u47 47) u64 64),(R u65 Z21 65)⟩,⟨Z950,Z4389,Z950,Z950⟩,⟨(R (R Z1737 u42 42) u50 50),Z5798,(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7038,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩⟩,⟨⟨(R u65 Z202 65),Z3531,(R Z7726 u64 64),(R u65 Z202 65)⟩,⟨(R Z1124 u94 94),Z4657,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1935,(R Z6532 u64 64),Z1935,Z1935⟩,⟨Z2649,Z7190,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3761,(R Z7837 u47 47),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5187,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2057 103),(R Z6803 u47 47),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2789 117),Z7296,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4162,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1438 96),Z5396,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2230,(R Z6931 u64 64),Z2230,Z2230⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7435,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3325,(R Z7626 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z4412,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1796 103),Z5834,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2472,Z7080,Z2472,Z2472⟩⟩,⟨⟨(R Z254 u14 14),Z3587,(R (R Z7753 u64 64) u94 94),(R Z254 u14 14)⟩,⟨Z1154,Z4719,Z1154,Z1154⟩,⟨Z1964,(R Z6644 u47 47),Z1964,Z1964⟩,⟨(R u114 Z2695 114),(R Z7224 u47 47),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z493,Z3828,Z493,Z493⟩,⟨Z1312,Z5232,Z1312,Z1312⟩,⟨Z2083,(R Z6839 u94 94),Z2083,Z2083⟩,⟨(R u117 Z2847 117),(R Z7340 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z719 15),Z4218,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1498 u94 94),Z5529,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2252,Z6950,Z2252,Z2252⟩,⟨(R u121 Z3037 121),(R Z7458 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3376,(R Z7650 u94 94),(R u4 Z145 4)⟩,⟨(R u53 Z1036 53),Z4502,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1836 4),(R Z6092 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2494,(R Z7128 u94 94),Z2494,Z2494⟩⟩,⟨⟨(R Z328 u79 79),Z3644,(R Z7781 u64 64),(R Z328 u79 79)⟩,⟨Z1177,Z5083,Z1177,Z1177⟩,⟨(R u103 Z2009 103),(R Z6721 u94 94),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2724 53),(R Z7249 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3874,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1377 91),Z5294,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2164 106),(R (R Z6882 u47 47) u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2897,(R Z7369 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z814 1),Z4252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5571,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u106 Z2282 106),Z6990,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3098,(R Z7480 u47 47),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3470,(R Z7687 u64 64),(R u68 Z163 68)⟩,⟨Z1082,Z4620,Z1082,Z1082⟩,⟨(R u53 Z1879 53),Z6317,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2602 114),(R Z7170 u47 47),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u68 Z371 68),Z3725,(R Z7807 u64 64),(R u68 Z371 68)⟩,⟨(R u96 Z1213 96),Z5134,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2028 103),(R Z6776 u47 47),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2749 117),(R Z7271 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z614 15),Z3970,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1410,Z5354,Z1410,Z1410⟩,⟨Z2191,Z6912,Z2191,Z2191⟩,⟨(R u57 Z2916 57),Z7409,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u114 Z897 114),Z4294,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5684,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2346,(R Z7013 u47 47),Z2346,Z2346⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41030 ok41030)
