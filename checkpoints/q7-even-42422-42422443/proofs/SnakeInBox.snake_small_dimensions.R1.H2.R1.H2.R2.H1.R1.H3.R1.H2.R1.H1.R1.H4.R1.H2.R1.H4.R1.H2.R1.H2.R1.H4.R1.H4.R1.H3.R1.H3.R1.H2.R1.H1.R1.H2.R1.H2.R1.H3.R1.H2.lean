import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s24808 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1035940073541779532) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 1135019264605601868) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 1153006176531857422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389566565)) (node (node (lf 9731940491) (lf 1135019264605519902) (lf 9731940491) (lf 9731940491)) (node (lf 1080961229026295952) (lf 1022408384273760268) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16443449557) (lf 1153025968278323222) (lf 16443449557) (lf 16443449557)) (lf 3195149)) (node (node (lf 83573018345606) (lf 95665968070702) (lf 83573018345606) (lf 83573018345606)) (node (lf 66524279119913) (lf 1022413883442593828) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076870068535266394278) (lf 7010609514903689986084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601)) (node (node (lf 11476983971) (lf 138550948364346) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 5903597691702104670220) (lf 4765294659) (lf 4765294659)) (node (lf 7584211047) (lf 140750239793214) (lf 7584211047) (lf 7584211047)) (lf 3383707))) (node (node (node (lf 565253) (lf 131950455947350) (lf 565253) (lf 565253)) (node (lf 103915728511141) (lf 1135023662652112980) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712327) (lf 7010591488410552565774) (lf 1712327) (lf 1712327)) (lf 8523800631)) (node (node (lf 11745239183) (lf 102266124582956) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 1022424877082640398) (lf 12550824083) (lf 12550824083)) (node (lf 14564368537) (lf 1153009475872096282) (lf 14564368537) (lf 14564368537)) (lf 3244321)) (node (node (lf 14564139161) (lf 918833286070501428) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 1022431476434206768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 131957033582792) (lf 8560118009296671146032) (lf 131957033582792) (lf 131957033582792)) (lf 3473755)) (node (node (lf 98967590600869) (lf 131955086458956) (lf 98967590600869) (lf 98967590600869)) (node (lf 954875284611965122) (lf 1153009474932572172) (lf 954875284611965122) (lf 954875284611965122)) (lf 13577312605488510795824) (lf 11543830572))) (node (node (node (lf 79791760605869320014184452) (lf 1080990363466727526) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 8456536150) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226405969936) (lf 6789095455934860443670) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2072701)) (node (node (lf 11879456911) (lf 94566456410156) (lf 11879456911) (lf 11879456911)) (node (lf 12685058213) (lf 1022425977131155478) (lf 12685058213) (lf 12685058213)) (node (lf 1777825) (lf 738678305993293856) (lf 1777825) (lf 1777825)) (lf 3244337)) (node (node (lf 1548449) (lf 102266795671606) (lf 1548449) (lf 1548449)) (node (lf 68723570860085) (lf 140749837197368) (lf 68723570860085) (lf 68723570860085)) (node (lf 109412288176133264657432618) (lf 1153024871048380472) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3228009)) (node (node (lf 8486322024707295297670) (lf 983126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 7969822179145682452492) (lf 7047028807) (lf 7047028807)) (lf 9445818463007429755056) (lf 12483354682))) (node (node (node (lf 5033385995) (lf 100061598367774) (lf 5033385995) (lf 5033385995)) (node (lf 62125695688749) (lf 1135033558256894052) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151171) (lf 720658409925640214) (lf 5839151171) (lf 5839151171)) (lf 1720444884832075838)) (node (node (lf 14161240211) (lf 112161863598126) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1022407286104293408) (lf 101717107859607) (lf 101717107859607)) (node (lf 57731139018789) (lf 855771896305139744) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 10551816850382935736334) (lf 100064014549046) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 140752723673156) (lf 1564735) (lf 1564735)) (node (lf 7584194661) (lf 855787289467928636) (lf 7584194661) (lf 7584194661)) (lf 3252619)) (node (node (lf 11879653541) (lf 138553901154406) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 6936651389728249266190) (lf 15638143177) (lf 15638143177)) (lf 2056439) (lf 819207)))) (node (node (node (node (lf 1204359) (lf 116557292945492) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 112158642487372) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 7010483402019495477262) (lf 114912724082829) (lf 114912724082829)) (lf 7852564533)) (node (node (lf 13758505101) (lf 138546787303454) (lf 13758505101) (lf 13758505101)) (node (lf 3557187619) (lf 1022424876948422668) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419557713788998) (lf 936831192039817238) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162383)) (node (node (lf 3825410071) (lf 102266661453876) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 1022435873675477028) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 62129454243941) (lf 7969930278730879074340) (lf 62129454243941) (lf 62129454243941)) (lf 3342673)) (node (node (lf 55528894308389) (lf 1135009369000951866) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 1152999579327774732) (lf 14161600707) (lf 14161600707)) (node (lf 7449927727) (lf 7969930296323065118788) (lf 7449927727) (lf 7449927727)) (lf 3506559))) (node (node (node (lf 319495) (lf 9060728918) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 1080980466318475348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663119) (lf 846754801445732366) (lf 1663119) (lf 1663119)) (lf 66527500640313)) (node (node (lf 1140973581) (lf 11543429164) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 124804099964942) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191374874) (lf 7010591495007622332442) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3178789)) (node (node (lf 50031738740763) (lf 954862085505450036) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 140752723509296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1080992019110232232) (lf 7674728336952530599984) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342685)) (node (node (lf 88859811084653856798556166) (lf 14227783764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 116561924391109) (lf 1153011673955860492) (lf 116561924391109) (lf 116561924391109)) (lf 132507191877809) (lf 954858787574546478))) (node (node (node (lf 1646727) (lf 8456699911) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 131949449314390) (lf 131403519221903) (lf 131403519221903)) (node (lf 1974481) (lf 7305604289999667413014) (lf 1974481) (lf 1974481)) (lf 14020088513050675216444)) (node (node (lf 11879587985) (lf 1135001672419835948) (lf 11879587985) (lf 11879587985)) (node (lf 31339772796967) (lf 1044959918186889238) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248755921) (lf 792721501521838112) (lf 17248755921) (lf 17248755921)) (lf 3375413)) (node (node (lf 18144022454295) (lf 12214550582) (lf 18144022454295) (lf 18144022454295)) (node (lf 1423205656064065580) (lf 1130522266342981692) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1941707) (lf 8560145035292481929272) (lf 1941707) (lf 1941707)) (lf 3285391)) (node (node (lf 3825541159) (lf 15435874394) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 846753701934104588) (lf 5973352521) (lf 5973352521)) (lf 958515) (lf 1135009369739460666))) (node (node (node (lf 13624254603) (lf 13690830878) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 9298240003512342544486) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1153018271696814102) (lf 1744981) (lf 1744981)) (lf 3162371)) (node (node (lf 14295670931) (lf 11677761582) (lf 14295670931) (lf 14295670931)) (node (lf 135802505322647) (lf 1022418281220735008) (lf 135802505322647) (lf 135802505322647)) (node (lf 107598678076771388835266596) (lf 936836689597956128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178821)) (node (node (lf 158331889238040) (lf 1080963974583681078) (lf 158331889238040) (lf 158331889238040)) (node (lf 69823216705583) (lf 1044959921408114758) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389501029) (lf 1153030368875036732) (lf 8389501029) (lf 8389501029)) (lf 3449251)) (node (node (lf 15637815465) (lf 16107159664) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 7674521152677973508110) (lf 6107521091) (lf 6107521091)) (lf 2056419) (lf 983045)))) (node (node (node (node (lf 1335435) (lf 1080980467862077524) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 8855473095452583051340) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 720654011879129102) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16443416757)) (node (node (lf 25840603766799) (lf 95669054717996) (lf 25840603766799) (lf 25840603766799)) (node (lf 92484965266054652776169490) (lf 124803965747212) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777753) (lf 140747555438614) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 5973155865) (lf 12080332852) (lf 5973155865) (lf 5973155865)) (node (lf 101717040857240) (lf 1022413883576811558) (lf 101717040857240) (lf 101717040857240)) (node (lf 66527500738601) (lf 8560081975002093977638) (lf 66527500738601) (lf 66527500738601)) (lf 3424599)) (node (node (lf 88255274414891845003001860) (lf 102263037919290) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 675616916093714444) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175194287) (lf 140750642446404) (lf 16175194287) (lf 16175194287)) (lf 112159246352414))) (node (node (node (lf 1368199) (lf 138547525812314) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1080980466855444564) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1153029266276384782) (lf 1712209) (lf 1712209)) (lf 13872496543862660726840)) (node (node (lf 2214731789) (lf 131952938975276) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 1022401787874983958) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 51133398294605) (lf 7010609509406131847194) (lf 51133398294605) (lf 51133398294605)) (lf 3326245)) (node (node (lf 102264984453258) (lf 1035926877187637300) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911211163) (lf 936849884207251512) (lf 105015911211163) (lf 105015911211163)) (node (lf 893003) (lf 936845485690978352) (lf 893003) (lf 893003)) (lf 3391845)) (node (node (lf 127005875314855) (lf 131955623329876) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 7674638245168773726220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141303419314385) (lf 12080021509))) (node (node (node (lf 1384601) (lf 11677319198) (lf 1384601) (lf 1384601)) (node (lf 131404458745999) (lf 8456699990) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 6125039690877872898070) (lf 14027432081) (lf 14027432081)) (lf 1153060609606975724)) (node (node (lf 1812127763) (lf 100067235512366) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 1022408385213284378) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140751985574048) (lf 7674674284960909033504) (lf 140751985574048) (lf 140751985574048)) (lf 3211577)) (node (node (lf 34636831121431) (lf 138550679928886) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107373) (lf 1022431477373730878) (lf 12685107373) (lf 12685107373)) (node (lf 1958091) (lf 1153029269094957112) (lf 1958091) (lf 1958091)) (lf 3457393)) (node (node (lf 7046766629) (lf 1032282) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 7969876222341210996748) (lf 14027399367) (lf 14027399367)) (lf 811091) (lf 14228185172))) (node (node (node (lf 11476885643) (lf 819230) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849709) (lf 1135039055815180400) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 7969822184643240591382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3383707)) (node (node (lf 116560313385106) (lf 11677974574) (lf 116560313385106) (lf 116560313385106)) (node (lf 9076653869361651925142) (lf 1022424878290599968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108203214782563847118798918) (lf 140748226527264) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)) (node (node (lf 1319065) (lf 112162668904506) (lf 1319065) (lf 1319065)) (node (lf 69823216672799) (lf 1044959922079203408) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389500973) (lf 1044938474623041596) (lf 8389500973) (lf 8389500973)) (lf 3375485)) (node (node (lf 3959791659) (lf 954875276960628812) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 5903651735997144842254) (lf 13758980235) (lf 13758980235)) (lf 1859763) (lf 16912449543)))) (node (node (node (node (lf 1597603) (lf 9060434006) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 1135019264740130892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 7674638246268285353998) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147479)) (node (node (lf 9961448974183116652550) (lf 98967589650476) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 1022407284896333838) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 7231844337501482516506) (lf 66526426865689) (lf 66526426865689)) (lf 3490079)) (node (node (lf 14563877015) (lf 12080578612) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 124805710577702) (lf 1531963) (lf 1531963)) (node (lf 108807751488355205487591464) (lf 8560118003799113007142) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293529)) (node (node (lf 810742502202319010) (lf 13690912844) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 97926090784102505085681668) (lf 6789122472035066576908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974385) (lf 140751447752784) (lf 1974385) (lf 1974385)) (lf 138547525812254))) (node (node (node (lf 335879) (lf 8053882887) (lf 335879) (lf 335879)) (node (lf 91277957943850287122137102) (lf 8456454230) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513254010118275088) (lf 1153040261392826382) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1007707)) (node (node (lf 5436088337) (lf 8855392013067104190508) (lf 5436088337) (lf 5436088337)) (node (lf 12685090997) (lf 1022413882503069718) (lf 12685090997) (lf 12685090997)) (node (lf 1567320846287716428) (lf 1153025968546758682) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3457325)) (node (node (lf 1269901) (lf 8855473082258443518004) (lf 1269901) (lf 1269901)) (node (lf 9224218816401005428890) (lf 101161714286648) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 909355) (lf 7010609525898806263864) (lf 909355) (lf 909355)) (lf 3359079)) (node (node (lf 127005875364007) (lf 737366) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 7010591487311040937996) (lf 1646665) (lf 1646665)) (lf 9445818464107210014896) (lf 1080962875676033076))) (node (node (node (lf 1138699) (lf 1135002771930857502) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 126451891093594) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 7231844335302459260950) (lf 1728595) (lf 1728595)) (lf 1139548161054703804)) (node (node (lf 10403111059) (lf 8855274920576303972398) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 1022431474957811738) (lf 105015777091763) (lf 105015777091763)) (node (lf 1892579) (lf 1153022670414479392) (lf 1892579) (lf 1892579)) (lf 3359035)) (node (node (lf 34636696870927) (lf 8486457137089800208438) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 1022431477776384068) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056363) (lf 972878680756518968) (lf 2056363) (lf 2056363)) (lf 3424627)) (node (node (lf 11342766245) (lf 16912449636) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 140746884349964) (lf 14564270277) (lf 14564270277)) (lf 2023669) (lf 737285))) (node (node (node (lf 9887652990688889487364) (lf 16912449566) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833297) (lf 1022399588180606988) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308438262711230532) (lf 7010609507207108591638) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3260681)) (node (node (lf 47832447049751) (lf 1135002771931185198) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 124805307924512) (lf 1515577) (lf 1515577)) (node (lf 128108608413863) (lf 1153018272636338212) (lf 128108608413863) (lf 128108608413863)) (lf 3375437)) (node (node (lf 3422855203) (lf 12483067962) (lf 3422855203) (lf 3422855203)) (node (lf 12819316918) (lf 140752723837016) (lf 12819316918) (lf 12819316918)) (node (lf 16175177901) (lf 1153030369009254462) (lf 16175177901) (lf 16175177901)) (lf 3473789)) (node (node (lf 12550774955) (lf 954875279242330188) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 7231817309306648477710) (lf 51132727140421) (lf 51132727140421)) (lf 8389599349) (lf 1106046))))) (node (node (node (node (node (lf 548875) (lf 1080976069815566412) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 112158642454604) (lf 12550758539) (lf 12550758539)) (node (lf 100344827885064449117683724) (lf 6493974567954688507918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389566549)) (node (node (lf 11610988683) (lf 116554273030174) (lf 11610988683) (lf 11610988683)) (node (lf 1080961228892078224) (lf 1022413881831981068) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16443416773) (lf 7674728322658879438870) (lf 16443416773) (lf 16443416773)) (lf 3244301)) (node (node (lf 100065759912070) (lf 95665968152622) (lf 100065759912070) (lf 100065759912070)) (node (lf 66524279119897) (lf 1022418281489170468) (lf 66524279119897) (lf 66524279119897)) (node (lf 8781695141208057757862) (lf 846766896073637924) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244369)) (node (node (lf 12013854883) (lf 12483280954) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 6493893502061884063756) (lf 5033730115) (lf 5033730115)) (node (lf 8523751535) (lf 1153049060707205182) (lf 8523751535) (lf 8523751535)) (lf 3408255))) (node (node (node (lf 1105927) (lf 9060679766) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 116556688965716) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027382927) (lf 828740402936217614) (lf 14027382927) (lf 14027382927)) (lf 7986798679)) (node (node (lf 11745222795) (lf 7822257251347178405932) (lf 11745222795) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 1022425976594284558) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311240331416) (lf 7010555466210603302938) (lf 119311240331416) (lf 119311240331416)) (lf 3277089)) (node (node (lf 1269787) (lf 9298077846437966217268) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1022435874480783408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131957033582760) (lf 1153022671488221232) (lf 131957033582760) (lf 131957033582760)) (lf 3490139)) (node (node (lf 1368103) (lf 13691191372) (lf 1368103) (lf 1368103)) (node (lf 112163609419970) (lf 6789140486433576091660) (lf 112163609419970) (lf 112163609419970)) (lf 13577312605488242360368) (lf 1080958477629521964))) (node (node (node (lf 1187975) (lf 126452897874022) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 1080990361923141718) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712333) (lf 6936669408524805292054) (lf 1712333) (lf 1712333)) (lf 68726792364093)) (node (node (lf 14026940559) (lf 94564711612460) (lf 14026940559) (lf 14026940559)) (node (lf 16443154597) (lf 1022431474689376278) (lf 16443154597) (lf 16443154597)) (node (lf 2105553) (lf 6789149504627947126816) (lf 2105553) (lf 2105553)) (lf 3260721)) (node (node (lf 12684894349) (lf 112162400469046) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860077) (lf 140752723574840) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958125) (lf 7674701319752812838968) (lf 1958125) (lf 1958125)) (lf 3309929)) (node (node (lf 1384489) (lf 16912449622) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 828739303424589836) (lf 5436416069) (lf 5436416069)) (lf 974965) (lf 918836587625283642))) (node (node (node (lf 9597722763) (lf 1135007169977434142) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688721) (lf 1135039055815114852) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916739) (lf 1153009475603660822) (lf 14295916739) (lf 14295916739)) (lf 14093884496544902529086)) (node (node (lf 14295441555) (lf 116559910174766) (lf 14295441555) (lf 14295441555)) (node (lf 135802102669479) (lf 1022408385615937568) (lf 135802102669479) (lf 135802102669479)) (node (lf 107598678076773038304280644) (lf 1153025968949411872) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277117)) (node (node (lf 1318945) (lf 100063611928630) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 1022431477910601798) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389533805) (lf 1153025970828460092) (lf 8389533805) (lf 8389533805)) (lf 3375481)) (node (node (lf 12416524453) (lf 15436071014) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 7010438366023221690382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023651) (lf 1106020)))) (node (node (node (node (lf 1335431) (lf 116554944118791) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 1035940071327170636) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 7231844330904412749838) (lf 112713566560397) (lf 112713566560397)) (lf 7852433461)) (node (node (lf 13758734477) (lf 8456421406) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 1022425976460066828) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788950) (lf 1153035863883120662) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211535)) (node (node (lf 5972893719) (lf 112162266251316) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974313) (lf 124805576359972) (lf 101717107974313) (lf 101717107974313)) (node (lf 66527500755045) (lf 8560226089090658467876) (lf 66527500755045) (lf 66527500755045)) (lf 3375445)) (node (node (lf 55528894341157) (lf 102263037804602) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 6789077436038792790028) (lf 14161633475) (lf 14161633475)) (node (lf 8523735087) (lf 8560226106682844512324) (lf 8523735087) (lf 8523735087)) (lf 3539327))) (node (node (node (lf 581639) (lf 126452897726554) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 116556286427220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1630351) (lf 1153024868229808142) (lf 1630351) (lf 1630351)) (lf 13872496543863466164312)) (node (node (lf 2214731791) (lf 11543461932) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 1044959917650018318) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191309338) (lf 7674674281662374150170) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3195173)) (node (node (lf 10404224882845061103626) (lf 1080962874132316212) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105016045559979) (lf 1130506872911527992) (lf 105016045559979) (lf 105016045559979)) (node (lf 131957033337000) (lf 882802290162434096) (lf 131957033337000) (lf 131957033337000)) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 14227816532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 6789194529629104635916) (lf 1630279) (lf 1630279)) (lf 141303419347177) (lf 1080959577141149742))) (node (node (node (lf 1253521) (lf 9060728952) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 1135039055815114838) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712273) (lf 7674539171474529533974) (lf 1712273) (lf 1712273)) (lf 14020088513050138345532)) (node (node (lf 14027202705) (lf 94566456688684) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 140752723296278) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564335777) (lf 1153018272367902752) (lf 14564335777) (lf 14564335777)) (lf 3424565)) (node (node (lf 18144022454287) (lf 12214632502) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 124807186972732) (lf 103916399665325) (lf 103916399665325)) (node (lf 1941675) (lf 1153025970560024632) (lf 1941675) (lf 1941675)) (lf 3375473)) (node (node (lf 7046766631) (lf 16107044954) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1153024868095590412) (lf 7047094345) (lf 7047094345)) (lf 974947) (lf 13691314252))) (node (node (node (lf 10403045515) (lf 14227767326) (lf 10403045515) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 1080990362862747750) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076883) (lf 6936804516513626652694) (lf 51133264076883) (lf 51133264076883)) (lf 3227907)) (node (node (lf 1482905) (lf 131953073193006) (lf 1482905) (lf 1482905)) (node (lf 135801968320663) (lf 1022420480244023328) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 1153035864554209312) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 158331889238032) (lf 1135007169977974838) (lf 158331889238032) (lf 158331889238032)) (node (lf 69823216705567) (lf 140752723689542) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693645) (lf 936852082760745020) (lf 7315693645) (lf 7315693645)) (lf 3473785)) (node (node (lf 15637881001) (lf 16912449656) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 675618015605342222) (lf 6107521035) (lf 6107521035)) (lf 2056403) (lf 983047)))) (node (node (node (node (lf 1597579) (lf 116557293224020) (lf 1597579) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 1035940072535146572) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936861435992506508) (lf 1153009475066789902) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543)) (node (node (lf 25840603750411) (lf 783720899202629676) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282405043) (lf 1044959917515800588) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 6789122479731647971354) (lf 66526426882133) (lf 66526426882133)) (lf 3277079)) (node (node (lf 1253527) (lf 12080414772) (lf 1253527) (lf 1253527)) (node (lf 833265998702641304) (lf 1022418281623388198) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 66528037642313) (lf 1153018272770555942) (lf 66528037642313) (lf 66528037642313)) (lf 3178841)) (node (node (lf 95119098552483) (lf 9298239979323086733370) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530505183301) (lf 1153003977374351372) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958119) (lf 140750776664134) (lf 1958119) (lf 1958119)) (lf 9060433950))) (node (node (node (lf 1630343) (lf 9060728922) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 1135023662652391508) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 1153030365788028942) (lf 62127843418185) (lf 62127843418185)) (lf 13872496542763149099064)) (node (node (lf 3288473613) (lf 11543707692) (lf 3288473613) (lf 3288473613)) (node (lf 11363716799950764785700) (lf 1022405086409916438) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 68725718605909) (lf 846761398515499034) (lf 68725718605909) (lf 68725718605909)) (lf 3162407)) (node (node (lf 1319067) (lf 1080962874132430900) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029098) (lf 1022431476971077688) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 892971) (lf 1153035865627951152) (lf 892971) (lf 892971)) (lf 3424613)) (node (node (lf 100617059360931) (lf 14228062292) (lf 100617059360931) (lf 100617059360931)) (node (lf 15503794375) (lf 792710506405560332) (lf 15503794375) (lf 15503794375)) (lf 141303419314353) (lf 12080021511))) (node (node (node (lf 1646745) (lf 95663283355678) (lf 1646745) (lf 1646745)) (node (lf 7010555477762724118670) (lf 126450683117658) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 6789122477532624715798) (lf 132505178579089) (lf 132505178579089)) (lf 9445872513900345131196)) (node (node (lf 3422773267) (lf 102266258800686) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 1022418280818081818) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 827491) (lf 7969822190140798730272) (lf 827491) (lf 827491)) (lf 3227961)) (node (node (lf 34636831121423) (lf 12214845494) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 138001460723774) (lf 139100906021037) (lf 139100906021037)) (node (lf 1958059) (lf 891813887463702584) (lf 1958059) (lf 1958059)) (lf 3482023)) (node (node (lf 3825606697) (lf 15435874404) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 8560172032700990390284) (lf 14564270279) (lf 14564270279)) (lf 811059) (lf 704517))) (node (node (node (lf 13624369291) (lf 15435874334) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849705) (lf 1135039055949430896) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308438262711230546) (lf 828744800982728726) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3178761)) (node (node (lf 1237015) (lf 9298077843139431333934) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1022425977802244128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214782563847118798886) (lf 8560036937906308562980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439)) (node (node (lf 1319057) (lf 116560715481146) (lf 1319057) (lf 1319057)) (node (lf 69823216607263) (lf 140752723771472) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315497005) (lf 140750105575484) (lf 7315497005) (lf 7315497005)) (lf 3391869)) (node (node (lf 3959808043) (lf 954875277900152908) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 6789095451536813932558) (lf 1663171) (lf 1663171)) (lf 1728691) (lf 16912539772)))) (node (node (node (node (lf 873787397950750854) (lf 6711590919) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 90673421238057828838834188) (lf 116554944135252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062963875027648652) (lf 792711605917188110) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8121147447)) (node (node (lf 9961448981879765196806) (lf 7822230229749414133804) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12282388643) (lf 1022408384407977998) (lf 12282388643) (lf 12282388643)) (node (lf 12691760790363645214744) (lf 7305631313796454940698) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522847)) (node (node (lf 1515673) (lf 138550545711156) (lf 1515673) (lf 1515673)) (node (lf 34638710399027) (lf 1044959919260631078) (lf 34638710399027) (lf 34638710399027)) (node (lf 108807751488355205353373736) (lf 1153022670817132582) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359067)) (node (node (lf 94569275629730) (lf 13690945612) (lf 94569275629730) (lf 94569275629730)) (node (lf 97926681115941660810297348) (lf 7231844329804901122060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454063665) (lf 140751984623704) (lf 62129454063665) (lf 62129454063665)) (lf 9060728862))) (node (node (node (lf 204817) (lf 9060679780) (lf 204817) (lf 204817)) (node (lf 97318524510375) (lf 126450683117654) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226405969936) (lf 140747018567694) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1007675)) (node (node (lf 5436219409) (lf 9298113870836938735660) (lf 5436219409) (lf 5436219409)) (node (lf 134702859493557) (lf 1022418280549646358) (lf 134702859493557) (lf 134702859493557)) (node (lf 1567320846287667276) (lf 891797394789285914) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3522861)) (node (node (lf 1548443) (lf 1035926878395613236) (lf 1548443) (lf 1548443)) (node (lf 9224227823600260169882) (lf 124806918537272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811083) (lf 7674692312553558081592) (lf 811083) (lf 811083)) (lf 3408231)) (node (node (lf 6715398561535624495238) (lf 819286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 7231952416195958210572) (lf 4899528773) (lf 4899528773)) (lf 8892402629997261095088) (lf 98964099989511))) (node (node (node (lf 1006739467) (lf 95665967710238) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 1135033558256894042) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 7305631311597431685142) (lf 5839167571) (lf 5839167571)) (lf 1720444884832141422)) (node (node (lf 12013723795) (lf 837765196256067630) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1022435873004388378) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859779) (lf 7010609512704666730528) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 34636696838159) (lf 100062269718582) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 1022435875822960708) (lf 16980091061) (lf 16980091061)) (node (lf 1663147) (lf 1044936275599786040) (lf 1663147) (lf 1663147)) (lf 3473779)) (node (node (lf 11879653543) (lf 1032292) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 5682272792713718054926) (lf 15638012101) (lf 15638012101)) (lf 2056437) (lf 737287))) (node (node (node (lf 9887797105876965343236) (lf 1032222) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 797232803100295312) (lf 1022401787203895308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368595) (lf 846759199492243478) (lf 14564368595) (lf 14564368595)) (lf 3293449)) (node (node (lf 84022336846697872777953286) (lf 95665968037934) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136309) (lf 1044959918857977888) (lf 66524279136309) (lf 66524279136309)) (node (lf 131407143297191) (lf 6936804524210208047140) (lf 131407143297191) (lf 131407143297191)) (lf 3457357)) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (node (lf 12819316910) (lf 127558583386204) (lf 12819316910) (lf 12819316910)) (node (lf 16980484301) (lf 936853182272372798) (lf 16980484301) (lf 16980484301)) (lf 3506557)) (node (node (lf 11745452195) (lf 9298113888429124780108) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 7305604285601620901902) (lf 44535388872717) (lf 44535388872717)) (lf 8121131109) (lf 954875276826345479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112159246712908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 112156897656908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947084) (lf 6789122473134578204686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389566517)) (node (node (lf 13758472331) (lf 1135023662652096542) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 1022418279878557708) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 882787996511272982) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260685)) (node (node (lf 100065692762246) (lf 1135002772065714222) (lf 100065692762246) (lf 100065692762246)) (node (lf 11511025036863824265240) (lf 1022420480512458788) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076870067985174806694) (lf 1153024869706203172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260753)) (node (node (lf 8338730055520019054755) (lf 9298077849736501100602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 6789041407241773760524) (lf 13356277955) (lf 13356277955)) (node (lf 7584210991) (lf 7674737355146901635140) (lf 7584210991) (lf 7584210991)) (lf 3441023))) (node (node (node (lf 122887) (lf 138547525812310) (lf 122887) (lf 122887)) (node (lf 6936768500368374268044) (lf 1135023662652145748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712271) (lf 8560117990604973473806) (lf 1712271) (lf 1712271)) (lf 7986667575)) (node (node (lf 783705509597364358) (lf 112161729380396) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 1022431474152505358) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 1153018271965249562) (lf 50033349713947) (lf 50033349713947)) (lf 3293473)) (node (node (lf 50029859659795) (lf 918833288486420532) (lf 50029859659795) (lf 50029859659795)) (node (lf 94905178124558541550600218) (lf 124806381666352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1080992019110232232) (lf 7010609521500759752752) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539291)) (node (node (lf 56628540203047) (lf 138552156323916) (lf 56628540203047) (lf 56628540203047)) (node (lf 116561655931074) (lf 7010501415318493364236) (lf 116561655931074) (lf 116561655931074)) (lf 13577312604388730732592) (lf 94566053412871))) (node (node (node (lf 1253511) (lf 1135033558995271782) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 126451891093590) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948557) (lf 7010456384819777716246) (lf 16174948557) (lf 16174948557)) (lf 14020088513050675347548)) (node (node (lf 11879456909) (lf 8855473077860397006892) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 1022435872735952918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712289) (lf 6789194540624220913696) (lf 1712289) (lf 1712289)) (lf 3309873)) (node (node (lf 1548429) (lf 116560447045686) (lf 1548429) (lf 1548429)) (node (lf 68723570810925) (lf 140754334187576) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941731) (lf 7969849224932702535736) (lf 1941731) (lf 1941731)) (lf 3391851)) (node (node (lf 2751782949) (lf 1032278) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1153022669072302092) (lf 5973286981) (lf 5973286981)) (lf 958563) (lf 1135009369000722437))) (node (node (node (lf 10403029131) (lf 12482723870) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 138546787582052) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 7305658333195195957270) (lf 14295916691) (lf 14295916691)) (lf 17249050865)) (node (node (lf 1482899) (lf 11677646894) (lf 1482899) (lf 1482899)) (node (lf 100617327796375) (lf 1022413883174158368) (lf 100617327796375) (lf 100617327796375)) (node (lf 107598678076773038304280612) (lf 7674728328156437577760) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935)) (node (node (lf 1297054836638023696) (lf 1135007169977729078) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705591) (lf 1022435875957178438) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584194637) (lf 882808887232200764) (lf 7584194637) (lf 7584194637)) (lf 3408249)) (node (node (lf 15637749925) (lf 16107110512) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 7231799294908138962958) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 15436144742)))) (node (node (node (node (lf 1597575) (lf 116557293060180) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1080976068271964236) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 7305631307199385174030) (lf 114912724033677) (lf 114912724033677)) (lf 16980549845)) (node (node (lf 918828891648401546) (lf 138546787336222) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959840803) (lf 1022431474018287628) (lf 3959840803) (lf 3959840803)) (node (lf 103367511405016791359471638) (lf 972859989058846742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391)) (node (node (lf 3825475609) (lf 116560312827956) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 1044959919126413348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 66528037642343) (lf 1153049058962374692) (lf 66528037642343) (lf 66528037642343)) (lf 3424597)) (node (node (lf 88253503491431971867082756) (lf 102261293006906) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 7231799293808627335180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175194343) (lf 1153035866970128452) (lf 16175194343) (lf 16175194343)) (lf 112159246352389))) (node (node (node (lf 1171591) (lf 131950455947354) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 8855473099850629562452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958031) (lf 855762000700489742) (lf 1958031) (lf 1958031)) (lf 13872496543863466164280)) (node (node (lf 3288473615) (lf 11543543852) (lf 3288473615) (lf 3288473615)) (node (lf 11363464596172608782372) (lf 140752723230734) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 104576584816600607743361050) (lf 828747000005984282) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227941)) (node (node (lf 12550627475) (lf 98964502921268) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 1022421581366280248) (lf 105016045559963) (lf 105016045559963)) (node (lf 909421) (lf 1153029268558086192) (lf 909421) (lf 909421)) (lf 3514795)) (node (node (lf 88859811120685952419553286) (lf 14227898452) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687883331) (lf 7010555458514021908492) (lf 56630687883331) (lf 56630687883331)) (lf 141303419347121) (lf 95665565057031))) (node (node (node (lf 1384593) (lf 783720896249823262) (lf 1384593) (lf 1384593)) (node (lf 105015105904783) (lf 131949851967574) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 693636812161368086) (lf 14027432137) (lf 14027432137)) (lf 114852565098911132447113276)) (node (node (lf 7674638256168252850316) (lf 98967723868206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772698647) (lf 1022405086678351898) (lf 31339772698647) (lf 31339772698647)) (node (lf 17248755873) (lf 6936804522011184791584) (lf 17248755873) (lf 17248755873)) (lf 3473717)) (node (node (lf 34636831121435) (lf 131953610063926) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 1044959920737026108) (lf 12685107381) (lf 12685107381)) (node (lf 1958115) (lf 7674728341350577111096) (lf 1958115) (lf 1958115)) (lf 3408241)) (node (node (lf 3288670245) (lf 983130) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 855760901188861964) (lf 7047159881) (lf 7047159881)) (lf 974931) (lf 14227767301))) (node (node (node (lf 11476787339) (lf 704542) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 1135033558257041510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369477) (lf 7010591492808599076886) (lf 48933972369477) (lf 48933972369477)) (lf 3416479)) (node (node (lf 1745049) (lf 11677925422) (lf 1745049) (lf 1745049)) (node (lf 7010591510958326464662) (lf 1130506871300915232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029942616103) (lf 972865486616985632) (lf 61029942616103) (lf 61029942616103)) (lf 3227973)) (node (node (lf 1297054836638023696) (lf 100064014827574) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638307647519) (lf 1022435876628267088) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693613) (lf 1153035866433257532) (lf 7315693613) (lf 7315693613)) (lf 3187075)) (node (node (lf 1400875) (lf 1032312) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 8559964868217642598414) (lf 1679563) (lf 1679563)) (lf 2056371) (lf 1106040)))) (node (node (node (node (lf 1335443) (lf 116557293273172) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 9298194953222417596492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 1153011674090078222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523817079)) (node (node (lf 81604190059559036492267526) (lf 9297942734051098345516) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550840499) (lf 1022399588314824718) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 6936696432321592819738) (lf 66526426882073) (lf 66526426882073)) (lf 3293463)) (node (node (lf 10805780631) (lf 126455917625396) (lf 10805780631) (lf 10805780631)) (node (lf 101717040758936) (lf 1022431475763118118) (lf 101717040758936) (lf 101717040758936)) (node (lf 66528037642281) (lf 6936804525309719674918) (lf 66528037642281) (lf 66528037642281)) (lf 3227993)) (node (node (lf 99517413499043) (lf 1135009369001230394) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 6789095450437302304780) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 8560262142076933308496) (lf 16040911023) (lf 16040911023)) (lf 131950455947294))) (node (node (node (lf 139271) (lf 126452897726564) (lf 139271) (lf 139271)) (node (lf 34637770711055) (lf 6711623766) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 1153035863346249742) (lf 62127843418129) (lf 62127843418129)) (lf 1024123)) (node (node (lf 5435957261) (lf 138550008840236) (lf 5435957261) (lf 5435957261)) (node (lf 11363716799950966136868) (lf 1022407285433204758) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 68725718605901) (lf 1153024869035114522) (lf 68725718605901) (lf 68725718605901)) (lf 3227943)) (node (node (lf 10805797005) (lf 98964100382772) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 972878681226281016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909411) (lf 1153040263674527792) (lf 909411) (lf 909411)) (lf 3457381)) (node (node (lf 127005338427555) (lf 138552693194836) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503777987) (lf 1153018271025725452) (lf 15503777987) (lf 15503777987)) (lf 132506789224625) (lf 12080701492))) (node (node (node (lf 1646761) (lf 95663551791134) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 8053882970) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 6936696430122569564182) (lf 16174948553) (lf 16174948553)) (lf 1153060609606975676)) (node (node (lf 1237139) (lf 837765193974366254) (lf 1237139) (lf 1237139)) (node (lf 93696104730989123407757334) (lf 1022420479841370138) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843875) (lf 828750298540867616) (lf 843875) (lf 843875)) (lf 3277113)) (node (node (lf 17044242358287) (lf 918834387595395126) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091067) (lf 1044959920871243838) (lf 16980091067) (lf 16980091067)) (node (lf 1859787) (lf 936849883737489464) (lf 1859787) (lf 1859787)) (lf 3359091)) (node (node (lf 7046832169) (lf 16107044964) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1153029266142167052) (lf 15638012103) (lf 15638012103)) (lf 679987) (lf 704519))) (node (node (node (lf 7453250302387237781643) (lf 16107044894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849681) (lf 138546921832568) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308436063486623812) (lf 8560117995003019984918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3211529)) (node (node (lf 47830836387863) (lf 95663552118830) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 1022431475360464928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108203214782563297027211302) (lf 6789194542823244169252) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591)) (node (node (lf 1335331) (lf 12482953274) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 124809066020952) (lf 105015911309487) (lf 105015911309487)) (node (lf 16980517101) (lf 1153049060572987452) (lf 16980517101) (lf 16980517101)) (lf 3416479)) (node (node (lf 11745468587) (lf 8486457149184428113996) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 6936669404126758780942) (lf 1663115) (lf 1663115)) (lf 9224480056518695862450) (lf 1032197)))) (node (node (node (node (lf 106501) (lf 9060515926) (lf 106501) (lf 106501)) (node (lf 90673421238059478307602444) (lf 1035944469373567060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712331) (lf 1153018271159943182) (lf 1712331) (lf 1712331)) (lf 8523800679)) (node (node (lf 96216999387275) (lf 100067101294636) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 1022413881966198798) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601361141784) (lf 7674566195271317061658) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3178785)) (node (node (lf 1777817) (lf 12080627764) (lf 1777817) (lf 1777817)) (node (lf 34638710399003) (lf 1130506872374657072) (lf 34638710399003) (lf 34638710399003)) (node (lf 132506789404873) (lf 1153025969352065062) (lf 132506789404873) (lf 132506789404873)) (lf 3391835)) (node (node (lf 98967322140834) (lf 13691027532) (lf 98967322140834) (lf 98967322140834)) (node (lf 117111747289283) (lf 7674566187574735667212) (lf 117111747289283) (lf 117111747289283)) (lf 13577312605488510992464) (lf 11543085061))) (node (node (node (lf 335889) (lf 138547525812324) (lf 335889) (lf 335889)) (node (lf 105015240155307) (lf 8053882966) (lf 105015240155307) (lf 105015240155307)) (node (lf 1513271052884082704) (lf 1153049057485979662) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 2072827)) (node (node (lf 9731956877) (lf 94564040491052) (lf 9731956877) (lf 9731956877)) (node (lf 12416622757) (lf 1022421579084578838) (lf 12416622757) (lf 12416622757)) (node (lf 1777873) (lf 936833391063072794) (lf 1777873) (lf 1777873)) (lf 3457327)) (node (node (lf 12684845197) (lf 1080962874669400116) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 101163324899384) (lf 1548349) (lf 1548349)) (node (lf 811051) (lf 846777891189915704) (lf 811051) (lf 811051)) (lf 3424615)) (node (node (lf 8486285992611741450374) (lf 15435874390) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 7305739392490930634764) (lf 5436416071) (lf 5436416071)) (lf 9445818464107209818288) (lf 12214255623))) (node (node (node (lf 1812045835) (lf 12080021534) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 138546787582042) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 7674566193072293806102) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529086)) (node (node (lf 14161207443) (lf 9297996778346138517550) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 124804905271322) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859747) (lf 846764697050382368) (lf 1859747) (lf 1859747)) (lf 3440955)) (node (node (lf 10551816850933027127318) (lf 1035927976699150390) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 16980091053) (lf 124807723843652) (lf 16980091053) (lf 16980091053)) (node (lf 9224444023323630321834) (lf 140749837140024) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506547)) (node (node (lf 12416524455) (lf 131956831289446) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 5903633721598635327502) (lf 14564335817) (lf 14564335817)) (lf 2007267) (lf 1106010))) (node (node (node (lf 9887797121270128132100) (lf 954875276826345502) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1080961229026328744) (lf 1022405085738827788) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916741) (lf 1153024868766679062) (lf 14295916741) (lf 14295916741)) (lf 3326217)) (node (node (lf 84023517438318590189256710) (lf 95665565417518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279136297) (lf 140752723378208) (lf 66524279136297) (lf 66524279136297)) (node (lf 135805189808295) (lf 7010591500505180471332) (lf 135805189808295) (lf 135805189808295)) (lf 3490125)) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (node (lf 12819284142) (lf 17181728860) (lf 12819284142) (lf 12819284142)) (node (lf 16980484269) (lf 1153035866567475262) (lf 16980484269) (lf 16980484269)) (lf 3539325)) (node (node (lf 12550791339) (lf 954875279644983372) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 7674539167076483022862) (lf 51132727140365) (lf 51132727140365)) (lf 8121131093) (lf 112159246434380))))) (node (node (node (node (node (lf 1138823) (lf 112159246762060) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 1135019264605634636) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 6936696425724523053070) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7852564565)) (node (node (lf 11611021453) (lf 8053768222) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 1022420478901846028) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 891795195766030358) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 2214797335) (lf 100067638165556) (lf 2214797335) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 1022425978070679588) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1908841) (lf 1153025969217847332) (lf 1908841) (lf 1908841)) (lf 3293521)) (node (node (lf 1351717) (lf 1080966172667199546) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 7674485122781442850828) (lf 13624713411) (lf 13624713411)) (node (lf 8523735143) (lf 8560181070686570725444) (lf 8523735143) (lf 8523735143)) (lf 3473791))) (node (node (node (lf 188423) (lf 8456421383) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 1035944469373681748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663175) (lf 1153022669206519822) (lf 1663175) (lf 1663175)) (lf 16577781943)) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 1022435872199081998) (lf 33538930286643) (lf 33538930286643)) (node (lf 12765696388745191374922) (lf 6936804518712649908250) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3326241)) (node (node (lf 50029859659787) (lf 954862083760619572) (lf 50029859659787) (lf 50029859659787)) (node (lf 94905178115550791936065562) (lf 1044959919931719728) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 128108541313192) (lf 1153024870511509552) (lf 128108541313192) (lf 128108541313192)) (lf 3195229)) (node (node (lf 88858040197222780681601030) (lf 13691240524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 116561924366530) (lf 7231862344203410636812) (lf 116561924366530) (lf 116561924366530)) (lf 141303419363505) (lf 11678048302))) (node (node (node (lf 1384583) (lf 138547525812344) (lf 1384583) (lf 1384583)) (node (lf 131404458762415) (lf 126452293746774) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712329) (lf 7231817313704694988822) (lf 1712329) (lf 1712329)) (lf 14020088513050675347516)) (node (node (lf 14026940557) (lf 1080958477025542188) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 124804636835862) (lf 1499191) (lf 1499191)) (node (lf 2105505) (lf 7674638256163890004000) (lf 2105505) (lf 2105505)) (lf 3162419)) (node (node (lf 103364831690892) (lf 12214517814) (lf 103364831690892) (lf 103364831690892)) (node (lf 1423171021246464044) (lf 1130517868296405052) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 2056429) (lf 855785090444673080) (lf 2056429) (lf 2056429)) (lf 3457387)) (node (node (lf 3288670247) (lf 819290) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 7010609501709550452748) (lf 7047028805) (lf 7047028805)) (lf 958547) (lf 1135009369000722439))) (node (node (node (lf 11476770955) (lf 1135009369000722462) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 8456700004) (lf 62125695672337) (lf 62125695672337)) (node (lf 116562394103954) (lf 792716003963699222) (lf 116562394103954) (lf 116562394103954)) (lf 17249042672)) (node (node (lf 1745043) (lf 11677679662) (lf 1745043) (lf 1745043)) (node (lf 105015642742935) (lf 828750299010629664) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678058756990325784612) (lf 882793494069411872) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3547567)) (node (node (lf 1297054836638023696) (lf 1035927977907241014) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638576082975) (lf 124807858061382) (lf 34638576082975) (lf 34638576082975)) (node (lf 7584194605) (lf 1153029269363392572) (lf 7584194605) (lf 7584194605)) (lf 3424633)) (node (node (lf 12416589993) (lf 138554572243056) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 7305586271203111387150) (lf 6107537483) (lf 6107537483)) (lf 2023603) (lf 16107233392)))) (node (node (node (node (lf 1204363) (lf 1035944471588290644) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 1135019264605716556) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 7674566188674247294990) (lf 130305886822541) (lf 130305886822541)) (lf 16980549813)) (node (node (lf 1171471) (lf 1135039055815114782) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 1022435872064864268) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 1044917583902113814) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211543)) (node (node (lf 5972959257) (lf 12080300084) (lf 5972959257) (lf 5972959257)) (node (lf 101717040857256) (lf 140752723410980) (lf 101717040857256) (lf 101717040857256)) (node (lf 66528037642341) (lf 6789194543922755797030) (lf 66528037642341) (lf 66528037642341)) (lf 3490133)) (node (node (lf 88255274378863047984037892) (lf 1135009369001066554) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 7674521151578461880332) (lf 1613893) (lf 1613893)) (node (lf 1974511) (lf 8560262135479863541828) (lf 1974511) (lf 1974511)) (lf 1105950))) (node (node (node (lf 1237127) (lf 9060679770) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1035944470581657684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074081079438) (lf 1153025967741452302) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 13872496543863466033208)) (node (node (lf 5435957263) (lf 126455380754476) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950966136882) (lf 140754333843470) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12765696388194831515674) (lf 1153022670011826202) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309861)) (node (node (lf 12550627467) (lf 98964502954036) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 1022425979412856888) (lf 105015911276699) (lf 105015911276699)) (node (lf 893027) (lf 1153030368069730352) (lf 893027) (lf 893027)) (lf 3375461)) (node (node (lf 100617059377319) (lf 126458065109076) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 7231916387398939181068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507057660081) (lf 1135002772669693998))) (node (node (node (lf 1646737) (lf 11543085086) (lf 1646737) (lf 1646737)) (node (lf 105015105872015) (lf 138546787582038) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 1153006177068728342) (lf 16174948557) (lf 16174948557)) (lf 141304224653501)) (node (node (lf 1204243) (lf 9297969756748374245422) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1022407285701640218) (lf 34638307581975) (lf 34638307581975)) (node (lf 17248690337) (lf 7010591498306157215776) (lf 17248690337) (lf 17248690337)) (lf 3424567)) (node (node (lf 18144022421519) (lf 12214796342) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 1022425979815510078) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056431) (lf 882806688208945208) (lf 2056431) (lf 2056431)) (lf 3441009)) (node (node (lf 3825541157) (lf 16912449626) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 1153025967607234572) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 14227767303))) (node (node (node (lf 13624270987) (lf 737310) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 126452293894246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51133264076869) (lf 7674674279463350894614) (lf 51133264076869) (lf 51133264076869)) (lf 3514795)) (node (node (lf 1745077) (lf 138550143057966) (lf 1745077) (lf 1745077)) (node (lf 9076653869361651925158) (lf 1022421579755667488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731273252903) (lf 1044923081460252704) (lf 57731273252903) (lf 57731273252903)) (lf 3260741)) (node (node (lf 158331889188880) (lf 1135007170112225334) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216672815) (lf 124808529150032) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389501005) (lf 1153040264479834172) (lf 8389501005) (lf 8389501005)) (lf 3219847)) (node (node (lf 3154485291) (lf 16912466044) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1153003977508569102) (lf 13758980291) (lf 13758980291)) (lf 1859795) (lf 16912449541)))) (node (node (node (node (lf 1597587) (lf 6040502279) (lf 1597587) (lf 1597587)) (node (lf 90673421184014633310388236) (lf 1080976068808933452) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062963875027697804) (lf 1153012773601722382) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121147495)) (node (node (lf 9961376916589078724614) (lf 783720901618548780) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12148170915) (lf 1022405085873045518) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865737) (lf 7010483408616565243930) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 12416393367) (lf 131953475846196) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 1022435873809694758) (lf 101716906541208) (lf 101716906541208)) (node (lf 108807456308923179341512744) (lf 7010591501604692099110) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277145)) (node (node (lf 99517413531813) (lf 116561923440716) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 6493974566855176880140) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958063) (lf 1044949469739319376) (lf 1958063) (lf 1958063)) (lf 9060679710))) (node (node (node (lf 204807) (lf 131950455947364) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169894) (lf 138546787336278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884082760) (lf 8560262105793049591822) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 1040507)) (node (node (lf 3288604689) (lf 11543756844) (lf 3288604689) (lf 3288604689)) (node (lf 12416622771) (lf 1022408384944848918) (lf 12416622771) (lf 12416622771)) (node (lf 68725718556749) (lf 855768597770256410) (lf 68725718556749) (lf 68725718556749)) (lf 3309863)) (node (node (lf 12684894363) (lf 98964503035956) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150619963546) (lf 1022435875017654328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 909387) (lf 140749300269104) (lf 909387) (lf 909387)) (lf 3506533)) (node (node (lf 127005875298467) (lf 14228111444) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035937878814244998) (lf 6936804511016068513804) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9445818464107210014928) (lf 918833289090400308))) (node (node (node (lf 900812294652559494) (lf 95664222879774) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 8781442908838841073806) (lf 138546787418202) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 7010483406417541988374) (lf 16174948497) (lf 16174948497)) (lf 1153060609606910140)) (node (node (lf 1269907) (lf 837765194913890350) (lf 1269907) (lf 1269907)) (node (lf 93696104730988573316399126) (lf 1022424877887946778) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 811075) (lf 8560118000500578123808) (lf 811075) (lf 811075)) (lf 3309881)) (node (node (lf 34636696870935) (lf 9298077847537477845046) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058221) (lf 140754334236734) (lf 12685058221) (lf 12685058221)) (node (lf 1859755) (lf 1153035866164822072) (lf 1859755) (lf 1859755)) (lf 3391859)) (node (node (lf 7046897705) (lf 983140) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 1153035863212032012) (lf 14027399365) (lf 14027399365)) (lf 111830139851395718072385586) (lf 1106006))) (node (node (node (lf 1155085) (lf 983070) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 1022395190134030348) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262509879364) (lf 1153022669743390742) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3227913)) (node (node (lf 47830836371475) (lf 95665565384750) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 1022435873407041568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135805324288199) (lf 7010555471708161441828) (lf 135805324288199) (lf 135805324288199)) (lf 3293511)) (node (node (lf 2617548835) (lf 12482986042) (lf 2617548835) (lf 2617548835)) (node (lf 105015844192430) (lf 1044959922616074328) (lf 105015844192430) (lf 105015844192430)) (node (lf 16175177933) (lf 1153029269497610302) (lf 16175177933) (lf 16175177933)) (lf 3441021)) (node (node (lf 11611234467) (lf 8855392030659290234956) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 7010456380421731205134) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 1032199)))) (node (node (node (node (lf 303109) (lf 126452897726550) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 116556286312532) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415695) (lf 6936804512115580141582) (lf 14027415695) (lf 14027415695)) (lf 8523800663)) (node (node (lf 9731956875) (lf 819749698637578284) (lf 9731956875) (lf 9731956875)) (node (lf 12550824099) (lf 1022418280012775438) (lf 12550824099) (lf 12550824099)) (node (lf 14564368585) (lf 720660608948895770) (lf 14564368585) (lf 14564368585)) (lf 3211553)) (node (node (lf 12416458905) (lf 7822338320538517733428) (lf 12416458905) (lf 12416458905)) (node (lf 34638576115739) (lf 1022425978875985968) (lf 34638576115739) (lf 34638576115739)) (node (lf 132506789404841) (lf 7010591507102250238000) (lf 132506789404841) (lf 132506789404841)) (lf 3440987)) (node (node (lf 98967590576290) (lf 126457528238156) (lf 98967590576290) (lf 98967590576290)) (node (lf 117111747322053) (lf 720652912367501324) (lf 117111747322053) (lf 117111747322053)) (lf 13577312605488510992432) (lf 11543085063))) (node (node (node (lf 598033) (lf 9060728932) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 138546787418198) (lf 97318524510351) (lf 97318524510351)) (node (lf 1513271052884049936) (lf 5903651740395191353366) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 2056379)) (node (node (lf 10805715087) (lf 1080958476085805100) (lf 10805715087) (lf 10805715087)) (node (lf 16443187381) (lf 1022424877619511318) (lf 16443187381) (lf 16443187381)) (node (lf 2105561) (lf 140747823874074) (lf 2105561) (lf 2105561)) (lf 3211569)) (node (node (lf 1319053) (lf 1135006070466347060) (lf 1319053) (lf 1319053)) (node (lf 33539064504365) (lf 1044959920468590648) (lf 33539064504365) (lf 33539064504365)) (node (lf 614443) (lf 8560136028093227171896) (lf 614443) (lf 614443)) (lf 3457383)) (node (node (lf 8486322021408760414342) (lf 16107044950) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 7674674273965792755724) (lf 5973286983) (lf 5973286983)) (lf 9445818464106941382832) (lf 12214919222))) (node (node (node (lf 1812062219) (lf 12214255646) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 138546921832538) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 7969714098252183502870) (lf 6107619411) (lf 6107619411)) (lf 1720444884832141374)) (node (node (lf 12013756563) (lf 837765196658720814) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 1044959918455324698) (lf 135802505339063) (lf 135802505339063)) (node (lf 59930430971941) (lf 1153024869437767712) (lf 59930430971941) (lf 59930430971941)) (lf 3506491)) (node (node (lf 10551816850933027127310) (lf 100063611895862) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1135011022429913260) (lf 1044959921273897028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1941613) (lf 1153049060304551992) (lf 1941613) (lf 1941613)) (lf 3539315)) (node (node (lf 15637749927) (lf 15436021862) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 6789077437138304417806) (lf 15638077641) (lf 15638077641)) (lf 2007219) (lf 819205))) (node (node (node (lf 9887797121270329483268) (lf 112156226453534) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080961229026328720) (lf 1022407284762116108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564368581) (lf 855766398747000854) (lf 14564368581) (lf 14564368581)) (lf 3178765)) (node (node (lf 819738705199775878) (lf 1135002771931217966) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 66524279136281) (lf 1022408385884373028) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076870068535266394310) (lf 1153022670682914852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178833)) (node (node (lf 11476967587) (lf 12483231802) (lf 11476967587) (lf 11476967587)) (node (lf 105015844192430) (lf 140753059471464) (lf 105015844192430) (lf 105015844192430)) (node (lf 15906480301) (lf 1153040264614051902) (lf 15906480301) (lf 15906480301)) (lf 3359103)) (node (node (lf 11745452171) (lf 1035940071327055948) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 693632414114856974) (lf 51132458639373) (lf 51132458639373)) (lf 8121131061) (lf 112159246467148))))))
set_option maxRecDepth 524288 in
private def p24808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f432a418589ba06121c6c4db0719141626c8504820300bc0804105805e0412081c02f0205029601680a481ff00bc07f450389b2140a280c4d90a0113fe26c84fe866718fc19943358c7e0cd219bc63f066d0ce631f83389b6b18d46da46598c7a196232bc63d0cad194e31e86528ca318f43284a5f8c6a297a712c0311c49371e1a181291b8e36825d4c20f04162ea2334c66900093b5605d83bd1d4901be052806d00de1572769c9e711de098445a4ed1876e136c1c485f480eb155c2aa80751c2d3b3e2c384f2842b15b40c5821494bf18e431b8a5e9d9b13742ab819d04513b2e67384e119813b260fc8351026a08aa64cc0470016067262cc02f00620bda605cc0b18b2055464c4ec7993e31840aa8c109d8b163c761c4450b7919c631a86709d83367c3974ebd83e60da475e4ebf8316341a75ec58b0cbb18d432e4df98c021b2636482b29b5f18042b486478c6a191a35cc7530d71345e0d28d168c9318d4324473583e636ba11bc1a304be08da36cc58f089216f232ec6471bf21972338c6710db11b3639a87530d993aee2a985bc8eb31da422c87589b87370c2eb4b0583162c1275cc1c516353a660208e9900fd3ade2c784490b6d3ad62c881fd06ea0972759c58d0a013ac63a987348d1300943b68689012d3abe31f824506f53ab64328eab86e22502754c58709e119de3b0867700813a9e38481670dca1a9a752c43f1cef39dc0204ea390a20da44324e7d808239f40c64ea18e661da43bb4e9f848206f274ec7130d1b1db434647578eea1d5c2eb4e879d0e22841a088989d0f0d0c1a289088d23059c74386909d370f1424e4e999d0619d274bc6a102dd37b608c80fe8d0337b43404e9588ae015a749c9ef1d230da447746cf8ed21b3a747c6091d1b1da43acc7590bad1c563b087149d171db43444e898e2a3a1e3b086a09d0b1c04741c76f0d013a060168033085d39fe043822a9cfb1aac33a4e7b893a19e602086790e2d39de73b86769cf31c5473bc7610e0539d613c80568d5b1d843564e738242015a738c571115939be0f88343064939b62c882589cd70424088848a9b47368c30185310c89367631e8d9c9ccb0c9473284ae9cd30bdc17780d9022e04026d4c3511b51399e150829f1c41399637086e70e49398e31d83651c6137f631e8dfc8e231da43884e618b06187c3914dff8dce1b8239fc7530e7d1dfe31d83651bfd19763bf86d90c6e19742e783209cbf37043b84e5d88be129a72dc63b025212aa72cc61d0b0e196a72bc1b904ad38662e38e189cab079c18b4e53888a10ba728c3ed0821393e1ed80569c9b141c2db4e4b83da08626dec63f0caa195c2ef8dbc9c931a8c723c6790081391635086d38ec21b4a36bc72b0dad390e22f848a9c8313e42934e3f8aee16da3b9c5830e351d1e2c1865a8a831d1c2a0466d8cda1dca705c63907ce15bc70546718ce21dc43234e3d83fa157271dc6410ccd1c6e31c85c70e3638621fac3f50e2138de2bf8e369c7307e41a88e37811608aa38dc71b0cb619c42e187710c8938d63c0871a9c3318e425584a90a6e3862330c6370cc138ce30686549c63188432f45c78c6a1dfc3c186710cda1dc438e84ab095214c42e386449c5f03640824e2d88c6119400d427f83d209ea13ec27f009a09f2715c58f0ab90fd63b4878487e70fd41f9801a9c5318dc3228e051c4f18dc30e85870cb913d626a84f49c1f0fb47074e2589b213740de47238622196a337c66f0e45388e3ba871c9c430fc41f7801a9c3f196c6dfcdbf0e39387628484f29c371cf43c24e198b9a196a70bc4db09ba006a37dc7530df538562bd86569c27167c3b987750e9938466cf874a9c1f15fc6ee4e0d88ba12c42534e0b8f0619b438e877f0ce21dc425a86450b8e129a704c5831c0f18dc32e4e059bf21dfa39ec7690e79380e0f78261046d37de06282808cc7198c6fb82369c03022c1164dff85160c8232dc6370cb537f630686508df3129c202871b0f021be26fdc71b1bf31e043b842398c6e198c6fb82388d7b1d4c35e4df78d7a1d4c3c34df581aa03c26f9c0410daa19e63a486789be30a742fa80dd05e137be0ec817d033937b63b7869e9bd702c40b24de9852a0cca6f3c29305e1148e31385229bcb046c02b4de389f20f546e944fb89b213ec2ae4de1830208126efc4271bbe0edc21083850821377e1e783d10821377631f81f90ab9376e2c983ed0ab9374e0188dd29bb300c40ee80569baf074c1824dd5809e01340218dd3837e00641db4dd180660f5402b4dcf87be16c429446ab8ede1aaa6e6c1d9006205f40df4dcb9b92329c09a8bb69b93050c09b8b948de71db4379444d889a015a6e3c6350db21b7c338866f0ee21c8c25484ab0b8e14c43264dc58c6e18841b886629b871d643b486dc9b831e0436c4dbf8cda1e0a6d6c4d30c1215b46d64dbd8a960cca6ddc25f043136e609483289b6f03e40ae4db58c0a15c41a286469b6718dc32f86610b8614b43234db18f061b6e3ba86da9b5f0a1c1904dad831613a26d5c6370e361c74338866d0ee21e0c322852d0cb536a60fc83369b4f0a641be47458c6e162c0f7865d062315043c187750e890c3e1888051061d36962fc856f0c8d368e31c845d0966129a6d0c63902520c926cfc7810efd367630686588a4713642ca81b90a09148629080550a45) (q (ReplayFast.packedGroup 6 0x11141f6858f085e00cc2bb825703fe07f40fd855900360de414e843d0bea11947c5443d888a15dc1f6841109060e9221bc437007e10f27ccc72b07da15dc2c7842b1f323e6c28285e10c4e1574126837c9f370b6c127837c9f3307ac222857707da3e62395c3ed0aee111426c8f9b088a15dc2c7872b0b753cf61e48b708e573e7479e47078e561c1a7cec4d90ecd3cf60f383ed085e03041228f8906f63ba479e4b1796ca2c5c2778b769f3707ac7ccc4111f2f0f6c2934f9581820914757806e8d4f1a9c0b34e1b8c3a389c70d875c81ef0f3c07b4f938c3a389c7728f918e661e127c7c55d047a0ddc6ee827a831b05dc0c64f8d8446066a7c5c3a508213e2612280c104f53e1e2ef83389eeb0a647ba4f85822a040a7c1c593036e14127c0c5930ab93dfe2c58e06981305546044f7d8d960aba7bdc33b054204127bcc1fd1e7d19262fc86489e67116c7994ecf8c063b3a7a1c56b1e853dde02582809eeb0dd40fe833a9ee7185432f4f718f123d82325c56f0c953dbe29b84a69edb0a141694f6b83f20d441994f6981f20b4a6d0c1f31b413d9e1b5897c9ecb185479c4f598e4a19bc6ff87891eb1198e2c586629ec7062c30484e49ec30dc43a04f5f850a3a327aec53f06513d6e1b9865e9eb30dac330865f0a72173c1944f5786e63d4a7aac4d31d191cd61a087349ea7162c3304f518c0619227a7c6171d193d361b381f30ec13d2e0fa822a9e9307d42ae4f4782520c9a7a2c45d09513d0e1cb84e89e830d3414a8f131e593cfe1a68de89e5b0d347964f3d86a207e42bf8ddd0be20ce279dc3f30ab93ce63228e050cbd3cbe30285711e5d3cde031801a9e6b15c43224f3381f2124c2454f31892611c276ac56f1da936ae6d58e189e5f0d143264f2d852a0cd2795c5c70cbd392633d877082cb39240b24f298ab608aa721c0f90c4a390a793c11902053c9629a865a9e4737ec2554f21873a1212771c3511dc53c7e08a80fe9ddf116c7774f1d869e196278dc57d1e330d7432c4f178b2e157278ac32d06f13c4e19c81fd06f939de73b843a9e2319bc3c4865e9e1f18542fc8f029e1b1e0c785c66d0c893c262b486010c893c1e0fc8de89dff117477f4f058afe022c20b4f039b56129c29885370c8a381432d4eff8c0612cc3b48dab094e1e0c77f43f587ea122a780cd9f094e3bfe29b865a9dfb3ac42714efb8a0e0eac27f4ef99c0a191a701c5fb08be124c7014ef782e6134212cc149190102760ff809d04b13bd60ef81ba9de703640804ef19c46129a378c3990de20102777c49309113bb6037842e9dd70be41624e03872e380a774c06b01493b9e33687649dcb17ec285862c9dc707e419c4ee1869a0ce276fc1fd06653b7676a84aa8dc30dac37083229db7142c6e3c56b1b8d380e2588e030e713b663c18e230e713b5e37583989dab37ec3264ecf8ae219323b4ce230cda1da2754c01301493a7e2b786449d3317e4737c56f096a39946fd86449cd315ec3284e6588be12d4730c3e7094d3976609815117dd38c60f081a09c1b07a42924e0388e21c3438f4e0181b203fa6efc3e70955371e1cb84e281ef0e141db40f581ea03dc334866a9b73124c315473987ce1ce26d1c02b1da9316600e8e988f0318ec73247758c6e3982331c6370cc51be631c86f88edf07c46e3406f805a01ba3b6cc591cd11da631a8da28473162c11c47678066377a3b0c63b1b711d7e26a8ece8e6b18ec39a475d89aa3aa23adc0311d3d1d5631d8e6e8ea718e472e47518b0a380a3a4c57f1c011d0631b8e308e7318e470644e389a6138a278c4d509e1063e00f818e8323007c0c8418d803e06321ccc02107310e6e010839a80fb007403e4079803a01e203dc01d00f501fe00e807e81fb009c07e40fb804e03ea04ac025012902660128098812f009404b409b804a026a0d4c029035106ae01481aa834f00a40d341ad805206b21d7c02b075d0ec601583b08cbf18dc32f44f389aa13ca398c7750e6119ee3c0867a8e5b1e0439c46ef8e921bba342c7490d091b0e3a486c28e0b1d2438240058ec20012376c7610e811b9e3b086ec8d6b1d8435a46bb8dce1aea34dc6e70d351c3e396870e8dfb1cb437e46998e5a1a622a0c7530a811d0e3a987508e671da43b346cb8ed21b2a386c7690e191ca63b487328dcb1b9439446f18dca1bc2384c6e50e111cae39587428d8b1cac36246b78e561ada357c72b0d5d1c9e3b787268dd71dbc37546978ede1a5a148c76d052119a63b686688d671db435945d78ebe175a363c75d0bad19f63ad85d68cf71d542eb42918d8e0a42020c67d008119d633d80408ce719d4020466b8ce60102002c66b000938760c384e88dc31b84373878b1c0d0c962c084d51c390c8e1b581290646175431b83250a7e173c29c8e070e3b1e0c3ba871d095d0c8631d8320865318ec19443238c760c8a193c63b064d191631a86448c9b18d4326464b8c6a192a6d2c6351b4912ae31c84aa895f18e425744a78c72129a254c639095112b631c84ac89cb134c27244e789a6139a274c4d309d137b60178dec9d6713647594ec58aee3b1271cc57f1c7136a631f8da89c6718f47194e2f805e38ba70ac63d1c2937a631f8de89bc7077c6f14dcf83d6373a0ddc031037506f601881bc837f00c40df41c1806207021dbc033076d0cee31f833a8cab) (ReplayFast.packedGroup 6 0x39f605e8e4180c60292524c4dd1f5528f626c8a491f8a28f2405c80b127537c608d83149bdb07440e58afe9bc70f2c1e38b589baf05dc73e4a1f816202e454646ef8dde287a6eac0c1048a0a026e9c2bd05c92c6e6e98b27038e2c6a6e9c1d503962c426e6c3d306252d0e026804b062d290e0298055062d287626c8a3b148a143c5214a1b8ac23f6249ec4d9146224e65158509145d21264fc89f50a1627ca41cc0fd1d3a126a40dc50913bd202e284893c8fd7142c49c4079816201740a480790f771a040b347ad89b207ac2938053062d0b9626e82e48f4b00ac0138ac08ddf136450e850b143519e65bf8b790c522d0a27ec3e10a4d120e26e847d83ca06721c4c2790b790c4e26c84db076d0bae1668ab285cb078c0ce42c384e216e2151c0d700ca385a0b6c5830c2a381a01ac027006a2fba06dc679093500e633a86d71bad00d601c8029182e0c4c6138aad155e00ac61982c309fa0bac06d84f9187a00d46f78c15071230e40b686290f7620e4155818b18561e9423e83510bea0b940c182a2871300a460b8aad155e00ac61982c309fa0bac06d80351bda0b9423d85f485d700ac6198029182e0b0c27c8c3d007200d41898def184e120c60a42c3807200d40148c17005e0b0c17582e505c2309c0148c17005630cc1c48def182a1bbc61e84838906120461c46ef83be1bba1c4c02b186603dc6138029182e2abc76883d307aa30e46f7816d987a30c40b68c14858700a460b802b18662abc55682c3037e00543d6838901fd1eb60158c330052305c16181bf002a37b461c8dcd182a00e401a8313184e120c61e86ef87aa149a241c16d090630c2161c02b1866015402883b7002e03fa01cc0ef006b00a460b802b186600d408182e1184e37d401c8c390dde0f541e78c3d058630c2377c029182e00ac619811518621bbc61e82c382da0b0c60a46ef83be39020b6c62909c220e208ac385074904163778716820703540824035805630cc01a8039823200de1e984a2806b00a460b803503ba077c6138037187100d60148c17006a304c0818039184e00a460b82e1022a0c52081c11505ce040a01cc2f9006a304c08a8029182e00ac6198aaf155a00e40b680ff1baa13f406d416d822a0bac6e94039806a304c08a802f00ae30e40158c3307aa00de61e86290fd500d661c8029182e00ac6198035006e00e440584f909fa30f440d82c705ce0b840dc8c2f184e18a418487ad10921b4c1b986a102d9206e5568aaf01b60412405cc390052305c0158c33155e2ab407b8c311be237346f18c15187a1384405881b092620e26f8c38905ce0bac1708dd39be204021c4c05300a20edc6e9838905d63ed2817c1dd037d37d60898df49cd31834734502d8532189c178502b853e08041994ef58a0a3bd427f50298afe08b27f2c5fb1fc9409e05f8ee8a04b16bc2d4855ca0470e74208502188be12ba80fc6211c0d3f767ee8762a03b078c0d0501b8ad2142c77550198ec618ba76ace65096a3b522e0cef90cb516fe2e085430b7d405e2bb844f0b6d40566fd84aca0271914773cee70c55404614286250cf5403e30f865a9d2f19dc74b500d8a1e18aa805c2ab09c9376e26c8ddaa0130e3c27150078f0a1ccc31550059fc61392801c1e104f51afe059826900f23a0c35f50019fc618aa7ffce070a720c827fec62d0e661d3a7fdc299066519f62a0867c8e433ac439046fd880e1bf439b4ff983ca06827fbc3db07513fd6142867a9fe70f6c1d14ff18cca39a27f7c2930be93fb60f883209fb3160c30a850f1fb2381a728c4431ca136de1b88db69dd71e1c3c28eb10e66139431681871dd53fae2f382c49fbf3f7c3c3474d8e621d327f4cf9f0f093f9e28784e51fc618b27f2c50f09c53f8e39887649dfb3bf43b54fe19b3e381a7efc7430b3d3f766cf865a9fb718141a086469c3b0e3c70e4fd99c2216727ebc6030c89036e06e80db0be93f1e1f685971f8d1ace359866a9fab0464080441b883615242094ea781723a9c21c4fd3853e080419c41a989de06a2189c11703ba0b8418946b38d66069c11880a49fa3152c2ad84169f9f0af40784fcd87b615dc1d14fcb87020e62135c6750d8a09aa7bbc0511eed3f262a18551082d3f1e2bf8f489f8b14245224fc380be1a22709c5631c253f0602a82809f7f189c2ca81b90a013ef62a4855b044d3eee2be82f58c1e1962176c2f50bce0bb27dcc3ed082d3e8e05e8fa29f6f081c0cc40df81be17d27dac2e50be93ece35786869f630b340bb81aa8ba717c42f182f28b97172c2e98faf9c0e3eb66d883209f5707840ce4e139c2619127c0c3f31f013ea61e48ea581723a927d3c63f0c7a3e96743891b116a0cfc4c04fa380c60232050c0a106f53e861f68f049f3f1ccc3164f9991660d0c4bf4a2588be116c5124f8f8a5a381a395c67b0ec5173e75084e289ef173c19041ff8e5615dc222858f03fe16ec7ca84450b1e0fb421784450b1e15dc0ff85bb03ce1cac1f6876709ee0c540258f8f0c7e0de227bc2df05b63aca0ffc3ed0aee11142c78f99085e1d9c22283ed0b1e3e6421783d50b661cac1da84f709f207fa7cec0d101f53e6e05680ab198d3e2e08d82b9062d119602f8096887b02e40578c0283ff11141f6858f085e00cc2bb81ff06f60df431f82d90aba080c1008411074a38b424185f483ff))) (q (ReplayFast.packedGroup 6 0x104a87dc0d7026143e60448085014943de2218fb8a1eb005c09840df81be04c2879cd5507f62f0a86fc4b121bd3d7e30d8f5e98cf332460d814f18cd43c6028804b04f543be062808ca1db07840cd50eb83ce09ea874c0d905b93c1e1a58f0694e314342cf4a6983fa0cda531ca7114c6142c534440f8a1e29b2205c40b081e1572873c7430b41437e303839721be439622e90e49fcf15847f350e587ce12b2871c5610a1e438c7f250d989624362871c74d0b3d438633d872ea1bf1c8427450dd81d603fa18ac1e70629436e2bd8e50a1b3181c2b0850f08ba0e5c1f384e30e4212b286bc38f082141b68368338a1ab16142cf506b985233740a78c7a9e270dd483543359e260cd2869c3c9008301043848438a1a31864249862ea19f04740784eed8e9a3d8a59ec5530aae156c7764b39967a2ce433d438b8716119a866c63908ba1d5a778d00f08be3bc43c150cb8af216f211bc58d0b7608dc7594feb8bb23faa864ceb10e861394105859ea18f045c08050c58372189c7df82ef0a0e0be431650c383fa37a2860c0d5020107ee0fd81b3030942fe2b4860109c942f60db81849e470f9c25a8f231e1137c66f882c4a17706540c2480f89b2203c70b4e1d852a3b8a228c44f01163f4420d8e1d0e911136228844ca17315842878eb10e863f941fc859c9e5704a425a8f2aa16f07e411350b58a1e42ce7f4816c946717ec3008a329fbf160c2b0816d0a1e3f7a858c1f91ff542be0fa85790ab91e0609486610cbe14e429b85cd0f0142b62218fa0a157191c7028f60a15336d47028f56a14f182428790a29ffb0a6419c4fab8afe40a47d5822a9dbb0f9c25a8edc9fc73ff42cf477d8ada182428790a31fc63d8a35dcf9102d908566da82150d761df277ccef91c0d3a5622a8e94a14b158c302861502da143c3c387850f063ac4399866d09ca18b415586468e6b3f6c72f87349fdb0a1c19f8fec93a7143c4e950a385f6186c31640f5804e03d2848c29921213e0626c8f809e1b158c78646f187761bc210ec1c5043906ae0e581aa856f046c15b4fa9821e3ea237cc3e70df10c260888308a1070f3484140fd81a203f20d6c1cb0359418e30a9062800702c40014fbb80be3eea2e5c5350b953cce3128f329d9b1514766509b8516426a80fc583203d12761e6849ca0e30d7483843af878e0eba7d9c10b1f6501e608380788353072c0d4476989661da2772c6171dc942560629094a14307947cb42f586b60bd2837c34f20dd06360e2818c9fcb15847f24eb98a8a3ae27e7c11b1f9d3e0e3138f829f1b07847c64f9b815e3e6a21ec0bb08791d7e30e875e8ebb18743ae475b83b61d6a720c0bd1c81427e332825a806b009401a4115879e045284ec57b1b39426e0f8836506413c36786901e9ccf3884733812d067142661388f4aa12f0d7432b4faf8a5a14cc7d74e7383ce39ca84ac1e104460a0a849c1e1033119ae1e480bb0cd542461ba8ee304f5423e2bd8658861318a4184508d804e042c33b508b80aa013c13d8591050542260e584e1031f05dc0c750878b1e0a02842c597085d420e0eb81110ced42062bc85ba893b0444314849c80030084373867700020e6283fc0c11dd11a06340816ea0fb1b0c351407380e601c42ae507b888a1482344c68902cd41e62c783ed0aee1572082c3c308de0fe408283989bbb3b8c6ee9077825e04b470b5075849237f6060806e84b715d46fe425384b6154c12950738caa183c48c50719ed615f42ef8658a0df37a4307906d8a9619626dbc78b0cc11a6e6db869b0f163712209c115082541ae14c8edea0d3136c1d250678aee07a42da8e4f082141962b18fdaa0c717e42e050618b1a13fa16ec11705ba03fa070d03b076d037e07080dea0bf0ff411ac05b20bd06b611a81aca0bf02a403d41a782ee069a82ec0210786391a7e1c1671f861a723ddc7bb00f540fe083903ea0b70fdc03d50598d46059a0d6c4ef035908be1fb83a0844b08942a5822ea0af12fc2de4105820a126a82ac1212089414e1ea83b6a0a30f64251504f824241361f084a2a0970e141e783a0a09302d41fd807a8d23017403d40fd820e052434880fc812f016c0548096a08f0f0c001869f02dd0b7e1fc839885b30b7c16c85f48d131a2434e40039d061bac001479b8f36015a822c1eb062d000e1ff8399000601ea821c00900ad41060038056a07f009c0a48164870f0e1c1d146f180560e0437842bf83d6149a15bc0f1056e0afc2fa503d81ee40ee2c9850080d3019c034855ca0730f6c1d24fbb82aa08cc04a446582aa11921d7c38109de0eba1c4c5790711046608c8ef29c83165c720435986b23eea124c23f049215727d9c48701f9087603e8fb30319084e109853304393a260b38e89093540de01486d78cea1b5c18241ab80520f0427786750d6e06aa81ac019033940ce08380d102921a4407d5031837a00440524191838a05dc0c84fd9890e2b2275cc5571d713f1601780310ba53ab6756898312a60d8c43d4ead9d5a0d941b5885e9f6b0dac42e4f1981562a9275cc22d149208aa513c59b15e9285e2be85dd1e31274e2868a26927b02d403f49358a1a274a499c4d9126624f41cb8a170a12284a499c50f0a1628441cb8a2c9263136449889350a1a24ca6f1cde316be0f0c5b84ded9bda3ae45864ed18b66148274ec2e1037d) (q (ReplayFast.packedGroup 6 0x22b47f689128eff229c7f6890c8a5f0b5c1ac82d70afa0abc29785f70cb114be3bf852f0f0a1ccc3c1861b051618ec8cb8f55219a0bec26990d11375465e30d828b0c7626b42698e8d08be26a23bfc52f05ae15f41578365051626ac32b89c70cca05ac4e5452f85ae15f41578d9c85af0d9430d828b0632468c2fc877f232e0b5c74380ef114e14bc45542d7a352468c2fc828b0c360d943c286cf05ae1e1c75882af235a466429787cd132e26b42b4919b08a226c28d6c5f90f0619b43c38eb1055e0d9414589c7135615a40b59163139646ae228899aa353468c8d480ef0516186c1b285f9233211a43bf83410f0a1b3c16b87871d620abc48987b1121615a48cd8451122d46a607791a30efe469e1a08910a34b0e141d151a3939e1e0c1b2828b1386117c7ae812910f13d7636d8e231eb90b0e2bc8591058546862c7842ea33f160c2ce46bf841e1afa8cec5bb2013104428390089e77163c79d4839821620e216bc029004e0b5a8cdc36502da1e1439987871d62186c145863b09a617ec7ef90b514363f947a48e8d01760bfc17e83c508be036a7aecf5d095d46662b784b51e71465e1a1877e8eb31ccc3ac500d8bf60d940b687830db61e1c2c185672019464e31d858b03e615028c6c60f0ca91d6626985fb0eb24002851c5ff2145426e31d81f10ace1502219c433086a036a806d0c9213540067f28f49071e12442424f498bf640326d8c63d1e91172e2fd90c8855f0cf4800877f231a0abc8c9891a855f0cf41b2828b0c36172c36582fb0bfe0aba3c0c3231b621e023c5cdff0f161b7c337845f1c0e465629b84aea3270d5c45a51918b22095a8c7c55b04ad1dfe30d85f90efd40061ad918d200217fc8c75001867a0d94145861b0b961b2c800918d06b6463e1ae8898a31b0cf484d8dff0f16398a800c2fb055d3ebe328857513a93d56488891308ba3d523bfc28b06ca3ebc323877f200119ae2cf859d0cd618aa8c5c0d7219d46262c6850288e3134c1cb84708e831b0413443f186e21d02042c08507e2105a3aec50d0eb93db617d8f6ca30f07e413d50019f5e3be2297c45d0a5d1dfe3b885391b821dfa7a4c5971e9138167028f089fc30a2c1944f8f8bfa3f826ecc009200114d62bc85b88a5f12cc7c7852f0a6a37643224f338bfa0e5c3b047419e661c443a051058a1e4412864c50f219146162c68488a1ff17f487f516d8ac61912800c04501e13df60c58fe69c93134c7248f089e1b3df43bb4f0ba2da05b20b5d12302d905a60b4803b02d53b6e78587649b87160c78647618a1e40047f2472586aa36f229dc5fd1db50d8e1b1828b0c7611740948725095e14fc29d8dc30ec13e3e31a87571d1a1e0c3bb8f8ea3073fd43b8472586c60a2c0948724a30318543a34dbf9b7e403a8bfc583201d45f61b0816ca26717f422d9132a2f713642908b7ea257189c89546cd816e3a5a159c18b1ec61b34159517986d63fb28bbc50f0ac218542fe87870f0a448c758873305531394154862ca2eb162c70f517385521392891c50f09a6185431b85fd0f0e1e14758873322463a32776c5850a1e3bb42cf5171864e45be6e0872e9e9b04a431d8f4d0e4a1b7488184ae8ca7183c1ad8652a2db1e0c36d8feca2d7154c11551698b16418a7c7cf8f0c893ffe6cf8dc11ffd1d7e285875ea2cf15e411551658a163d8a27ac58709e93bee1b48f7e89131864249845b0e221ccc2448efb1b7136861b38da0a2c712dc74f51138536444a3a0c7850e8111e61cb85fd0e521c346e3862908f1458608990c09db33b6432f515f8ef63a7a70fce1f0e7145760b68ec12221456e0948f59095145667fb83a907ae16da8abc58f22ab11142dd453d8c6e14f28a9cd9f02d945463138eb29fc3143c7f2846f0c5537667f087708baf062c2b684e88b971b742e5453d8a7a175c7468dff0b971e147ff453d8a7a172a229c4531bb1453e1a68f129c7b164471e50af8b2242ba8a6c1db04f53f060278fc0a29709f469b51498af6451e1aa8656a28b0d5c89f51438aee11147dc5141985a31fc0a78ce0a27f09c489ec1f51c6d379e0798de69f4311147d0513b86ae0a540fc8ddd0e920654733513987ae0ea289bc3532161379e17c8de6a26b0d547894ff58c363fd2899c6190e5636e27a4c57d142e3d22898c3d9075144be05f806ea1ff116c87f512d8c5611bc2714f4f89aa3d3a504c4b709662822895c59309fd44a62638cdca24f1bac380512589663d12770c2951dc13da63128f68a24718ac2368fe4a24300c4019850494e3156c11446978b0229c2347c68f02571a5c095511f87ce101288ece85087105f60be81bca2371604286861709e51eee02e80b10f75446628686170c59188e26a862283f70a6c0fd5117871e394288ac38f00ee106a387c627046d1b1e2b684e288e311c438786c6a2270a7400d4db98bfa36e2868c5fd21a13cc622d8f30a2230e5c7f2510f83720bba886c62703720bca885c57b05e936e630c8db8a21302e407e5107817240ca5dfcbbf07f22eea882cfe50e9b1d342ce473788ba17f41cb8fe50e6e1c3c23b51038a763a3280ccb392031188e3118e8ca203068c17c82eea177022c07590ba83ef0a5c0fb50ff892611ca392c63b0e3e1c947468dff0a7a0ca2872c4b121c942ee2a98fc92052065c22641f783ee42ea87ec41b079e) (ReplayFast.packedGroup 6 0x1bec2b48635238216642698209239a1bec2a08401080e161c1e580b50a321c1c21f51cd87ce2732104c53f0411472e8d990bb0f0619b478491cb139937f66fe8e5089ef198432f853909ed472e30891b3096626ca8e4c44f09a137f622283ed0b1e15dc85d86110bee17742ed838f022a10bc6fe85bb0a0e3d5c76086c6a38f149c2df45a188ba0e5c258847684c7098c21a85a0a38347044e651c591da3d5c43b51c38c3e3bfa8e0c60f13d647044f690bb0c2226cc2598f090ee2367c80789c0a38327b42c189e4a37f160c33051b38c1e27aa77ac3b51de942ee4eb8611135a46cc4ed86151dfe271a2bfc57f2175443e1ba8f1305770aec88751bd87aa079429551bba1ca44ee6fd90cca21f177c2ec910ea17742ec89d44f5805600a427a51b98aee38f26f3c45b0926379a8dbc87106d625e26f3c5f70bb21c44399848b1bce18ba8dac0bf014946ce30789d89f1f1e1c3c28eb10e663e3a516c5610a1e28b27f4c6151fd24602518c5990ccd28b62cf90e30e9e11bc3998f489453273428789c693a728a4518850b145924e64e98938a36318444b951af8a1a142453251ad8316468a104c209080d46a68bb91809f1f18547c751a38e721c847a1519b871e121273fc5791cfd037e03980dea32f03241415155841e2f62843c06b026140660eb8e969fd719843b487829bb70cf484e45018b2617642ed85011bb608ee0ed8181047606ea76dc5fd0ac612cc76d8db89efb36e47c8900e9baf07146eb4efd8182421c6fe4e4b82ee06aa6aacee50a163bf25a0c35320311d66150833a8e6f0d5484e44e98aee455210ac1ff13de40344c1861b06aa276c2fd8737136e367410a90670aea22dc4f48fe7031613a239bd00d130607fc4f7861b13a235544ed85fb09a618e422e87370efe24747fa86650e5e1d8c7c789e88e6f07fc4e8845d1682048c4ed85fb09a618e439b8759123a3d7c38f84a88e6f07fc4f789d108ba2d0409189db0bf6134c31c90e50e6e1c7c4f48f5f0aea0bd448e4d5586aa276c4e891491c66195c4d389b70aea12c439b89e8968340344c181ff13de0d5430d89db0bf635547708339168224742ef86590aea15f44f48f7d116d35560ff89ef201a260c1aa89db0bf6186c2a581f905ea195c45b8b41123a062c7f38b398cca27a210ac0ef168107fe0ff89d1096a269c85681ff13a212cc4db88b7042a0b5c4ed8b391ec613a259cc7290eee36d4274c0ef1239085645b857103fe40344c189d1096a269c1f684b3136e17e42c784490aee02144ed82150b7646742838eb10ed6466a10ac8b70ff2097c27488f103de03bc48e8345042913a62bb83ed1c7a11e60738e16842f0df47b541ff8bf207fc4d38e9f0ee2186c1638217061e2d0448e8285138a274422f8b38842f17e474f87770e6603bc4db89db08f243444e241ffa3521ddc399919b0c82468c85688b70ae20fb43338577088a10441c790f7011201dc2c7900d130617e48d487770e661de435c8eb10fee1fd430d85070b76097c725834d03fe0be44ed850b09d2278c0c391971fd6453428041ff888a163c2bb85070b7602242cc83ed0c7e18bc10b8f3f0aba07fc59d421784be01dc0f681fd042e43ac0e88d55027e3ea466a4e4b8ae240344c1863f058e0c3c5a0891d16760d147259078a34746a48d1850705ae38fe222858f1c7d46a678489daa3471ddc399919ba14624744e28db923193c5e0fe8f16a2bf19bc8af519783fa15dc31f8ddaa30742fc7508f089b7701dc6dd4ec38aee3b0a832c35b1c6540360b589c5201a247483291650c76276c8cb85f909a6460c6d75065a0ca05ac1b189b7213e27ba84bc3e70a8141960b5828b212e17e48068b4122ca24744f48f0d20c9463607789b6a12f05ac806918d212e276a8cbc45f13a1425e0b58b410c3617ec84b8fe7116e062c48e500d81de40328c6d00d02d6419c4f75165868224723c0c36b0f01458e2b691649c7b18fc71e430983ae0c227ddc0ad1f753d0e3038f4289eb187427a50cd8c06458a6e3c6071b8d28ce3038a32a17b0a6c85e4f638ada3d8a359c0290d65406e300901a9dd717ec7755037803e40da84bc16b13d1419e1ae90198afa3672806c36302d626da5a0c2fb12392cd62be90968e5715dc2db90670b790d8e59a83630bfa05ac30d828b0c760b1c18789c5123a116c17d90d116821caa7aac9a50962273a59ac3630bfa05ac30d828b0c760b1c4e2830f123a116c24982fb21a21d943ab84bf1669398e51b84b114010d8e0b583630eff274425984b10eb327bc88589a688e30d6c8c6436382d60d8c22d89c486c70d8c2fe816b0c360a2c31d89c5092611c21b1c16b05160d8c2fe861b0c7627bc72489da86c717f430d82c722162714187891d09260d8a246c02b004e1232335c6690cd517164668261113114be25989ee88e3276c23889a686c70bec80c42d793b6143c4f442af84e242020b5ce6302d617ec2e285f70a5e0b5c3c382af211e1954456899d0cca27542c1909b07ce271a0b5c77f0eb20b5c3c183650c360a2c17a857506c6134c0b590cd13950d8e4e3836310e11dfe16b87590a5e0bd42ba80ef114e26b480689b08eb314bc16b87830db61e1c7588785055e0d9430d828b0eb21dfc7aa816b232e46662ba86650cad1d66306863b1b3a15d47aa8759232f22c47f689169eab)))) (q (q (ReplayFast.packedGroup 6 0x1e0c7118f4502463874333834d1e823c4c769914a87e307b430789ce852307b410486150c1e396432d858b13c221e44778f61221e25420bdc1ed2176082400083830c1e279c1f881ed0412000430a860f08a205ec32f8e590cb60d842c5846b09623de4148446b8c1e1b448878a5a82f70fc416381ed0576000410490bb0c1e0a942fb85d90f0e1e143c18eb10e7e388c0bd846b07ee12c452d91851cc511ae2fb82a52176082400082bb03da0fc416387850f0e3ac439f87831c4605ec228860f0bb21bf450a918514010a4637e88f282f71ccc30a863709a6142c3af853b0c5644b4235846f0a6215b474684e702f6063435486b105221b9406984af09710fc6000873d096207b410480010c1e259444683f1146d1cf685d820900020e0c0f6860f0e7a223c4a683f114951cf600081ed0412183c39e888112ae0fc4500473d88a21bf622785770c2217742ed907921ee0fb472881fd21f204548d0445183da0aec307898087073e3c8c041ed8412000485d85f703da08ee2b486150a1639643c387850f063ac4399866d225a3c220f6c451046242ec10486150706197c3c1866d1b5e0cf42fb80010ad23ce43c38eb10f0a1ccc89685071f1e12dc0f68eff0576177c2ec89c912ee272c4cd837d0b1a3acc274823b0665114600082090c2a0e0c77f89c92176082430a865f0f0619b46d7833d0bee00042b48f390f0e3ac43c28733225a141c7c784b71dfe0aec2ef85d912ee272c473899b0b1a3acc27482411dbd0e0e0f680010412185477f886f06930dc44a4423786e60dbc43041ed83da000410486151dfe42ec2b485f7046e3ce432f87870f0a3ac4399912d0a16272211bc1ed0002082430a8eff06c2272472c873d0f0907b600082090c2a3bfc85d85690576134c2fb85d903da0d8479c865f096e3e3c3c387831d621af43368daf067a272c4cd83490aee113c228858b115607bc3a2823707ca40220f6c0010412185477f82bb03da1e1432d858b069325dc88788e683db17642ef80010412185477f90bb0ad20aec2fb87290e660d2486283830b82196c19e87870f061af433690cd1e123e3c472886f06e625dc4e5899b1e0e0ccc2c68577089e3f440f6855b046e02248ce851f04f50e0e2c588e48577082430a90bb0bee177c0b582bb070615a46d78ebd20c61ddc3b885870e66367c32f836106d6214442f90c510e50e0e15d820902d6183c1c188630f0225921c1c60f041200041c187110632185437e837b0e82148c1d58eef13851d06307820900020e0c39990bb0e82142c6dc89c28e83183c4f0473d8e661cf410490bb0bbe17643af91011dc91bf637e860f0412185415d88790dc2273a37ec60f0412000415d83830e6618541a488890b0e082430a860f0bee177c3c086d1218a296a368c58b11fd0e0e1c187851ee51b1e248843109a10c6e086816f1c8a0c1215dc2090002185415d831b1dfe10061a188aa8637183c18d838386d621e218dc5f7054a183c85d820900020aec1c1816b0c2a176443c88b512a207c418d84010e5e371c36389a5071e198e2bb8e50880338d46cf8e070a6e273c094845d095d0c6e30a85070a1627842c68eb31f7e068c4778f5b0cc61e1c12f820b1d6213a47a189a48577082400090bb0c1e0a942fb82bb06360e0e0b5861510f21fbc3f889e706d615047ef90b51436125c24c86d08693379c104431b8576081c19e80010c1e0a941a486e30d0a0c6c8568f548637183c43c836b040e0c6418d89a5089e44fc045837b1af624f45e6431b8412185485d860f063623bc8ba89ce86370e5c2b585790bba176c857827103ea0f947de822b030e01dc37e8f4285770cf410480010c2a42ec2fb85691dfe0aec18d8f390cbe12dc3c38eb10002082430a8eff217615a42fb91aa86370dac43742bb8002082485d82bb06360dac43a912323010aee00082090c2a3bfc85d85690bee3ce432f8f8f1395000610486152176184415285f7080246c415d9193219221ac4d8836b0b06185432f87871d6215a479c816b09a615047ef90b5143642e47f2811103a602ec1e4800107061d02864c5f70c2242ec10484010576432475891b10ad2185419e88a710d611441b589970cbe382c4d550c98c2a1e1c86451b18576082420090bb0c2a18441a191939b5e1dc46cf90c98cbe0dac43542bb857646c26fece0b1ec11b460e980bb00710aee308860f136a184415d86d110d50aee10490bb0ad218442fb834d23260aec3c387830cda36bc3e889ab096a265c2bf88a71bfa47044d88583219147060fe8611132e46ce2ee85db20f137f63088209217615a42fb88e30b1643244d885771bf9464e308886a8577082430a86111cb2197c7ab8f6106c20aea7c8c36106e63de44714ed79c7e450c7628fa1018a09fa368c2090c2a42ec30885f70ad23c2479c877106c20dcc1b88d9f1cb20aee47186110bbe3b7c4a282bb135d150630a91811f223d221c1d193060a0e0c76b86d08803184430789b4841327b48e58209080246cc8e086110bba176c4d988b320f221dc4e684b30a820dac1b9836112fe3de447645418a8223b43b781fd12fd15062c58e070a33187c4e04401a15a082630889b304121de48d990cd134508264d191cb04123ac485d8dc70a0e47042c784491166420413891c4841346cc75890bb1e86371c0e88397096e) (q (ReplayFast.packedGroup 6 0x276a2dccb251616083454841cf839e074c5804393948e00e42dc8a4909060e4a2dcca4d030e291c01c84d9072642840f286fd07c217bc2ee89db13de42fc39487771e1212144c543938a9a151426d8b3f0b7216ec59384e908aa074c1d18cc90992276c3fb87f5134e2d7c57d8b770726043c3664cc98a9a15142dc84cf0b7533060e980b704dd2f3658984ef165d292e2ab8545044e247452588b6960b10341d14a5b89ba078473a819a949b45842e94a2788fe289a525c3451609291e4ed84d913c6142c4f64a2da0ee0ce22e9c5e30be2136426e82f10eb6174a50ac13f026601d24b2c5570a8a08a413882771c491cb6586820d1525125e06a80631c2d0e5600f81cf1d2d0c6e05b831a85af15142ee8650807300e417c89e909b2137450a83950616148416b89ed142e066c5868a17116e13644f1861713b617ec2c08561142a3f8c105835b16990e564f48039072a285c16b4395923a0b9450a89db09b222dc0c5852116190c9626c8520807313642908038860b077c71242c189b2013c0268524807327a416089e900720e5416385ef09b2177425f89db12ca2cfc5868b77145a2c9c5bd8325136e12141c78111039e007c2b089e30fee22dc4f6858104ce062c8828305079237ca192c111039e25942b0860708de278c45b89ed09c6185c133818b092e1cbc81b872d064928b612f84d913d212fc4ed89650bde17745bd89e313da160430b8a2d21c6466c4db4a2787b241a250ac4d912ca276a501c8f104c222da500c13b01ce051403a49658a1e1424537403989ba00e40cf8395942e27a416bc667058313644ed89e30a1245ea01cc4dd007207840cd8a170cce0b5a115c0c10502178c2f8824504860bba01cc2c1054a27a416385570a8a137426d80e501de0e540cd822b1c6e04fc04183a7003600e40188b1a872b17c407780e512ca0a944f482c70bc6015402381c303b241a41778a01007313644ed89e30fee1fd44db8509167e2c9c57d8b5f021a02dc1ca80389403385c099813f00ea028c1bd422189ba0884876499395f6289c572498b8efe26da4b2c34d12ca0b5e5bf82d713d925962a285dd0cb2199a4b0c54d0aaa17c42a28ddc92af0f7c37e40c9819243aa49ecf9f0eed23ee6608cc9041a2e7a479c8e704c222aa447cf0d0c99222e15c830c9113117c78748738b1e00cc01683ed1ca510762c78549083a16da124c24900dd1a2602d868890c703140658fd090c315f432c462388be188a413c3ed088610ba3e3c34303e20da43e2c58b0cb91e2e30f878a86a715f41a981f91f0e19623afc4b51d3d0ca622f878b1eba0ca43c185391c0d1d561e883b68e83187c703473d8b92191a29ec45b0c3e14f2338c33d067e41ca193c671064d1bf626c85268dcb15bc25a911e8da343347508f428cbb197436885c91f591b4670385c30cb91aee1b2901e8d63158c323466b8ad61804308c4b50c99183e0f2819a8a770a7c100833a8a6f31f40a78c2a89e7307c0a78c6a89cf367c71a845f232a403a256c61f0b8112ae22f861f1e0512a61b68d16893319bc7b844739e2212aa236c21512a51146287850b13b90fc66138c77029e33621c8c94d06c625f2164c0291bad0a462bb8410841304a47a385d5095107fe22f8129095d01061a187551cbe36ba000c611000201044db417b868622da0bcc5792131010600083f12176010414884e6808311441c882090eee1ccc6dc846d041205e430d85cd05920e443bb87331b721dc471a804103fe161429b817b095a00044458a4712c223ec094910f131505ee0008a38808308240bc85cd07221ddc3998db90e1a1de43a18eb1000242ec2fb81ff08e6209c2b4859f0b3a02ec85f81cd09c60e5400f817b008111ce24c847283ff00042598a3882f342ec2b483910bee1de475884e3072a42fc00f82090eee1ccc6dc874302f60004896862b0c5a12640bc853b03fe384c2ce80bb08721c0c413867683ff000410481ff09e514ee10487770e660e446dc845108d913ce22883910bee0b2410487770e6618b417c8db9000211b44b085850002177c52388fb22c24432236c00114990b261c882090eee1ccc6dc845100020b242c08a4c859317dc31a90bb04121ddc39983910ef23ac42b48617225a138c315846d1c92126477283951b721d0c39f8451000213cc164853b0b3a293229dc2090c2e0e443bc873f09e61ddc39985f721763ac47728179217e000415290370176384c526445188a214ec1c88001041242ec5048f090ef21ddc75887331b8e36e4501453b8002274422291b30ab615dc1c890bb0bee11442b482910ef23ac486b84e28a23269c0bdc17b1b8d139e00089d087231144000861109ce26dc4e884b307222712273d0bb0412142c00089e289731864777446b8182090c8a6445180020fc630789ee8723000410490bb0bb23c243bb87331b72461416b41ed8c2a07b215dc36906de2502148c4b31e1107b635d8f4882f73a8486641798a22073c85f40d39c6a3c02030d0b91de1000622883f10002034c3c18e230c1e07b403087390dfa2692069c29108a1018600083f108ba05ec0f682bb0412185485d860f0bee11ac3e387c5132646042b085830a1e15048918fe90f0e1e143c184991d621d0c3998e231fca13947a284a70722073c0bc806101a619aa235c29100020fc40bd81ed0c1e) (ReplayFast.packedGroup 6 0x3565bb8b5515be035456440e389b224c43f5880a81330264263822a81ab03440ab8838817b034441c40998456026408b8a9709b606a41ed83a3207200b42aa854509ba289c57b81ab15ea105c1e480bd00c6006c06a80e301d22acc72784830216070c0f581df03d22b845748ae315ca007c166817701761aca0d5c4db0352289c57b83db07460fdc26c84970b62108c6e781ad14fa14945798ae915ca183c0e1802b077e044433c41a9884a2bec1108ae103a2007c016854d0aae151426c84dd15ea0f2c5138af703522b944c985bb12c202ec0d5908d1566035470b80630b7208a446282b903ba3a7215cc54509b6262c1e78085074506ae05d802d0e062be40d584411c2e0ff40318a7c8357136c22083f701ce0e9a0d4ca2715ee2bd457d802d09b2137426d8e3715c606a405a8a7d00c6006c06a8ab303562ba42e98629059a259c215898a835700b426d84dd15ea06a405a8a7d00c6006c06a8ab3144e2bdc71b80c109b2079c6f283cf15e6262c24389bc835308845708e3715c605dc0608a2715ee2b4457d8af50796074400f802d09ba136c0d48a7d00c6006c06a8ab302161acc16382cd15d2046c18a41a995c600a45668a2715ee2bec57a83cb15c2074400f84db00ba0ae43398e471d061c5c0d48ae920b60e9c234849c83532bec1e58ae103a22b8c014801f057219d435b807702ee155c0f38de5079e2bcc4c581ab035228541638231111640a413d42b9959a01745718a2715ee04440858ae91566079c6f283cf131628541fb839f1bea0a9415c821d04222baa50ac4d915f20ff44cf4a0788d20e9a4b0cae915f618a44b042219ba62ba457d842509ba289c5688af70c5225847c68221028d25862a68545132616ec4f2467981663162115c09904562bf2307c4dd040e183c2dc422b8982045c115867909b60f6c4b083a28cf30f6c50a422b822e2a845568a15085601545038a430a8a15342db867913ca2dac5b98b7916fe28f42cd848716522b2c1158f84901713644058930940f15542a284db01de281c1d34a158aaa151426d8a149543109455642e58a9a151426c852105ca16f250ac3a3140f04fc20b49578ac2441204cc1170132281c4ab8af2940f045c5508117011e281a04cc117142a2afc04c4a07827e281a55fc4c50aaa0eac2a6808f085d2a8626d83d70746125c540c54521ed0c161188233060a2a024b0c4d920f51ad62a68555085d06b626c86b48133136426d8af507ae125c1d18a7d07ee007402d80a900f61a0c33f8e8b013208c40d6830515c608cc57286b58b6a38320d6cafb035a289c57b42e185c225820d6c3c10d6a00948418ae91ba62b840e8908d1566035408182dd058e0b8457781ad15c52a265ba8487158d28562aa83ab0a9a023c218842e940f15542a284db082e0e9c1d1804901ce28524abc4d901ed125e26d83d71609045e08b84bf16c1045e08b84c316c1045e5ad8de715e22d745ac83c90172125c56b8ad102722a845448117223a08d224bcde715e215142aa84110bba17bc2428b5d0aae17c40918abf028a255c19c8497140e22344428883896a220a446c4b1096e2232503ca0710fe12cc43e4abf9bce2bc45ad810f16ba2a2408b87bb1c92458455f4a07940e26140948880892f39240a58abf154200bc24b4e81816203f2731c04700921bf2729c02d1e6d39260a4814f15ae2b445504e4581aa385a568c02d15a11d5626c84db0ea938de0ed82431c491fae28787ea9c270914774411f823e3952703c3fd00fd37ce05c81669bcf131c5b04ddd84f60d441bb4dd7842206326bdc9c7031622aa5a6cb3f161a0aac5a64a9d815602dc54e4d178a1614244f24cc9859e2aea5afc4d909ba076c0df42eb85d62ba2568c4dd09b601ac06b801a9583136426e81df037d2ade55b8ac909de2b0255ecad115620b3456942eb85d62b8a526cabd059a2cb2501ca0313d1292e26d910b149303bc1d349e393c62d8a4c5c98b15e5291e52383cd07962db2523cf3d16ed28b61e083bf16ed278e5b884ef1629262e57184ef15f5222e08d888a92cb28046fa496189b2137481749578a8a177432c403980721fde23689ec8f5b155c2f88a2c8eff15342aa8e808a233d8c8b78fec87270f84172c1e90df9045e54483fd16b1020e572820b15d500e604185450bba194404186650071020e4f784d90726020c0f58a470aaa17bc2a285dd0a4e255c31183e1090a10442884083822e0e4c0418a4705720b9458689db123a062c45b87f912c1045e1c980830572051408b4083948e155c2f88b4d01061dfc09c833913de45944c1477f948e0e4c1728b0d169a155c2a2877e8107291c5a683930aae151415e89ef161a020c3bfca93045a084445b40838ff2155c2f884dd09b60a8c19c8983068622dc07280830035188e26c81eb1f2d045e1c98a470072178c2ab85f10a8a0b943d686230452259472a8271022e0dec17b462386be27bc7438b4c80f32a4c564807915bd16e653e8ae5041a2b821c9c393149a1fdc311835701de051445b89b70efe16e2335c1df0379188e48e89ef0c6a276c30084d913c60e4c52687f7067a155c2a2898b0452022c1a889a713060a1c4e8866b138a188c3bb498b923a27bc4ed8a47116e3d8c39487771b691fde2f885dd058a276c52589ee8feb076c71246cd826e3dd2288c9b70a22))) (q (q (ReplayFast.packedGroup 6 0x53c0a4823105822a9c7748ada813b13646e78b78813706b426c81c3039e07340e385251606114c57f40958f4a02541068ab500f22c1a04ac68100fd016e04c8025022e0f6c2a284db0746155420b81ad035640e40778483045211a426c8a8f150629fc08781cd00b629e407b8027151601e61df803880b7045c1ed81ad1506120c53f81cd0132043c0d58229005e016c53b8965060a2a1c105807582de41f4134405b8132043c08b83db035a06ac2118a8b00560efc74b4025a2c2045c01283d720d2039c07680ef09b60e8c24b855709ba01d4047805b033e32645008faa80b7026405584d9022e0f5c07b81a903361e948348469092e08a402d8a93151e29e45458a7f090e074406d405b822e125c11480990156136c1eb83a307ee153426c84dd00b608d4341867f0cee3a2c0e18ded01d200c40df82310036015c04a80cb013a053c0e782db157501d626c8117004a0f5c07b906901ce03b40778469092e026426e807515a204ec03c8eb9033d01d604c8117092e0f5c834846909b203dc0d4822b013601e464c807481370264058801d09b2045c1eb80f70f4a136c1d183f7092e137401680c30036015c02c81c3013508ae53b8a8f14f22a2c568848714f602f60a480bc835702dc0588a828137066c04d41a9945a2d941e68b688337043c0838ac48137391c33986a31d06059c03d8a79029229ea03cc2290f4a2aac5538a9914ee2a5455183cd021e07440588039890e036a012c099022e291c15c819b0072035403c8025154e2a64165822a804b026408b80390a9a1554012810f020e2b1401781aa804b026408b82b9033600e406a8a470a9a15540d480251bda00c40d54025822e0ae40cd809b004a3a5c04c409b803e08a409c8ace80f3026401c80d500f2045c15c819b148e2aac5bb8b0d004a043c00f81a915be08e40b3869d0d423a2c33b80e90462026a11cc14f02a62b248748b548457043c00f822a835708e40d540e395122d9a01cc039022e0ae403c802d0356014c24e84d90476278411d80e300f2045c01681ab09b20b3452c8a2f2386291211dc0e300f2045c01681ab1cb21e1c3c1873f0cda13d4183823b062a0b3452a876914550c5608b802d0a8a136c6d7833d0f5a3a1c07783a701ca021470b423b80f2045c72c87870e7e13d41838eb1057200b40d58053093a038c2a284dd09b608ec18a839f010a006c07288c91466175c49f4315822e01e401681ab09b60b341d3430781c6045c215802d0572066c52380990aaa136c78283a708d203bc0738e1700c608a47668e371bda278c58b80b9021e39ea11dc117057200b40d58053093a2762071c09900f2045c071802d0356014c17c82b90aaa136c16683a71e0a0c1c24e8315007239643c28733047643447728a3e8477161c30b85fd06fe08ec46185710b820cf41a187ad13190dfe30b8eff00710c5626c831514a60dfc530449d94960c5a1bfc45d09663c3c01c431585f213642ee837f062a3fc401c861513923bfc4f0437f8bfa143c7f48038862b13644ee430789b226bc17c89ad0bf635542b685690ac222ec33288b8859b03bc52140e382c6134203cc1170572066c03c80e28573015402381aa8337155426e84db033606747828a4881c7026406a82b9148e045c0718aab153e2a640eb801f1d2e0b2e015802315460f3c0d540e38132035415c8a47022e15542a284db004a06a407182cb059a2b6c56f8acf03ae007c1558e4715aa1c5c0a2849d082e281a166ca4701320ae406a81a90596038c012813b02722d341149018859700945998b3b167e2b4c58181d10272007c3398a851d06417a15cc10f021a2cda071c09901aa291c08b854d0aaa151426d81a901c604e420b83a304730f3c217422b83a23a5a114c01f003a29fa0d4c09902963f0a074c1c31c4a37b2071c02515be2b4c0748acf03ae007c72386d50d460c1c0b382c7029e040c55840d581723c6203cc117005a06ac02a842b013215542a284db15a201e41d384171e0a05140d487ad1bea038c06a8df50bc617c4179837881ab08ac11480d484572b7c5b88ac908f24422114c5e30be20bcc2a285dd0cb21364114894f157a0c54115897b12762964536834109662d2a115cab713c60b2c88442298bc617c417984d901d208a411c822b12ba18a45e6422989b20d8c18a897b0c522c5a06aca4701aa1bbc4d982cd0471035623c80d481c7178c2f884d909ba038a03ccad1022e00b40d58055085602642f185f109b2137426d80ef01ce006c8b0807901c706f40df824f05e101e603184dd00aa067411480e300f21cb459340e38a9a15142dd85e30be20bcc07182b9147a2874285895a81c7038c2f185f105e60b34051837c8453178c2f882f302c60154114847905720b347c482451dc60dfa23ccb771fb22da2166c4d9062a0b2c16682fb12290c565898cc916590b3626c89df05972c5c55b848705962d3a15cc5e30be20bcc4a7823981d208ac3148b2f090e2aea115cb6d220e2b12114c063028e178c2f882f300aa013c2ab82290676251c047822b014608e2071c0e3147a287417d8bcc847323dc80688d48457097c01c862106de293411c4229848a3772110c2211a2e2672110c4d91422284c2878a0a8357151426d90690746021423c41a98be213742ee80ef058a41a402a819a81d32b6c56f862915a5) (ReplayFast.packedGroup 6 0x175c4ab8fe521c602ec3978eb11b3e1dac807862d022201623d2c06111c91d9628788e30d022392030c3e70b06403c030878685770aec468836511a51d8e4d0826111c11d8614982c48eb70784162475786b6245a345c1110dad04ae095868a83b30f9c3af84b5202905f60ec817c8eab01a404641b18362147c8a8472d81ee10ba390c26121a91c5e31c909687df0fbc1c64713803a00845e98bbb0c522f4237ec587201d1bde22b8ef687eb03e41fa8dc48deb463c84246f392e20d0448546f1821600e2167c6f1059e34c41fd8d2a859f0ffc16746f197662ec41fc8bae8ddf0fec5c846d59796083468245d3a146174c3b146b38bda0a8414f81f91e751aae2698609050a1d5a343ce5d02b6054c63145cb8ada172a194c61f06510b2600f82c88d03160c7be405b8ada016a311c5590c450ec605a83b08cff18fc78b40cf86e6033a33cc5fd1e61168630385a08ad715ac86f453f8bf614fa18ec2950639073e1ba81ce834f07140d342c580020b1233bc577233919d6000901a8ce70004775465d86ce3d32311c54b1679183e1b58f2a8baf17ec3b045d38bfe3fd22dcc5ff1ebd16c62fd8fe68aaf1854859453f8c2a42d2299c0210de11496499802485ef21e44328343109d0bbe33686db050e3f6c299832081bb0bdc17780dd218d13d61a78f1289c3324461d814f19e1137664881551875136e0a58bea899304a47ac8e5a893b46047608fe4892f150c2a4842e89072e7c67483fb19cd114e5c683fd1905108e09f84d088331ce43908dc6882b38fc76281e9088a15dc2c783ed22861044062838f004a383c71e827a87bf10b4214855c879f0f0c01080b9021a19ca1d8c3fd042201fa1d7c47f07370474828437f842208721a5c3c30796361a192c1110176036a18ec00106960b1212ac3750b2207f412a431b85e21d6c17943158a3a16da183c7650cda1d7a182cd27176a084467c42eb99ea08445d542cf87fa34a2166c34103e70da40f987c485970d0c32e42c1850a06aa15cd13b0e710ace1cb84b704750a8e6e08d9f06d613da137c5830b3d08ee79782399d4236b2115c5830ac61702114c3e7096a3bc2104c18b2305073e7ba82990372189c3b641ab89a63a3a0cdce5b0a7e08220c8c56f1db905a664b8c0918ad045e7658cee820b0e5c6d640fb806200b42ad855104b903a61e791a481ab23c4067c36b11a5020e0e9831a80f3143c2c185690c2a1d1c3c390631fd23ac4805403b807600f40538025071e15542ab85f10a8a177409f8139028a2b3457c865915d60ce404180cf15ea104405783f9152e01e407380e501aa261418e80e915dd035657580d5068225c206ac9210966247a067c03b027e00f42618afc810700ec09c803d027e17c42ab8145067215142ee865915f2009457280ad01762a5c57a80790846039c072808308de2bdc2648afc81072bac2ab8545019e089c5708083113622ec1a088a2819f178c2f884d91ba637bc24182f305d6262c4ac407989ba136c729403b80f200ec25e80b5007a2bd42668b72807701e401e80cf01aa2a0407d803b098a2aca07dc4c515ed00fe2aa8545083100ee05980a9007a00ec01f802509b2131454b8ae515e606ac71b8381090e262c1d889ff14761bcc1cb8713093503560678079016a00941c785550a8a10545618b6316da121c5b68025071e17bc2ee8b6f090a0ffc23789f0819f01e405480b50eaa10ac552407980f22a2c01e8a7d098a10ac54680af14ed01e653c803d14fa01e424380ce80f300941c08079151a00f453e803b004a2a4408280cf89822a3a03cc03d098a29f201ec03d016202ac53b8425143d00f601e80d5005a018c1518079017200f45618ad90292033c346869d02d103a6031819a819f02e401e811701aa00b40318e17019e38dc58a803b014e03ec16780e8807b109426e81171f1a02ac54c8421007a00bc55181ab155600fc053844703222a6c0ed811300ad0646012838109c20ebc37a86ab0dd606441cd82a508d237d201ec0ab1546111c0558a95004a045c0d58aab09c2029c26c803d154e121c51d881d09de2a6c5af81db1bca174a01ec0ab152a00942708117007a029c26c81cf15360ebc27786f7106a1adc7398fb1153d073e0188b5f1ce6174a0d6c62105160ca20d5c3df0359045e05b8a9d017210945904025822e289c01241a98782391a0cdc245014903a6052824516a1026e26e8b1b1f1a37b204cc0c11c25025626c850f0a1a20d203cc02f1c89016e30482b280b30f2421c8e790935009608b802507b6016424b82b90df9016601284db022e40e4077848301ce03b41ed83a3013215542a28417045206b40d5805b012a2c8c580810f00b22b0403c81c51621016608b862300b101e61ed81ad1646136c81c846909b22b0407f8b11157200a407b8079163d016608b83db0a8a136c1d18555082e06b404c81ab2072039c1fb84dd1f8a006c02c868100f5025602d8099004a045c1ed854509b60e8c2aa8417035a06ac81c80ef0906039c1fb80ed09ba026c04a802f0036016403d86870d8a120c19280e90b62083458740e9864a1664137409d8b32148204ac117004a0f6c26d83a3207203b407784830a8a155420b809b00b602640d681ab04520fdc23484d9033603dc04a8ac51612083403f86871d061b1434f809d166e33046f582690b32)) (q (ReplayFast.packedGroup 6 0x31c3aa4abd92220d14455477589a615843ba4abb8af238aa55cc5490aa216f2551c58f088a2a8c7624ab78fee25dc4a4816b13992ad60ea81cd038e33ca559c58d07ba471a172c54d0a8a0b942db4391872226c2558c1211ca929866208bf3029e324a193c57103e20c9a1e0c3c114c12ab65568151029e30b2556cc7f02a62faa1e0c3c102a2052465b43c1989a053463f434b86960f021eec3e107ba16fa555c025078e0eec5b44aa792fa40344a641af835e0bb2552c9b113aa0e5c4d04aa3a0ea10ba550c7830cc12a7e6ff8db6953b06dc00d427584e609d402b4a9b84ee39d254cc36b13012a5e2bb9156952b39644e44a938ad222b2547ceb11b591dce2b18772847b08f4123855c94ff29fc6068c5b02aa326a53fca7f17f6053c6244a7f829605245f34a7b9b0232440ad8c3a8d6717c435940dd8be603722bfc3570afd1d9605a8e0683b7076c53d41ad86ca06b22e7c5690b9d1c862b38720849701b412543d787ae1d920c7c1c5031d19d630b867480f317fc03c488f8c0a223a1b3c55b1ccd035661d8cf1029632fa067c0d5019e0d9c4c1402b805629fa546c5f90d6102b60568c10951702ac05b8c1a8e9b1d34272424b84963782544c38f004a0944126840a91933824708826e8907232424149f1977e0ff41ff8d4c919327c446448c59ffa0df2396c8c50e5929b64ce8509133d289e2b0856711591cb61f68fc90e5a106a061c0c31dd1282e47384b511dd264e05980b51a6525664ac899293e30ff41fc8b9a8a6f14dc66f438781d20e1c21749e3984a053c63a4965815602c45c4496193c633aa4adc3ed2109256605b895a887b10f44b2488d88e22cd44ac80f0910b282c442814b12c122165fe814917d1137626e8cbe84b309646508c6302ae338a12cc259197205446274259829a0962124c42904911eb63d68f551369220e6058a27029605245f2487d90fe2214441887c910327c45368c01029e313a43fc88d10fe2234259888094db052c0a48bee9417317460781551939136e5058ca481e729b407984db1d8d2a1e630815b18212a1665e814919112a0e1f6857b082d2a06484890d120e0d8c48c4a7f804e321a53ec5450aaa10424dec6190c2e26f253dc241050129e652c842e80a301540284a77809201142514a71809e012c251405180a2128a536c0f318990f061e08d9694c331846708157193d060e0ed818294b3152479446338a8645aa318c6310b8618ca525ca4b116529562b085fb200a3d22529c05911d129361b58eaa9497227480688a09317262c4594a49a08641040984a47868a2292522c3f3085d28f64838a3b868a2272519c54914e10e3600d8e2d07190f061e383c11b09103e8d7840f14c128be0088a2e940328045194935a10e033240dc81b126a275a014c029004e3142500c0b7140128ce50080bb01662e7249bc01321e90d2e1de834a82d324dc0b44a2f802a04c240dc50f103528b60ab8c94945702e4013810720ba4162513cbf9029e311a50ec0b907963a5a39ec027143910f605b843c82d305a439e8bf102b630fa4b2c965087901d605b807492cb02ec4b24a1f80260eda50ec02b0052319250acc2102a22f7a509cccb183a053c6344a0b99960524634407180e204c2343c687185e338c0a78c8093bf02e44ef4a07a082023249bc73d126e054c0a88bda9403280405880b9176128065cb80b5198d264e4c98c0301522e5a4ffc9ff140202d40578b8094032e740548c0e93ff02c405c80ab170d27c66508c1302aa318a4f1cc35029e322a4efc0ab186910f67cd843d1831264e05880ab170516960b8817300ad168e2d2852d0b450aee15d87f6931b111c00381308b9f36bc30085ce9317098447649858f4e09843d0496798ee32bc0aa8c2692cb02b46074961829e312a4aec20f00fd256e05680b317012566007808c8de3009c3784257829231ba0d4c02b035101c6038825692af255c4ac81d5038e34624acc9571a1e072c69049578392075c0e98d10927f346c0e38d22872b04341ca43f58c3e0fd2169c2ff05a6042c317493b980e32540aa8c54926f311464b814f17ed1cf639e8159029a055c5ee473d82d2052c0a48be28dab1b5439e8bd907f22f5239ec3fb07fa364236acd8d17ae0ffc6cc4305860a2ea436a4321868607c42b8873d064113261f384c89267000426c86271fdd06b609481ac926324c4259845d0ed23d443c187710cc238d47b7493188ba12cc787837106d60dcc8e18f510ee238d470c812311da253c7ba89748f8f12cc8928dfb1d9d0b2e0f882ca833315c43e3417f82fe0662490c5df0be6121216fc38105bd247e0878e8891ab000478e41bf83be06120c1c183037d03ce0798ec70292053c5ff48c999ca0ffc5ce48c587da164c21748c3805e00c417648bb8062077c02b444b83e23f82223c44b088e015a305c6070c1624da45cc021003e00745d342d18c420b42451c001052a0d3c836489b83a63a5a41cc5f5090a0e3c01248358a123d8a17cc5fb0e521ccc272862d030e0be4162453d8c160a1c29e480b892e16f23f5d12110851f1614381aa8f5b1eb44d584b5132d1eb625984b713351e9610582ab113103de31380f683c7079c0f182248ecb10341d045d786723f4c2f882a11e750bbe1a082ee80b323c428785fb0c2a160c473876508d21e9447090db071e) (ReplayFast.packedGroup 6 0x17bc7318033006200bc012838f0bc615340298837007e026c01d8939012a11bc58b87ea80772aac01d802500422ddc5648ad516d1038e7318033006200bc26c8b7b16322d9c07184ee84431dfc01e4083806600bc73185e90bde202423c803109b2201440082e109262c5a029c5e90bde210201ec03d05ae130c01e82d7097e00941c78a7d007a13642ee8a550a42151432c85e90bde014c0418b7716e211bc1fc8996810717a42f78025071e29f449c822108de020a029c025071e29f426c852116de2dec11083fb028a2a4201ec053097a00f2189c22122f500f60298dcd07260c4c012838f14fa014c2a68545007a2bec57a83f9044212fc2db4113a24e0e6201ec03d07260c4c0128053097e0f8c2348b330a9a15142db8025071e378c53e84d916fe2dcc536811287c70e4c2a6854500a612fc2db8313004a0e3c53e840f22f5044e01284d907f2044c5068a110e06345c3738fcb16d10e4e029854d09b214842a2839320ad0c4e02984bf16f9014e56684c300a50b8626c884882270fe4220408387f22db2029c0530bd217bc208405389e2112457c8b75021e00941e284f10b322dbc041831300a6044c8608ac6822700f4215843f15521c240a786a681072be45ba810f004a0f1401e8acd09e217a42f78021071e15342a28b670a4a044c0818df5058e0a940418b7b0b760f8c13a8a5b0fea2c2c7258b18810700f426c8ed1164a020c59d8b3d1ba60b845a58b0b1632082c1644525807a2b1c07180fd15ba2b4435a44f1959a130c57284d90a4217a42f78025071e29f46f185250756103c57d8b7716e200f423783f913f627cc4fa89f70ff627e42fc86170b0213c439d873f0e621dac85f839522311496012838f14fa2b9426c85210bd217bc59b840f89b2103c49c8525096e12cc5024b37804a0e3c6f18afb16ee2dc45b4803d08de0fe41c083990dd61c0459b4ae589b214845bd84d908a12b3626889d3089e17a42f78acc93a717a42f7802516fa2b944e94841805e00cc731880908f220dc04a8525107520de7318033005e136441088371082345c23c4b3d83d63e2a4e9d17b1273136449c84d913a52cce1fc8b7295cb11bc5bc4ad588de1bc2566c7ad16f9202601287fd10120e5c40e45558f821ed41a087f2882300941c785550a8a10443d6476f914e1dbc4b946f583ca0b122cbc5970de9088e111900289df13bc40f4a8b957246822dec4290b1e109483a85bc82fb05f4176493f8ae22b322f8c5f1127d217e42e887705f6217a530ca61151630140aa8c529517052c0a48bde837b0bb481681bc93c7278c66b4a2d95162b545168c54910703cc44183f9110913ce2798ccc95c7310c0a78bf495ab05440a68c429517336c63c8149196129e65728ae315aa334a319c63314f1072e12683de8353072c0d4457b8af643da50bc77b0fed262e599890a84d70f2413548fb93d6246c17d8950815325940548ba08fd3152c75d41d183ae074467d44f989f219aa08bc8fb022e22b21e6c98b13c902b654580ac878f285c1e68d95078e3622389c7130fd12cde21c8a178792285a572c10f15c9285e1e183cb1b1d0f361e283cd1b15076e84a81db03090dbe1b788b68abb285c2ae494192fe0bec4a04b3393460bec4a14a598792036a2aec1f90afa18cc52c855c9187011c022831711852c7e58f89ee8e4718dc2c581ef0e452cbe1de8e7691e723cc4e5474d8ac21d32257c45f095d2cb64d0918113450dbe44e836f11212ca613088e28e3b117c38e4b2789aa162438b4b239396271c50d89cc964324444a482fb13991dee30f877a8c4b18941604a9d8c4e44ac81d83b515392c7e477836f12a12c6e2278577082d2c562b788a48ef718843bd4a6391d6294e52988ec94ab15d4332865092bf143c52a440f881e298a1b1c99706c6250a1d9c51d07651dee30a895e89af18547bf41b58b2a06d428242a98e6617fc2b0850f055206aa230c4d708c23a32325c66f0ef6192a0c8c6050321118e2318f209627143c7b14329850e0ca22f7c5e30bdd2c466d78e710c8d0ece1d9912a8c9317e47738648956707f48c34707956616f228dc3cb0a361c1c2204b0f8b2209c48654b0d84020a7c0c24b098a9215442db483987e60e3220ec41d234117c60e481d31a2502a64b280a918250c3607680ef0619114640d89d508a227922f7c5dd0be217bc41c4b07938625d41a0890e957f2afc4da4b05909e21e41a2885c83c7078c11282bd062d2bce5798c049607017402f8b88960315d432b48bb87b622ea57fcd7322aa34da57ec36b12e108f611e837a95ef152c2a985ba95e7324c0ac8cce95e3052c0a48be095df10b406085ad0491219642e887906822192575ce2d1e42006a556c7850e661e1c758850f0ce617cc8004a878a1e19ca396caad150e4502209c4130e592ba61d483a700aa40d2572c10b0222314a571c10d020e31c2570cd9b1922121c6c94adf8bc217b41784adb821e041c6464ad98bca121256bc29b05e52b560848c5e95a7180c3008605124d2b3e0a78c22952715c454948dd810e0332433ce9111ba219a566c5f91ec923761b988dc959718547ee862c958b17ec31644af8b0636fc2574ac389a618ec14390e11b592b064d388b7136e46b448e47c58c761f1255fc8a7068625ca10fc44520f2450c2a9821f219504ae068812a8eab))))) (q (q (q (ReplayFast.packedGroup 6 0xf4406381391bca329469182fd20651036665810709b634dc6998df30d3e3a0c2068ca50e0a307482f85528e0b1eec26d81071a6e37cc3518705017210e41fe855382722ed2206cccb09b6041c69b8d331be61a8c38280b90ec62ed42068553183a1eec73e8fa3085236c443e843908fe0fe469645538172136c0838df30d3a3a2c232440d9996136c0838d331be61a8c382869d1d1602e41fb843908ca1eec60e40b181622ed42068139194a108469783bf090e02f4234913880070f1423780028163043c26d80b102ce1a747458425012e307226dc16322c2284c2128d330f761d242a98d3709b605bc5da86a307fa1c1421c447d803211f226dd16102c604e426d47bb877a10ac6974749817210946994553820e0b7e8b08c68850330ec6188c3507860b7a123cacf18e5032e2a9855106a21eec8158f051c72091c1a881f90e92078406585a905011fd6150812d1dc51eee0fc835101163eaa363ce991231115e3c387850e861ccc2ce86c70c550e2622b8388865b03cc196906a8ad726dc2b589d08f170cec09b8ffa8eff201c40a8833083220fa3bec7e30fba1f4420c87ca84470314111476387fa1eea3abcee31b4e36a23aac86111591b86094845d1eb914f64cc86e10eae15d433286531602242c19e835512e21d5429e475793421b844cc89a309261d5a370c99720ce229437089a3213e26843be91350ec621a44ce86a71fbd1df64cb909f134203bc48589a320ce22944b88f0b0eab2bf443446e19332187c4d189430dc2265c249875513421d5e2a0899c8eab268c4a1900d12e21c261aa91988dc3268c806897106aa18348338d9d114a157c2ba899d13422cb4556877d12151b268958033153919f646283368ca31854300ca8702d90a8e1b5834105460bbc3b887831b65127614b8708873b15c43234239897e08e2190c627207508e6306865506aa39a478d909f064208e44b8897712f225fc4ba8061130508e684f860d1e3639a432a8355064219442af90650c760e744f688b31232268c4e089cd13ae160c0f8828707ce187c22f84d304710e7684f860d1e3639a432a8355064241941ce890f123a242c488806112250e7684f860d1e3619541aa8321067a0e744e389db0c2a160c3708870873b427c3068f1b1cd219541aa8321073a229445588b700c222a21ced09f0c1a3c6c32a83550642143c143833d00b50c8632a833d13ca1d5c4be8faf1162272c4df82870bfe18ec269818b08be186433d86c88473182433e4041808239a447780411dae0c82020c755093a198c1ce838f10e60fb458d909f0b1e15dc02088d311d223bc31f852500d2080400d80e5119a08e46da449d9c7623bc02090db071e1cdc46c88df11ae127446d43218eaa15c447888e911d623942c1861f0c0217041a280ef11990c7e6da8ea116250106020831f0efe0c8418f82070632110c541909d067a09f41bd878b10b6240450180cf025204f4651478b90a21e04473477f863223fc42c89050252219c3bf83230f1623e23bfc33f01de233a190c041213e23ba18fc041215a224c4268897112a376c3c040418642010418f8755a15a224218fc63b06861e0442b885309a618046d7845f0c3e1dc433d8d9f09ce0c7c16b40418632216c4818129215a225c06780408e9704a43c543219202215447a861f06d6197c3c186db0cda0c8485688928a97110c2a590f71ca2022408a8622880317e480942e1880225da16bc2e105ad1d1e2b88b1482f705ec4c1473b8d9e186a2b5c9a70ad6276a398c0011be1085e26b88e68137026c10b4709832a0b121b4c36911cd1bc65988a1d15cd1ad61b988e68d670dac7b9461b8c363db233fc67f0e711a9e1b988e08cff19bc3c491be86c725c41b189a28cb33d6c0f783108c2f23ac789894c8beb03e44a84521a2a61d2a0e5cab30a41001e00381ca8bdf001c897423d800e08f22f4c00715dd087e003821e8bc7001c55145dd800e1d522ebc0071575092600382488817001c20543df800e0f7a2e1c0070cfd16f600391b88b77001c77e40df800e037a2c0c0071e75154e0038e0e80e7001c039454d800e3f1a2a2c007215d1496003907880d3001c03442d9800e0b6215bc007056d1486003902489e3001c7ca406f800e01ba277c0070be913661b68952899f15c439144cd8176434a265d17f1371113e003858f0a96156c22744798a96154c2db42af8b220aba11bc23711cd113e2de842e88230dc480f440f82a631b21fdc9eb12a240344c042cb859621aa1f1c57903f200f2170c65f1eae3dcc17042d785ae197a1c9c6050c02244a189cfbf12f50b961b8895085c3187c47b42d78c2a187c44342d38c2a24f2165c877092621b2110c37111a1038e1b5897280a70f0c02940dd8c122b0a04dc5790d6502562f280dc810712d470587470b860f9c2e6915f094d00fe30d82d2807b18fc2eb403b877e1bc2012c5710595001e00380250a9a151401e803f007600fc01e80070bd215142ee85ef028219643d6405387f602d48248e85088100fe00384c716f900f60038025071e29f426784cb089e274a01dc4cd099600ec2db8b33062500ee26c8521000e133426583e105c9001e110803d097a398c019802f004a17a42ee85ef01c600ec2278083101211e400384b7072e295441e40078012001c40788130a16203201dc0e30bd2) (q (ReplayFast.packedGroup 6 0xb402180330062011c59a80ae8217180c30287d101de1ed207dc043006600c40168047015f0a0c00185971309008e00281250466008c0578045008600cc016802f008e01248d080fb021620cc3cd84b514f5042e114878e815f21cc3e54023824a16640028033001a00b40178049001632046be8d79077a008c07780af07ee096c1d08d76804704940028d7d0b32008a057c0af08761bfc3808e8b1d06119411a8cb902722f3a011c0331af200b400580af006234740178c81004600340248c991a0e007c0e281131aee0e8c1d283f7165e042c23f8d7e822700cc6bc83bd005a002c05783811bb211a412d81130875096e1fc8d808467001402280090fe6096c2ba865301e108a61b987a6824f07bc5934125824a001409383991095049e0168033083a141c43987f304b61dfa092c005005a002c1b08045008600cc01780470b1e468440583e50ab60494093884710623dcc3c18e230f322094810812302aa04a43e48ee121220c5c47d8c76824f0d84439858f024e21cc1b08f730f96382c3ee4127905e20147058e590cbe184c3f54125805a00cc20e850710e6096c3be4005824a00143f386650fe50496023837f09d61fe402485990a52001472c87871d621e1430e8637098e0114019802d092e049441788230f2e211c22f82f512320c5c41d85610a1206ac304917307750496023837f09d61fe402485990a52001472c87850e661e1c3a1873f0b0e131c25f875d2236143409386970b4614c42b28561103a0ef40178db9024a02bc21c87010e4e12ec7788cef191e053c3c94127806600c4016825f0b2e1f5c6dc812504661ebc3d4906713090496016802f17da121c61b40058c8228c41bf87f91cb20014410881910e6382c3fe400586fe1fe42c3800504521f72002c37f0ff200141f28e590f0619b4019802d234220b44018769215a20443d18db501de1ee2002c37f0ff239643c18e230f0a187431b84d5098e00cc01683cd079e200c40291a10bf2156c3ff878d004600b4017845f2042048c18681270252049444283ad086e1c0c3e18f4f000a0a2477087b6879f00cc0168873215a256c3d184cf0f550f363ca88730f210eee016802f13c50e664398833077620a21bfc39906fd0eee74c88068733199425f803300620e648c4858d0a0e14142ec85e5001a012443983a3090a1df21ccc843108a21cc2fc882b103e39bc400437f806600c402380490fca164c2958502861b00cc016802f14fd0bde8c5814685931854803816c857b09f4501800285031ccc31840c7818e0232117c0ef12e50876487894705f627020e5c58b0e810726487891b1f4a42b436386f2834f18f43318525088a0454227418d9cca12d432540b7821a02dc44d4177a13a0e8a0b2c9d712260bec4a540d983a6075c2cf40d1879a000a05ec35520d902c61f384ae80fb036478f4039a09e134201ac5d915b1002e023802f17de0724613800b185600d401c8c131116051409d82c7180222040588b0301a21a3a01cc00b028230aa01ac319008a010c023804914921e3c60081290fb9002e01c8c13027e00e46098033186600c460b802f17de002c0238035171200740998c0118762c0c06880bd18620eec1c083ff02ca376423483990dd21b9c334868302ee01f47db8c1482cb2e2401c8c13187602f461883ff0266300458181c9184e00c460b82a5057a0dfc60a40bd8072304c0998c0116062e240e48c270062305c0068049017a0a9415e80ef182a0e8410883f7043902f60e48c27008a011c18b403982ca00e464c8c14807305940c68c31007200cc619802f17de376409c8469050211fc6008c39090e02f201cc18d186200c460b81c5003e05940178bef020e00cc619803512ca3764234828108fe00e461c418d8062305c0e2802f17de041c0198c33006a0eec0c68b8912ca084462c83ff187506360188c17038a058c0178bef027222040c68a2b186906360b1802f02722204600833d02ca37647198469006630cc1dd8031182e071400f8bef020e072461380450086011c0248035031a281c103830d058e02c434a86930d6e1abc72381a7211202dc1188c3d000616d46fb418d82c600bc440803318662fbc0838aaf07ee14cc05b81cb00050596152802f17de041c0e48c27006630cc0188c17001a012415e80ef182a06340b28b890422375c16486ad07761a0c618822f00fd05960c68031182e072461382bd182a071400f80ef005e2fbc0838163006630cc0068035027230044408165186a0f5c61883bb207d05961de8164831b072461382bd182a0a940b18033186600c460b802f17de0114021804700922abc4b280b713be04e400184711802220406881cb140e081c0c686a90d1a3ecc25e8c388397010c023808b08120a0c0e582f685030eec1df8c3108fe30e20e4c7d7005e2fbc0198c33090e30e425e83d1186200bc5f780331866121c61c8031182e072401a8c3514ee11a4260828118261bac1e743d1805e2fbc0198c33090e30e423f8a7685bf11ec27740b1820e3e7203dc23713a1000e16f8003098a04cc69b84c11a6a34cc1e48ca5027e2ed44c9805d07fa447403d400399960f4425e80031a6a02c469643d1881a1342001c0211996041c26d80271a6e12f469a846f078a109460e80ab02ce247c0b2869f0d42121c0e180030e2a34bc5da8e9b0066) (ReplayFast.packedGroup 6 0x35a201cd16118fa337c01c8d6f012e32d41d080fd090e35a421084d0812f337c1d0803922c231f408384d1084a30ac29b81670d3a3a2c09c8097179500e601c839b1acd00e625e8d6d1ae60fe41e18cdf22c231f40838039016f04e465a81491d4d00e625e8d6d1ae60fe41e1802119be0e848b08c7d020e009c5e5814701ae0f340a885371ac6026400180b71a8200e47e78d75060a075462c43cd87f20f0c8b08c7d020e3a9a1e2c13919690eee88e8690875b13146b643a5823a128a1d0c0b9015635b42128c2a81ef03dc81e439983d200ba1cbc24320fd0e46579814d02a62fca1c6cb931712053c5d043818a1e062c3a6402586d6009211dc381136e08242bb838d1ca20e3c11d81a78cca069a11dc52f123a27bc11d88b684130e4410483970702260c33380cb05790e46104891d13d215840438a6313da280c77688b6841308241c891350fed0e461cb898284130e5c4c1863f0702153448e89b70c160e641d281cf072227bc28784b31db608244604391919629d41c883a0874b11742698639074a232c53a896d03160d141428df9202229421d2c45d09a618e428785d3113e25bc1d0c4b304110e6622e84d30c72231c53989e509663cbc104850b0eee29ac2dc81cf12d10e5e48e89e9050e0e3445b89ed067e07c4589872f1b823d1c43d438da15a0e064db837f95820e044d384b108ba0dfc3fb82991dc6048c1c690e48723345c53743818702260a1c6c3970c121c7c386847687070fa41f5866887032b041c0837f0c120e0c26f838d0ee20e444fe8087143228241a0864c87230e3438585a1136d0e364db89a71c6a1ce21c1c9a7234626da1c0c9b70832269a1bfc92512521ce438f870d0b410d9e1c78dac80b3016438489b080b3021c02c89ac86bb3bcc176405980b226da130c59904fa000c59488a681b70fb42e140598ac226cc30a85fb0a1e0164137874f0e52139406d890d0316229a06dc34f052a0be202cc9b30c2a15843e687cf114e0994130826700b2036c486834f052a430c543917c81b7143c2fd86150b06062c7b185b112be1d3439781110792367c8bf80da86a7062c2d8874d12be04441808432863717f42ff85fb124d0c5e101812f066d0c368bc836b153d0a2615c897283b718142fc80ef123106d62598fd6833b21dc1b5897e81e3164c77a40878afa0bd418683530272021c18687f5033a1664833835d0c7a15747bb80f0810f0c34838836106ba21842ec8353226a067404380cb0fea166431e8db1004614f43bd8565084e06d409c855d04be114446440878fee0c340fc87f5033a16641ae857d226e44d414c83170512061c85b822d1eee21840438e550bb2076c080831a8513419c18682890246032c2b54317862e0c340fc87f50afa18f4016d0bd00590c5e1868289025e07e43fa819d0b3215f431e802d1f0646f4364430d861a27441869067136e0c5c18689ec862f0c340ce83171306276c86c812910f50c9687d8146862f0c344d3808b0af50c36186897f061a21dc1868919050e06742c1906706d627344d986e115410c360ce9067061a26ac18b89730f9e1f344868189a30217ec28785610c2a1e1c3c28eb10e861ccc3e28fe509ca467c1378f49158a117c1e2818906490c5e186906713590c360ce830d062e25dc14389c70c6e134c287913313710d6612f913c862f2444186c19d08ba0c34484885d12260c561c1915a861b18540ce85831c3e46a4856899c833b0c344f29067166a2ce430a819d129a26c44e5839110ea015c1b882539db226820cec2c7061a0d744f29067166a2ce430a88610bee0d642be89b1139621d448b845d04a6268404580cb033a25f447582870cb9094e22e887513aa279430a91750962380c30b915b130d06760fa8f4b045a07840ce8015145e094c0a3430d86ba4662185c0cf1d4621ea144d1350ead0a0e18581970ec109d64a28973201a26ca12dc53d134d094e0b880f08467163422a831480af015c065422984fa000a04dcd9f23010016002809a838b00141f14177800a2912095c005107104960028aea8227001413a410b800a2a6a07dc005071902be00285a480bf0014223403d800a00f202bc0050afd0126002872a808f00142c04045800a444a021c005089900ce0028e94806300141b3402f800a393a016c0051f01008e00283f280370014710400d800a006a005c00500ad0026198832b028d00163eb800b01f6001426184c5097a110c004802d005e220443e80228013002c022800908e203c2005c033001a1fe400583190fe61f9c2b18583021603bc2aa84ad0fad002e00687f9008a010c018802d008e199c3f987ed0fce17e42b186150b0603bc18b87b500160a0c05780031df226141b0825280171fe42c187c101f600142188ee31b520a641b087bf02da0bec3c390e7005a002c018802f195e31dc68d805f02aa044a006c0fb047200343e080ef213e419c07d8239001a049446183610ff21fb43da87a11e161f9a006c60d001a01241aa906d02ee2482092c7f90f7e1f040b587ec822704ac7dd40fb800a131426180fb0fe61fe43f686150bf200cc3f385830ac6460422b850f0fc503ee00280450012011c261898d008a00241aa84711c6603c2057c3450f4100ce2248004804700cc0178ae0800b001401187e7015e1fcc3fc80fb215a1f7404187ca815f))) (q (ReplayFast.packedGroup 6 0x8be030808703ae038c84e833d020a08bc129c36b0f0224444e68f0b115508be030808703ae27b448e88b713a204a41f989da81c704144db89b3121a229c0718f0a833b46fc8c0819c83af442c0eb89c513da03bc4db84930c3201844d38f3313b5075e0eb825306b601848c080870042289c30a8293045d094e0eb89c0845f2a1c4dd41d780c2160c0108293010e0004332861f0cb61e1c35e874303ae0d3c451906f11aa13d4847812306c2157c529822f150e22b40d1c7510e42068c283832108a108be13a89a283af075c000835b211e096a0ebc61f00c2160c32d87870e863ac43c280210cca094c4bf81d7045d094e0308565020a0084149826301de094a131c36b0c3e01842c1865b0f0e1d0c75887850042199433f89cd03af116c3998711054a444424990d1097236e42468e6b0756144c0eb8565058e1f7c22886d70a46098c52942538c3e160c32d89b306b62a1c4d64061804219944f289e90c2a01844be825305260bd41ad85430abe2754082836b137e3dcc3c2867308a2189c24480ef1361094e3328087116201844be89e9122e0cfc4e581ed8f020412030c66500c2245c4f489e50c2a00841638105010e0d544588617139627547ad858b03de134c2b687871d621c5c6d689a1071e436a030c0210cca27a431b89e50c2a0004043834f11aa13d484788b10abe275453189a1020a134c2c5865907ce272a010c6650fee00840f6806113ca26fc1298001069e228c837908f06c2268409189bf13960f9c38e8f7284a7245c08283711ec203e439d878480c3094c18781ed142e1fdc145878500c21ccc3ef89d70fc2059448989bb052e18b428a89c70e6618bc24a862d0c6e117c2dc84c709861bc2145c7f703da285c70483710209018612981ed0fee285c3c287330e221e1c3a18eb10f06158431b828b0bf6143c7f290a709ca09bc8cf8ac51222243c0e680bb05fe041422f80610d0203e4299848e851724644e089cd08be1aaa129c021142e1fdc0008087069e228c8378295211e289c09183611c12094c54389a3138209d605889cc84a7048c4dd899d0162271a0f6c021142e1fdc332894d129e07b43fb8665129a160c4a3894f0c6e285c483894b1292403c22f81bd0f0907b6043834f20de0a5451383610c02252a0d5c253139500863fb8665004225fc4a789d713ca0d9435d84d30b061e1c3c186db035607b404388b283db426c22584a5139906ae3fb802112fe19944f2894f0d761e144eb84d3051618dc50b81ab1d1a2464303816b81de09d2010c7f70c6e285c3328aa7085a0414526853f02da3f7c50d81ed0f0e1e140e983c9017612447588fe5071e00841b182750c1a121455b8459037a436c219816b12ea01844b844338f7a1a2a1b1c42d0cca2a9c3fb8105149a05b4234915d22ee0d8c8858a80885b25e4806894a86533e8c2c790ca80a7017402942c586d604a419441ff8c32117c88181fe852f17ec2ff891283bb0e3c5474193844e23740c9800a832b0a5c0fb8195058a077439842638b0a098a213c0ef1221103e082839195e60e44654814b1841053e50a814f081d012e0258e00884339f411f82710a4a3e8a209c5991f81103687e904a88130dcc26c4221844223c204dcb1301361cba02dc50f050e0cfc02d43f3850e2c4c0f8833f22e10fae6da88ac87d315cc3a243e38892134407783e307ba0e921f1c3e3052a112416583e91bd20f1408e83eb01de00dc8d043eb823a2c24077904c87d32acc0778a7087c7112426843d78bea270a1e8c63f008e0f3e101800c83d707ac37a42cb83ce1d6a0f0c1e11f11086637f8438820b04141658875213e21e410c887b10de21dc444886c843321ec165887510de0f4443c84b510d221dc2bb85f910e215a42c78e5121ee42b41c78077109e0f3c58885cf0ef21dc428386b91b3e13a412f821910da14e480743d1859621d484f8104879f04140778b04859721dc1e783d105961dc21e8c8790bf221bc082875f0d6221a4077886500ae2c121e7c3cf10ee0414077885d010e213c3978b1310e10f3e43b82cb813621ea082c3d1020a21ac43f83cf10d9041643d83d110d221ac4388087109e21b430f82cb08e22174082872f1c6a1ce443742cb87a221a4435866510ee0b2c799887487a321ec43583d110f221bc2598603095621b21e8c87b059621dc4388541034e21d21e7c87b10f221dc444886e879b11f47f943c59d5e3e246ea82450af216ea1e1c5951cad0eee25b84b513550b7e867848105bd0b6616c837c845b15e411643b3821614d21d6c3b3036202ba1d0c38d041e000a1cdc35f1f4a00e21bfc5790db10c16437894901f226e2154cff7227216fa037c58f00dd0926234837e83c70dac3704167885a059a078c01901e106f639482a883030fb4209411b8236078a0b3c0c1049105267c880e281fb352c1558d06816f40ac78981bc816b352c6bf86291b05025e0c084f8807300e41d68097098200e204bc0971ade0f245e580b51ae60ff405b83bb196902de0998038812f04fc01cc03908d2458463e8cdf020e0e846b98097179602dc23f84bd1ace411c6b640b799be0e84268842522c231f466f8107185614dc344409799be00e48b08c7d020e35cc04b8d6d09a211fc6b383c307f202da04bccdf0742458463e809701fa0f1204bc4bd1ade458463e84870842) (q (ReplayFast.packedGroup 6 0x5c070446586460dac3a5445988922c3a22bc49308b611d2177c2ef0f060d0427b8e5f1b65115625a89cc81a3166406844518be60a841f7800c84ff1fa413f8478889f128408942219a9631dc0a88cd881a3088406843e3869a0f8a1b6c4b513710bf643688e506da251a088c5f90c420b242ab821311920bf408884cc889b32243778c8488971bcc1af439b947a0d52114c39b0451111e2a38559044d10ee2cc822087af0de42de837c804300841eb41c98042072221cc02111f50b9601082e48867008454c442d80423a4a206c021163d10260108b0687f7008443243f380423e921e7c02114150ed601087ac8767008452743a9804228921cdc0211da50e060108a5e86cf00844ec436580421fba1b1c02111690d7e01089a486b700843f84355804225421a9c02111dd0d3e0108a64867f00844ca432d80422622190c02114b90c560108a36862700844f04311804225aa186c02113010bfe01089ee85eb00844f342a980420d7a14bc02112350a2e010892284eb008452b42638042283a12dc021147d094e010898e847300844da422f80422882112c2a1001908860108666842b00844e74211804227aa106c32d0e5908262488400812b025411241ff80422afa0bdc02102f627ba0ebc021073506e601083fa835700844e141a783662b5a0c9c10b032506760ce81a7175a082c5d241a78422083c67b419d9a0234941068bc6831304bc77140d184fa0342093c573024d056e2048220829f14ec1e7833a823b1634005851f0765023e07c848f02c20eac047895a808b0a6c0228205076a148a071c4d50b0e1c5a06ec5070a160c4a04dc6371b3e3c9433d408786d225da034c14f18a630140ad8cce80b335746ab83fd17890086010806900b2195a034c10500d2021c07181d7045e0cf41aa809a80b315242a1811d00d206741fb808701ba01640eb80210caa00e42ec81890daa10341d48ff715d213fc02a8a4308a2465c6af8d0d0f4a000a0c4c13f023b06741fb80dd00b2008426891310daa0624538811c831300840ce83f7010e016406e84d122621b547d180e3045e0cf41aa813d020a1e0406a84b112e501a60ce83f7010e037402c80210aea46640dc86d502861344028806881371e040c48909114225e404d897c833b038c29e802101ba385419e914901c6075c11781050f0225cc0c4890912f246a40d3897c823b008470a811c80d318f42ba825b21de0314034859104f5037602c802101b9038e02c81d7045e008413180dd847209d42684059845e075c104860d00b208ec06e802114ce08544a5808706aa44d48cc82bc80b308bc104860d01ba0164218802106aa094c8a4919906c2038c30a81ab0cfe286c4ce40e393ca19fc4d140dd810e082430681d7045e098c06e80e3089225f2071c0dd041217dc21881d70b0625e44bf89090702228206ec2090c1a075c06e80e301ba07fc0eb822f004211742c1810522b61e04186819d0ce23e3c48940dd83fe037422489e481bb082430681d7045e185406e84491361037622e844913aa245c06e8443154907fe104860d03ae22cc45381ff089222c2104c425004219540a0813b22c2082213ac021028238ca131c23b13b5096e2ba8706845f2734043822f0042096c1b08471122227444e388ab0136272c2ba914712ee0dec28885911c99096e1298087045e00844e88105139a25dc1b584711156271c4888f0b0a223afc4e585071c6216fa129c0210e49047608e888c845f08bc224843113a204144bb836b164508be224843100420d546de836116462742109c5830a421672104c881020907764f890f31a9d075e0108470837345641d4908b0551068e13e88f3000502f60c58dad222a084a04ac2cb0e61018618988d280b724cc0dc809480431994010806103ae016c05e808703ba068c0ff8105041246a4484891108ba0c52104c979122646dc78541a3810e44d45318105034607fe45691a91131068e30a8f5b0f0e1d0c35e837303450776030805b03ae021c05e80211232273445989d703fe25fc89a88ed020a0dcc33f91bf13461e1c0ee90da83ff273448c833f03d906f60f688a083130d544bf40bd80b611a40eb866513a208244ed405b83ae0184010805b00b22d0405e89ed116e276c4e2861913a2117c31c891d0a1e06f43a78721226a23c205ec05b00b2075c03080bd1382062439b89988313185402c8b4111521f4c3ea890f0b0626ec2ff850f06a502f6030805b00b22d040eb80bd12222734455809b138d02f6010805b017a048c030858300b22d040eb900f0f0e3ac405881ff0312268c45990db06ce275a0ffc73712150626030802100b602f409180b10b06403c3c2845f0c3e18dc02c860d037a0d54847899c817b016430682990179016e12d806103ae08bc043825300b627344d188b313ae0f9c0f887751381016e03081d7010e07fc12985830abe18ec117805b1216244c44c89111f6a134c0f883e7062205b202dc06103ae021c0ff864f04a6038c306805b0f3e1e7445581890ea9016e785805b236d094e4f6891d116e016c4ed41ff80c2075c0718d9d04a6021c45b81f103ae247414389ed0bfe274419e863b020a3d1c36e86df0cde07fc4e242539b3a0cf404381d700c2094c08240e3810e038a117c22f04b7018404388a103ae24244bf898323021e1c7588b1312f1) (ReplayFast.packedGroup 6 0x99e06589a68467032c4d38f6b06c2429410cc0cb133907c614c8f6b06c20d4478982d683c710f474b409586ae025208ec3b1046604720c0cc6b194e055460f412199e232440a88d8081c70aa419240a1820a02842a88389085213841d8827309a20dfc0d68415043e0f8400584a1076902860fc863f0a85027613984d120aa048472a811080b70bb41218686808708a41b182ff0b06010c14b81d7039e0c4c30e865b0f0e3ac441a836680870414114805b0626073c23e804280b708a417f805b013a3de4219409d89d60844286809d1b05016e1b1822905fe0d6c1b2836106ea0c3423e8239042a13542c18e270f0e426c3a181f10f0618742b380e30f02078c171828f051a386c464919f07060ef4133821880870bfc186836b04723efc291805b042a11741ea830d05260bfc10a915b0f020ed419e80eb03d6374402180a10112060202dcb5700b50b8e28684ce856f25dc259897283ef0d5c00c8015093a07dc07782e308ce0ada10ec43b09c9059673e882681f710ac07d40f990be1fdc21c83930afe2c8407c821d0ef639bc4c582fb215a14dc0b28a9316220e3c85585c10ef2173c44e85390d72141c228457f8fee10e41c9857f01f303e4590457f8ef608aa2bec56f0c2102ce50b8efe80af02cc02b44ef89de015a1ccc39900ad0ca619480568af7464402b445188a2015a272c59909c912c62588056873f0e7c02b401b8036015a13fc27f00ad11de23b80568af31c3c02b42918522015a1ebc3d700ad0f8e1f1805684f309e402b445988b2015a23dc47b00ad08a62cc8228855f0abc02b411d823a015a0c9c19300ad10862108056834716640d143d187a2015a116c22d00ad0eb61d6805680df01bc02b447988f2015a1bfc37f00ad08ce1198056857b166415e43898712015a002c00500ad07160e280568aef2c3c02b45759636015a2b5d1c700ad15a63f480568ac3459c02b441d883a015a2aed06100ad156658480568aab468402b455395ee015a2a6cab900ad151673680568a87175c02b41138226015a085c10b00ad0f761ee80568a83432c02b453f952e015a29ec5991ba914de33180568a6b1bdc02b403d807a015a0d8c1b100ad105620a80568a67454402b45318b7a015a12ac25500ad0b0e161805682f305e402b452f9dae015a295ce3f00ad13a627480568a533b0c02b45258cee015a024c04900ad011e02380568a43450c02b451fa28a015a28ec54500ad146680b8056806700cc02b45158a4a015a288d08100ad14267e680568a0b3adc02b45038db2015a27fceb500ad13e628f805689ef147402b44f58b66015a26dc5af00ad12ae2d68056894f16ac02b444b8b52015a224c5a700ad11162c8805687f7163c02b43f98b1a015a1d8c57900ad0bee2bb805684fb166413e427184e2015a13bc44500ad09ce2248056843f09dc02b41c984e6015a0d6c5b700ad04462df805681f310e410e821f120e217c07c81c9123217e417d86190f661ec431f845f0fee12ac7b086430f0e1e1475887111c86123c31483ab10be0dc44c584390bf20fb4221811102ca015c0d6858f0cee17a48d042fb9cde10e210fc1c90872181410f80cb1cde262a10fc439068a22cc17d839a839310e40e48341128102ce277830f043e02cc22c837d000a0fec067844b1a96360425a84388167087c277830f0166217c21c87f7131608d66fe839a816702cc1fc8104816711246ab8d5d1f4e075c2778599086e1c0474180b3178a129c08240b3867a08d405983b1184e000c67f81e109b5129e2248329027e112425344ef882a3e840eb421f861e04145908b4507f2266c10f841503ad0fe65a284491aae35741fb805907f2354419484a7073311240b88173073203a454544a789a23c9c1f84399873203a420e432988420ca224cc3871d520e8a0cec371033911462228a971b763ee2112c29f04490fa62158450808b0a6402241ad87da06b20e5c37303950bd61f3858b0cc21e0c71184a70ba217341f442ef85321e2a0d6c5770bc5015e4f484ef1362041402b89cb035a1e044be41ad820a015c7b382f512fa0bbc07780e080af272c17a81ad0f06382c33689a100ae22c46da80ef122d06b60d681051eae396427b43eb8a963cfa0d6c4f5020a25344e582f5035a26fc4d084991cc906b64a683eb020a272c4be81ad137d0fae02b8105129a18844e582f51ec21e0c33680ef09f2117c48b866d0c6a1aac1f544f985ea24ac6da88be89ef27740e788ea89eb26c4277c9e9137e187c17a8eff139513967ba87570451137e30a851889b740ac84944d9855634243148d0a8493288c51c82491481133e7cc82108037006c2de44cd8552051a261c89106e622da05fc0bf014a004c007814f05323c7a25dc24f14d112e673e8146896309fc06087e888a72a4c322444d9a8a0f246a140b3816625721ffc3ff0899114614f8450885b10b418643ff88a60ffc1fc8b8e895f28042128958889f189c27f439f8b22198c7619017095e16443318ec323920e7c227434395621342193c343064d12be0f483db015d12961b08f78892b22bc48a83450625123649d8af115c512263308feb1c16265a240c34d0071095e6688257195511f607781d688f70f8c0998f4088ef112413f427984f239fa23ad0cd0ebe26aa238c363114a22ac79188ac81c3072448840178202)))) (q (q (ReplayFast.packedGroup 6 0x1d4248859b0f0a0a0405f40df87e607f401b83331f4e3c4c18780f900ba018c04c812d020a006c7d180df033e03d6175820f04162e8a06fc8b7113a3d84014c8a51156382c1b1401d94f2330c66280291732334466981c7003a083c135403787e63e9c789830f01f20174031812f020a17cc197829f044a03d41f9819f1f4e3c4c02e8063025a006c0978123020a07f406f803701f61fdc1cd819d08e103ee2558166806f1094268803705ee11fc07d40f58876088206fce411f4610ac20583ee80c73c4c19a8a69028e3e8c544806307d101761f98133097629a412284c7027e0fcc78980f9061e08c45e28caf0be2000c02e86be81ab33546a3815118e5032e4668353068a224205fc919068a0842059c2fb082d02c608c84d080af38bc7bd4021804200040108173098a03bc0a0803900ae3c4c13f81330cf90086077802080df0fec06f402183ae0ec403780210a0501be13981d7020a15dc067837b02e60ec42bb8b5700de05c41bf8e550732352c490803508461b544c5916105e102a61c986468143260c4788735123902562708ef301a9024e0f281be8123218c559407f98f632cc0aa8c2880fb13e427b800a80bf0d04070403f9f46133201bc54902ce00da01ec3b1055e01ba002c0bf1eea07f40024037883e1532002c07d0eb23c7a000c0051c3a04e40fc8351000a37a43fa803705ba0a941038319000210ec01c83470dc61a1401e81051c3a046c04c8133007d00de00282a5040e0c641a88001087600e41a386e30d0a1b0c01e81051c3a07e46f487f5063a04cc09c8197006e08c478990dd007e14f412785f1000612bc134403f815201fc1c64037800a0c740cb8e1d06a204bc09c80eb007e04cc000843b00be1344251803714e2104c0528632800300140fc83510fea18fc1d88001093a011a000c351000a07e401f8de900021fd431f809105b20e2c2a1409186a200143fa863f1e2614740ca8022807f03bc002403d800a387414a81f906a237a401e837d026602440bc80950876065c075803e8123001409c8e1c807b001470e81390c7e00140fb835101d60a0c3fa81f9007a02441d88046812310ec01fc05f09a20ebc36a403d800a04cc70e4021893e1284085400580420e4c0b680b10c2a02cc01f80cb06a207e401e80a1031e056c00280f91ff60d840c4856f096a0f3c488858b09ae3be43c287890d320a9c18087d90fb618fc0fc835104f20ec40378123020a185431b87f5008e09cc0ba89b908c2078c0af815d0122024c07a83b9038a064a0f1c3010606058c0c98e9703c627fc05c84f5097e088c26c419387620ee407681928313048c06581f90c7e23844cd84d70f06388c2a183e5031100161a880cb02da02c4010803d031e056c09783930fea07e40028ffb06c207c4470858b1596141c4ce8f930d92267a0f8c35103f23fec1b0812f0c2a1fd425a83cf09ae1e14399862d0a0e271c7c986c91391001601f800482b704141c981f101f20c3c1be815b1a8d07c6091861503f23fec1b082d70b8e3ce42b7899a814300fc13980a0838b0ec4764821f015d028601e803f02660284268403d807e00f20c7c03f06a2063c0bc402182da02c430a80cb06a2008414c8ee3024607e47fd83611e2608541af835307ce3dfc3c18e23204206aa010c16d01620a5c082835505ca3dcc3c286cf0042186a0c7c03f027200f2058c211007e032c1a883931346273422a875f0ee2071471a80b0831340844cc40b38196062410880b305323b8c09189a3136646ec4e640b382da062410889b3016627320c4c0cb03120d7c0c4816d0c2a0d440c78f13020a0b9410a8ed90471063e01f8005031205b430a80cb06a207e414c8ffb1dc60d84091821507ce0ed4239418982da185418d803f06a2062423a87711b3e063c0f88004831f0c6c23a87770e661de437d856f0c7e14740bc8f1307ca01dc07c862d0c5e141c157843108061b94202846f135506260658997019605b430a8eff133505b60b682fe807b07e41a883b10079028608c84bf014105b61c9826713da27443af84b50ee238d423682991dc602c60918dde807f02c44e880cb007e0e4c058816d0246269c3af84b50ee238d46ef416d81623b8c14c87f6816300fc1c985630196160c058818902da0d846d4810502460dc44aa8963096a1c6a0b6c16d03130d447898757134611540918773139905b64d184551b86253a058c233007e0e4c05890a502da1e0c336916d043212d44e340b1816204141a88f13069200fc0418218816300fc1a8821901620d848588083046d02c610c8233007e0e4c852816d0f0619b43af89c6807f032c1af835103f200fc7fd836105fe08740918211046617fc2b282150cfe02c40c4855704260b241818301086a0d941ad8a58831300fc14c81890fea141c364881a807f0bfc119803f0622188419085830702196c3c2834f0582117c4e0403f85fe08cc2ff80f91fd2041428780f905fe08cc065818f007e098a0c7c50f04e900fe289850f0c2a17fc2c182072302387c3c286cb0d9e1ccc317894b050a0dc47b482d1007e126c38c86af031e0ac2119c297123208641a8810504660d84858891d06e2241a119c393046624bc737892c846705b43c1866d0ebe244210cc0cb043217e42ff828a8433032c10c8299121608cc1af421981f2099c7f4850f0431) (q (ReplayFast.packedGroup 6 0xd340cac9d112ee064e3598104831f06344e641898bf20b4c6d2417f85fe197c7b9861f076505d6012847a82db00941cf852e80e3421c038416787521174117416180ba03a4215888282bf03bc0ad815d87ee0ed20add0ad00b9055655b84b5037104be5698452810f021c4e8412785b615ea092c2ab217d048625a8daa8157085405591a7000225da08dc47f0249014625f811b00a200941398121074a0fec1f083d307ba15647c4842e82430094000845906f5046e260810522c212fc08d8121076a009420a852b0a6e24dc81c41258836036208dc4bf04b1042e2a3854f035903f62ac84790a863e8c20e40f580ba3e8c08281011105037e170821481b31b5402e40d188523e8c2988e7c817f008c17d827720460f42055cabd0429023e1b389c713760e4c76a40838a56017203cc2ad0b920ad203ac3fd00b9010e0738124804b10ec03c8105010601d4012804313a222ac48881a31b6a1de43b88eb11b3e10444a481cf139220d44e34079820a01d401289d1008601e44a484110f121a643c287110d9e1e1c3a180ef069226ac7a081230c42160c04188ab0fb21f6c2b189b9060a116c34d848f0916058408783bf015605bc74b86a301b2099416a81a9119101e60128075069a020c78980788107000403ac02513a2160c03a80430ac62734041834120c5020e01289cd0106010c0478779151a42b4170408f804a2adc488829313a22734021858300ea158c3a1808f05c2418a047c025139a020c021856306ae271c514865104de0d641b440798876068a03ac977004b009403a8983004a01d44ba80430b06020c0128075011e158c30f91c30b8225cc07790ad07e501d603a89c50086158c03c89b7096606d43bb870d21fe27b203cc083215a22dc02180ef123a276c18f89ec80eb020c8568105008601d445480bf135203bc48789bb00f2270205fc0430b0612cc4988feb0ee60d141b081231e5a243a03ac0430b06020c22190ad020a187c8e1900f08be1e1c3c287830f121c443368699017e229c6da890d029203447a08945024601d2068d14f0876098205fc66d0086020c85680ef017e22644568079116502fe021861f01de0e4c11585831b6a244c2e580be81873dd4789813719e1023e021860303b625ca012c02501de041409483190106010c856808f03fe05ec2598772811f020c01280ef0086017e856810502521e0445b87c7136d009608281290632020c021805f004a181414390ad0f020c9c45b40258106010c8568899123a160c012408380ba010c04780df018603bc06f80d10b06017402185630106109c30280f48107020c02140f5895a26e2068c0df01a2017402180831579037e068808f00ba010c4e889b7116e12d4077891d1e5e1dc471a8e6513890346047805d0086158c00080d113a226dc4c184b501de017c48e86050c9a1dc471a8dc11306066c08240d18002010c06880df122225dc078c2a30209037e021808300b90346021808f00ba03bc061c0831355023e021856300ba12dc7eb87711b3e023c26589d0811f017415c804280eb023c036c37d07d5010e108806d01de0a5c2ff82ff0c2a160c21d81ab201e1e1439980750c5a03e40218001061a085404ac2c5020901d6108850f06cd01b60d5823905fe160c036805d201e1e0c7118739042901b611c82110926116c17f8583087601b4000804306aa0fd4082406d887606e4856804280bb01744d340638e8e02a202ec07506be266c02e87830cda1da403680ef132d017602e810500c639647b0899f039e250a02ec1050d4e01d41af899b114a23842c590a900ba122203ac00100c501b61af839306be01d41ce88a480c725c41af8105133604a41518f59224a265c02ec0ef121500a61f98105067a000c0148f13061e03e408183f080530fcc096800300c600a4076805c80530d8409c8105000645841d088b700520b5a031c3f3005a0414001827d21e243bc8b08273012a0e344b083fd00e9017608281010d0d00b609782030cf9000e00e83f31f4e0174097812d1dd20134001806d0876018c1b0837d01861b2425381a10059018e001801d00ba3ba45a1804d07e604b409780630209030e00e8e7d00da10ec2908105016f0e04065849509aa162403a80b704220bfc10a83630c2a0f9c2b98658816f01d41c98abd0e8e1d7c25a87791c52049c45b40759216291c1af406d8006007402e8ee91686013402780c320fe0fcc096812f020a00dc7d384d10922018c1b0837d065e01b424a856b01a20af4114850d07260b22036c62705bd018e06583f320560ccc7fd800d0bce03e40dd839b01e212a424a4003803a01747748b43009a030c83f810507e60cc40bf80cb00c612c415e800306e603f42e24063803a01747748b4307e641fc198804d02fe048c73e843b0a42458405b847101f203d202ec01d1cfa0fcc0a38037a04e46d4036867c803b3e9c1f98f1300ba018c717842504620fcc789805d03fa00dc199824f1f4e0c3c07c8063013201d408c84af01be2c3408384bf0216007208cc5151f45042e1f981fd006e0ccc1278fa71e260c3c02e8063013201d406f8b0d0032094408384bf14f206847fc8055038613a41d1842b1f460f1c39e84af0e263a5a083cff9022101d61f98f13061e03e402e8105046210ec2f8800318ee336421287f70736041c2688d571ec2) (ReplayFast.packedGroup 6 0x14d40b9809f22c20584073847f0255003601280070a06151c1fd852904e60ca402e80a50026142436a4009804a09cc2b4850300320a6c04981fb217a06142b59053009e40c424b4007804a023c01182a5094e00241f982a9001a131c0088015026204140769045020228b4246837b000e17840d3400d804a0024253808f07f6003401a8045008e01cc87d4047897e04cc01285eb0bb609cc24280e701da04e449a88ba808b0094006803503be008c152800905520fcc047846904e612fc02285db0bd62d245a38b1d090a03b405d83c9087e0f6c8228703015e2cac38a8aed021a126a022c025020a129c26380e7008e4584125848c801b009401182a500120aa4253808f0bda0a74023806f097e003403384c7028d003601280ed12420f6c14e85df04e60fec102800d008a118c1c382bf0a4e040412681ae80df00942f685e70bbe01ba01ac0350012008c1528025094e0fec09980710bc201cc09c80e280e300941fd876d06f6035c038403580460a94004808f004a041415483f3094e131c0769161208a0bb424682f306f617840034009804a0a6431f808f054a002404b80150402061428a83cd01da411408082f3097e00d204bc025001218fc253808f054a025c0968047066203b4822835c812f009400484a701860a6431f806d011e0a9404b851506720cec02e833d06c215bc05487711b3e0b5c4e24097a2c2025c1958b3d05d9025e2638025020a09cc1fd81471cfa039c0bb80bf02c1002601284a70186008c13982a5022a156c10080970cd6155431183ad01a22d0c8b0800920590456012863f094e023c08a80e7008d0456012863f0a2a01741528023020a129c061806d036e04547e9853b067a0d8417380630ee2367c1ef82d702fe048625a89d0822b048c012863f0a2a01740368605138226e44e289bd0241030e012863f03fa09547ba81b3025a011a047c023054a023c061806d138a03de26f89a91dfe26e2061c0250a0e105402e8115004a105402e82730776014426881630492030c07b408f80460a9404781d6822b08bc12d84190629023e082806d138a0a8c4ba4023804a09cc1fd80010a8242b4011806d00ba27144dc81950209008e01290ad00ba0fec1398541000201b428382a5011e03b48228115092200d449080e7098e040417982f103be0dec0d3824f0046421446e8dd0822b270415289c51372102426f84b50c91023e000802507b642b41e6838f00ba0fec139854100da141c0748115025e10bc2638149028e0cf42e7808e8293009473e851d028a111a097d0ad079a0e3c02e856f07ca3ef4519833d00ee02a43bc86fb06da101a08ad0ad126e0e8a07bc105025e1dc46cf8f57119a23a447182b311210376185837b1b01034e01282fb07f6394429f8827229a03da03cc01f00f101b601282ff0422185401b82970bfe08541c0806d00020d8c0d580d306260fe41b384d30ada03741aa81cf03620d4c2c58723201e0f941f3878700ba3ac4139816b011209ec29240dd88be18943c28f610209034e17f82110dfa1e1c758916306cd01b614b81ab061a025417f403781de00da02fc373020900de02f821500da00dc0af805f01a60ed401282fb1ca20e3c01282fb01b604140b381b904720bfc26f865f0f0a1ccc386878301ba1e040948f5d099e06ac2e4845681bb0cfc196825301ba36e2069c02507f600dc1da82fb1ca205ac08a816480db00dc02f836100da10b479f854b076901b61b082ff1ef210cc0824037820a017c03680d3069a05243c18e231e8a048c7a08f7522c205fc01b84b882ff131c079414985fe3d5c1a984a502fd034e01282ff08ba456c219833f0c2a3b64069805d0e1609cc1f68291071e19e4196406d8472017e0778105030e017c03681970332068c8a781a9029211743b48f0f0f0647120a4c149136624fc45341a9804a068c8a78273052612cc1da81491366229c47182fb0c2a3dcc2b8858b03de1e1c3c286bd135a0be433a85070af226ba0d1c19d09660adc0ff8780833b0674498845d1e1e133a0cec1490edd065625a8194833303bc082818700be00040af815b032b1324144405f81de04140c38195130604a44db91bb00ba056c0bd805e832b27b40c38001116e15c407789b709663f5c3bb870d21fe27120b5c0250a4101b63fb8187142e3bfc0b58025020a285c77f80ef128a37f402e82fb01b601b20c3c9cd032e17e40cc819d1e26061c45582e1073a1dc46cf8194830f00940cb81990762147c13881f500ba089c077818713561b444e3419d833a000455b419d93a204141a4819d127e22aa0cec02503322adc31f80ef03fa0eec0cdc51500b906664e881050d6a18540cc815f11ce271c7028f7e8333041445589d10d6a18542fc88e71efe1e143c1870d0cda3cd44dc80ef004a26ac1da845705f6445a0cbc357033222dc19e834d032e27b42fc839d0ee238d44c18105025244948c64199832e0d341ab833d037a06641a6833d033617e430a839d0eee1dc43998d9f033a234c0d182931ee639641b090c512f5068e7568f72833b0cf40f681968337065c1a6833d03da25fa0ccc34d06ae066c4f6897f033222ca0cdc33d032e17e41ab819b116e0e743b88dc1069a260c6d0810483370d341ab833d0336228454981f283370cf42b89168832f273419e8357115617e41ce87711b3e))) (q (q (ReplayFast.packedGroup 6 0x8b47fe83f2802b0094003810b0ab205cc0b88005054a38c41d880010586047411e817c802300940038011098a131c0884011804a001c63380ad002212fc25e811080230054003801114f200940038005058e006c13686c10d8a1b4c352816f19de0c24676401b89c203cc091872d06c20a94118837b00020834055806d068a171c7a988b6802b091c66a401183aa074c6ad4005854a004400a8001000a006c18b8023005200d41fb80f9061e041401d8fa3011a007402580688077041407c830f020601a406a800307fa2eda01ac02907ee0054008801b062e000400682a501f20c3c0b984c7011a0162014c025002a004400d902b000a0034003805d006215d401484c7026a11e433e4029804a017400d8015002240ac018857500020a9407c830f005234e40018139081d00a6012801500020a94008801b2056067c011800501f20c3c003836f081a15c41a28d3f19f633341e581d1031602e4220851b12961c0c376851709d6070468a81a509da418c47840238036001400880150002003415280f9061e350c69d836f068a103200dc00500220a9407c830f003601740b5813d0286041400ece7d0721006e002801500361034302800106de15c403d833d054a03e425a857d0ee238d473085d5111d006e008800d054a03e41878d471a8600641fe81451771006602e814502d500160128011002a000431f800d054a03e418781fd020a006c00c80051a8e350c0cd83f707fa008c5dc401b804a00540fe84450002004400682a501f20c3c003833d066e3b7c8158317003a04b42f382250a8a097400d90ef030601740ee83850ab90016012801503fa0044000863f001a0a9407c830f0a2a006408281fd00ba008c0148035000a015c06a4005820a00ec6118137000a32b40ab8c72807705640a98cad026e335201ac3fd020a00d4668814d02a232ac7178c6e806b131c6ab4029820a00a45c28035173204dc0028dcb02ae2e2a01ac105029a05445ca8e2f171500a60ac81531b922e62011cfa3027a050c1c84019804a07f419b902b062e34f469d812d003601741fe8bb71f4643bc2a24015804a004400682a501f20c3c0038015055e0fcc1548ead1a71005600882a501f20c3c15d801907e6005200cc025054a03e41878011001a0aec6a180071a920f2c6a382071a96131c66780b900320fdc045844117721c04741876480330a9418780f9057600446a3815500b90046012800d000e0044157800106ed00461be82a501f20c3c00c83f303fa008c014805d1aba00440364029804a0a947d3851480470094152801907e6008c0968445000e00a4274801b048207240d08b0c80530094152805d076a004403680210051008e152801907e60cf4082801d01f20c3c19a8041054205c426380ff12cd00660128445001a0a9407c830f000e008c01a8245049e041408884e912ae131c25f805d1f4601b40ee8a0101d2018c081877704ae006436583fd096e01e45e08bbd00762e2a01ac025000e0a9418780f9001a008c22280350082131c0a1851900b20172020c105054a03e4187810314c100d660f8ca7020a0de419a818102960a8478f8ccc8047009422281051e2a0de469e8d3b0662008c01a81351c5e13ca01ac0251a7a04140818bb709e60ff4263851900b9008e0128b2b088a091408c84e900ea2eda00ccd59178631cc66a8cad1aa6121c740400d804a09ca004c025011202ca003c0250a0e0a94003800900ba0bec856816b1ca201dc1c7801f00da0064302800d157a22ac30f85711b6a17043bc85390d7235ec10d401f804a05ac04483ed04e60fec0b6804900a205c42684019804a002402e80070a0e0a9427784f5004a041485682fb1ca20e3c15284ef00da003416291c30c0a0fb413983fb003236d445088a701b6010454988ad03963b042924019804a187c082845f05f639441c7816b215a0fec3bc87770ee23ac43888d9f09ce403c32f852d02ae138c24783ab104e03444bc400d916e0d142e789da8013001c00486051cde0a94004856f0a0e00340008abd115602a43bc8eb11ec6271a006c97701e22742004c00705fe08540048095061900260038215001a00643978507000200241b1401985fe0f9c71a8d9f2042048c08282c503960d4c7ba830c801b001c17f821508be187c10881b906aa17fc000828506c6026c283872f00133d8c1b340078356001c1528009001900561548d38801b009402e80f9061e42b47fc84ef09ea0054006802500ba0fb41eb82731a86347c67e8437003e07343818715098e009413983ed07ae350c66784bf1a8a11347d4810f093612cc40b4015804a017407c830f07da00341eb8d46801b009417d82fd01b63ab2004c0070a0e00243fb894f001a2732004c2a501f218140048a1701560c1c31640118fee0a9455e8a3b001b37f40824009854a03e40c487f6800f06ac0128507000e13d400482a501ee274411d8a4080132714012816d00ba09cc4e081ab0ade137c01089b909a212d41044007804a0fec2838023011e001c29485030abe002409181ab004a09cc4e085ff00ba00842688491001a173430a81d9147100362ff862b08021dac25a8eb1146a3d8c45e4009804a023c003810507f614a4004802122c22202004c025011e001c152827300460fec08380090a5200440068f7503ad0046012810504e6) (ReplayFast.packedGroup 6 0xdc240800500ba0024006818d12ed0036006805d000a00444e88da50ee2367c0c94011800a00342fc80091daa0172006c00900ba063c0024009938225d402e8005138a26e430a860f0209001e4a38975201a2702002c21505fe000c01b81ab00720d3418684650209000e002800300020384484891d020a1e044884003804a001448e8105052e22642b88003000e0bec48c80a90c2a1dc46cf8f5b119a036c48887811211001e002805d00060a5c488818d121d000e0028899123a041414b833d01c22af4001805d000e23347898234800f001414b84b5020a24741b982f4800700140128105123a0a5c55e8fa701c20cf444c857105f609dc04289190726000c30a8eff121a244c2698007119a3d6c391878707ca3ac400483fb082a14542178525040212fc3b384f501a614040214007800a009417d80db01c100161528005002a0cf400683f31e26001a006c011002a0a94006806d015612d40ad4007804a004400a82a5001a01b405584b500ba09dc1a286430c0a0cf4002800707e63e9c45b80cb1166185408288ad09863d6c3c38eb1002e125429981b7006200641fc85248033009400a833d00220a94006806d015612d402e8005000e14cc0db803103620bec224844f012213ea00bc015001a01b428581251f2500360128015054a0044003800d015612d402e82770046006408883f3003a005a006c025002a0a9419e8005000e008401383f305323c4c0168105001a11e419c812d0d9214ac05b4027804a00a2010c025002a001c152802700420fca013c2ff002a0cf40028f1300be0d4a010c2c30859005600a90ad00220174010812105fd0086012805d002200540008007054a009c143802b096a15bc16680a90ee2008413982ae8043008447e86151ffd00ae012801500530ec40038028804f009400a83b1000e009c014c06d0a09009e00880150002017425a89768047022c00c4021885a12d4043401b86160dec05a4019804a001c13b8fc90a3100561528019002a075a00bc025000a18fc00380c5229a09ec2998055004a006c003852b01fa287c8774015804a008c00a90f1000a0a6431f8019000e00e401080c5028604f48a6827b00aa006c23c833b020a046420e888105d2005a00dc0250035008601280190052009c2ba802104e6046c2684029804a006400385490a09009e0128019000e020c0ae8010802b009400c80070029008e00c801d804a001400382a503ae0dd47ba801d020a09cc08880b1013a016a00cc01100da008c01384b50031009e08288ab1b6a1dc46cf89cd13a2001400380291f7e2a52011c06d000a008c7898105004e27444558db50ee2367c01490a911f900a64e886b5042d009e01281050022001c25a805d05f6009c2b88db50ef21ae4014802b11e100a66da87790d7242a447680250ae2004425a805d05f6001c831853908a1009e45b88b311222a4c8b440238046009c0de88b6804f01b401380290ae20a9418580a0805300946da87790d723ac400884b500ba09dc003844509d2097c05e8105132218141438129064d009e6da87711b3e001400380290462009c72c8060805300a4082402b83de1142014cdb50ee2370419190a911a5008e03688ab1b6a1dc46e089d1004625da013cdb50ee23704011d179020900460088104803b1b34789401b84ee136c22585dc8023458401280230036004400282a51caa2d0c0b8872d05b6007487584ff0051008e012800d0022006c0f3800701820f14011800104e200f40678b528047006c008800d054a008c15483f303ce0f146b08c7b02a2047c66e4023804a0304875823f03ce0f1400282a50c7e0bbc07d8342803700941398025000e0444011801b098e1cb200dc025000a004401180070aa6009c088837b0002131c00d4027804a049c2a24023804a004400682a500462d0c77480070a7e0174088806d0c0a3a7c3b88d9f000a3efc09180271e260cf40c88a9513a1009e06b90868047009400882a5001a001c1fd8511203a14fc7d18a431686009c24c88b9014a003c009805d0222001416383ff059e008c1548299029e0b6c55a81411402045c81984bf08562a1456d8da31975008e0018022804f0094006800707f614fc2888fa3022200141528f7501460aa42638324804700946b28bc91966014c6b54011804a001c0118011002b00340884011804a09cc0128005002200540608023000e11e40858559084200f4059846b00ba14cc1768245078a0dec0f080a500aa070c1fd867d002612641db81dd07fe0d2c45c802b021205042418ea51509008e0128011000a003401180150956112427882ed07822b7c12185ee80470094008800700460fec29f851100ba009c7d184c700da181474f87711b3e051c1e0833d06c20b5c4e8818d1389009e0128011000a001c15282af1eea0aa41f9803f02c644a2011c025000e00441fd853f0a223e8c01184c7002201ac00282a501c604ec7894023804a001c1fd80110a2201ac1528ee9236a013405381a10276009400383fb0a220a940018d3d19ba31ec6b88d6b1a06009c1e58394802b02641cb82ec8023005400882a50e5a0074011802985520fcc83540238e5a00141ba801b841a0a9400d80ca802b13142638014803b0094000827106f500560128011002a001c23c801d026e137200ec025000a0a94099813f00fe)) (q (ReplayFast.packedGroup 4 0x3ac089800f09a214d406480af026607a4006801b099d003e001800701d603bc2514007800e004402e8009001e013c00480010022001400184d1020a03bc09983b5001a32fc0bd801302520674186400f87b21b52000c025000a0cf400381790006057c000800901b9002e0128273004a001419e8007001215a42b0800300160a54149801100ba292c0aa8afe8017009400481110006001419e81eb000e003c1ee80af07c6002c066814700d60c92009c0df0009002e0f580eb0015003e01280090222000c002833d03d613440b88173005e004400480d9000f00940048005067a000c00380eb001e00040af8283006615dc06e400f804a000c002833d000e03ac1498011002a43bc1658013001e019401980ef074e04fc07a4015804a09cc01280150102000c002833d000e03ac1498009022201f40f584fd0845005601280111f46001c0048003018e02342b4804f009a05cc1f1801506f60f0c2b54015820a002400880c7011a05cc26880031f46039409c8fd502d1001e03b801100ba002400187f7142e05d40dc8ab702aa0054004800302ea001a00ac025002201741f3856f0012001422f88890ea61be4267897f0cde10c43c485771df623b2008c009003d00160018037003e0012006c02502ea453c23b8ee0801300dc00140058006) (ReplayFast.packedGroup 0 0x4a09cc0128001001600240028003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24808 : (runProg 6 (evenMask 217) (s24808,get4 s24808 0) p24808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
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
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h96 h103 h110 h111 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u103 Z2429 103) 111) 112)
  have u107 := (R u112 (R u111 (R u103 Z2432 103) 111) 112)
  have u127 := (R u112 (R u111 (R u103 Z2435 103) 111) 112)
  have u79 := (R u112 (R u111 (R u103 Z2436 103) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s24808 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4496,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),(R Z5678 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,(R Z6931 u64 64),Z1945,Z1945⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z256 78),(R Z5000 u79 79),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1233 u96 96),Z5978,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u74 Z2178 74),(R Z7264 u64 64),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3373⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z5291 u109 109) u127 127),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1409,Z6354,Z1409,Z1409⟩,⟨Z2661,Z7522,Z2661,Z2661⟩,Z3690⟩,⟨⟨(R u65 Z849 65),(R (R Z5519 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z6716,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2807 53),(R (R Z7793 u64 64) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4608 u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,(R Z5759 u107 107),Z1113,Z1113⟩,⟨(R u111 (R u103 Z2008 103) 111),Z6983,(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u103 Z317 103),(R (R Z5102 u32 32) u96 96),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1280 121),Z6070,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2281 112),(R Z7306 u64 64),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3471⟩,⟨⟨(R u68 Z592 68),(R Z5355 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,Z6470,Z1469,Z1469⟩,⟨(R (R Z2713 u114 114) u124 124),Z7641,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3738⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R (R Z5594 u32 32) u96 96),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨(R Z1760 u66 66),(R Z6792 u64 64),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R Z2883 u64 64),(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4696,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,(R (R (R Z5806 u107 107) u114 114) u127 127),Z1160,Z1160⟩,⟨(R Z2056 u48 48),Z7177,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3158⟩,⟨⟨(R u68 Z366 68),(R (R Z5164 u107 107) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u74 Z1331 74),Z6206,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z7407 u110 110),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3547⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5418 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1507,(R Z6529 u64 64),Z1507,Z1507⟩,⟨(R u53 Z2736 53),(R Z7696 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3795⟩,⟨⟨Z969,(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124),Z969,Z969⟩,⟨(R u4 Z1828 4),Z6834,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2911,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4958 u79 79) u109 109),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1186,(R Z5855 u114 114),Z1186,Z1186⟩,⟨(R u57 Z2097 57),(R Z7198 u110 110),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5235 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z6294,Z1375,Z1375⟩,⟨Z2576,(R Z7457 u110 110),Z2576,Z2576⟩,Z3596⟩,⟨⟨(R Z731 u47 47),(R (R Z5480 u107 107) u127 127),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1553,(R Z6626 u64 64),Z1553,Z1553⟩,⟨(R u53 Z2754 53),(R Z7737 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3854⟩,⟨⟨(R u68 Z1008 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z6907,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2935 121),(R (R (R Z4447 u32 32) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4556 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5686 u109 109) u127 127),Z1082,Z1082⟩,⟨Z1954,Z6937,Z1954,Z1954⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z269 78),(R (R Z5027 u79 79) u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1244 57),Z5998,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2210 u47 47),(R Z7279 u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3382⟩,⟨⟨(R u4 Z554 4),(R (R Z5327 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),Z6382,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2667,Z7552,Z2667,Z2667⟩,Z3696⟩,⟨⟨Z879,(R Z5557 u107 107),Z879,Z879⟩,⟨(R u65 Z1700 65),(R Z6730 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2819 53),Z7803,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4620 u107 107) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R Z5775 u114 114),Z1125,Z1125⟩,⟨(R u111 (R u103 Z2018 103) 111),(R Z6997 u110 110),(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,Z3072⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1290,(R Z6086 u110 110),Z1290,Z1290⟩,⟨(R Z2318 u47 47),Z7344,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3488⟩,⟨⟨Z615,(R Z5381 u127 127),Z615,Z615⟩,⟨Z1473,(R Z6490 u64 64),Z1473,Z1473⟩,⟨(R Z2717 u124 124),Z7661,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3749⟩,⟨⟨Z940,(R (R (R Z5608 u32 32) u96 96) u107 107),Z940,Z940⟩,⟨(R (R Z1764 u66 66) u114 114),(R Z6805 u64 64),(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,Z2895,Z4216⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4727 u124 124) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,(R (R Z5811 u107 107) u124 124),Z1165,Z1165⟩,⟨(R u112 (R u103 Z2064 103) 112),Z7181,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u68 Z377 68),(R Z5190 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1343,Z6226,Z1343,Z1343⟩,⟨(R u112 Z2497 112),(R Z7430 u110 110),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3563⟩,⟨⟨Z706,(R (R (R Z5435 u32 32) u96 96) u109 109),Z706,Z706⟩,⟨(R (R Z1526 u14 14) u32 32),Z6552,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u117 Z2740 117),Z7703,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3823⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z6844 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2918 57),Z4416⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),Z5864,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2136,(R Z7237 u64 64),Z2136,Z2136⟩,Z3317⟩,⟨⟨(R u74 Z476 74),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1386,Z6306,Z1386,Z1386⟩,⟨Z2585,(R Z7475 u110 110),Z2585,Z2585⟩,Z3632⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R Z5505 u127 127),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1568,Z6646,Z1568,Z1568⟩,⟨(R u53 Z2758 53),(R Z7753 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),Z6911,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2939 121),(R (R (R Z4457 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4576,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,Z5698,Z1093,Z1093⟩,⟨(R Z1971 u110 110),(R Z6942 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2982 121)⟩,⟨⟨Z289,(R (R Z5060 u32 32) u96 96),Z289,Z289⟩,⟨Z1256,(R Z6014 u110 110),Z1256,Z1256⟩,⟨Z2242,(R (R Z7289 u64 64) u110 110),Z2242,Z2242⟩,Z3425⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6402,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2681,Z7576,Z2681,Z2681⟩,Z3719⟩,⟨⟨Z888,(R (R Z5576 u114 114) u127 127),Z888,Z888⟩,⟨Z1720,(R Z6760 u110 110),Z1720,Z1720⟩,⟨(R u117 Z2836 117),(R (R Z7814 u64 64) u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4076 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4644 u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z5783 u124 124),Z1129,Z1129⟩,⟨Z2030,(R Z7015 u64 64),Z2030,Z2030⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R Z5123 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1312 u10 10),Z6170,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2353,Z7353,Z2353,Z2353⟩,Z3496⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5403 u114 114),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1487,Z6509,Z1487,Z1487⟩,⟨(R u53 Z2724 53),(R Z7674 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩,⟨⟨Z952,(R (R Z5613 u32 32) u96 96),Z952,Z952⟩,⟨Z1789,Z6823,Z1789,Z1789⟩,Z2902,(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1175,(R (R (R Z5815 u107 107) u124 124) u127 127),Z1175,Z1175⟩,⟨(R u112 Z2071 112),Z7189,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u1 Z398 1),(R (R Z5209 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,Z6242,Z1363,Z1363⟩,⟨(R u112 (R Z2506 u110 110) 112),Z7438,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3582⟩,⟨⟨Z711,(R (R Z5441 u32 32) u96 96),Z711,Z711⟩,⟨(R u78 Z1534 78),Z6578,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u117 Z2744 117),(R Z7711 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3829⟩,⟨⟨(R u4 Z986 4),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z6858,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2926 57),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1212,(R Z5869 u124 124),Z1212,Z1212⟩,⟨Z2157,Z7243,Z2157,Z2157⟩,Z3341⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1390,Z6318,Z1390,Z1390⟩,⟨Z2634,(R (R Z7485 u64 64) u110 110),Z2634,Z2634⟩,Z3641⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5509 u32 32) u96 96),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1572,Z6666,Z1572,Z1572⟩,⟨(R u53 Z2762 53),(R Z7764 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3873⟩,⟨⟨(R u53 Z1032 53),(R Z5663 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z6917,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2943 121),(R (R Z4463 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4592 u107 107) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1100,(R Z5707 u127 127),Z1100,Z1100⟩,⟨(R Z1975 u110 110),Z6976,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z304 u39 39),(R (R Z5075 u32 32) u96 96),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1274 121),Z6046,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,Z7299,Z2258,Z2258⟩,Z3465⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R Z6434 u110 110),Z1447,Z1447⟩,⟨Z2691,Z7586,Z2691,Z2691⟩,Z3730⟩,⟨⟨(R Z911 u66 66),(R (R (R Z5589 u32 32) u96 96) u107 107),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1734,Z6782,Z1734,Z1734⟩,⟨Z2859,(R (R Z7839 u64 64) u110 110),Z2859,Z2859⟩,(R Z4116 u79 79)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4683 u114 114) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1154,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1154,Z1154⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z7030 u64 64),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z352 4),Z5153,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u74 Z1326 74),Z6186,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z7369 u64 64),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3531⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5408,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1498,(R Z6517 u110 110),Z1498,Z1498⟩,⟨(R u53 Z2729 53),Z7688,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩,⟨⟨Z961,(R (R (R (R Z5617 u32 32) u96 96) u107 107) u109 109),Z961,Z961⟩,⟨Z1818,Z6830,Z1818,Z1818⟩,Z2907,Z4300⟩⟩,⟨⟨⟨Z175,(R Z4935 u79 79),Z175,Z175⟩,⟨Z1179,(R (R Z5829 u109 109) u124 124),Z1179,Z1179⟩,⟨Z2083,Z7194,Z2083,Z2083⟩,(R Z3209 u110 110)⟩,⟨⟨(R u65 Z424 65),Z5231,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z6270,Z1368,Z1368⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩,⟨⟨Z719,Z5468,Z719,Z719⟩,⟨Z1544,Z6606,Z1544,Z1544⟩,⟨(R u117 Z2750 117),(R Z7723 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3837⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R (R Z6880 u64 64) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2930 121),(R (R (R Z4437 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R (R Z4989 u32 32) u79 79) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1224,Z5962,Z1224,Z1224⟩,⟨(R Z2162 u10 10),Z7248,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3355⟩,⟨⟨Z512,(R Z5283 u107 107),Z512,Z512⟩,⟨Z1394,(R Z6334 u110 110),Z1394,Z1394⟩,⟨Z2649,(R Z7511 u64 64),Z2649,Z2649⟩,Z3671⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z6686 u64 64),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u117 Z2783 117),(R Z7781 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3877⟩,⟨⟨(R u117 Z1058 117),(R Z5669 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,Z6924,Z1935,Z1935⟩,(R u57 Z2947 57),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4500,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R (R Z5679 u107 107) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1947,Z6934,Z1947,Z1947⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z262 78),(R (R Z5013 u79 79) u109 109),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1234 u96 96),Z5982,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u74 Z2182 74),Z7266,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3375⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R Z5302 u114 114) u127 127),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1410,Z6358,Z1410,Z1410⟩,⟨Z2662,(R Z7527 u110 110),Z2662,Z2662⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z6719,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2808 53),(R Z7796 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3882⟩⟩,⟨⟨⟨Z88,(R (R Z4612 u107 107) u124 124),Z88,Z88⟩,⟨Z1114,(R (R Z5760 u107 107) u127 127),Z1114,Z1114⟩,⟨(R u103 Z2010 103),(R Z6988 u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u103 Z323 103),Z5105,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1282,Z6074,Z1282,Z1282⟩,⟨(R (R Z2292 u107 107) u124 124),Z7334,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3472⟩,⟨⟨Z599,Z5361,Z599,Z599⟩,⟨Z1470,Z6474,Z1470,Z1470⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7642 u64 64),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3739⟩,⟨⟨Z917,(R (R (R Z5595 u32 32) u96 96) u124 124),Z917,Z917⟩,⟨(R (R Z1761 u66 66) u114 114),Z6795,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R Z2884 u64 64),Z4176⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4700 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R Z5807 u107 107),Z1161,Z1161⟩,⟨(R u112 (R u103 Z2058 103) 112),Z7178,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,Z3178⟩,⟨⟨(R u68 Z367 68),(R (R Z5166 u109 109) u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u74 Z1334 74),Z6210,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R u112 (R u111 Z2488 111) 112),Z7412,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3548⟩,⟨⟨(R u78 Z692 78),(R (R Z5431 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1509,(R Z6530 u64 64),Z1509,Z1509⟩,⟨(R u117 Z2737 117),Z7699,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3799⟩,⟨⟨Z970,(R (R (R Z5623 u32 32) u96 96) u107 107),Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z6835 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2914 57),Z4376⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4964 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1192,(R Z5858 u114 114),Z1192,Z1192⟩,⟨(R u121 Z2117 121),(R Z7201 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u74 Z470 74),(R (R Z5237 u32 32) u96 96),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1376,Z6298,Z1376,Z1376⟩,⟨Z2581,(R Z7460 u64 64),Z2581,Z2581⟩,Z3602⟩,⟨⟨Z758,(R (R Z5485 u109 109) u124 124),Z758,Z758⟩,⟨Z1565,Z6630,Z1565,Z1565⟩,⟨(R u53 Z2755 53),(R Z7740 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3858⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1865,Z6908,Z1865,Z1865⟩,(R u121 Z2936 121),(R (R (R Z4448 u32 32) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4567 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1087,(R Z5693 u114 114),Z1087,Z1087⟩,⟨Z1957,Z6938,Z1957,Z1957⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z274 78),(R (R (R Z5028 u79 79) u107 107) u127 127),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1248 57),Z6002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u47 47),(R Z7282 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3384⟩,⟨⟨(R u4 Z555 4),(R (R Z5340 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1422,(R Z6386 u110 110),Z1422,Z1422⟩,⟨Z2668,Z7555,Z2668,Z2668⟩,Z3707⟩,⟨⟨Z882,(R (R Z5558 u107 107) u127 127),Z882,Z882⟩,⟨(R u65 Z1703 65),Z6753,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2821 53),Z7806,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4632 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,(R (R Z5776 u114 114) u124 124),Z1126,Z1126⟩,⟨(R u111 (R u103 Z2021 103) 111),(R Z7000 u64 64),(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,Z6094,Z1299,Z1299⟩,⟨(R Z2319 u47 47),Z7347,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3489⟩,⟨⟨(R Z620 u14 14),(R Z5386 u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1475,Z6496,Z1475,Z1475⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7663 u110 110),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3756⟩,⟨⟨Z941,(R (R (R Z5609 u32 32) u96 96) u109 109),Z941,Z941⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,Z2896,Z4240⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4728 u124 124) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,(R Z5812 u107 107),Z1167,Z1167⟩,⟨(R u112 (R u103 Z2065 103) 112),Z7182,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z379 68),(R (R Z5191 u124 124) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,(R Z6230 u64 64),Z1347,Z1347⟩,⟨(R u112 Z2498 112),(R Z7433 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3566⟩,⟨⟨Z707,(R (R (R Z5437 u32 32) u96 96) u114 114),Z707,Z707⟩,⟨Z1531,(R Z6554 u110 110),Z1531,Z1531⟩,⟨(R u117 Z2741 117),(R Z7704 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3826⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z6847 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2920 57),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1205,(R Z5865 u127 127),Z1205,Z1205⟩,⟨Z2137,Z7238,Z2137,Z2137⟩,Z3321⟩,⟨⟨(R u78 (R u74 Z478 74) 78),(R (R Z5243 u32 32) u96 96),(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨Z1387,Z6310,Z1387,Z1387⟩,⟨Z2613,(R Z7478 u64 64),Z2613,Z2613⟩,Z3633⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R Z5506 u124 124),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1569,(R Z6650 u64 64),Z1569,Z1569⟩,⟨(R u53 Z2759 53),(R Z7755 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3862⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),(R Z6913 u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2940 121),(R (R (R Z4459 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4580 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1097,(R Z5699 u124 124),Z1097,Z1097⟩,⟨(R Z1972 u110 110),(R Z6945 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2999⟩,⟨⟨Z295,(R Z5065 u109 109),Z295,Z295⟩,⟨(R u121 Z1265 121),Z6022,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z7296,Z2245,Z2245⟩,Z3427⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R Z1444 u124 124),Z6406,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2683,(R Z7577 u64 64),Z2683,Z2683⟩,Z3725⟩,⟨⟨Z891,Z5582,Z891,Z891⟩,⟨Z1724,(R Z6763 u64 64),Z1724,Z1724⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7829 u64 64) u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R (R Z4092 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4648 u109 109) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R Z5786 u124 124),Z1135,Z1135⟩,⟨Z2042,(R Z7021 u64 64),Z2042,Z2042⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1313 u10 10),Z6174,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2354,(R Z7358 u110 110),Z2354,Z2354⟩,Z3498⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5404 u114 114),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1495,Z6510,Z1495,Z1495⟩,⟨(R u53 Z2725 53),(R Z7677 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩,⟨⟨Z954,(R (R (R Z5614 u32 32) u96 96) u124 124),Z954,Z954⟩,⟨(R u103 Z1797 103),(R Z6825 u110 110),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2903,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4928 u79 79) u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1176,(R (R Z5823 u109 109) u114 114),Z1176,Z1176⟩,⟨Z2072,Z7191,Z2072,Z2072⟩,Z3206⟩,⟨⟨(R u1 Z404 1),(R (R Z5222 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1364,Z6250,Z1364,Z1364⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7439,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3583⟩,⟨⟨Z713,(R (R (R Z5442 u32 32) u96 96) u127 127),Z713,Z713⟩,⟨Z1535,(R Z6588 u110 110),Z1535,Z1535⟩,⟨(R u117 Z2745 117),(R Z7714 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3830⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z6861,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2927 57),(R (R (R Z4433 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1215,(R Z5871 u127 127),Z1215,Z1215⟩,⟨(R Z2159 u10 10),(R Z7244 u110 110),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3351⟩,⟨⟨Z493,Z5256,Z493,Z493⟩,⟨Z1391,Z6322,Z1391,Z1391⟩,⟨Z2635,Z7499,Z2635,Z2635⟩,Z3642⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5511 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1573,(R Z6670 u64 64),Z1573,Z1573⟩,⟨(R u53 Z2763 53),(R (R Z7765 u64 64) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3874⟩,⟨⟨(R u53 Z1038 53),(R Z5666 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6921,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 Z2944 121),(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4599 u107 107) u114 114),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1101,(R (R Z5755 u107 107) u114 114),Z1101,Z1101⟩,⟨(R Z1976 u110 110),(R Z6978 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z306 u39 39),Z5078,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u121 Z1276 121),Z6050,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u48 48),Z7300,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3467⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z5350 u32 32) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1448,Z6442,Z1448,Z1448⟩,⟨Z2692,(R Z7587 u64 64),Z2692,Z2692⟩,Z3733⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R (R Z5590 u32 32) u96 96) u109 109),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨Z1736,Z6785,Z1736,Z1736⟩,⟨Z2878,(R (R Z7845 u64 64) u110 110),Z2878,Z2878⟩,(R (R Z4120 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4684 u114 114) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1156,(R (R Z5802 u107 107) u114 114),Z1156,Z1156⟩,⟨(R Z2053 u39 39),(R (R Z7033 u64 64) u110 110),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z353 4),Z5155,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1327,Z6190,Z1327,Z1327⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z7379 u110 110),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3534⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R Z5409 u124 124),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1499,(R Z6518 u110 110),Z1499,Z1499⟩,⟨(R u53 Z2731 53),Z7691,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3786⟩,⟨⟨Z964,(R (R (R (R Z5619 u32 32) u96 96) u107 107) u114 114),Z964,Z964⟩,⟨(R u4 Z1822 4),Z6831,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2908,(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4936 u79 79) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1180,(R Z5830 u109 109),Z1180,Z1180⟩,⟨(R u57 Z2086 57),Z7195,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z5232 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z6274,Z1372,Z1372⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7444,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨Z722,(R (R Z5475 u107 107) u114 114),Z722,Z722⟩,⟨(R u78 Z1545 78),Z6610,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2751 117),(R Z7728 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3839⟩,⟨⟨(R u68 Z1002 68),(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z6901,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2931 121),(R (R (R Z4439 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R (R (R Z4990 u32 32) u79 79) u96 96) u127 127),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1229 u96 96),Z5966,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u74 Z2166 74),(R Z7253 u110 110),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3357⟩,⟨⟨Z514,(R (R Z5284 u107 107) u127 127),Z514,Z514⟩,⟨Z1398,Z6342,Z1398,Z1398⟩,⟨Z2658,Z7512,Z2658,Z2658⟩,Z3675⟩,⟨⟨(R u1 Z825 1),(R (R Z5516 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z6694 u110 110),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u117 Z2787 117),(R Z7783 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3878⟩,⟨⟨(R u117 Z1062 117),Z5670,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,Z6925,Z1937,Z1937⟩,(R u57 Z2948 57),Z4475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4504 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R (R Z5681 u109 109) u114 114),Z1070,Z1070⟩,⟨Z1948,Z6935,Z1948,Z1948⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z263 78),(R Z5019 u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),Z5986,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u110 110),(R Z7268 u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3376⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5312 u127 127),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R Z1415 u32 32),Z6362,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2665,(R Z7530 u64 64),Z2665,Z2665⟩,Z3692⟩,⟨⟨Z859,Z5530,Z859,Z859⟩,⟨(R u65 Z1689 65),Z6720,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2810 53),Z7797,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4616 u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,(R Z5766 u109 109),Z1123,Z1123⟩,⟨(R u111 (R u103 Z2012 103) 111),Z6990,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z328 u79 79),(R (R Z5115 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,Z6078,Z1288,Z1288⟩,⟨Z2313,(R Z7342 u64 64),Z2313,Z2313⟩,Z3473⟩,⟨⟨Z612,(R Z5362 u127 127),Z612,Z612⟩,⟨Z1471,(R Z6478 u110 110),Z1471,Z1471⟩,⟨(R Z2715 u114 114),Z7643,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3741⟩,⟨⟨Z935,(R (R Z5596 u32 32) u96 96),Z935,Z935⟩,⟨(R (R Z1762 u66 66) u114 114),Z6797,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R Z2885 u64 64),(R Z4179 u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4704,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R (R Z5808 u107 107) u124 124),Z1163,Z1163⟩,⟨(R u103 Z2059 103),Z7179,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z372 68),Z5183,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1336,Z6214,Z1336,Z1336⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7423,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3550⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z5433 u32 32) u96 96),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1518,(R Z6532 u64 64),Z1518,Z1518⟩,⟨(R u117 Z2738 117),Z7700,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3803⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z6838 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2916 57),Z4413⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1195,(R (R Z5860 u114 114) u124 124),Z1195,Z1195⟩,⟨(R u121 Z2119 121),Z7220,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u78 (R u74 Z472 74) 78),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨Z1381,Z6302,Z1381,Z1381⟩,⟨Z2582,Z7462,Z2582,Z2582⟩,Z3613⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5486 u109 109),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1566,Z6634,Z1566,Z1566⟩,⟨(R u53 Z2756 53),(R Z7744 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3859⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6909,Z1871,Z1871⟩,(R u121 Z2937 121),(R (R Z4452 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4568 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5694 u114 114),Z1088,Z1088⟩,⟨Z1963,Z6939,Z1963,Z1963⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z277 u66 66),(R (R Z5034 u79 79) u109 109),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u57 Z1253 57),Z6006,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2213,(R Z7283 u110 110),Z2213,Z2213⟩,Z3422⟩,⟨⟨(R u4 Z563 4),(R (R Z5342 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1441 u96 96),Z6394,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2671,(R Z7566 u64 64),Z2671,Z2671⟩,Z3710⟩,⟨⟨Z885,(R (R Z5560 u109 109) u114 114),Z885,Z885⟩,⟨Z1706,Z6756,Z1706,Z1706⟩,⟨(R u117 Z2833 117),(R Z7807 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3926⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4636 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,Z5779,Z1127,Z1127⟩,⟨(R u111 (R u103 Z2023 103) 111),(R Z7005 u110 110),(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1309 u10 10),(R Z6098 u64 64),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2320,(R Z7349 u110 110),Z2320,Z2320⟩,Z3491⟩,⟨⟨(R u78 Z631 78),(R (R Z5389 u107 107) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1476,Z6498,Z1476,Z1476⟩,⟨(R u53 Z2721 53),(R Z7666 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3763⟩,⟨⟨Z942,(R (R (R Z5611 u32 32) u96 96) u114 114),Z942,Z942⟩,⟨Z1779,Z6820,Z1779,Z1779⟩,Z2900,(R Z4243 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4904 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1169,(R (R Z5813 u107 107) u127 127),Z1169,Z1169⟩,⟨(R u112 Z2067 112),(R Z7184 u110 110),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3183⟩,⟨⟨Z384,(R (R Z5195 u32 32) u96 96),Z384,Z384⟩,⟨Z1349,Z6234,Z1349,Z1349⟩,⟨(R u112 Z2499 112),Z7434,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3568⟩,⟨⟨Z708,(R (R Z5439 u32 32) u96 96),Z708,Z708⟩,⟨(R u78 Z1532 78),Z6562,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2742 117),Z7706,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3827⟩,⟨⟨(R u4 Z982 4),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R Z6852 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2921 57),(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R Z5866 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2138,Z7239,Z2138,Z2138⟩,Z3331⟩,⟨⟨(R u78 (R u74 Z479 74) 78),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,⟨Z1388,Z6312,Z1388,Z1388⟩,⟨Z2620,(R Z7479 u110 110),Z2620,Z2620⟩,Z3635⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5507 u124 124) u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1570,Z6654,Z1570,Z1570⟩,⟨(R u53 Z2760 53),(R Z7758 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3866⟩,⟨⟨Z1023,(R (R (R (R Z5651 u32 32) u96 96) u124 124) u127 127),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6915,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u121 Z2941 121),(R (R (R Z4460 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4588 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,Z5700,Z1098,Z1098⟩,⟨Z1973,(R Z6958 u64 64),Z1973,Z1973⟩,(R u57 Z3000 57)⟩,⟨⟨Z302,Z5071,Z302,Z302⟩,⟨(R u121 Z1268 121),Z6034,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,Z7297,Z2252,Z2252⟩,Z3428⟩,⟨⟨(R u68 Z577 68),(R (R Z5347 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6426,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2684,Z7578,Z2684,Z2684⟩,Z3727⟩,⟨⟨Z895,(R Z5584 u124 124),Z895,Z895⟩,⟨Z1726,Z6768,Z1726,Z1726⟩,⟨(R u117 Z2845 117),Z7835,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4108 u79 79)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4676 u114 114),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1146,(R (R (R Z5790 u107 107) u109 109) u114 114),Z1146,Z1146⟩,⟨Z2046,(R Z7026 u64 64),Z2046,Z2046⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z5125 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1314 u10 10),Z6178,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2356,(R Z7361 u64 64),Z2356,Z2356⟩,Z3501⟩,⟨⟨(R u78 Z680 78),(R (R Z5405 u114 114) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1496,Z6513,Z1496,Z1496⟩,⟨(R u53 Z2726 53),(R Z7681 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩,⟨⟨Z956,(R (R Z5615 u32 32) u96 96),Z956,Z956⟩,⟨(R u103 Z1803 103),(R Z6828 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2904,(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4929 u79 79) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,(R (R (R Z5825 u109 109) u114 114) u124 124),Z1177,Z1177⟩,⟨(R u112 Z2073 112),Z7192,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5226 u107 107),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1366,Z6254,Z1366,Z1366⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7440 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3585⟩,⟨⟨Z716,(R Z5451 u124 124),Z716,Z716⟩,⟨(R u78 Z1536 78),Z6594,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 Z2747 117),(R Z7719 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3833⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z6862 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2928 57),(R (R (R Z4435 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨Z225,(R (R (R Z4987 u32 32) u79 79) u96 96),Z225,Z225⟩,⟨Z1218,(R (R Z5872 u124 124) u127 127),Z1218,Z1218⟩,⟨(R Z2160 u10 10),Z7246,(R Z2160 u10 10),(R Z2160 u10 10)⟩,Z3352⟩,⟨⟨Z500,(R (R Z5277 u107 107) u109 109),Z500,Z500⟩,⟨Z1392,Z6326,Z1392,Z1392⟩,⟨Z2639,Z7501,Z2639,Z2639⟩,Z3644⟩,⟨⟨Z811,(R (R (R Z5512 u32 32) u96 96) u107 107),Z811,Z811⟩,⟨Z1590,(R Z6674 u110 110),Z1590,Z1590⟩,⟨(R u117 Z2781 117),(R Z7768 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3875⟩,⟨⟨(R u117 Z1053 117),Z5667,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6922,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2945 121),(R (R (R Z4465 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4600 u107 107) u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,(R Z5756 u107 107),Z1102,Z1102⟩,⟨(R u111 (R u103 Z2005 103) 111),(R Z6981 u64 64),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,(R u57 Z3010 57)⟩,⟨⟨Z310,(R (R Z5089 u32 32) u96 96),Z310,Z310⟩,⟨(R u121 Z1277 121),Z6054,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u48 48),Z7301,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3469⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1450,Z6456,Z1450,Z1450⟩,⟨Z2698,(R Z7604 u64 64),Z2698,Z2698⟩,Z3735⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R (R (R Z5592 u32 32) u96 96) u114 114),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨Z1743,Z6787,Z1743,Z1743⟩,(R Z2880 u64 64),(R (R Z4137 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4688 u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1157,(R (R (R Z5804 u107 107) u114 114) u124 124),Z1157,Z1157⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z7036 u64 64),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z5157 u107 107) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u74 Z1328 74),Z6198,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7384 u110 110),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3540⟩,⟨⟨(R u78 Z686 78),(R Z5412 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1500,(R Z6519 u110 110),Z1500,Z1500⟩,⟨(R u53 Z2732 53),(R Z7693 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩,⟨⟨Z966,(R (R (R Z5620 u32 32) u96 96) u107 107),Z966,Z966⟩,⟨(R u4 Z1825 4),Z6832,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2909,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1181,(R (R Z5835 u109 109) u124 124),Z1181,Z1181⟩,⟨(R u57 Z2089 57),Z7196,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z428 65),Z5233,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z6278 u110 110),Z1373,Z1373⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7449 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩,⟨⟨(R Z728 u47 47),(R Z5476 u107 107),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u78 Z1546 78),(R Z6614 u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u117 Z2752 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3840⟩,⟨⟨(R u68 Z1004 68),(R (R Z5643 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z6902,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2932 121),(R (R (R Z4440 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4992 u79 79),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1230 u96 96),Z5970,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u74 Z2171 74),(R Z7256 u64 64),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3359⟩,⟨⟨Z515,(R (R Z5289 u109 109) u124 124),Z515,Z515⟩,⟨Z1403,(R Z6346 u64 64),Z1403,Z1403⟩,⟨Z2659,Z7513,Z2659,Z2659⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R (R Z5517 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z6698 u64 64) u110 110),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u117 Z2788 117),(R Z7786 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3879⟩,⟨⟨(R u117 Z1064 117),(R Z5671 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,Z6926,Z1939,Z1939⟩,(R u57 Z2949 57),(R Z4480 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4512 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R Z5685 u109 109),Z1076,Z1076⟩,⟨Z1949,Z6936,Z1949,Z1949⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z268 78),(R (R (R Z5026 u79 79) u107 107) u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1242 57),Z5990,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z7274 u110 110),Z2198,Z2198⟩,Z3378⟩,⟨⟨(R u4 Z551 4),(R (R Z5314 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1418,Z6374,Z1418,Z1418⟩,⟨Z2666,(R Z7538 u64 64),Z2666,Z2666⟩,Z3694⟩,⟨⟨Z864,(R Z5555 u107 107),Z864,Z864⟩,⟨(R u65 Z1692 65),Z6725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2817 53),Z7801,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4619 u107 107) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,(R Z5774 u114 114),Z1124,Z1124⟩,⟨(R u111 (R u103 Z2014 103) 111),(R Z6991 u64 64),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,(R u121 Z3040 121)⟩,⟨⟨Z334,(R (R Z5117 u32 32) u96 96),Z334,Z334⟩,⟨Z1289,Z6082,Z1289,Z1289⟩,⟨(R Z2316 u47 47),Z7343,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3475⟩,⟨⟨Z614,(R Z5376 u114 114),Z614,Z614⟩,⟨Z1472,Z6486,Z1472,Z1472⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7651 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3743⟩,⟨⟨Z938,(R (R (R Z5597 u32 32) u96 96) u127 127),Z938,Z938⟩,⟨(R (R Z1763 u66 66) u114 114),Z6798,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2894,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4724 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1164,(R (R Z5810 u107 107) u127 127),Z1164,Z1164⟩,⟨(R u112 (R u103 Z2061 103) 112),Z7180,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z5189 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1341,(R Z6218 u110 110),Z1341,Z1341⟩,⟨(R u112 (R u111 Z2490 111) 112),Z7428,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3553⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5434 u32 32) u96 96) u107 107),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6548,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u117 Z2739 117),(R Z7701 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3806⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z6839,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2917 57),Z4415⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4977 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1198,(R (R (R Z5861 u114 114) u124 124) u127 127),Z1198,Z1198⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7234 u110 110),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨(R u78 (R u74 Z473 74) 78),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,⟨Z1384,Z6305,Z1384,Z1384⟩,⟨Z2584,(R Z7464 u110 110),Z2584,Z2584⟩,Z3620⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5500 u124 124),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1567,(R Z6638 u110 110),Z1567,Z1567⟩,⟨(R u53 Z2757 53),(R Z7747 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3860⟩,⟨⟨(R u68 Z1013 68),(R (R Z5648 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),Z6910,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2938 121),(R (R Z4456 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,(R Z5696 u114 114),Z1090,Z1090⟩,⟨Z1969,Z6940,Z1969,Z1969⟩,(R u121 Z2979 121)⟩,⟨⟨Z281,(R Z5052 u79 79),Z281,Z281⟩,⟨(R u57 Z1254 57),Z6010,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2215 u47 47),(R Z7288 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3424⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6398 u64 64),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2677,Z7567,Z2677,Z2677⟩,Z3713⟩,⟨⟨Z887,(R Z5575 u114 114),Z887,Z887⟩,⟨Z1712,Z6758,Z1712,Z1712⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7810,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4640 u109 109) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,(R Z5780 u124 124),Z1128,Z1128⟩,⟨(R u103 Z2026 103),(R Z7008 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5122 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1311 u10 10),(R Z6100 u64 64),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2321 u47 47),(R Z7352 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3495⟩,⟨⟨(R u78 Z633 78),(R (R Z5396 u109 109) u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1485,Z6506,Z1485,Z1485⟩,⟨(R u53 Z2722 53),(R Z7672 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3775⟩,⟨⟨Z948,(R (R Z5612 u32 32) u96 96),Z948,Z948⟩,⟨(R Z1788 u39 39),Z6821,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2901,Z4248⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1172,(R (R Z5814 u107 107) u124 124),Z1172,Z1172⟩,⟨(R u112 Z2070 112),(R Z7187 u64 64),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3199⟩,⟨⟨Z387,Z5206,Z387,Z387⟩,⟨Z1358,Z6238,Z1358,Z1358⟩,⟨(R u112 Z2500 112),Z7435,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3575⟩,⟨⟨Z710,(R (R (R Z5440 u32 32) u96 96) u124 124),Z710,Z710⟩,⟨Z1533,Z6574,Z1533,Z1533⟩,⟨(R u117 Z2743 117),(R Z7708 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3828⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R Z6855 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2922 57),(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R (R Z5867 u124 124) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2147,Z7242,Z2147,Z2147⟩,Z3337⟩,⟨⟨(R u78 (R u74 Z485 74) 78),(R (R Z5245 u32 32) u96 96),(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,⟨Z1389,Z6314,Z1389,Z1389⟩,⟨Z2623,(R Z7484 u110 110),Z2623,Z2623⟩,Z3637⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5508 u127 127),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1571,(R Z6658 u110 110),Z1571,Z1571⟩,⟨(R u53 Z2761 53),(R Z7762 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3868⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),(R Z6916 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2942 121),(R (R Z4461 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4591 u107 107) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1099,(R Z5702 u124 124),Z1099,Z1099⟩,⟨(R Z1974 u110 110),(R Z6970 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z303 u39 39),(R Z5072 u127 127),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u121 Z1270 121),Z6042,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2256,Z7298,Z2256,Z2256⟩,Z3443⟩,⟨⟨(R u68 Z580 68),(R (R Z5348 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6430,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2689,Z7579,Z2689,Z2689⟩,Z3729⟩,⟨⟨Z901,(R (R Z5588 u32 32) u96 96),Z901,Z901⟩,⟨Z1729,Z6781,Z1729,Z1729⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7838 u110 110),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R (R Z4112 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4680 u114 114),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1151,(R (R Z5794 u107 107) u109 109),Z1151,Z1151⟩,⟨(R (R Z2051 u39 39) u48 48),Z7029,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u74 Z1317 74),Z6182,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2365,(R Z7366 u110 110),Z2365,Z2365⟩,Z3505⟩,⟨⟨(R u78 Z681 78),(R (R Z5407 u114 114) u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1497,Z6514,Z1497,Z1497⟩,⟨(R u53 Z2728 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3782⟩,⟨⟨Z958,(R (R (R Z5616 u32 32) u96 96) u127 127),Z958,Z958⟩,⟨(R Z1815 u107 107),Z6829,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2906,Z4268⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z4931 u79 79) u114 114),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1178,(R (R Z5826 u109 109) u114 114),Z1178,Z1178⟩,⟨(R u112 Z2076 112),Z7193,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5229 u114 114),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1367,Z6262,Z1367,Z1367⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7442,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3586⟩,⟨⟨Z717,Z5452,Z717,Z717⟩,⟨(R u78 Z1543 78),(R Z6600 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u117 Z2748 117),(R Z7722 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3835⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R Z6873 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2929 57),(R (R (R Z4436 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨Z228,(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124),Z228,Z228⟩,⟨Z1221,Z5954,Z1221,Z1221⟩,⟨(R Z2161 u10 10),(R Z7247 u64 64),(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3353⟩,⟨⟨Z506,(R (R Z5282 u107 107) u124 124),Z506,Z506⟩,⟨Z1393,Z6330,Z1393,Z1393⟩,⟨Z2647,Z7503,Z2647,Z2647⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6682,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u117 Z2782 117),(R Z7775 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3876⟩,⟨⟨(R u117 Z1056 117),Z5668,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z6923,Z1924,Z1924⟩,Z2946,(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4604 u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,(R (R Z5758 u107 107) u124 124),Z1105,Z1105⟩,⟨(R u103 Z2007 103),Z6982,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u103 Z311 103),(R Z5101 u127 127),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R u121 Z1279 121),Z6058,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2279 112),(R Z7303 u110 110),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3470⟩,⟨⟨(R u68 Z589 68),Z5353,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1459,Z6466,Z1459,Z1459⟩,⟨Z2699,Z7634,Z2699,Z2699⟩,Z3737⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R (R Z5593 u32 32) u96 96),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z1749,(R Z6789 u110 110),Z1749,Z1749⟩,(R Z2881 u64 64),(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4692 u114 114) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,(R (R Z5805 u107 107) u114 114),Z1158,Z1158⟩,⟨(R (R Z2055 u39 39) u48 48),Z7173,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z365 68),(R Z5161 u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u74 Z1330 74),Z6202,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u112 (R u111 Z2486 111) 112),(R (R Z7394 u64 64) u110 110),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3546⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5415 u124 124),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1505,Z6526,Z1505,Z1505⟩,⟨(R u53 Z2735 53),Z7695,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩,⟨⟨Z967,(R (R (R Z5621 u32 32) u96 96) u107 107),Z967,Z967⟩,⟨(R u4 Z1827 4),Z6833,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2910,(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R (R Z5837 u109 109) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z7197,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z5234 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,Z6286,Z1374,Z1374⟩,⟨Z2573,(R Z7452 u64 64),Z2573,Z2573⟩,Z3595⟩,⟨⟨(R Z729 u47 47),(R (R Z5478 u107 107) u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1548 u96 96),Z6622,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2753,(R Z7732 u64 64),Z2753,Z2753⟩,Z3841⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z6906,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2934 121),(R (R (R Z4445 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4994 u79 79) u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1232 u96 96),Z5974,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u74 Z2177 74),(R Z7261 u110 110),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3372⟩,⟨⟨(R Z540 u79 79),(R Z5290 u109 109),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1404,Z6350,Z1404,Z1404⟩,⟨Z2660,(R Z7521 u64 64),Z2660,Z2660⟩,Z3689⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6710 u64 64),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u117 Z2789 117),(R Z7790 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3880⟩,⟨⟨(R u117 Z1065 117),(R Z5675 u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,(R Z6928 u110 110),Z1942,Z1942⟩,(R u57 Z2950 57),(R Z4484 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24808 ok24808)
