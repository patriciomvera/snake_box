import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s28865 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94566926499884) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 1116991671687921716) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125297806) (lf 140752723509296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566517) (lf 1153022669743390742) (lf 8389566517) (lf 8389566517))) (node (node (lf 1646725) (lf 1080981567239487574) (lf 1646725) (lf 1646725)) (node (lf 1080961228892078224) (lf 136347898544186) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12691792317210438467608) (lf 5682272791614206427148) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3383707) (lf 7674692299359418548256) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 1035926877187244060) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 125352782299236) (lf 16711622837) (lf 16711622837)) (node (lf 131407277777063) (lf 5903651735997144842254) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 1153035866164822072) (lf 3547567) (lf 3547567))) (node (node (lf 2214813711) (lf 94564442914860) (lf 2214813711) (lf 2214813711)) (node (lf 8486466154191170060422) (lf 1022405086409916438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 6789122476433113088020) (lf 7315497005) (lf 7315497005)) (lf 3187075))) (node (node (node (lf 1138823) (lf 98965106671668) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 8486529193584326639668) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461164236816) (lf 1022435875286089788) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712130775) (lf 7674566195271317061658) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403045515) (lf 125352782102533) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337380) (lf 136347764326476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 7231844329804901122060) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 7969930276531855818784) (lf 3277077) (lf 3277077))) (node (node (lf 12147925139) (lf 117653516156956) (lf 12147925139) (lf 12147925139)) (node (lf 68723570745373) (lf 1022408384273760268) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500754985) (lf 8560009904213916385294) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359055) (lf 7969885260326791331908) (lf 3359055) (lf 3359055))) (node (node (lf 6509830161) (lf 1026915281362780204) (lf 6509830161) (lf 6509830161)) (node (lf 14564270279) (lf 1022420479841370138) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 1153012774004375572) (lf 16175194319) (lf 16175194319)) (lf 8925855751))) (node (node (node (lf 1155205) (lf 9060319290) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 6443073594) (lf 103915728511117) (lf 103915728511117)) (node (lf 2007189) (lf 1022439174492110918) (lf 2007189) (lf 2007189)) (node (lf 136905641238745) (lf 7969840201240773361690) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 94567664820356) (lf 8456732677) (lf 94567664820356) (lf 94567664820356)) (node (lf 9002857885867424645268) (lf 1080977168723214414) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401457315872) (lf 1153022669072302092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195173) (lf 8560118002699601379364) (lf 3195173) (lf 3195173))) (node (node (lf 3825410069) (lf 1080981565829988380) (lf 3825410069) (lf 3825410069)) (node (lf 12685025441) (lf 1022407284896333838) (lf 12685025441) (lf 12685025441)) (node (lf 9150666052579048063144) (lf 7674692289463813898254) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440993)) (node (node (lf 99517413499043) (lf 113254932627502) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663115) (lf 1022435873407041568) (lf 1663115) (lf 1663115)) (node (lf 132507057660081) (lf 8191327227616722354196) (lf 132507057660081) (lf 132507057660081)) (lf 117653515763719))) (node (node (node (lf 204805) (lf 117656670355532) (lf 204805) (lf 204805)) (node (lf 11142328842320922066958) (lf 126450683084858) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804250415303) (lf 6493893502061884063756) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 6936723457217891975200) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5435957261) (lf 3892690972) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675349635222) (lf 125352782102624) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 107598678076771388835266596) (lf 7305577264003856629774) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326257) (lf 8191183127821809025072) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 1117019159478976540) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 1022401787740766228) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958091) (lf 5903633724897170210836) (lf 1958091) (lf 1958091)) (lf 3457387)) (node (node (lf 1035920284480454790) (lf 131948912312366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644899552838074382) (lf 1022418281623388198) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 7674566193072293806102) (lf 974899) (lf 974899)) (lf 9060712476)))) (node (node (node (node (lf 286727) (lf 3892690951) (lf 286727) (lf 286727)) (node (lf 15637815465) (lf 98962489573428) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 1022425979412856888) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 1153029266813255702) (lf 2040053) (lf 2040053))) (node (node (lf 1384601) (lf 126452763508832) (lf 1384601) (lf 1384601)) (node (lf 3959840787) (lf 117654187327564) (lf 3959840787) (lf 3959840787)) (node (lf 16711885015) (lf 1153003977374351372) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 1153024869437767712) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 98964502642716) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 1117019159881777254) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135805189808295) (lf 7231817309306648477710) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260741) (lf 7674728343549600366652) (lf 3260741) (lf 3260741))) (node (node (lf 6375612431) (lf 94566321963052) (lf 6375612431) (lf 6375612431)) (node (lf 4899528773) (lf 1022424877619511318) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7969714097152671875092) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 1204363) (lf 98964972765236) (lf 1204363) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 8855473082258443518004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912791167120) (lf 1044959920737026108) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023639) (lf 1153009475872096282) (lf 2023639) (lf 2023639))) (node (node (lf 13624369291) (lf 1117019159478976517) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995733) (lf 8412679181188222074958) (lf 103915996995733) (lf 103915996995733)) (node (lf 8523620447) (lf 8560009903114404757516) (lf 8523620447) (lf 8523620447)) (node (lf 3211543) (lf 8191327234213792120864) (lf 3211543) (lf 3211543))) (node (node (lf 5838675991) (lf 8456339484) (lf 5838675991) (lf 5838675991)) (node (lf 1548465) (lf 1022420478901846028) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 1153011674090078222) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244369) (lf 8560226106682844512324) (lf 3244369) (lf 3244369))) (node (node (lf 10805772432) (lf 1035922480751755308) (lf 10805772432) (lf 10805772432)) (node (lf 15638012101) (lf 1022435873004388378) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 6936804515414115024916) (lf 62129454063665) (lf 62129454063665)) (lf 94560953008135))) (node (node (node (lf 122887) (lf 6442926087) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 8322121786) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1044959922079203408) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956054201) (lf 7969876230037792391194) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 81605370723237347941498886) (lf 810742494416699420) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515671) (lf 1080981565830070358) (lf 1515671) (lf 1515671)) (node (lf 827491) (lf 8560136003903971360780) (lf 827491) (lf 827491)) (node (lf 3162407) (lf 8191201135623248773156) (lf 3162407) (lf 3162407))) (node (node (lf 5973155865) (lf 125351037239324) (lf 5973155865) (lf 5973155865)) (node (lf 17248493745) (lf 846754801915494414) (lf 17248493745) (lf 17248493745)) (node (lf 9150666052578913616040) (lf 1153029266276384782) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375461)) (node (node (lf 125906229502117) (lf 126450682773550) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827885064449117683724) (lf 1022408385884373028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419117745) (lf 6493947550754970746902) (lf 141303419117745) (lf 141303419117745)) (lf 9060483100))) (node (node (node (lf 335897) (lf 131950321729612) (lf 335897) (lf 335897)) (node (lf 62125695688721) (lf 8456503354) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116066455) (lf 1152999579327774732) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529118) (lf 6936768493214165762080) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731956877) (lf 125351036829724) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058262892584) (lf 131949717749856) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 128108474179749) (lf 5903633721598635327502) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178809) (lf 1153029268558086192) (lf 3178809) (lf 3178809))) (node (node (lf 18143888236557) (lf 131949717749788) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940561512800755716) (lf 1022413882368851988) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1663147) (lf 1153003977911222292) (lf 1663147) (lf 1663147)) (lf 3441009)) (node (node (lf 3825541159) (lf 125352782102574) (lf 3825541159) (lf 3825541159)) (node (lf 114912858267791) (lf 1022425978204897318) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 1153009475603660822) (lf 2023669) (lf 2023669)) (lf 9060728860)))) (node (node (node (node (lf 548875) (lf 8926265390) (lf 548875) (lf 548875)) (node (lf 3959791659) (lf 8855364995867386429492) (lf 3959791659) (lf 3959791659)) (node (lf 53331750395977) (lf 1044959920468590648) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007221) (lf 1153040261929697302) (lf 2007221) (lf 2007221))) (node (node (lf 1138699) (lf 8456503303) (lf 1138699) (lf 1138699)) (node (lf 1466531) (lf 131948912312396) (lf 1466531) (lf 1466531)) (node (lf 1117012018962432152) (lf 6936669403027247153164) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3244301) (lf 8191237162221244547104) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 6442926108) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 131949852065904) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908841) (lf 1153006176531857422) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1153030368875036732) (lf 3211591) (lf 3211591))) (node (node (lf 6375530511) (lf 927836089694666796) (lf 6375530511) (lf 6375530511)) (node (lf 5436416069) (lf 1022439171270885398) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 6493992585651732906004) (lf 7584210991) (lf 7584210991)) (lf 3539325))) (node (node (node (lf 1597587) (lf 1080962875541815348) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 9150666023434607001652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1777861) (lf 1022425980218163268) (lf 1777861) (lf 1777861)) (node (lf 66527500640313) (lf 6789149501329412243482) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 80999653353768227677749252) (lf 126452763705446) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973625493) (lf 963883578277150798) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523604047) (lf 7231862344203410636812) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 1153049058693939232) (lf 3326231) (lf 3326231))) (node (node (lf 14429642899) (lf 1035941170838618140) (lf 14429642899) (lf 14429642899)) (node (lf 1515681) (lf 1022435872064864268) (lf 1515681) (lf 1515681)) (node (lf 136904835916005) (lf 7674638246268285353998) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211609) (lf 1153043563685855302) (lf 3211609) (lf 3211609))) (node (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 8560262142083443769540) (lf 1022408385615937568) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419363561) (lf 7674692292762348781588) (lf 141303419363561) (lf 141303419363561)) (lf 98964972404764))) (node (node (node (lf 1171591) (lf 126452763508794) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1080977167783411770) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 140752723837016) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 1153049058291286042) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 113259295359110) (lf 94564442800156) (lf 113259295359110) (lf 113259295359110)) (node (lf 16577405079) (lf 1026938371241181270) (lf 16577405079) (lf 16577405079)) (node (lf 1876195) (lf 8560172032700990390284) (lf 1876195) (lf 1876195)) (node (lf 3326247) (lf 6789194543922755797030) (lf 3326247) (lf 3326247))) (node (node (lf 14563877015) (lf 8322285596) (lf 14563877015) (lf 14563877015)) (node (lf 1597507) (lf 1022431474152505358) (lf 1597507) (lf 1597507)) (node (lf 909355) (lf 8191291195521168441358) (lf 909355) (lf 909355)) (lf 3539301)) (node (node (lf 8412526040113556504708) (lf 8456192046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232238784583) (lf 1022420480512458788) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464107209818288) (lf 7305604289999667413014) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 126452763508764))) (node (node (node (lf 1106053) (lf 1080977169192976462) (lf 1106053) (lf 1106053)) (node (lf 11216124826914660876304) (lf 1080990361923141690) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108004270018969750) (lf 6493920523659648335884) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14093884496544902529118) (lf 1153018272367902752) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805715085) (lf 8321875996) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289616048152) (lf 8456732768) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003056068993060733092) (lf 6936651389728249266190) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309881) (lf 1153043562209460272) (lf 3309881) (lf 3309881))) (node (node (lf 33537051025421) (lf 8456732700) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 1022424877485293588) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 6936669407425293664276) (lf 8389533805) (lf 8389533805)) (lf 3424627)) (node (node (lf 7046766629) (lf 136347764326446) (lf 7046766629) (lf 7046766629)) (node (lf 122609439695047) (lf 140752723427366) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023603) (lf 6789149499130388987926) (lf 2023603) (lf 2023603)) (lf 94566925942828)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950321729582) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 1035926877187604532) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192777) (lf 891816086956720188) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 6493974574551758274586) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 1117018059967332357) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 125352782102604) (lf 33538930286613) (lf 33538930286613)) (node (lf 14966939803) (lf 1153006176397639692) (lf 14966939803) (lf 14966939803)) (node (lf 3162383) (lf 7969885240535582031904) (lf 3162383) (lf 3162383))) (node (node (lf 83417800140907063963435012) (lf 136347495383068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 1022399588180606988) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273498665) (lf 7231844330904412749838) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342663) (lf 8191327249606954909756) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 1080958476085887020) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 1022408385213284378) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 7674584206371291693076) (lf 8523735119) (lf 8523735119)) (lf 3441023))) (node (node (node (lf 106501) (lf 98964973010996) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 1116991672091082804) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564237461) (lf 1044959921273897028) (lf 14564237461) (lf 14564237461)) (node (lf 141303956300009) (lf 1153018271965249562) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 95117487743115) (lf 131949851967495) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759972) (lf 8855464089352839921742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690018337) (lf 6936768482219049484300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 8560081973902582349860) (lf 3211553) (lf 3211553))) (node (node (lf 2214797335) (lf 113258154016796) (lf 2214797335) (lf 2214797335)) (node (lf 2105505) (lf 1022398488803180558) (lf 2105505) (lf 2105505)) (node (lf 132506789388489) (lf 6936804512115580141582) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342681) (lf 1153043564893814872) (lf 3342681) (lf 3342681))) (node (node (lf 55528357437477) (lf 1080962874132037678) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198019) (lf 1022420480244023328) (lf 13893198019) (lf 13893198019)) (node (lf 141303419347177) (lf 1153024868632461332) (lf 141303419347177) (lf 141303419347177)) (lf 9060319260))) (node (node (node (lf 57349) (lf 8926494778) (lf 57349) (lf 57349)) (node (lf 26941189349391) (lf 1080981565829988410) (lf 26941189349391) (lf 26941189349391)) (node (lf 103367511432038389123694614) (lf 5460875833932270125068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 6936714450018637217824) (lf 1024123) (lf 1024123))) (node (node (lf 3288473615) (lf 1116987273641295900) (lf 3288473615) (lf 3288473615)) (node (lf 1368215) (lf 1117010363654537302) (lf 1368215) (lf 1368215)) (node (lf 1876069) (lf 5534689832924518449166) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 1153022670817132582) (lf 3211569) (lf 3211569))) (node (node (lf 12416458905) (lf 1117018059967332380) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 140747018625038) (lf 13356277955) (lf 13356277955)) (node (lf 1941731) (lf 8560289127390813863950) (lf 1941731) (lf 1941731)) (lf 3309929)) (node (node (lf 88859811084653856798556166) (lf 113256140750894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232104501263) (lf 1022439172210409508) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 6493974572352735019030) (lf 958563) (lf 958563)) (lf 136348502523932))) (node (node (node (lf 1646727) (lf 1026938371710943318) (lf 1646727) (lf 1646727)) (node (lf 16174686381) (lf 1117024657037197370) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 7969660049559096819724) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 8191183119025716002848) (lf 3195139) (lf 3195139))) (node (node (lf 14027071633) (lf 927840484519739420) (lf 14027071633) (lf 14027071633)) (node (lf 1515689) (lf 1080989263216902244) (lf 1515689) (lf 1515689)) (node (lf 108203214782563847118798918) (lf 7969669057857863204878) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 1153024871048380472) (lf 3473723) (lf 3473723))) (node (node (lf 33537050976269) (lf 810742494819418156) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486173379) (lf 1022439171136667668) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693645) (lf 8559982885914686996500) (lf 7315693645) (lf 7315693645)) (lf 3375481)) (node (node (lf 11342766245) (lf 927840484519788596) (lf 11342766245) (lf 11342766245)) (node (lf 131406606491791) (lf 1022431476434206768) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389599349) (lf 1153018271696814102) (lf 8389599349) (lf 8389599349)) (lf 1026915281966759980))))) (node (node (node (node (node (lf 548869) (lf 98964972404782) (lf 548869) (lf 548869)) (node (lf 12416524453) (lf 98964368474164) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125265038) (lf 846777891659677752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564533) (lf 7674692293861860409366) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253521) (lf 1117010364392734806) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 8456732730) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 5903633720499123699724) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3178761) (lf 7969840204539308245024) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 1080962874132037660) (lf 1812111379) (lf 1812111379)) (node (lf 11585104750433446281258) (lf 1080990362728530022) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 135805324288199) (lf 6493947546356924235790) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 1153040264211398712) (lf 3178821) (lf 3178821))) (node (node (lf 6375612443) (lf 1026915279751823404) (lf 6375612443) (lf 6375612443)) (node (lf 8486466157489772093574) (lf 1022408384944848918) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177957) (lf 6936696429023057936404) (lf 16175177957) (lf 16175177957)) (lf 3219847))) (node (node (node (lf 1204359) (lf 98964972601396) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 8855464075059188760628) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178595529) (lf 999902478013808700) (lf 132505178595529) (lf 132505178595529)) (node (lf 2040055) (lf 7969714100451206758426) (lf 2040055) (lf 2040055))) (node (node (lf 11476787339) (lf 125353252077668) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 136347898544204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510338135) (lf 7674566187574735667212) (lf 6510338135) (lf 6510338135)) (node (lf 3293461) (lf 8191291205416773091360) (lf 3293461) (lf 3293461))) (node (node (lf 12147957909) (lf 6443073564) (lf 12147957909) (lf 12147957909)) (node (lf 12685058221) (lf 1022413881831981068) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642341) (lf 1153009475066789902) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408207) (lf 8560181070686570725444) (lf 3408207) (lf 3408207))) (node (node (lf 53328528777241) (lf 1026915281496997932) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638012103) (lf 1022424877887946778) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 6936768486617095995412) (lf 16040911055) (lf 16040911055)) (lf 98965106622469))) (node (node (node (lf 1220741) (lf 113258757996602) (lf 1220741) (lf 1220741)) (node (lf 130304007577741) (lf 126450682921018) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443285653) (lf 1044959921408114758) (lf 16443285653) (lf 16443285653)) (node (lf 136905641238713) (lf 8191201130125690634266) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1171471) (lf 8926511228) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 1117005965608026190) (lf 1515699) (lf 1515699)) (node (lf 1585320401457250336) (lf 7674692288364302270476) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 1153022670682914852) (lf 3227941) (lf 3227941))) (node (node (lf 5972893717) (lf 1117010363385823260) (lf 5972893717) (lf 5972893717)) (node (lf 17248526513) (lf 1022408384407977998) (lf 17248526513) (lf 17248526513)) (node (lf 8855486620552901755048) (lf 8191201123528620867598) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473761)) (node (node (lf 125906229436579) (lf 117653516009518) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 1022439171941974048) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314385) (lf 1153043560330412052) (lf 141303419314385) (lf 141303419314385)) (lf 6442680325))) (node (node (node (lf 204817) (lf 8926265420) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 131948912312378) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 6936615359831718608908) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756220) (lf 8191102054232423186464) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3288604689) (lf 5100650524) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 1080990361923141728) (lf 1515577) (lf 1515577)) (node (lf 130307766132933) (lf 8191020979543525720078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 8560118009296671146032) (lf 3375413) (lf 3375413))) (node (node (lf 3959660571) (lf 126452159528988) (lf 3959660571) (lf 3959660571)) (node (lf 11953832472922519257092) (lf 1022405086275698708) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958059) (lf 6789077440436839301140) (lf 1958059) (lf 1958059)) (lf 3285391)) (node (node (lf 1384489) (lf 136347495694382) (lf 1384489) (lf 1384489)) (node (lf 122609573945547) (lf 846767996055027750) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059)) (lf 8455946245)))) (node (node (node (node (lf 548871) (lf 9060171822) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 1080962874132234292) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 1022431476971077688) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114357) (lf 1153030366324899862) (lf 16712114357) (lf 16712114357))) (node (node (lf 1646745) (lf 131950321729632) (lf 1646745) (lf 1646745)) (node (lf 1482931) (lf 117656066375756) (lf 1482931) (lf 1482931)) (node (lf 14564384921) (lf 5903651734897633214476) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 7305793446681575456800) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 5100748828) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 126452293927014) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870068535266394310) (lf 7305604285601620901902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293509) (lf 7969876248729490063420) (lf 3293509) (lf 3293509))) (node (node (lf 1812127759) (lf 94566456180780) (lf 1812127759) (lf 1812127759)) (node (lf 5436416071) (lf 1022425977131155478) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 8191075026037589147668) (lf 7584211047) (lf 7584211047)) (lf 3441021))) (node (node (node (lf 1335435) (lf 98962489376775) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 9150620987438333214772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131955422773392) (lf 140750105632828) (lf 131955422773392) (lf 131955422773392)) (node (lf 2039929) (lf 6789140494130157486106) (lf 2039929) (lf 2039929))) (node (node (lf 7453250302387237781643) (lf 126452159528965) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 8486466157483194499150) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364418639) (lf 1153009474932572172) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 1153040262600785952) (lf 3227927) (lf 3227927))) (node (node (lf 5838659603) (lf 963883575726948380) (lf 5838659603) (lf 5838659603)) (node (lf 1548449) (lf 1022424876948422668) (lf 1548449) (lf 1548449)) (node (lf 108807751456828358694338600) (lf 6789149494732342476814) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342673) (lf 1153035866970128452) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 1080958476891324460) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1044959918455324698) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 7674674278363839266836) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94567060045852))) (node (node (node (lf 188423) (lf 9060483130) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 8456339514) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232775720983) (lf 140752723771472) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 1153035864151556122) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 79174434898054) (lf 94561892663324) (lf 79174434898054) (lf 79174434898054)) (node (lf 2023609) (lf 117656066457686) (lf 2023609) (lf 2023609)) (node (lf 843875) (lf 1153024868095590412) (lf 843875) (lf 843875)) (node (lf 3211559) (lf 1153024869706203172) (lf 3211559) (lf 3211559))) (node (node (lf 10268893333) (lf 126450683084828) (lf 10268893333) (lf 10268893333)) (node (lf 17248493729) (lf 1022420479036063758) (lf 17248493729) (lf 17248493729)) (node (lf 909421) (lf 7969885230639977381902) (lf 909421) (lf 909421)) (lf 3391845)) (node (node (lf 6641602578041397330052) (lf 131948912001070) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386380) (lf 1022413883442593828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107210014928) (lf 6789095455934860443670) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 125351036682245))) (node (node (node (lf 598041) (lf 136348368306252) (lf 598041) (lf 598041)) (node (lf 11215841098488869093392) (lf 1035953265466703930) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568621101254) (lf 5682263784414951669772) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1720444884832141422) (lf 7674638256163890004000) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805715087) (lf 126450682675228) (lf 10805715087) (lf 10805715087)) (node (lf 1405189058262892568) (lf 131949851967584) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 9003074085041039229124) (lf 6124994650483552600078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211577) (lf 1153030368069730352) (lf 3211577) (lf 3211577))) (node (node (lf 33537319477275) (lf 131949851967516) (lf 33537319477275) (lf 33537319477275)) (node (lf 15369543875) (lf 1022418280415428628) (lf 15369543875) (lf 15369543875)) (node (lf 1071986468854513834) (lf 5903651739295679725588) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3457393)) (node (node (lf 7046766631) (lf 126452293746734) (lf 7046766631) (lf 7046766631)) (node (lf 131406606508239) (lf 1022431475763118118) (lf 131406606508239) (lf 131406606508239)) (node (lf 2007267) (lf 6789140491931134230550) (lf 2007267) (lf 2007267)) (lf 94566925844524)))) (node (node (node (node (lf 286739) (lf 6442827783) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 927840487606960180) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192781) (lf 140752723574840) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 8560289131788860375062) (lf 2023543) (lf 2023543))) (node (node (lf 1006739467) (lf 1035953267547095140) (lf 1006739467) (lf 1006739467)) (node (lf 1466515) (lf 136347495694412) (lf 1466515) (lf 1466515)) (node (lf 1827019) (lf 7969687071156861091852) (lf 1827019) (lf 1827019)) (node (lf 3260685) (lf 8560172043696106668064) (lf 3260685) (lf 3260685))) (node (node (lf 801725406134829203) (lf 125351036928028) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 68723570860085) (lf 136347898577016) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243941) (lf 6493974567954688507918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227975) (lf 7969930291925018607676) (lf 3227975) (lf 3227975))) (node (node (lf 1288081172622163990) (lf 963864886579478572) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 5973286981) (lf 1044959918186889238) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 6789140490831622602772) (lf 8523735143) (lf 8523735143)) (lf 3359103))) (node (node (node (lf 1597603) (lf 1116991672560844852) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 1080962874937835572) (lf 97318390292645) (lf 97318390292645)) (node (lf 2007257) (lf 1022431477776384068) (lf 2007257) (lf 2007257)) (node (lf 13872496543863466164312) (lf 6936723453919357091866) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81000833945388945089052676) (lf 131950321827952) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915996881045) (lf 963883578411368526) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038159) (lf 1153011673955860492) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 1153012775078117412) (lf 3490077) (lf 3490077))) (node (node (lf 963853893275631750) (lf 1080977167783411740) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2105529) (lf 1022439170599796748) (lf 2105529) (lf 2105529)) (node (lf 136905372803303) (lf 7969786151448175050766) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227993) (lf 8560262142076933308496) (lf 3227993) (lf 3227993))) (node (node (lf 11476983971) (lf 94566456721452) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 1022413883174158368) (lf 5302231115) (lf 5302231115)) (node (lf 132507192074449) (lf 7969840197942238478356) (lf 132507192074449) (lf 132507192074449)) (lf 98959536390151))) (node (node (node (lf 1237127) (lf 131950455947322) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 113258019799098) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426780905495) (lf 1044959923018727518) (lf 65426780905495) (lf 65426780905495)) (node (lf 9187586568371679461560) (lf 6125057710773940551712) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1187857) (lf 1026915279751708700) (lf 1187857) (lf 1187857)) (node (lf 1466535) (lf 1035945570495938646) (lf 1466535) (lf 1466535)) (node (lf 1892579) (lf 1153035863212032012) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 8560081975002093977638) (lf 3440941) (lf 3440941))) (node (node (lf 10805780629) (lf 8456503324) (lf 10805780629) (lf 10805780629)) (node (lf 4765294659) (lf 1022435872199081998) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 1153035863346249742) (lf 614443) (lf 614443)) (lf 3424615)) (node (node (lf 8412526040113757855876) (lf 113254932774958) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535523106831) (lf 1022424878559035428) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464106941382832) (lf 7674539171474529533974) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 126452897726492))) (node (node (node (lf 1187975) (lf 113258624155726) (lf 1187975) (lf 1187975)) (node (lf 11879686313) (lf 1117019159478976570) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553853078) (lf 6789068428839538032652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018097) (lf 6936804522011184791584) (lf 17249018097) (lf 17249018097))) (node (node (lf 11879456909) (lf 8456093724) (lf 11879456909) (lf 11879456909)) (node (lf 1515701) (lf 9150621013826612281444) (lf 1515701) (lf 1515701)) (node (lf 9003074083391570215076) (lf 7231799294908138962958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 1153049059767681072) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 94561892679724) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687948871) (lf 1022425976996937748) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 7674539170375017906196) (lf 7584194637) (lf 7584194637)) (lf 3195253)) (node (node (lf 3825606697) (lf 136347898544174) (lf 3825606697) (lf 3825606697)) (node (lf 122609439694991) (lf 1022418282294476848) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763)) (lf 94566926090284)))) (node (node (node (node (lf 1138821) (lf 8926494766) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1080962874132398132) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1022425979681292348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 6789122479731647971354) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403029131) (lf 1117018060839911524) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 126452293746764) (lf 31339638464533) (lf 31339638464533)) (node (lf 14899822746) (lf 6493974566855176880140) (lf 14899822746) (lf 14899822746)) (node (lf 3178773) (lf 8191246169420499304480) (lf 3178773) (lf 3178773))) (node (node (lf 10182728842672787832836) (lf 8321974300) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661785629) (lf 1022401787203895308) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642343) (lf 7674566188674247294990) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375437) (lf 1153040264479834172) (lf 3375437) (lf 3375437))) (node (node (lf 2214830105) (lf 94566322274348) (lf 2214830105) (lf 2214830105)) (node (lf 7047159881) (lf 1022413882771505178) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 1153011674492731412) (lf 8523735087) (lf 8523735087)) (lf 3473791))) (node (node (node (lf 172037) (lf 5100748805) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 98964503232564) (lf 103915728511141) (lf 103915728511141)) (node (lf 16443449493) (lf 140752723673156) (lf 16443449493) (lf 16443449493)) (node (lf 141303956299993) (lf 6936804518712649908250) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 774698310208405636) (lf 136347764326405) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 1026933973194670158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 1153018272636338212) (lf 3244321) (lf 3244321))) (node (node (lf 3825410071) (lf 117654187327516) (lf 3825410071) (lf 3825410071)) (node (lf 12685090993) (lf 1022399588314824718) (lf 12685090993) (lf 12685090993)) (node (lf 136905372803273) (lf 7305739393590442262542) (lf 136905372803273) (lf 136905372803273)) (node (lf 3318163) (lf 1153049062854688862) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 98964368425006) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695947) (lf 1022424878290599968) (lf 1695947) (lf 1695947)) (node (lf 132507057856721) (lf 8191237155624174780436) (lf 132507057856721) (lf 132507057856721)) (lf 113254932381701))) (node (node (node (lf 139271) (lf 9060712506) (lf 139271) (lf 139271)) (node (lf 26941189316623) (lf 1117010363385823290) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881991) (lf 5534662810227242549260) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 7674584212968361459744) (lf 1040507) (lf 1040507))) (node (node (lf 5435957263) (lf 94566321848348) (lf 5435957263) (lf 5435957263)) (node (lf 2023591) (lf 117656200904790) (lf 2023591) (lf 2023591)) (node (lf 57731139018789) (lf 5682263785514463297550) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 8191201136722760400934) (lf 3244337) (lf 3244337))) (node (node (lf 14563942553) (lf 125352647884828) (lf 14563942553) (lf 14563942553)) (node (lf 13624729795) (lf 140752723230734) (lf 13624729795) (lf 13624729795)) (node (lf 1941707) (lf 1153043559927758862) (lf 1941707) (lf 1941707)) (lf 3342697)) (node (node (lf 10847144904496058220550) (lf 113258154016814) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028197523471) (lf 1044959919126413348) (lf 61028197523471) (lf 61028197523471)) (node (lf 958547) (lf 6789122477532624715798) (lf 958547) (lf 958547)) (lf 8321728517))) (node (node (node (lf 1187973) (lf 1026938371845161046) (lf 1187973) (lf 1187973)) (node (lf 132503030833297) (lf 131949717749818) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348761) (lf 8191020978444014092300) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 8560118000500578123808) (lf 3227907) (lf 3227907))) (node (node (lf 14027202705) (lf 963869282075574300) (lf 14027202705) (lf 14027202705)) (node (lf 1515673) (lf 1080989263351119972) (lf 1515673) (lf 1515673)) (node (lf 108203214782563847118798886) (lf 8191029986742780477454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 1153029269094957112) (lf 3506491) (lf 3506491))) (node (node (lf 10478020867438799962124) (lf 810742497369554988) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023109831) (lf 1044959918052671508) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693613) (lf 1153006176934510612) (lf 7315693613) (lf 7315693613)) (lf 3408249)) (node (node (lf 11879653543) (lf 98962489425972) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125297862) (lf 1022435874480783408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131109) (lf 6936804516513626652694) (lf 8121131109) (lf 8121131109)) (lf 1080958476085460999))))) (node (node (node (node (node (lf 90119) (lf 3892690949) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 98964502691892) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092016033906830) (lf 1022420481854636088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566708) (lf 8191201127926667378710) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1384593) (lf 117656670666838) (lf 1384593) (lf 1384593)) (node (lf 3959857203) (lf 1117005965339246668) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987383320) (lf 6936651388628737638412) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211529) (lf 8191201133424225517600) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 1116991671687872540) (lf 1812127763) (lf 1812127763)) (node (lf 11585104750433446281242) (lf 1080990362862747750) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 128108608413863) (lf 6789095451536813932558) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195205) (lf 8560289150480558047288) (lf 3195205) (lf 3195205))) (node (node (lf 2214780943) (lf 1035922479140782124) (lf 2214780943) (lf 2214780943)) (node (lf 8486466157489704943750) (lf 1022418280549646358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177901) (lf 7231844334202947633172) (lf 16175177901) (lf 16175177901)) (lf 3375485))) (node (node (node (lf 1335431) (lf 927840488210939956) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 9150611980239078457396) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178595473) (lf 1022439173821022268) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577781975) (lf 8191075029336124031002) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 125352782102535) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025196665124454420) (lf 8456732748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 69825498701903) (lf 7969714092754625363980) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326229) (lf 8560226086891635212320) (lf 3326229) (lf 3326229))) (node (node (lf 810731505810817156) (lf 125351037075484) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685050028) (lf 1022418279878557708) (lf 12685050028) (lf 12685050028)) (node (lf 62129454227529) (lf 6936714440123032567822) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457359) (lf 1153030369411907652) (lf 3457359) (lf 3457359))) (node (node (lf 53328528777233) (lf 8855473077860397006892) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027399365) (lf 1022425977399590938) (lf 14027399365) (lf 14027399365)) (node (lf 131957436235982) (lf 7969786154746709934100) (lf 131957436235982) (lf 131957436235982)) (lf 94560953008133))) (node (node (node (lf 1351813) (lf 117656670355514) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 131948912148538) (lf 103915460010125) (lf 103915460010125)) (node (lf 134154915709076) (lf 1022435876628267088) (lf 134154915709076) (lf 134154915709076)) (node (lf 141303956185305) (lf 8560136011600552755226) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3154239499) (lf 8456732679) (lf 3154239499) (lf 3154239499)) (node (lf 12416606359) (lf 1117005965742243918) (lf 12416606359) (lf 12416606359)) (node (lf 1585320401054597152) (lf 7969840193544191967244) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260709) (lf 7674692301558441803812) (lf 3260709) (lf 3260709))) (node (node (lf 3825475609) (lf 117656066375708) (lf 3825475609) (lf 3825475609)) (node (lf 17248526497) (lf 1022413881966198798) (lf 17248526497) (lf 17248526497)) (node (lf 9150634525732254580904) (lf 1153024868229808142) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490145)) (node (node (lf 99517413531813) (lf 6442926126) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 1044959918857977888) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419314353) (lf 1153049057888632852) (lf 141303419314353) (lf 141303419314353)) (lf 8926265372))) (node (node (node (lf 335889) (lf 125353251864652) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 136347495694394) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 7674485122781442850828) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690684) (lf 1153012774809681952) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5436088337) (lf 117653515911196) (lf 5436088337) (lf 5436088337)) (node (lf 66524279119913) (lf 126452159529056) (lf 66524279119913) (lf 66524279119913)) (node (lf 130307766132901) (lf 1153002877996924942) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424565) (lf 1153022671488221232) (lf 3424565) (lf 3424565))) (node (node (lf 10403070090) (lf 126452293746716) (lf 10403070090) (lf 10403070090)) (node (lf 97926681079912863791333380) (lf 1022407285298987028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859787) (lf 6936651393026784149524) (lf 1859787) (lf 1859787)) (lf 3375473)) (node (node (lf 2751782949) (lf 8322285614) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 1022420480646676518) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 8191075027137100775446) (lf 679987) (lf 679987)) (lf 8926511132)))) (node (node (node (node (lf 155659) (lf 8926101550) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 98964368621620) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1022435875017654328) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 1153035863883120662) (lf 2007269) (lf 2007269))) (node (node (lf 1646761) (lf 8926494816) (lf 1646761) (lf 1646761)) (node (lf 12148170915) (lf 117656200593484) (lf 12148170915) (lf 12148170915)) (node (lf 16711885001) (lf 6493947545257412608012) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 7674728328156437577760) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 113254932627484) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 1117024657305698416) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394278) (lf 7674539167076483022862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 8560172059089269456956) (lf 3342661) (lf 3342661))) (node (node (lf 6375563287) (lf 1080958476085723180) (lf 6375563287) (lf 6375563287)) (node (lf 5973286983) (lf 1022431474689376278) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 8560009907512451268628) (lf 8523751535) (lf 8523751535)) (lf 3473789))) (node (node (node (lf 1597579) (lf 1026919680013271092) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 1035926878664048692) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080978823360086160) (lf 140752723607612) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 66528440295481) (lf 7969732114849716273178) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1155085) (lf 126452763689062) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 8855401038958056620110) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376054863) (lf 6493992581253686394892) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 8560289137286418513952) (lf 3277079) (lf 3277079))) (node (node (lf 10256777027746147745798) (lf 113256140750876) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2105533) (lf 1022425976460066828) (lf 2105533) (lf 2105533)) (node (lf 108807751488355205487591464) (lf 7305658328797149446158) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424599) (lf 8560262135479863541828) (lf 3424599) (lf 3424599))) (node (node (lf 11208532131) (lf 1080958477025542188) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 140752723329050) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 7969822183543728963604) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8925855772))) (node (node (node (lf 319495) (lf 125353251864634) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 113256140750906) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 1022439175700070488) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812360920) (lf 1153040262198132762) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 927820697673220230) (lf 94563100622876) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416508055) (lf 117656200675414) (lf 12416508055) (lf 12416508055)) (node (lf 811075) (lf 7305793435686459179020) (lf 811075) (lf 811075)) (node (lf 3260711) (lf 8191291207615796346916) (lf 3260711) (lf 3260711))) (node (node (lf 10805780631) (lf 131948912312348) (lf 10805780631) (lf 10805780631)) (node (lf 17248428193) (lf 1022424877082640398) (lf 17248428193) (lf 17248428193)) (node (lf 893003) (lf 8560181040999756775438) (lf 893003) (lf 893003)) (lf 3424613)) (node (node (lf 8412490009117514285188) (lf 136347495383086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124497688531337228) (lf 1022418281489170468) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9445818464107210014896) (lf 6936669408524805292054) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 125351036682247))) (node (node (node (lf 598057) (lf 8926494796) (lf 598057) (lf 598057)) (node (lf 91882494582086001678942224) (lf 1117018059967332410) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999917878962077846) (lf 5903624713299868942348) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1720444884832141406) (lf 7969786161343779700768) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 11879456911) (lf 131948911902748) (lf 11879456911) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 136347764326496) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074085041039229092) (lf 6493929531958414721038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227961) (lf 1153035865627951152) (lf 3227961) (lf 3227961))) (node (node (lf 15944730714125) (lf 136347764326428) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369576645) (lf 846758100450377748) (lf 15369576645) (lf 15369576645)) (node (lf 1941613) (lf 6493947549655459119124) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 3288670245) (lf 131949717749806) (lf 3288670245) (lf 3288670245)) (node (lf 122609573945487) (lf 1022435873809694758) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007219) (lf 6936714444521079078934) (lf 2007219) (lf 2007219)) (lf 810742499852582956)))) (node (node (node (node (lf 548883) (lf 125353251864622) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 963869282746941492) (lf 11611234467) (lf 11611234467)) (node (lf 53331750395921) (lf 882808887701962812) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523817079) (lf 1153043560464629782) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812045835) (lf 1035953267681312868) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 8322285644) (lf 1482805) (lf 1482805)) (node (lf 1826971) (lf 8191048000041778364428) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1153029267484344352) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 126450682773532) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 1022395190134030348) (lf 33539064438813) (lf 33539064438813)) (node (lf 66527500755045) (lf 6789122473134578204686) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260743) (lf 8191291220809935880252) (lf 3260743) (lf 3260743))) (node (node (lf 1288081172622163982) (lf 963864886713696300) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 7047028805) (lf 140752723296278) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 6936714443421567451156) (lf 7449927759) (lf 7449927759)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1116991671687872519) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 1080962875072053300) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777813) (lf 1022435875822960708) (lf 1777813) (lf 1777813)) (node (lf 13872496543863466164280) (lf 6936768489915630878746) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81000834017446539126980612) (lf 131949851967493) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 113258019946574) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967029966) (lf 6936723446222775697420) (lf 14967029966) (lf 14967029966)) (node (lf 3408159) (lf 6789194542823244169252) (lf 3408159) (lf 3408159))) (node (node (lf 1253401) (lf 1117005965339246620) (lf 1253401) (lf 1253401)) (node (lf 1450145) (lf 1044959917515800588) (lf 1450145) (lf 1450145)) (node (lf 132506789404841) (lf 8191147080333092323342) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277145) (lf 1153040265822011472) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 98959939239982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996995) (lf 1022418281220735008) (lf 5167996995) (lf 5167996995)) (node (lf 141303419363537) (lf 8191201126827155750932) (lf 141303419363537) (lf 141303419363537)) (lf 98965106622492))) (node (node (node (lf 1368199) (lf 136348368306234) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 117654187327546) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 140752723886174) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302006923448) (lf 6493992592248802672672) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1140973581) (lf 1035922479140667420) (lf 1140973581) (lf 1140973581)) (node (lf 1466519) (lf 1080981566635507798) (lf 1466519) (lf 1466519)) (node (lf 1859779) (lf 1153043559793541132) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 1153018272770555942) (lf 3457325) (lf 3457325))) (node (node (lf 12416393365) (lf 1035953265466703900) (lf 12416393365) (lf 12416393365)) (node (lf 5033730115) (lf 1022439170734014478) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133264657432618) (lf 8191327224318187470862) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457383)) (node (node (lf 1368103) (lf 6443073582) (lf 1368103) (lf 1368103)) (node (lf 52232238784527) (lf 1022425978070679588) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818463007429755056) (lf 8191048005539336503318) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 131950455947292))) (node (node (node (lf 1253511) (lf 117656670437462) (lf 1253511) (lf 1253511)) (node (lf 132503030833321) (lf 126452159529018) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 6936642381429482881036) (lf 1777753) (lf 1777753)) (node (lf 17249009904) (lf 7674674284960909033504) (lf 17249009904) (lf 17249009904))) (node (node (lf 14026940557) (lf 98959939239964) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 1035953266943115364) (lf 12416622761) (lf 12416622761)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 7674692312553558081592) (lf 3391803) (lf 3391803))) (node (node (lf 33537319477269) (lf 1116987273641312300) (lf 33537319477269) (lf 33537319477269)) (node (lf 98530627489893313900199942) (lf 1022431474555158548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 7969687075554907602964) (lf 7584194605) (lf 7584194605)) (lf 3277173)) (node (node (lf 7046832169) (lf 8456732718) (lf 7046832169) (lf 7046832169)) (node (lf 131406606491847) (lf 1022420481317765168) (lf 131406606491847) (lf 131406606491847)) (node (lf 135256306630834) (lf 1153012774138593302) (lf 135256306630834) (lf 135256306630834)) (lf 963864887183458348)))) (node (node (node (node (lf 1204357) (lf 8926511150) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 98964368785460) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 1022431477239513148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 6936696432321592819738) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476770955) (lf 1117018059967332359) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 131949717749836) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826911) (lf 6789122472035066576908) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 8560181050895361425440) (lf 3195157) (lf 3195157))) (node (node (lf 10182836929063844724740) (lf 8456192028) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570810925) (lf 1022405085738827788) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243881) (lf 7969714093854136991758) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391821) (lf 1153043563014766652) (lf 3391821) (lf 3391821))) (node (node (lf 6509830173) (lf 94566456492076) (lf 6509830173) (lf 6509830173)) (node (lf 13490512069) (lf 1022418280818081818) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 6789149498030877360148) (lf 7449731119) (lf 7449731119)) (lf 3506559))) (node (node (node (lf 303109) (lf 8926101562) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 113254932774970) (lf 97318390243469) (lf 97318390243469)) (node (lf 2007237) (lf 1022431477910601798) (lf 2007237) (lf 2007237)) (node (lf 136905775456473) (lf 1153022670011826202) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 79174300680324) (lf 136348368339064) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002839869819446395028) (lf 1035941172449427534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287299617) (lf 1153018271025725452) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 6936804524210208047140) (lf 3277089) (lf 3277089))) (node (node (lf 5972893719) (lf 1026938369496236060) (lf 5972893719) (lf 5972893719)) (node (lf 12685090977) (lf 1022401787338113038) (lf 12685090977) (lf 12685090977)) (node (lf 136905372803241) (lf 8191183109130111352846) (lf 136905372803241) (lf 136905372803241)) (lf 3375457)) (node (node (lf 88253503491431971867082756) (lf 98964502642734) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893197963) (lf 1022425977802244128) (lf 13893197963) (lf 13893197963)) (node (lf 132507057856689) (lf 1153029266679037972) (lf 132507057856689) (lf 132507057856689)) (lf 113254932381703))) (node (node (node (lf 204807) (lf 8926511162) (lf 204807) (lf 204807)) (node (lf 11142328842871013457958) (lf 117656066375738) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804653084887) (lf 5903597691702104670220) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007675) (lf 1153011675298037792) (lf 1007675) (lf 1007675))) (node (node (lf 2214731789) (lf 94566456066076) (lf 2214731789) (lf 2214731789)) (node (lf 2023575) (lf 1035953265466703968) (lf 2023575) (lf 2023575)) (node (lf 107598678076773038304280644) (lf 5903624714399380570126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260721) (lf 1153024869840420902) (lf 3260721) (lf 3260721))) (node (node (lf 14564139161) (lf 125352782102556) (lf 14564139161) (lf 14564139161)) (node (lf 1017924579749298371) (lf 140747018821646) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1941675) (lf 1153049057485979662) (lf 1941675) (lf 1941675)) (lf 3359083)) (node (node (lf 15503532199) (lf 1117010363385823278) (lf 15503532199) (lf 15503532199)) (node (lf 100949364644900102929465414) (lf 140752723410980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 6936696430122569564182) (lf 958515) (lf 958515)) (lf 8926494748))) (node (node (node (lf 1253509) (lf 1035945570965700694) (lf 1253509) (lf 1253509)) (node (lf 16174686377) (lf 131949851967546) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769417) (lf 8559955859918876213260) (lf 66526963769417) (lf 66526963769417)) (node (lf 3416479) (lf 1153022670414479392) (lf 3416479) (lf 3416479))) (node (node (lf 7674638256168252850316) (lf 98962489376796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2039993) (lf 1117018060235931748) (lf 2039993) (lf 2039993)) (node (lf 108203214782563297027211302) (lf 8559964868217642598414) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 7969930289725995352120) (lf 3522875) (lf 3522875))) (node (node (lf 10478020867438799912972) (lf 810742499248603180) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7896134315035445444742) (lf 140752723279892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 6051252713483388846100) (lf 8389501005) (lf 8389501005)) (lf 3424633)) (node (node (lf 12416524455) (lf 1035926877187293236) (lf 12416524455) (lf 12416524455)) (node (lf 8191291231262545068174) (lf 1044959919931719728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131061) (lf 7969822184643240591382) (lf 8121131061) (lf 8121131061)) (lf 1116987274514333740))))) (node (node (node (node (node (lf 155655) (lf 8925954094) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 927840484519936052) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 1022424879901212728) (lf 1712209) (lf 1712209)) (node (lf 16712114405) (lf 1153024868766679062) (lf 16712114405) (lf 16712114405))) (node (node (lf 1646737) (lf 125353251864672) (lf 1646737) (lf 1646737)) (node (lf 3959840803) (lf 113258154016844) (lf 3959840803) (lf 3959840803)) (node (lf 14564384969) (lf 8191029985643268849676) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 8560136014899087638560) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 98964368424988) (lf 10134659219) (lf 10134659219)) (node (lf 11585104750433446215706) (lf 1117019159747559526) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 131407143297191) (lf 6936669404126758780942) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 1153043562746331192) (lf 3227973) (lf 3227973))) (node (node (lf 6375612439) (lf 1116987273641410604) (lf 6375612439) (lf 6375612439)) (node (lf 1646665) (lf 846759199962005526) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 7674566191972782178324) (lf 15906676909) (lf 15906676909)) (lf 3391869))) (node (node (node (lf 1597575) (lf 963869285229969460) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 1026919679543509044) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422773448) (lf 1044938474623098940) (lf 131955422773448) (lf 131955422773448)) (node (lf 2023655) (lf 8560009910810986151962) (lf 2023655) (lf 2023655))) (node (node (lf 11476885643) (lf 125353386295396) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995749) (lf 963883576398102606) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510338127) (lf 8191075021639542636556) (lf 6510338127) (lf 6510338127)) (node (lf 3162391) (lf 1153035864554209312) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 8322121756) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 846753702403866636) (lf 1548473) (lf 1548473)) (node (lf 66527500738601) (lf 7305649321597894688782) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490127) (lf 7969930296323065118788) (lf 3490127) (lf 3490127))) (node (node (lf 10625756950164750401552) (lf 9150620983040286703660) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 1022431474957811738) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 1153018271562596372) (lf 1974385) (lf 1974385)) (lf 94566925828124))) (node (node (node (lf 1613957) (lf 117656804573242) (lf 1613957) (lf 1613957)) (node (lf 130304812884133) (lf 136347495530554) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 1022439175163199568) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 1153024869035114522) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5301985295) (lf 94561087356956) (lf 5301985295) (lf 5301985295)) (node (lf 1515687) (lf 113258154393678) (lf 1515687) (lf 1515687)) (node (lf 1859683) (lf 8191201122429109239820) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 7969840206738331500580) (lf 3309861) (lf 3309861))) (node (node (lf 5972959257) (lf 117656200593436) (lf 5972959257) (lf 5972959257)) (node (lf 12416589985) (lf 1022418280012775438) (lf 12416589985) (lf 12416589985)) (node (lf 9150666052579047833768) (lf 7305793436785970806798) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3514795)) (node (node (lf 125905692598437) (lf 125351036928046) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124497688531386436) (lf 140752723378208) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789224625) (lf 5903651740395191353366) (lf 132506789224625) (lf 132506789224625)) (lf 6442680327))) (node (node (node (lf 598033) (lf 126450682920965) (lf 598033) (lf 598033)) (node (lf 62125695688745) (lf 8322285626) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 8190993956846249820172) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347516) (lf 6789194540624220913696) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5436219409) (lf 6442827804) (lf 5436219409) (lf 5436219409)) (node (lf 1405154423310975000) (lf 126452293746784) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 134705812644005) (lf 5682272792713718054926) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473717) (lf 1153024870511509552) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236565) (lf 1117024657037197340) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 1022408384810631188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859755) (lf 8191029990041315360788) (lf 1859755) (lf 1859755)) (lf 3408241)) (node (node (lf 3288670247) (lf 8456503342) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945543) (lf 1022424878693253158) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 8560009908611962896406) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 8455946247)))) (node (node (node (node (lf 286731) (lf 117656670355502) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 927840485727911988) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192783) (lf 1022439173552586808) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443547829) (lf 8191327228716233981974) (lf 16443547829) (lf 16443547829))) (node (node (lf 7379454317793767374980) (lf 8322285575) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 125351037239372) (lf 12148170899) (lf 12148170899)) (node (lf 16711884953) (lf 6789095450437302304780) (lf 16711884953) (lf 16711884953)) (node (lf 3195149) (lf 7969876233336327274528) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 117653516009500) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 1117024657439916144) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870067985174806694) (lf 8191048001141289992206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 1153029269363392572) (lf 3162439) (lf 3162439))) (node (node (lf 6375563279) (lf 1116987273641558060) (lf 6375563279) (lf 6375563279)) (node (lf 7047028807) (lf 1022435872735952918) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 1153009475469443092) (lf 7584211023) (lf 7584211023)) (lf 3506557))) (node (node (node (lf 1335443) (lf 1026919677798285319) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 1035926878798266420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131955422724240) (lf 140750105829436) (lf 131955422724240) (lf 131955422724240)) (node (lf 66528306077753) (lf 1153011674895384602) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 42334217805837) (lf 126452293746693) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447573) (lf 9150548944137946316878) (lf 103916265447573) (lf 103916265447573)) (node (lf 8523604055) (lf 6936714439023520940044) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 1153043561135718432) (lf 3293463) (lf 3293463))) (node (node (lf 14429659287) (lf 1026933971449659420) (lf 14429659287) (lf 14429659287)) (node (lf 1515697) (lf 1022431474018287628) (lf 1515697) (lf 1515697)) (node (lf 132506789404901) (lf 1153012773601722382) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178841) (lf 1153035867104346182) (lf 3178841) (lf 3178841))) (node (node (lf 11476967587) (lf 1116987273910353964) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 1022407286104293408) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 1153022669609173012) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 98959536390149))) (node (node (node (lf 581639) (lf 125353386082362) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1035941170838618170) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 47834326425623) (lf 1044959922616074328) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 1153043560733065242) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 113259362508934) (lf 963864884028997660) (lf 113259362508934) (lf 113259362508934)) (node (lf 16577405095) (lf 8486529212276024311894) (lf 16577405095) (lf 16577405095)) (node (lf 811043) (lf 8191237151226128269324) (lf 811043) (lf 811043)) (node (lf 3309863) (lf 1153035864822644772) (lf 3309863) (lf 3309863))) (node (node (lf 12416393367) (lf 136347495694364) (lf 12416393367) (lf 12416393367)) (node (lf 1153024871049330848) (lf 1022425976594284558) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 892971) (lf 1153030365788028942) (lf 892971) (lf 892971)) (lf 3457381)) (node (node (lf 8412526037914533249156) (lf 8321974318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695823) (lf 846766896543399972) (lf 1695823) (lf 1695823)) (node (lf 8892402629997261095088) (lf 7231817313704694988822) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 126450682527749))) (node (node (node (lf 79791760605869320014184452) (lf 8926511180) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 125352782102586) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568621101206) (lf 6051198665889813790732) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1720444884832075870) (lf 8191147090228696973344) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 14026940559) (lf 136347495284764) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058262794264) (lf 136347898544224) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8707908163813707907236) (lf 6789077437138304417806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277113) (lf 1153040263674527792) (lf 3277113) (lf 3277113))) (node (node (lf 33537051025429) (lf 136347898544156) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026930679425286276) (lf 1022420479438716948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194661) (lf 6789095454835348815892) (lf 7584194661) (lf 7584194661)) (lf 3506545)) (node (node (lf 3825541157) (lf 131949851967534) (lf 3825541157) (lf 3825541157)) (node (lf 131405666967695) (lf 1044959919260631078) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023651) (lf 1153011674626949142) (lf 2023651) (lf 2023651)) (lf 810742494416699399)))) (node (node (node (node (lf 548899) (lf 126450682675205) (lf 548899) (lf 548899)) (node (lf 11611234443) (lf 9150548929844295155764) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418129) (lf 1022424880169648188) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147495) (lf 1153049058022850582) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812062219) (lf 1080989263820882020) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 8456503372) (lf 33538930286629) (lf 33538930286629)) (node (lf 1663131) (lf 8559982881516640485388) (lf 1663131) (lf 1663131)) (node (lf 3326221) (lf 7674737335355692335136) (lf 3326221) (lf 3326221))) (node (node (lf 29139004497941) (lf 131948912001052) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860077) (lf 1022398488668962828) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731273498697) (lf 6936696425724523053070) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293511) (lf 1153035866433257532) (lf 3293511) (lf 3293511))) (node (node (lf 1288081172622131214) (lf 1026915279752134700) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 5973352521) (lf 1022405086678351898) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 7231862348601457147924) (lf 7449927727) (lf 7449927727)) (lf 3408255))) (node (node (node (lf 1089541) (lf 98964972994612) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 1116991671956865076) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443449541) (lf 1022439174357893188) (lf 16443449541) (lf 16443449541)) (node (lf 13872496543863466033208) (lf 7969786158045244817434) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 81000834017453136398098436) (lf 131950321844336) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936804533563976614036) (lf 113258154164302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690018385) (lf 7231871351402665394188) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490079) (lf 6936768495413189017636) (lf 3490079) (lf 3490079))) (node (node (lf 1677910037) (lf 113258019799068) (lf 1677910037) (lf 1677910037)) (node (lf 2105521) (lf 140752723214348) (lf 2105521) (lf 2105521)) (node (lf 136905372803301) (lf 1153018271159943182) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293529) (lf 1153043564356943952) (lf 3293529) (lf 3293529))) (node (node (lf 1351717) (lf 98962489376814) (lf 1351717) (lf 1351717)) (node (lf 5167996939) (lf 846764697520144416) (lf 5167996939) (lf 5167996939)) (node (lf 132507191877809) (lf 8560136008302017871892) (lf 132507191877809) (lf 132507191877809)) (lf 9060171804))) (node (node (node (lf 1630343) (lf 136348502523962) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1035945568885194810) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 140753059471464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854496202495295672) (lf 6789140497428692369440) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2214731791) (lf 1080958476085461020) (lf 2214731791) (lf 2214731791)) (node (lf 12013854871) (lf 1080981566769725526) (lf 12013854871) (lf 12013854871)) (node (lf 1859747) (lf 1153049057351761932) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 8560118003799113007142) (lf 3457327) (lf 3457327))) (node (node (lf 14563877013) (lf 1080989262411497500) (lf 14563877013) (lf 14563877013)) (node (lf 5033746499) (lf 1044959917650018318) (lf 5033746499) (lf 5033746499)) (node (lf 1958125) (lf 1153040261392826382) (lf 1958125) (lf 1958125)) (lf 3211625)) (node (node (lf 10846892702916925472774) (lf 8456339502) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 43435743043599) (lf 1022435873675477028) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 1153006177068728342) (lf 974965) (lf 974965)) (lf 136347495137287))) (node (node (node (lf 1384583) (lf 117656804655190) (lf 1384583) (lf 1384583)) (node (lf 11879686289) (lf 126452293746746) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348809) (lf 7674512144379207122956) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 7969822190140798730272) (lf 3162371) (lf 3162371))) (node (node (lf 11879587985) (lf 98961147199516) (lf 11879587985) (lf 11879587985)) (node (lf 16711622837) (lf 1035953267077333092) (lf 16711622837) (lf 16711622837)) (node (lf 57731273252903) (lf 7674521152677973508110) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 8191201146618365050936) (lf 3440955) (lf 3440955))) (node (node (lf 33537319477261) (lf 94566456082476) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821732469624815622) (lf 1022435872601735188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 8191048004439824875540) (lf 8389501029) (lf 8389501029)) (lf 3252619)) (node (node (lf 7046897705) (lf 98961147248692) (lf 7046897705) (lf 7046897705)) (node (lf 122609439662223) (lf 1022424879364341808) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 8191147084731138834454) (lf 2007157) (lf 2007157)) (lf 94566926254124)))) (node (node (node (node (lf 1335429) (lf 98964972453940) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 98964503003188) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298454544) (lf 972880880249536572) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130791) (lf 7231844337501482516506) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 125353252061284) (lf 13624254603) (lf 13624254603)) (node (lf 33538661720085) (lf 131949851967564) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690001999) (lf 6936696424625011425292) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227925) (lf 1153030366995988512) (lf 3227925) (lf 3227925))) (node (node (lf 10182836931263069331460) (lf 113254932774940) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570810909) (lf 1022407284762116108) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500755017) (lf 8191075022739054264334) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457357) (lf 1153049060572987452) (lf 3457357) (lf 3457357))) (node (node (lf 6509830169) (lf 8855464070661142249516) (lf 6509830169) (lf 6509830169)) (node (lf 14027399367) (lf 846761398985261082) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 6936723450620822208532) (lf 16175194343) (lf 16175194343)) (lf 3539327))) (node (node (node (lf 565253) (lf 5100748807) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 117653516156986) (lf 130304007577765) (lf 130304007577765)) (node (lf 1613973) (lf 1022435875957178438) (lf 1613973) (lf 1613973)) (node (lf 141303956283625) (lf 7674692296060883664922) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 94567463469188) (lf 136348368355448) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857884217955877012) (lf 1080977168588996686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1585320401457315920) (lf 6936804511016068513804) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 7674674287159932289060) (lf 3178789) (lf 3178789))) (node (node (lf 2214797333) (lf 1035945568885194780) (lf 2214797333) (lf 2214797333)) (node (lf 17248526521) (lf 1022405085873045518) (lf 17248526521) (lf 17248526521)) (node (lf 9150666052579048063176) (lf 1153022669206519822) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408225)) (node (node (lf 88255274414891845003001860) (lf 5100748846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 1022431475360464928) (lf 1663171) (lf 1663171)) (node (lf 141303419347153) (lf 1153035863748902932) (lf 141303419347153) (lf 141303419347153)) (lf 117653515763717))) (node (node (node (lf 335879) (lf 9060728890) (lf 335879) (lf 335879)) (node (lf 11142328842871013457934) (lf 117656200593466) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122610110881943) (lf 6051171644292049518604) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065756268) (lf 6789149504627947126816) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3288473613) (lf 98959536537628) (lf 3288473613) (lf 3288473613)) (node (lf 16577257623) (lf 1080989262411497568) (lf 16577257623) (lf 16577257623)) (node (lf 107598678076773038304280612) (lf 6936642382528994508814) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 1153049059096592422) (lf 3309873) (lf 3309873))) (node (node (lf 7969822190145161576596) (lf 1080990361923141660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 1022399588717477908) (lf 1613893) (lf 1613893)) (node (lf 1958115) (lf 5682272796012252938260) (lf 1958115) (lf 1958115)) (lf 3391851)) (node (node (lf 15503515811) (lf 117656200593454) (lf 15503515811) (lf 15503515811)) (node (lf 100949364644900102929465358) (lf 1022413883576811558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974947) (lf 7231844335302459260950) (lf 974947) (lf 974947)) (lf 8321728519))) (node (node (node (lf 1384581) (lf 1035945571099918422) (lf 1384581) (lf 1384581)) (node (lf 16174686353) (lf 136347764326458) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 1153002877862707212) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 7231970441589584003104) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 1026919677798285340) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 1117018060370149476) (lf 12416622761) (lf 12416622761)) (node (lf 131407277777095) (lf 1153003977508569102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 8191291218610912624696) (lf 3350935) (lf 3350935))) (node (node (lf 2214813719) (lf 810742499382820908) (lf 2214813719) (lf 2214813719)) (node (lf 8486430125394151096454) (lf 1022401787874983958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 6493974571253223391252) (lf 8389500973) (lf 8389500973)) (lf 3449251)) (node (node (lf 15637749927) (lf 1080962874132086836) (lf 15637749927) (lf 15637749927)) (node (lf 8781587041621250719886) (lf 140749300326448) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 8191183113528157863958) (lf 8389566565) (lf 8389566565)) (lf 94566926483500))))))
set_option maxRecDepth 524288 in
private def p28865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11403f87d11d96078419490348fa30114694904706523acc12d8eba84bb22b412e881f0f623d5c414425d84ba180432c804709d61fac3f887f91c6215dc340425d8082011413c8251206a159c12e87ad100e3d5c408425d8c46196402384eb0fa2097442647d190e621443e88f57111121ce2bb860110e522b641c804709d622b445146e389921d2437184df05421444171864ea09317fc2bb86618cb219826cec4d31b391b9e37386d58eda1b52823c043008a41167658db905363be2821c16d172d41062d085cc9e9b38646bf816d1935198e32c86629c63084c7a64d9d8a66187c81846d79c6236740b38e5e84bb166c02384eb04260a1418186f90dfa1db438086d70f3e3f0c4498533206240d40ea826304b940fe6c7903d995605b4714503b83763b2a81ac5331f3f167c2e647938cc23e7c3c947258eda1c92819cfc5193e05b470e4fc582ce05cc64848ad8aee180432c885d103a084c14283030d031a0437948738cb23f14330401d803a01f403d81a88ea31e7c7e1474f8542165e3a7876d0dcd007640d8597003a21ca369c1730fb9007602384eb113e180c81a8533115a144426482fd0da600741a787ff061a15ec10788c310b2137c32d828520661d42369c6030992098c13c87ff0af6083c26f874d0efe1b4c1159029861e21622cbc81b0b2e21ce41b86718c1640a22cbd0350a6622b402384eb113e06ec3ff8279003b165c00e801b02ca230c30d8671093a12c47a18872a073158c2e85029808601141459028a06f06ec5e8501b83ca2fba05bc06f203602da81ac609205d40ce7f38302a063167c286502f85fa188c32744eb89a213aa338c041008a095c1868323106e094432d820d10b219c414287971ea60c0a275c6070a6e13aa816c48908d540ae3b6874ea0530bf415e50278b2613e2343c7770d0e01ba812c41f1ff73fec03750238bfe15dc26482bd057606dc18684df0cc240863a6877f0f151cce3bb87330909402e806900b0ca11a9e3c086a6a0170564805501f8e621a763c1869ca03b25fc189898aa0371a3c34250198e661ddc80bc6bb034d405637686daa0270e0420250118eee1cca34cc7810d31403e17e86508d1f1e0c347500d82b6402e07b808ea013014c02a82e0a00f0c5c18987eca00b0bf4327500381f2023a800c48f0ca13ffe242868980de1a2439a4ffb9ff61a1a7fec7331ff71ddc39446c38eee1b0a453c8a3114e023a7fcc0ef011d3fde0ae808e9feb12242374ff384fe09f40474ff184220c5c1834fef8276052422b4fed83da06f27f5c19d09851cb63bf872c8e4f1d1c3934fe981f6023a7f3c7010df91d563b687548f271e4c379866b8cb619ac2f083029fcb3db43c24fe38f121cfa390c7950e413f8630d85930cd13f7e2c080af1ed53f761d4808e9fb71a240374fd98d761bb63bb86ec9faf031c6ad4fd58e6e1bc639d86f09fa714142a247618b1a19a22aac7610aa93f462c28fcf87763f1a33ec67d0f0d3f3620585ae8d031a043c286608cdf196c3374fcb810e022c0d447458b3219ba33fc67f0e893e560378f9505e13efe2bf8fbf0cd13f2631484729f8f16842b543b9877a0ee401a465f8cb6197c7e2cfa71f87196c30d85930cd513f626584fc9f83134c2d1837b0c4a143a7dfcfa70cc93ef60ff81f909d93eee26984d703c11d76340875d0aa9199e3338fb98aaa1e143ca875c9f6f1d4c3cc4fb589aa135c01a4fb38c3a12ac334471f8eda1c7a7d8c5ad1f5f1e1c3c487669f5b3cfc3b24fab8b1a3ea632d866a9f4f3e7c3c947538efe1d4a3afc75f0aa93e9613c824e84b3153c2a985af04b20f7a7d1c5711f43196432f46698cb619a27cfc7950f093e763b686d69f37188c7ccc2fd0ca53e5e177806f1f2b1bbc344c7630d113e4e1ac837e8a03015428081e0858301140fc81ad039d0ade15b85ed058102ee020824101753e4608585f49f1f18a40994f8d80860a2c14981249f1711742fa4ea587360e5c7524f8980860554047450789a6141c2b54f87835a07327c2c61105753a761f184289d2f07ec0fc824e9d173a2c1c583891d193a2e74b83911d153a4e7c28e9d07123a4a7c2c38f072a3a2a1f8c3f106b60df27c1c1b30431394e0f381ed1ca53e060fa81f11ca93dfe08481249efb07cc1734499893215aa7bdc10902aa04927bcc5c3085d3dde02b83a3011d3dd675885a91d4d3dce199832f1ce13dc608482b102491c3e02080ba8d831e0c36046f58f021c3a35ac6f50f121ad23b8c0c703291bde1d6808e8bcf179c18187710efe1bda7b7c65b1ec63d543384f6d8f2a1bca215cf5b097d109e213808708553dae20483b307953d3e2c08f4e9ed3196c2cd82130cde3d541834f4b8992180c2bd8f4a9ecf13442754f658c5217d27b1c65b02c60c5410883069e8f2c147a38b029eb73cfc39e4f4794e23d1c7ad4f61838a023a7afc4b31e853d76300857f063a19827adcf5712bd3d6632d8f589ea3196c7a84f598cda19bc2eb854b0cc13d5e254865b02c63d467a886810f0a198c2eb85dd0cda0c147aac7971ea71e2437a4f518cb61bcc3c983050bc219b27a7c0af045d3d3614283029e9706ec2704f49881212fa7a3c31912bd3d161d485469e870eec24d475f8f121d7a7a0c5f90afa198279fc7950f253cf6057817a8a83127c1d9837307b914fe29f808d0a81) (ReplayFast.packedGroup 6 0x43ae2d1862506f6142a874c1bb0c06137a873c2f321cb0a2c7c250e386261dda870c59b0cdd418614590609423188c50850df81ee06a286ec3190626240a86dc2fd0fe143662a78660a1af0a2c17b82b8a01f183c2fa4a118c12403a505ca0b0812284286ac3b90ad5418e3079062a1a73e847d3866ca1a30c644b550a18b464282867c60f1ecd2a462be8a90a19b026401a50cb8c3e143a864c621218d420e3009082a18f182c1808650a18b0724276441d87321072861c31f2183180433150bf818e167442850bd8bf2415a85dc56904a542e685c8a33062229ea85cc31f063227fa85bc085011206a285ac08706dd4056173901504e142ce041842e9c1f058c1824d559c1e06146aa50b1848e15aa3a2c4a90e8942be34e8682a15b0724855c58709e542a61088306a14f3d6c2604ffb873207dc20ecffb083942962bb85ff1f41428e05180d082f71acc0bd50a186f60fea84fd09b0981427623c84c0a1371cfc39e867d1e7e3e842a58668a13314441b8850aa12f11d431950959f4e1982849c1b1039542461ac837ca11f415c2049047a08e1e3a846c17f08ad422e3308fe5060942260b19054a10f1b241b25085821a3e3a841c31f0cc142060ce8eaea0ff0d8c37f806ea0fb1e241ff507b9d563a7c2268de8a0f30b8c15c50778142032a83ac609091a1942839c67d0ef5199e1d98666a0e3082c2a1506f8bf6145431a506d8dbe1a120aac155024941ae05080d0a0d33e4409250679d623aac3188e7ca0cb1a1436f826ea0c7072415c4e9d9d3a3cea830c60b0575417e09686a70cf541763068f66a0b702840665059821a0592185c28506153cf60ce8f3ca0af15f47d045418812150282ac213063219847f28306a0a703bc067505181f206a2825c45b0921411e33f84be8ccf196410983190ccd409e0f98f96a04708040e94ff18412150a139c27704e6023a7f6c6850dbe09c27e2c57d0cbd3efe2bb865e9ee711e43194f7184260c2a7abc0ed019d0ff62b083fc9d3b3c1c3188f388cef0d641c0412b8a2a18ca094c129025619dc33d4e31809e412a05bc039016d377e32c902284b3167412c48738cb23efa3c4c051208d1e0e26888728caf008432b478186323d5a2a0c5950a811dfe2658dde8efb05d47e247778cba38c23bac4cb204d09762c2825c8ee719747f8476d807a3fb23b5c3ab1d391d8e0aa8f708eb70cc47b9474b81360592183c65d060d137626484dc823300ec08c44f9899613e20dfc03d037d06f601e81bc86cb00fc1b24363807e0d8a1b3c03f06cd02d601c80b4816300e405840b3807202ca096c04b0259047601d811c8193012406441d9809a07620edc04d03b5075e02681d6823f00ec08f4369807e0da208dc03b02350dde027837686eb013c1ba466d8cb619b227dc4cb09f51c763c4871c8e8f1e243a547098ec61c22366c7630d991b163b186c48d271d8c34946dd8ec61b7238ac7630e2900663bb80188e0f1ddc38346ab8eee1aaa34fc7770d3d1c4e3bb87128d6f1d1c35b46b38e8e1aca2aac76d0aa91d663b6876a8e9b1dfc3be46e58efe1b92386c77f0e991bfe37f870c8e771bfc3ad47398dfe1ce2395c6ff0e551c6637f87188e0b1cec3ac46df8e761b7a367c73b0d9d1b1e39d86c68d171e0c34546798f0619e2364c7830e0919de3c086768d1b1e0436446058eea1812345c7730c0901be346806e8d0b1a2c03746838d0a01ba33dc68300dd006633d80188cf319e400c47458cb61d12181c65d06050c2e32e830a860b197418243098cba0c22332c6590cc93d0632c8f4089bf132426f44e189921382380c5850e0140c626990309f1f014c7c7504f83f6140205dc0f301753ef62688fbc9f27015c7c94fb38b323eca1f8c05707e13e1e0fc8f869f07029c7c14f7b80863dea7bfc0431efd078602a81e08703015c1c0438580ae0e121bfc05706fd0df602b837c8707015c1c141cd808a073205fc041017d02f602080bc836b135c0da435d89aa0d72092c0430249034602880d08a1f134c287413380a604ca067c051019d032e02880ca819b014406640c180820302276c4d109d913c626884f08a1b134c286450b89a6142a0e5c0450395074e02281d2839f01140e741d1808a07421b7c04706dd3d7632c8f5c89df134427744f389a213ca456c05111591e4e022879289d7160c2754fbb80aa3eea826c223043e32ca33bc6770031412e1c59024a08f032c05180a50ad5404e1c084d50be9401e2fa81131fc540067448f17097a3c6a7f1c5670aca02ac7da4ddf8b2613ea456c0ef07ca22b268cc5eb0bde1932456c0a5019922262bd81bb045521ce26b8567039e0942428c3b308120f7a426c60920011c0613d8700903f36bc0b38e3c8fe3188430484890ca1195e01683bd2025195632a85e90cad1f460a8814f0ca11e5630485f48f2701dc01281ce8ea334646ef818b1c3d1c062d084250ba11bf637e87010ea11a0632c8680803b19c400e4787898a007e7f18786803b007400f86f380820114186825d200e207c18e87f084bb09e412b401f808e13ac12e857f003e200c416881f041e17fc41c859b0dc719643c9407182823e5a00fc659008e13ac00f8815109a38c437987950f0a3d7200fc6230c0215fc32c81bb003e201c142821106061bcc3ca86090dc5007e0dd801b00f601c406582fd003e)) (q (ReplayFast.packedGroup 6 0x1344269921b92b2259c2898960a43301bc37f8368a42f134426989031202144c47f5215874a4842909c7971ea60c1237ec6fd0eed484607a842ea41f41b4135520d81ea10a2905c5ef0be6134c26b808902ba0784170520589622a9a901c203039d47f65da8baf05362d8a8fccc41189a11345c851518212026c7da50c589a2134c04580890a853f562c686151f513f4e30790c49efb0e8c7e94437809610dc67f46898d12120241ac2ef1faa120a417c6850de23df2284c29b08d304946724437809a34bc5ad804f1a9e11a42849151009e353c0268d2f08d214146ae850923f22d6c2f6860d059a0b0469f8d29106a355c21b843b1a9247f46724469a3f20134697804f1a9e014c5ad82df05ae0b3469f882f08c611a43f88d570c1a0b049018d29106a3572417cd3f009a34bc0278d4f0cee352490286090c1a0b0469492031aba20d426d8d57105e10ec900520383fe480a902c04f1a9e19dc69f804d1a5e404c04683a1074641d46ab920524130b048fb92078b0e3d9a902cd5d1a9234a4278889ca4070e8c2a248358c1a182444e86311a9220d42219201853633928ffc107024947e6308804d1a5e2d6c8fc4fd383fe3f4a44ec63109b6227239ac7090e6947f614d84db105d47ee1dd840088d311a42fa51f985be45428fbc1ad039547d6079870ea3e713cc1028f6693a7104c20789d2a3e303ac83b51ef8b8216dc2b551ed891243228f5c5770a2a41e28f4d0950cd117567f985d38baa155c2e951e7829a04ca8f2cfa123c741cc31951e18f1a1d642d550178d0e405a8efc3b307b947762918632a3b70a5c26f51d98ce614cc81751d78f321d3431951d59e7e3f828e9c60f0392474619182b886db0db426f51cf8d2202c28e6c0df04d602c434786d8a39718d43a68768a39344847d451c7840a074a471c8e311cd47161d4836ea38714c432951c186e63ecc255879b0e4a0f72471c8e311e546ae1af83c691c7238c47848ef8b1a15cc20985aa91d7084418148e391c617dc2fc85ff0c0215f447788e911be23ac3cb867d06d6199447685830a6e13b40e491aa91d717fc47484d10c02237c2fc88ef09523f84475861f05161e528dfc6270be946ee127825504ee02f28dbc3bf06dd41e63cd879920561d3426f8635036e41e28dac5710cc946ce8d9879a8ef707242c3824e86d715c41b5877b236a3e842fc89cc8e8f1d1c3b34f199e321e62405c52309be0db431a477b86d615c47d085f911dd0db63a3877a86d746dc82b85710cca0c3430085ff0bee46ec8da8321100e202c4da89c712e60c040e48587056e13cc15c812302420dac1b6828d006a09cc10b824ea37b14447cd51bb861a237c47491ab0392161c2798301237310fc15b51b78ae246da0e0c25704a6070410b8034a36f26fc47191b5863219928d9c7590b5918e631c85f4a36318041898660a35f3eb433451ad8ae218047d051ab91c20c5c46350c58b0e43128d4cfad0b55469e7a38ae2a34b14f400e808ea347109c21780ef08094686087919f8c8218f42fa519d853606f28cdc10f0be903a604c80e9017946660a581250c223e3c7c685f485a30544168519782020472865c543219615228cac11923270b9c8c8c6f10d45076627b81d8a31f140c2308380a31b037401c804b02021a0c34e9184a31700bc0158164a3130eb421791878b7616cc2b5518582e6046a8c1c10302ce046a8c0c06d00d2019480cd019090145a632583af0a8a45a427944e38752138a8b4c64b22d245fe2c1854488071c6435843fd87fa100a136c6850dbe09b28bec4bd1e711a5e1b186ff0d2d45ee2a39179811212428bbc0fb085d45d60418490a2e70e8c1c151718dfe1a928b7c15b092145b62d48f3aa2d70234042842ca2d3192c2a34fb18ae23ec28b3c38f0d0d45962ad8569049d458e0f7803d009604ec7ed51618922182430f85f4886f10dc2fa44e389c60dba8afc1110be94576080811aa2b70a2c2fa41b18362073a15ac205005e3e4415a915989ce073a8abc4e90a914556035806700da06f436386a30d2a454e08c800d0161453e0358067001e004c8a742d188c604ca162c2d1058a17d28a8c2d70be9453e05890ff02354536314846ea297040c0b6811aa2930f9c233837ca28f026c05e46bf83b61a3435f51458d8e1a8a8a1c2930069032604980c8a283020c214513f813203a4066466b9e7e3db433545e38be617bc17045df8cba177c2aa86f90f3619aa2efc5df0bc644f67d4913b9eaa0c0a89cc09d226f03d405e51358402073a7d8cfb11f413f760238fdca2673f6c03786ad0e3204b400a8374a04b0e5c25e80e520493c663a686349e273c6478984bb1d0544c63088444a25f1784181512d81b2035c735512b81ca036c6894d97807600fc01e8d96a253189c28751278b36084c3715125872e3122891c61b1f863edc3ba4677873a19da890c74d0f31447e0d581bca23b08f40e6511b96f60a7c5ed51198bfe197a88bc2130ee21ad418351158cde444e7ad84c2a2233e9c332510f8c461e52886c0f10181442e07580cea213168c0ef850ea20f168c2b5510581d20302881c59b0cd144062fc8662a1ff1a4c35050fb9fb643ea87ec6150cd943ee39a8482a1f3188c86350f78c3a19b287ac57d0cc943ce0868132a0c30bdc83050f194a2102452250ef8c2a434a876c6110be9) (ReplayFast.packedGroup 6 0x3fda9b9c20103951cd609e8353089a0d9c39a8482a63303d406052f98c1a13c21c1c39f07ce0e0a899c3a925f1110e22185f48007013c2268001a266000c0009318a6e3012c09e8686a19f072c86781cc8b7b16f411f8280a6df03bc1f6905aa6db156c200536b89d2073a9b4c1490d0d4d9e2c285cea6cb0524318848486c700fc383868700160d8a9b1c0f326614d860769076a6bf0624678514fa29e45529aec5c722ed4d6e14d811ea6b31a8408e535789d201ac34e93570436471c14a811ea6af0814274806b00ce0e1c8a98295039e00cc96253558aae158c1275353808e03d4047802706dd4d4607a934fa59602f237bc2090ded4d3605480a70ad54d2e07d82090b8e0a029a4c0f9085d4d1e04d9136a68b0a3401a534387da03bc2145003829a400a9a0c0ed0f110f1e1d983c69f5f3ebc2d751d18516474299fc4d509a617bc235933d873e0dfa8bac08722e94cee3cf866ea67318a42385337862e24422f8c78d205613820cac5f103294cd6075905a8be31adc3ce45e98bd217c415d532f881e4cba999c34d0b9d4cc604d870ea65f031c6a9532d8ae246c2995c5f923d14ca610b80aa8a17167c28553278e7a3cfc7d9515d826e4572992c46702654c8e2f48444942f18c414d8a16a643086c0e8531f8526044a966c37d259a0e0298ec09301aa02ca98dc2370ad54c66356812c83af06ac0eb5317807e0e447ed53158742023a922d245234d4c4e0a981a8a623013c80b530f873e0fa41be530d87ee44fa985c3ab085145861d0815b08b64582984c15b260f03c40d4530585360bc2955c3e90199095e14d92aa849b09342ae8256a607013c9435161a2c20e02980c4470259100e096840306ed4bfe3138544a5fb0a5408e52fb82b60fba8dfc02f03c20a4c8df52f989d2151297bc16d25d14bd61d18380a5e70ebc24852f18c1a073a977c1cb240e073a976c0f10179403e145900ea5d703841e280b2a5d3025405952e78416023a972c5370b061732971d19b02654b8616a82dd0be94b7e1d0837ca5bb1ae40d352db820e04ca161c2cb058617d296cc2051eed4b5e21d82c4a2cf013c8b3401b8036008404751538d1e454a8c8d191023d4b568cd92b4a5a7188430f8380a5a3013c1a9907e9ef30eb47bc52cf84161512966c5a30a1938c60f7803d028a03947185183827e460a965c09d013e15aa964c45f257d4b1e01d81a70d721aec34e8687000e046a962c4e906dd47de0fc91f6a50f00ec94352c38076050c1cb9286a583244c47f831312b548a62c29228a57f054487943ef808203c404743e587ca0fbc2b552bd875610ba95dc08701794ae6081829b023102d611080b4846307a417342298452153c11851578752455a95bc4e705814ad60a8845f02654ace34292b18de20b9a957c04d071e13dc34292ad8d9e076a80fc1430236407c24052ab83de0b9a954c3f706f94a9e1fb905a8e2b1224304844480071c547ed800306e94a961ce83f721211bde07d86f6a547078401580cc98d700fc1c98fda8efb1df4635816b18e92e865d0817702d62c6a950c56709a2135c94980bd010a03cc0e7824e972711345c9529f965e12f4598529d989e12e4629529b81423ed294ccba9097a2e9a949c56725254a5e2f785f30bd60ae432990c502492dbe5b78bcd180a0a7c5b5529581ae2d42949c255226a094a948c5a9177d4a3e17b9202a51b17ac1af8444a4df0a640a08118944b025405a4a2389a2134c510ca21144a146c511501ba4de30e41c88c4897932f2480d8bdaa5170a7c88f45c58b8a14fa944c147027e2dda943cfdb0d42046a942c09901954a0e14a829923fe2dea5d0cba102d22ca2940c04500820952925c5670be6134426b85eb04a6093c8a8924aa4ef3f6c3189276a4ff30140b58b9ca4fb0254058527b983605ac5d2513589a2135c89a527981ce03645a8524b8576073a518c4d109a618c49254a2b946228aa5b7d27916de0a5c5b2527985320a6c5e852778dde0bb293acfed009e2ef2939cc1d097a30825e4c1f103d62f22938c03f007a2f4a937c399072a30ca936d26d02ea05ac5b0526d96de059c5d05267a4ce1a0a935c0dd01ca2cba934c6870d061a448a9c69d22a5499e34e811ea4b7496c594817316dd496e0ba925aa4cb008403980bca4c70ac49015261989212f4627525f85e6480a92ec04d00922d0a92dc177162d09b62d4826c97bf2f7c5fe81e717dd2f7e0fa81eb17bd48961d09224a4b3495c5e08bc3096e2efa92bd257188a12e46235257897a12ec626525596ee12f45ba52539776059c5d15251977e059c5d34b7396e611345af524fa43a315a918c25b16ad487626884d3243a48c4926c51b0a462552925ca2b144a28c62898a30a3ff052c8ff520389a2135c901524989a2134c4a585151291491e598863116492b8e9228add0a462b8a922c5150a362b7a921cc0b180e0f14592524187d20dfa91fc4db177548f616085e2a477038c7f65239809e012c5c55237817a00a409252358bde134c26a847108de0f9c1bf523398ae31443188c12a4631344269895f92be14544ab522f89a2135c916c205039d48ae1f6913ea45309ec2e852278e0a1a12912c4d309aa116c1c0426d84b609b2911c68f01611ec63d887b5011d48866288c4b097a2f1a90fc3a506dd40262f785f3201145460219150a43b))) (q (q (ReplayFast.packedGroup 6 0x6744e484c108f229cc5308915033a290c4e484c108ea518a527ca4f094e29842048a750afa24547f58fdf0e7d51be05081649393298453a84a90e7e19f482b85d7139151b63108652a35316348d48760a8d709e4a074a6ba0ae42942fc8a6b14e60c048dc52e7875a4b9aa34cd5b030a3852a33c4a10c3a1d82a32c6230ca5518e3398a1093931cf479f86690b362722a30c6150cd1517e0ad808f07420eac1fe4fdf8e3a19f41e38fdf218642941af898514d6183c4fe545d84824d8a1d3c3a7008e01440768ff6a8b7054c7bf54598052020c0925021a71e4084852542589a2509255ac5f315694fc62c193f089fb186c27e50e98af643a28f5c5ff23d541e62fd90788e9f15ec87481bb0e9d26460578990a8af10241e3545595762a64a29c4a7211d51462c7840f0b55513e2c585aaa89b148c4ae544b84260c0a7e6c5731f9950ee312943aa89340847d0544786b20dba903c60d240d51162d083fea88716342d55441881e2a728efc40923bd4fc62cf93f0a7b315f42bb8924a1ab168486a43c98b564f641e4543f835a4daa8dcc1c92372183aa1ec19d0826130a8eec5fb23b9281e2098a068af317ec2bc84de9e9312947a4543b86f611ca37dccbf1ce605a471d417b82f61bea4ddc311137550e6119823f0ad550de0b88caaa86b152c84a543382c6422aa18c5850b991a0634083028ebb167c3ae4f89842a4daa103c2071f1150be0418280a85b05640d45099876616ac84c83dc8ebb160c3ae542b875a10a2a14c0d91fd91676109859ca84f18543b0542589a614fc62b542381364bb22cbc1bb21d2165c152508d895e4232a10c2850c2a44f62cd82132279507e9a68164a427058c9098fa8a83b09942d6475d8a5e17322cec59d07661d72a0dc56304a550662c18f66a82f16141285415a286504e1df849aa823474c468540f8b0a094a27ec59309f94e2e142854b271646c256ec52315b920be0f9882ea81b09342c381cea6fb0c4c9be540b8ade1552951c1fb2545501e0fd8280956b17ac2688f8705712a5654a8ab508162ba2504d4071411450e1489142a8133c6c78f86311df1501e50d840b141d501698c93a70ba1500e15385f4a803059c6d953ff808a010c15f53fd8b363ea29fdcf3f1fa940c631390309c9b3aac708817f1c9948162579204a7f316342b89094a7ef25448528948a6fb4df43bb53f59a8a0624744511782c6445a9f9cf1d1a8a064470353f18a5e173a547c57d151d4fbe0bc8c8a933f267c28a89a4a7db011c02284f2a7d7327c74083c51cfd38de0b38e36a7d304c40894a9b8a2a2a6a9f3c62725e94f9696580bea7c715942fa53e188ea182a9efd3450be9182e311860b05ee194a9eec3990d0d4f6e7e98a6ea7b314441af8f668ccf15f42ce8666a7af015402b850ea7ab15a412853d3835a078227dc58b0a36185c27d53d1820604621b2c7290e0e0d929e7c51b0c2e18d29e6c40b078d435e30590d689f3185c27c53cba6aa173a9e4c58f1d5b102c2d547478e8e16aa6f3cead1a4206446f353c7808a010412653c5805a00c40b253c39bc6064468e53c19a2e37740c88e84a77f350c9af8e049a87061c0c28d429a7b34f473c8ddb0322345269ecd3d1bfe062467753bda77205e49ddcd611b16064466e53b9994e31740c88c82a76f05bc70d4fcd8b1e3f329dac18919d94ece58693b195f2145458153af8a462c1a9d6c7590b5d202e2b7880aa75705d40bb8c7ca75305d40bb8c72a74f03cc06053a5a74239a29d1ce1902e2326a9d0ccb902d238d2998c0f526614e7e2898b0aa0fb158c2b3856920f94e760a88132a737146c57b5399805a03328f9d1f30a8e3d9a7decfbd03c113b62768f4509e54e5e3ae8764a72b09e49c9c5850ba14e4628885aca71f15dc2ff84dea71b3c647ea51b38b1a15bc7ea852323654e2e84a937b8f0a15449bd41958b3612c406381950cd1472e8e585aca71300ac10a91baa70f02bc18d8caea12b42547d45385a3623f948714e0f850a0c4470748eb850a0c3c4754129809604a2963c13f258d20d60a48834a34b14ec8d2400180960002001c38d000545869129160a5a30e2496852af83d64aba925c559249546560a09194a04b051c812501380ae404a39ac38d0e6946fe7dd91bea657185499552a18ab24a828c6c139231946660839198a38316648e05169841645a28bdc3af22f54e0e1d284288f0715643c145bd841216f29b2c39b26c94d6e0a0935aa6a70e949a9500380a6400a8e8c2f323a14ae60a092b8816b037c05a500f89a2403a280c1ff0a014a2e0f2928aa54703b49515185827e46120ecc1eb03b146760f7919ca0df185c83750bf894e42fa899c20522654e061f69052a6d708149b55159840a4562898c12122614b6e0a592daa2af08148ab52c587524b1288fc1e5223d4a4e2ac9292a4170544905518f875e463a8a4c39f22914426313910881930354064511d84024472896c0db225944ae073912a8eff186c3bf47758c361dd2856c1fb03c11d8e0218762886f012421b460f8c1e42b2848c39d21213e4e1ce8f929f0f01147c34d3d830a061c69e5345851e4d129bfc1731b514df67f387910cc54dee7b68302a6f306cc0f0454b8a96153c89e51d385160bcc8e953778a6e19cc303902ea6eb031c2ce84b10cd21e6c7ce872504c2154c1f04ff7840e) (ReplayFast.packedGroup 6 0x19d4a12536da3fe1112993c57b0bd614447cd874ea5232c645c683c517114756a468766a3832f746008221166d3ec65ee8c1305362df2582c1ff1f752bee26884d31173021c0428542916b134c26a9482911317fc7d8474f89a61d3c291851316111d3e26884d327362bfa37cc5a918011b9e26884d70476180e10081cc8b2f2f149488bb285430a1430182110376222437382a08af7134457d84d3160a159c2ac84d70b2e470453e857b0e9e22d417c82f30df2073c8ea48b589a22bec45a88b909a62c149938c0517722fd461481f7028a038c28a85171f2d1d3e2bd84d115f6134c58285ef0bd60cbc19b936c8df30b8c17e82f3054a28d42fd8515061e0a143a7457b89a6134429f859723820bf4a488afb0ace29f42bd8b110aee14442ac89ef04260cdc12781b7271e40ac37c896aa923134c268853f0bde17ac1a7948f8ca20ebc7f851c189a62c142f7855f0aca17cc26884d50bd6523c29f90c505fa0cb44f790d10ca20b841d78543010a5244a49813115ae4bd48e08ac1085e0ffaa49c55f0aca0b4495a840515d62b0406384a716a9524606780cb20ee00a47af8132a91f0c9ca474bd597aa310c26d8c30a537043494d548f89a22bec2698b050bde17ac196936d8c9e0a9428a8c56a463118c1fd45978656165a868c5ef09a2134c2f5853f03fe19444d6c3af0a85165e0cc923109a22bec2f985eb26da29f4152948f0a2215ec58885770bfe165c15c81b709be1c343c590d12091165e2f7856709a21564269922f049e3fc41a690748af714442688afb09ae26b4a43857b21ae28d43018b6f050a0c3c08a8596a91f0664918936d054a17bc2f583390c9d4db653e84d115f6134c582862b0a2a14fc6149327a1a22c42918c4d115f6134c58285670ab20bf4179853f054a480c51a851517b62f140dd833d068e475612789aca383134c26a83cf018e0dcc1c28b4ea01f48c45f74ff9862624727e4c3ad13c53d9651c8a270a2a28ba798c96f12ba14544b24f2f8aba158c2e64d9d92ca25bc28d896a94eb0eac7fc4a578aae4db242fcb3716fa05cc5e3485b8fba0c6c41b4857863a0c843d8485389121932425d1431ec9211e2be85f90a36478482b48438a7614f4047445d88ba212a420cd5307b23cba410c5f914e9162679b8f3107a6356a22ec45d00ae014c7e4885f00ea01e423a88470922187425088411042210c1dd858890434c9c7a4445d88ba210c24e807500f211d425983bb108e124442f861d0b13212c039805700aa014403c88410b120ffc203842f097e367439e91d5122916262c485a10cd2295c429445d9096127423a845d0912208442384bf0e7a3cfc7d9885e909f0ecc8e048218812210222ec07500f2124422e8857109e216c2fe900f1041216e425849d08ea523c42d412b8c2e04aaa30c59928c1213e427885b0bfe212c24e8475291f423c420548d8cfa429298ac31f29154b6602292d8a563047400981bea15319cc8174b0f80a6015c2394b0d961a29f2148c629052217d2586c4a914c529e605e80c10b0a4b2a4b3c05726290a964b38a7882f70c54057817b0549259e5878aed161a1e044b342a5862a42a2115c7990dca1e6c36a902b0af60844142830f0c0606ec874822b05424ac415284e1072a07d4038547d862e0844a05c59b0dc54f8e2bf83210cc13ede0b18f509e331e5c2ee8f189ea30c647a84aed929e2bb23bfcfc31f6e1dfa9efc39f070144ee14286010d011be618c86f90f1a51f27e6c6110aca0f049ef4fb9a7c6126a7bcc2651f992bbe264940a952713242bb8fb920910c1e109830694cb03d47bc49e389a613442a247498b3a1d224a7c94f0afa2a4a4a7ca65129e2bbc89d859b13c544ee5778a650dc6084c4f146e38dc652342ee913aa91b3ea42eb86e2a91715c4330547da8fa52262ee8660a90f08140e654359c0e06146a24d399a7206146fd537b8afa420a88cc09b006929de2bb91188a97152ca1a937b0cc1143e308804500860af2286c50f14ee143200cc69f0032017408c54859a7e38040c28e7c8d7f06ac35f911e8ee70c5c3b98fe5209150ce18c94329ee718647b94ead8b1e3ab2a41c3a306fd167632e859ca903067c0d092b2a8ff06bc10c547d82c60c22a3dcee909b63aeaa3ccfeb003e429284ec19d213920be41785aca8ef0c348244ead8a463ab2a3ac5a107f54ac611780df04551abe95886aea6eb07549ba4fd9828a069c7ec82e6a6eb0dc49ba54738b3e27b2a38c4a921c1489e30e8942a25f3e9c337494f8632253a884c0f3228d42861bd943b2142442409883b88aa319bc3368551225d47962a285d2a29b1e6c87050d98b0a4d542e8508b8d8a1bba20bc31902c642542f0908a879b105c1e680df0b5d3f7e2c6866e9e333d4c33e90d9060d29de1d182050a9113f6027804d09f929d630b85710a364792539c399256529c630a8f19284d20be073882e94d7146c2898afc8a5b489c2964a61a84e295e209842a949f028482c4a438b1a27f6257861d0cd127261fd898587420e0248aca61122a06744e48a711486104c4c2878f0cfe130c2548a76930b290c53a89c914e215c448a90830cca27f4186832114d626124e4ca611486293c5218a61122a06742d08a7314ae12cc7af8a770952272426084c308ea101c8fd80a102ca04348a64a7394ee29842518a43122a)) (q (ReplayFast.packedGroup 6 0xba428885590abe2b842e7840715fe17e445f847513521cfc33e8663154752344ae49a9898a06744ae48bf89a2023426a836f05d214442ac855f0b9a173c2f58445117e159c2ac832d049e07144d448bf89a22a644d1895d263202bc92348b189a20cb45378317184218c460242fb89a20be457f88a30542144445f82e885f30a8428882e909a622c417c82fb161222fe45f833724652a6e100827903990bee15082f9247e145417485f309a2134c26b85eb04fa09e40e682fb06522a0415c8317206e3d9245fd23102a240242af85591fe60eac19b85ca85f3134c150923f0a220ba42af84d10ab2173c20382f908ea42943c7867f1536145445f894e953713442698ae7117f13140ce8f30916322c428a88be85f30ba428885590abe173c26884d5243e0ba428885590abe17342e784070aee402426884d309ae13542f58a9b088a0be455a80431352023421190a522620acc0e6878d03821c7c05683cb07662b1428a8abc95372a6c5514ab58a221564174855f0b9a173c2ff85772012134426984d70bd6111402190a50f1a40ac17c81b709c200fc1ca86e5020e052c4d482b31e622ad40e682fb1f0e4c640f1832117ca30145948bf51842013406f81491ec318c47cb4ab59f6a156426a81c101723d824d4d1ff0dcb13442f18ab505810be6288855905d2157c2e6856705f20cb412742f98bd617cc26884d305f60be415c86e51ec90be6288855905d2157c151c32d0b990a8691f82a105464a5c288855905d2157c2e6856709a2134c26b82f905e60cfc0e78f65049e0bec372c31d206d0bee4d8851513510a8e28882e90bd642a4150923f09a6134457b8aff0c2e17e4288855905d2157c2e685cf05c6159c26b85eb05f20bcc17d833f039e3d941278a6f13460c4c1428f5d17a22fd43c582210dca1d3459482a30c6e4d4c08a847508890a86171923f05d213442698263252e0bcc1a4833b04f23d9415089a3063a30b2150d3270a2a245415089a8a64f26c454082a1863a0a8294bc51105d217ac854523f85d217ac28884d11602134c585851521522c4a918c4d309ae42b42f14fdda47e2eba3a7d273177115ee2b3855904a209d47dd42e989a2134c2bd82e90e9e4e7c580474f85d23f74541874f065a315a3a7c2e91fba1d3c614831112e13f763a7829526da0ba4a41922f1fba47fc5b751d5945e26cc868c30f17a13f761958295245e377e8ff91fd15a725c40ce8af08e9f4db42f784d109a617ac569853f1bbe1d3c7f883af066e19423a7d36d0be6134c268900905d215ec26b85eb1fba0aec15c9487040a1d3c925854306722bc45418971075a2a940ce8163082638827eec5f309a2135c2f58323065a521c3a782bc9bbf0ba451d4ad39bbe0ba42bd8a3b064626cc56982e926da17cc2f583430dce40bc15e8b13086a48ca6efd36d05d217cc2f58a3b05760ae46ef81c51fba0cdc817939a9fbb0ba42b388c326da40242f785f30ab2134c26b8bfd04a607844fa82e1201e041c04c8fb49bbf17ac9b685f305720ba42bd84d109ae26cc0e6820115a72ff413289f4945f2c040dd89b291230a6c8ca474fa906134c268853f21b64b6a174c57b09a64c9c9b6874f145e1444a418ad321a248c4322889115ce162c6ef91ff020e0a547ee8c35181a18ac2b891d50b5a16ac0f980e705d21bbc98b90a5028a1e345e0902b068a4e3c0db92969bbf303428885f30bd6377c5bb922f143e0a6c5eb5231a1a24db451794830e9e17bc2f586510912254c53492bf02c62eb2868cad3145e14443a7862b26da15ec2b884d109a648c432283af21a2304c2a18ff117e2078c10290b7180201345ee8bc72922038c01e81ab028a0c347cb82ef20921064374878d0d1a1d64a2781daa46315ec569936d145e2bec86285110e9e18ac993857109a630340d48bc1028a48c44b287e70fc6162c0d091d50b5616b4a24c419204d48c60d4819d17812b4e5178afb218a1d3c99384d112ba2b840d4819d178e19145e04a2f8e9e17ac7cd843526da1d3ca2485eb205e15ec26884d315a6178c55a832d05822dbc5138513145d2b4e2bd936d0e9e5124a4985eb1f364c9c2b8855f0aca1344569948d15c219943c7867f033a13142608407081e12742518abb07f6118c5684ad38af64db43a79449292617ac7cd932709a6144c57390a50f1e19fc2af856509a6067426284c1080e103c24e84a3157a48c4569549389a2134c4b2851312b951262f5902f1f3617cc268944912ba525ca498ddf2929525e55a9495865a24247fc8c28a927122496d54498bd640bc7cd9449178a524c1968c28a92705d421a8b7aa89317ac19c902e8e9f1d3c2bd536d8af60bf43a7c74f27354c9e23a932726da0bf49cd536d88ea15ec2b885ef09a217ac9b694931f361944917948323fe0cb45b78a27121226f450285ff21111376a2484dca6db4db423a94931fbb40242f58f9b21f2431457d8fdd040a5252a49c475264e4e6a74bc0e31fb12ad617985670ab2134c26b85e3065a2ad474b81e0a6db11d499385eb26da3e6c9cd536da92617fc9b68475264e15ec2b884d109a614fc87c8fa10f1a40ac26f81b7292b0cb486b549388ea4c9c2bd857109a2134c57b895d0b16523457086650f1a1d642d5841315315236268831914dd4db623a93270bd64e6c17e8f9b26da520e58285e2a737) (ReplayFast.packedGroup 6 0x3845fb8b4d165602ec88e8c1d182e2f4c10d928a83b303ac0d4401783b213dc00b8376a01f01340f58682a0170d3461d4ff985da422c0de4fa5866e30ea7b5c51518712a8e1c38aa3071e3d9617c8c309e6317cc2f586e7057644d26efc62b09a2134c2e28c3a983b02648fa4c1b85c6075409385e28177026405d4bfb98222f6c14b8c2897cb035c0718b4484fb157c2ac827d160a173259ec1ff1f912cee28a851305492bfe57f817f03022cea584c5ef09a2134c2f5948f0c9d2bfe5c0818b167d2b9e02184d709aa0284084803495c32b4c51d8a0506322422569cad3063e0c445414ad39ff225c2568c9bd11b92aee55d8c3c956b2ad45de4ac5958a0e6c1cc8c44958b44946274abd89a2135490f4abb989213dc5f54ab5976213dc5e245f18aee17fc2f890a495470e541cd8c349537134c26a838109660dfa17dc5590ace4a042af808f04f64d9c17d824e9533136c5eb4a2f98ae30ec26d8bdc944f3f745e249e98c8e082c2f784d109a617ac838900b1181262e4de89b311ba0c644c549bd937a2a0c190891c937b0c5c18a8970933b0ebc29d46678cce23160b9816916c122c61058fc88a7708244f142e989a2135c30142a19766087c5dc417d82fa0a8410582e90b4e157c268855909a60bf417985451f9222c4901808707460ebc938833f135214ec4de8bd1183a308460d804f118a1744582834717ca2ee40f29025079e0f4c0678b4a918b480c19f8bd1135213441a58bb924e62b8450f81bb13390cfe2af855906760cfc2e8453b82fa0bcc51d920305d213444d4853a854305f417482a10abe156419d833f0b990a860be82a105d2134461488c524062f6c4d489bd145e28ea4dec977203926a62b385591f4925de18e831714092316179817c91631344269820b116123062af85590b9e191c2e848bf9652305c1e28c1c91630ea42a248a7a0e641ba452cb1d176608845d74851839a0ab4129484384b62ec23b9cb7f167a06145cb474983fe0782372cbaf176a0a5c5dc4667a0862d8a2a0c1fb1f75131e043808513c505f60be8335098d14ee8ea8a82898f05f4174855f0ab20ce42e885cd01f2520c23fc14d035105f60be84c708fe0ca419682e9043647042af855928090a8e0f781f3179509f626984d704f905f623f85eb02fa0a8c268853b134623742bb85ff131642244bb453b8bd6474450284d1144e17fc2bb8909211226f2151ca3b23a226ca0bec4c708fe0ba414a817d136609e41518ddf290509f613e81e082fb131c23f82e90a7609e4151817d0a810a8e2af8559054515064798295290647fc8fe819d13cd05f62b3855908fe0ba413c8251015a131c18682a109a21504537891d0aee420c3c6878f20561acc9c78a69033a2ed414d817c8a8313448718fe70f2215044ae937b15311506a3b84c68a770a5419284c788fe0ba42f984d10bd60ae42a082790a76131a2cac313227514ee1748541066e09e423f853b0bd611fc2f982b91476281418b8c2c8a83159c2f5847f0be60ae42688559049e131c29d8a3b144e28143b98163121114ee268853b150628bc868453b89a23d7418e878517a23db40dd88eb14dd131e4d189b312fe25dc4c58577270911fe15082e90b4e17bc2af85f309a2156426b847f226a073c0e882c1245e078c10d82e1182217345fe832d067230a45e28541028a1b6c376928305cd11fe17484d109ae2a6c2f985eb10a20aec29d804520120a8417485a70abe159c2ac84c7182217342e78bfd18521b940f9814b020e3ed43338749118223145788b131086086c12982fb0b2a02641c38c4f16ae11fca144843854213447c389b304462cd44fa8099201d1d260db90208ccf13445518b00898f159c42885f30bd60aec29d81b7008a4024150855f0aca131c268855909ae521c10294832496094c4f1814b020e021c1d683a31f6a02641ff81a90e922c0457f895d14de2a6455d89e90bf2199a3a4c74920422b4c4218a828e93131c2688971123a4f64494893911e61d249c7485185d2157c268855909ae1b9c1919487054514ee17485ef0bd614ec33986509087058c5cb453b90860ba42f590a9008a40242f7855f09a2156426b85eb0a7614f4a4386452452174404787d12461210e022900905d217ac450885101f2056c42190a8914317bc2f586530b861942428c2e909a2135c2f590a90ce648bc2e3948706460d3a2cac3ab0be617ac15d815705f515060f980e304e1147e7dd85e285430ba42f5851121520a8217dc0450ace156412981c501ea023a17cc4d309aa118c1c042a1a47e1444174855f09a2156417c8aff0bf20bec2e788bf054211d41d58ae10a3e482c453451f884a5152150c5110ab20ba42af82fb0b9e48fc26882f915fe17e42698af711460a8480485ef0a3e0e7c2118ae115762a642ca857d20ae1e3438f87251ed615040568ad108e211ac098849d092a21440618fe28a3f22fc288855905d2157c17d85cf09a20be457f88a30542402491f8ae10a3e18c423c8ad1246a400c098812f176a229c25c80f501de303c24a8fe28a3f0ba428885590abe173426885cf17f6147c4d488a68a3f13442698af70a42147c45288a105d2169c09a833911622f024d4c0f913522f0245fc2fb05f20a8445f923e935313441748ae109a62bdc290851f114a22842d3819f116322c491d48bf89a2)))) (q (q (q (ReplayFast.packedGroup 6 0x12f483980e5153630c41c68147024e013c26884d30b8a2fdc19f89490f86254480b81ed0be10cfe2d38c3300a204645b88ae7174605ac0b48c1716560cfc837913f180e2f4c1e78e3095372ae45dd826d0abe156454d922507460e7c61a8c39186612f457186310b9e172c1a48c06824f2d34136811916e2049c25992db1712062c24a8ba29ecb055c0cdc3ab0921049e1b8826d02322dc425a819b186630ec0938b8923fe117c61a8c1ba00e0bcc603412782322dc42f781270e5310d4238419b84da12d42238ab91776035c1c583d320e6169c60d892d083e06140cd87291712404481b84811869306e08c8c1b16e12ae6136811916e2157c2b284d10ab2134c0a98f6503523f2c85b80f701f203ac54d854517ee30cc5a683ff186230e42e785a907a62b8c7a38b3b15713d9608c8b7102a6157c268855909a606a47e590b701ee03e42a28bf718663d9461c508382322dc40bf818517463dac5a64ae389a2134c57150738c5619d461d5043820e3ed281bc11920162dc2366c6cd0ddd402e08392b4a00f1344269862b0c6230e461bc5c30a7d306e21a84bd186909b661b811916e209b460d8435186a12e45dd8ddf82a6414260ec5ef0be617ac7dc4c1b986e09b43628c351bbe04645b885ef0be617ac7dc8f6b169a307404280890352306a7b5c05115cd377e22384490dbe30c260ecc3709a6135460e933f154e0e141ec8c30983b030c61b811916e2010c2af8565080a0e7c36f92352006306e0c48bba8dbf134c26a93de8d8b046421a8b7084db30dc08c8b710bde157c2b284d309aa09b45dd81531f9606a40758b4d0802063c0c8837f17462e24084843508d6479a34ac1530086014c08381d91fc509b661b826d03062e8a28bd2db171109b608c8b710086061c0c48b89169a014c94d411984da046434a8bbb24a6145c595874b092a043436f4695867230ea28bc26d023205cc0bc8bbb0656305a136d037180e04540f981ef17ee3cc45e941198a2e30cc81b8c07028209b45c481010d8a2cac60d81190d2a039c9188bf6983740dc60384d109ae0a5414d829917a6305c12281d08d8b09b45c481010a2e30cc81b8c0702821344070869502320a5414d923d17a51a56080804b186640dc60381410076134c26a869b0d421a9c7ed8387071630c4980838084db145c6199037180e050408a803b0be6134c2f5805318361a5437786a10d8a30745a680490d061b041368bd3057a0a6c95c8119174603fc00981bd037e23b4595822117ee24041768ddf1ed523b626b84d500824462136c51718661b1401d8c1b206e301c0a08c1d169a0124341868f0d2a1a8402981150abe13442ac84d709aa01147988bf704da0a5408c80ff001a040c01a8ba301362cac058821b290e3e1c61c85cf17ce16a412d88ec84db40dc08a8f3117ee012460381410076134426b82c1245e07445f38c39043609b260ec51718661b1434a86a11836014c81b8c07028200ec26884d7183a2fdc8038bd3008a4a6c5d1810302320a5414c82c1245e074460b8be71872086c122900f16561a3c55150078d2a1a8460e8bf70a2e30cc3628c1b00a640dc603814100760a6c95c81191746001c009929b0d0601043608b2b044206f260ed037180e04547988bd325724d845d146c581ce03945fb900b17751a5628b8c330d8a1a540738c1d17ee15045f34f658b9e16a415246958076145c6198c1b206e301c0a08fdb009a2f9c0039037180e134434a82c117a60a6c3d94c1b870e0e5c1c58f6518691a5614a91948a2f145c5d18103206e301c34a829520e6465234ac5171746040c81b8c0702821a5408c86a30de241cc1734aa3812a037c05846958a2e2e8c81b8c0720e6050408a803b0bde17cc26884d309ae13542f5829b05322f4c60b80451e62073c917879303a20b041228bf7011a30e410d8be71656037c026927d0d221a1c8b38aa3186249048034517a06e301c08a86951776145c14a829b05322f4c60b8f31245e0d148214517a06e04542f985eb268e2cac28b8bd3057a306c60b9293044e232260dd037022a17cc2f58517057a4d1c34a8bbb06822f4c59585670ab22fdc12882211191145e34a8bbb268e2cac60d9037180e41cc0a0803b09a2134c26b9083245e07441608c3904362f9c8a9804d0d06240428b88fea10740dc2f981150bd60aec34a832b17753e9607c847e9837037c8058bf68d2b1a5406e80d716562d34020805126de4a6c36fcc37030e2e2234ad037180e41cc26884d71f4a0a5414d829917a6305c022879303a20b04122821b17ce2cac34a80b101223ed40868c1b17111a5634886950dbe420a839c4d109a6078c0fb81f318722fdc2e383ad0a853e96839869121123e9481b81150be617ac15e8bd3180e05045fb90a921a24cc459550d18076088405891530fde003c8aa8682a153159c2ac934704a1422681b8c07028200ec26884d705ce465437780ff000e00340808fdb0e962e245518b2b187202c410d9486a0e740dc8398c06a10740dc60381151e622fdc0f981410076134426984d709aa48bc0e882c1039e30e410d8be7011a459c1358c3104b60dfc1f48b4ca0e71bb40a082e6a0e31aec37682578282095a837c4d109ae521c191922ea08717bc2af85590bd630e432785cd243940de1998c3aa03b1a748c14c1d9866134426b80e701b6) (ReplayFast.packedGroup 6 0x2b1426884d5087e0cfc6068c0b164a2dac25e80e500760dbc1ce8c09009e1a24341844d0d3a2e148c1869517390cfe08c8abd087e0cfc45487d70bde17ac32980c312622b14558804915522d3425e8b2f01d22d42558c119087e2af40618b71188a2ddc59880e50d8a2ac4341901d25312dc608c843f157a030c0cc863115da12f492a8b2f0d8a03a49289299074e22660819286867f17bc2f586530abe13442ac84d300760cfc5bb8f310c62173c44c4aa9823222a43eb85ef0bd6194c0248aa9169b2cc40748b529563030c08c868300de1a7439c936516ee2cc48c186c5175122a645481f503ee07c45f98ab1179922a660881f303de2ff45588bda8faf22a406180dd02322af456287d7169a10fc9638b7a969b030c08c8173087e2dea3ebc0c302321f5c5a68173087e2daa5a6c119157a1f5c45480c301ba00e44988ac515ce4c4460447d7915217bc2f5865302321f5c554843f16ed2aa63188aec8faf22a406180dd007217bc2f586531262046455e8ac502e62b9c55486310fae405a554caa9187d22a6061893102322af456284d324ae498417c9255115230340fb8aa9187e19dc233918d171d2aa60fb80c302e6037401c84d109ae013c8b386830d221a748c2811f26b6003414a8bd7264202c2454c0c302322af493082f924aa495c4988ac5097a302c0fb8495018605cc08c8abd24ae037405684d3253222a461e8f9307ee2aa2454c103260522664548b3b11312b8e26884d315c6278a595c1f503da07cc5ed926318212b8e450854283fb134c26b81fd03c128c658f9263164928ae029904288370e5c20d8ffd090128a607180dd1645288e027804d17d124c60a387fb828a30321ecc1e31f762f221d3c0e525290cfe01d803d16c90aee6278b931885030e1d380c3067e0f6408c87fb068a0aea3fdcabd0abe156499942bb86960d342f784310bd6194c21f85f30bd60aec4988b6f0f861fec5bd493189a2135c85b81ce8ff730a45fe85670ab2093c5ed9105043e2cd40bc88c88f87134c51187c31676148c51440c3867e0e9c1ec80c3023210fc2188abd16a62ce45ab85ef0abe17cc2ac85eb068a0d341a58b4b0576173c5a38653053228c219fc33f0231165e3398542874f04640618b3f09a213548e28abd087e2f145df839916c603a458e80e10b2e1fec0a08143176a0e9c5e047fb92622ebc2a08bb1009a2f140f8803d0d061a749b0914b172d165e5df80e9163a03845b18bc5073224c45d781f1007a0144023855f0ace15645d985970b9e229412887fb14564a6c5c081371fd928ae58e866711ad24c65e28931176a2af42f785eb08622f04329863114562ac621f8f309457157c2ac85970b9e0a92498cbc5157a2efc26884d70406480c93181cd052a0ab45b184311782050c074803b1772086c1cc8b1d01c205e48a9900f1f762ec21ecc3d9178d24be159922e8df31be462b47c389a628ac511451395c62bb226ec55f09a21564269853f0a7617421e9c5cb249d030e08c80c307b2134c1e78f93177a0f4c55840c38f86137408c8abd09a2135408c91c50186157c2b28ae707fe310c2af84d10ab2134c498892f0a26145449989350ce6172a573c4d109aa2a6e1ce836e89bb1f0c06181190abe159426884d306e21374558833f157a0ffc6248931125e144c54d8932955f13442698aae95730e349b44ab1957a2efa557c5c71fe113761b887c30186157c2b2840707fe2abc08c843106e213444978ab91562144426e893695732f041b885ef170211c4226892a9563134c49884d1125e17bc2f58bc5156a145449a82cd0ca52abe2b283710abe030c20383ff0f86046419f891f080e24b454d841312651f0e08c87c307b22e5c5578abd177e036c02484d109aa10c421f8bc1067e2d8c1b78ea502862f1401d816f010e2ee4060821b048a09045d98f810b2e3fb2557cb1d087e199a556d233054a2aae62b86f918952aa655e80470abe15942f984d300ae3e4c33b8fe3080210fc23381129537157c2ac85cf069a172a1ecc3d902311f0e24a87c3018604642af856509a62af42008f93153609b61368c4707a6310254dc1190862134c7c985ef08d623b42248abd09a22aa45558aa715362ac42898aaf15592ac608c84310bde134c7c9846b09a22aa455884dd8bfe1372557c4d3155613445548673155e17ec28a8ab109bb15dc26e4a9b9896315425b8c50889347e454d844908962e2a54dcc3f08a22e3a476c14d21e51f0e24a80c3023217bc2af856509a62f0c55e8401177e3e4c1ea8bbd08622f0492c846b08922a9a362c4d109aa026c85a80bc8d2b014c08688ec8be303e428bc15b03510f6626884d51f960dba19fc4d109aa471217cc43f023109b61ea83d91879081e1d082f8824f0144866411982322dc40938bbb02a609b424a8ba3035203c40758695169a062c5c4412784da049c315811916e21b1461a814721062e248ff8295040e111c2338c3105ee0e34603848305b21cdc5f386f105db07a4176420782322dc48418516824f049c5768ab9177609b40be819d093a134c4b08fe10f2e19f42688959214a25b2093c11916e210d454d8c31024e04645b8826d0bde30d410383ed096a11c48ff8c1b1875081e61a8a9b1862049c028811916e2157c2ac9073067e30e41d885cf0c6203b41038c06867f30ec55c8bbb1866)) (q (ReplayFast.packedGroup 6 0x184414593fe803303b4a03400b873a511a003c05900160024003800500b60a7c0bc8019239d224e8ce9145257109ae12d826a90fb10ec2fa483583e63a5a36fc911123a12a448d86df123a182438cc9190c2a19a42cd88e08dbf17dc3cb867d20ae242a358c5230b1a15dc30a87610f364cac538902b23b511ce011812480c7018c069851701a617ac03180c306be4c4c22244038c6220d21d3c0c306be17ac28b844486eb49e45a280db17f1019e120931880c707ec069806700c62efc06d9077167d018e031934700cf018c0fd806700ca2bfc5cb412787ce28a2033c06300ce00a489b406783f6018c0698bbf01b64a1459f40658082135c26a812680c70dd41d3806301be07ec5d980d32626285a031c541246211cc45483a7070a1b7c0fd806300ce019406186b1068e2f045d88ab5177a0d4c226837708061c5c00992ac8d6348c40fd834717010e162f7838508e111ce1ba80df01c207ec5df87d717f10e9e1ba80e1074e312c07081fb177e037c1a68bf8874f034c28b83a687d30fb48b543a787560dd406f80d503f6034c59f8bb3074e0fb421685c9178d0e9e1f481fb1152150455a8bc5177a01445c083ab01a6030c1af85ef09a2134c5e1847308a22b3c43e8fdd1fee0804798815714e90e161cf923486eb0dd459684d309aa0e9c59987190dbe1ac41c2471986ea2cb41d38b33244a07ec58e84d309aa3f2c1bf92350d630fdc59780db16290e9e1ba8b2d03f62c7406985ef093a0e9c28b846e874f17bc2f984d30bd63f2c809437596320e9c58b8101112628c41ba819116290dd622880c306a6018c03380d320b60f3c1ba87190d6204b2518c49d1839285e94680c2912707ec58e8893165e039c5918a3102b248c2449cb3303f62c744498b151f964d0a449c3a7163207ec58e80db01b22cbc5918893146222a459a8b170bde17cc2f5808b02b2056c91a8f31164a0af43298b31142e2c7a518c1fb163a034c0d4489383f62c74069844d0a2e2cc23ebc34724610e9e0fd8b1d01a64c4a0fdc0dd01ae07ec9358b15074e2c643eb817f16351f5e9b7818716650e9e06e81fb0fae49ac4548b3501ae2c542a08b2107d22cb427b889300a24a6c1d348938186134426980451126136c58f43a781ba07ec06b8b1524d62c6c9c08183166507ee0fd83a70132034c06548958d821b1637582e683f7135c3eb84d3215a035c36281fb15362d3c06187d711522d5c26b84d1223a2d0426d8b4309ee22541a48b5a912b2d4c5ab85ef09a2134c2f58653168e18c457941fb81ae1b1454d8b4f01861f5c4548b5709ae134488e8b4109b6010406984d3075607ec5548b4309ee225451841fb8756030c06b86c515362d3c1a987d711522d5c26b84d1223a2d0426d804100ce034c0298151011e07ec5a184f7155e1c2c1b34aaf835601949564aa980aa28c254dc7d701ae1b141cf92110b922d6a518cff724610fa61f48a2989a6135499e49318bde3ee2454c3ad155d21461a983748faf038c0728be514522fe4362c099226d0dbe0f181f503ee07c41b78bf2823313442698c368187046421880c2867f03748c190ff15cd0be61c58fda858f0e3c7ed42bb823e1a7496e40c38232134426a91c509a6135c36281e30186313c0f581e117d9030e362833f01860b1c156c4d109ae2f7c88e8bc881871b1415681eb05f20cfc08c8abd01861f5c5f584bd05751f5e36281e31f750dbe2b384d10ab2135c5e5885124050aee15d8bdf170605fc5cc818526c22d0a15dc06900ca078c26884d7059a2d9c5908bc92406073414a821b02e60dba156c2f90d8a01a403281e3067e046455e80c309a2135c9308b7b0fae480c0e68295055a086c614817505762cd41b7d15325b90aee17c8b7b01860cfc3628119157a49843eb9203055a30a40ba84d109ae135488e836f17be0e748c082cd05751f5e1638bc88d8b046421f87d716ee030c944833f11522ac408c8abd188a03945628899175224c43628b3092631f5c0618119157a2b145bb833f231a0b245c747d782322af4061893101861f5c25e833f02322af456288a91562051c26884d5146200ec341806f0d3a1c641b780871552226494c8a9b228e2cba54dcc3d230a463400a8b8d06ee0b3455d4a3181861f5c08c8abd087e49523ebc33f02322af456288a915621f5c061814705c6134426a836f087e2a6c59c8a310d122d341648b72969b2ac40a382e314623ffc344808b1132111c5a6924902e62cb422690f316312d3658d88c524912ce608c8abd158a0cfc45484d509a210fc54d836f0116021c55880c3028e1b1407480bd00522ce401d88990d122e94223844d02662dfa59ccb6103022ce2573c16925d128c601d803d007228c458b4ab194460b3491c4aa9888e030c0a38119157a30f4027844d171a053c8798ba7113210fc5ba489982ce226254dc119157a030c498c0d3074e4a1493548a995ce04623ebc11909a2135454d80c3028e046455e92610fae2cd462480e5158a310c02780390d061a7419f843f0d122dec22382bb230a053c07f81328faf310c02780c302322af462480e524c2051c562843f16f600ec554433f82322af456280c309a2135449888a90fae0cfc6278c49166a4984072843f16f60dbc01d839d1886013c554c6890d060aec34e869523062eaa19fc11911521f5c0618931157a) (ReplayFast.packedGroup 6 0x10e01b8043117a08bc00e88b3022e166c022804723663f5444f879b0b0e1d6427785110f4216b2021c07b003a01fc0218281045e1aca021c22f00b2010c0228ebb1b220d8475b829905fa3ad21b0c041008a32b40218d91006e0d143698e54845f00dc00e88b3022e010c023826304ca1ffc9e3830d045d016601b801d1166045c021804700b2098c340407d82da38e202cc03700b200dc08b807d0426216203ec037003a22cc1b083c30ffe2aa444f856f00fa010c02384f30ada1d945b384db1b7a0a7c14d8f0f06763bea2b6c07d022e166c01b82fd10b219ac14b867089e700dc00e88b306c20f0c3ff8aa9113e15bc03e81170b36010c02280471b4e51ec14f85ad10b219ac3b243c386c201f401b801d1166045c2cd865b00f60104023807f0436083c2ba81bb0502227c7748cbd17fe181c2b6876710da0f0c3af436180fa00dc00e88b3022e166c0218045008e22f430a84f31b4e1e9c1b087ff00b620dc2fe829b0376472c44f851125f10d8601b88bd06c24f1a279c037003a22cc27991b3113d13ce03d801d00fe0a0430a80371166045c02280470b0e183c27984ef106e17dc379407d806e0074459811700f6010c022804700fe01f4131828106860d2415b88370d6622f430a85fd2366227c2c384ef0de7144442c8415052e4e32359c037003a22cc08b859b1552223444f86f30ade1d94359407d806e007445981170086011c03e868184ca1ffc9e38323061a20dc117c859045e105445e861d0e2a221203ec037022e1a0445e86150ec201f43b247618f4e00dc00e88b3022e166c2d6876116851e9e01b801d11661e862b9886c8ec318342b64681806e1a04446456d808a011c9f684f10ada4e42379c1171e7e51c2340c037003a22cc08b859b0086011c38a8609110a519c3cd87590d02227c2b786b396c216ba340c045008e4be49f685110ada2d9a2a9c29f053632fa02cc05b106d007601b801d00b620dc2a98059065a00dc3ee801d0082011465980af10d9016601b805900b620dc00e85a7008a1a045a686732075154e0dd85528d0300dc08b805900b620dc45e8615082a216202cc037003a0c3402c8037205119c602180451d860a7c6d7405980b220da2a9caf3113d1056142913c803b00dc00e8041008a09743ff401d806e1ffc2c28415117a19cc00e4415806e0d8642c822f8c2a0c3408b8037227a0a141918836822f00dc40d408186262e0201bc0370086011c04081170f0a3cfc406886328ce218438a8b7f10d5045e04080370ae216347d190a50c02045c3cd8759008a011c406886510464be43078511283a1fca08bc0470086020401b8fa30bf221ac38a822f28ce2182040c0370ae2169c03d8041008a011c040842f022e104c20a86751d9e334c1b0878d217a415c5a386651066226c113860f0ff90d8603d8081006e169c21781170826105433a80471e560114767858d06c215c43ac85ab0a22136c97c8fd51135105608b80370b1a0d84a338043008e1c544078671104e18047d187851eda438c4224361882615c402280470f361e5c3ac867d0b5616bc5a386650a22098c18692f9278e205413287f8822f00dc2b88043008e045c4a787150f8a08bc3cb867d26f642943328829110e0c8430787f6845f21d430e8037095e1d8208bc811006e18542fc8fa30f0a01f679f93fc806f00dc03e88310c0220642cd883d1116415c3c28f3f022e2204114c61d16ed045e40c8043008e1c545bf82a480fb00dc33882a50bf2185430888190b3620f402280471116415c51887850a223cfc97c86691632225c2508b1510e100de579805b0d0220f403e88030fd620547ae81bb0f1a40ac7a590e906c21fac4018f5d0f1a1b5438f831d0f4215f40218041006e01143d680af1e9e31bc1148553022e07d41e58811082a419203ec68100b6201c41e807d0ff21fb43d3859b0afa41243c28f3f045e1fd443487f6845f010c023871516fe1ff203ec05b100e010c023807d105a3d743c28f3f27fa185430e889b0e2a21e203ec07d00f601fc0408857041e166c41e865b00fa01ec03f808120922a4c3c6902b045e02bc1e18f4b0f6108be824878f0d661e3436a883d041e166c32d8a93076615f403e807b00fe020411781bb104a20a43d88869104e3d7c0b08f3c8d03016c2c2883d0afa1a0440388550de6449a42ac041008a2154186825c90ab201c340859b107a15f484a86150c3a211402180470e2a2152403c5ff0c0220b2340c83d100618042c2857d0082011413c86f3100e0944142820d0d0121a630e84a123d120f602d886910462bcc4328577101a4e1441e4b818426502a371c3170dc52dfe30a93fc906717e43008832905b2bcc4164b77894219a25bac76116e73e9c7d14b719eda3cfc254855096cf16342d64aa9808a011c5544b61882621b25a6c047113e13ac4594b478bfe415a3d3c31f0f4d2d0e44f852311652d06025905e96732c647d390bc965f3d247ad94609463185402180470bf242f4518878a965b104c8f04b19894a518258ac5110a46145444090eb234d2bce02280470c1a2b9e2c184f2959f3624652816d1c452b160c7818b1bc92aee68f818d19d12abe72b829f1ce52aa630390aa953731d46c181691ae129c60a28dac94631d3484b8444945318a4287c61122b50e762b8865e80b70a2c179850e80b3))) (q (q (ReplayFast.packedGroup 6 0x49da002c68f000a02c2692c09124451ace34e86b29a07484490a83ab0889047e0a09193023d34062c386071ecd33ee0a884908d2f0e441a98696994b32940b88e22998f329c71281711d0932ce30882ab0be932c66568cb103ea079c76b4cb1995a3b440f58ee2995b07a40fb81f31da531be76c81e71dc931b673c81e91cc5318e8b886d298bf07dc9ee4c4f83de4c12623cee11dfe16a4782477d953605dc3be4a85854a104c2078a84988318942384c3d9a2e38740c58ddc987705bc0b88c6c953740cc54d4c3982d2059c63f4ac595762b140bf818319f52aee61c8ac5157530e66808dc70322389261bc1e703e637c21e8c58907aa0f446a7483183de07cc75d401187220042021c043209a20c203ec07d197930d61ae803498670c5c108857f29120c0a618c61109a6189c8ad475f82b203e43af4c1b89a2161c2b546e384221b8a60bc611280530362bf947c9813121c222400f801e02c2603c1af03952ffe0a18147029236025fcc5650abe0ffa5fbc02901952fb60a0829b25612fae01d926897d303ac95483f72731005e34686f5002d2f9e07a938297cb06b482783a909d23e1c8db9438877f0efc1e08860958b06045624bd7811250ba5e9cd031c3206146e44bc99c1e3d544fe4bbb9d9a0a6c77f4ba781da023a5d2cd8f1af605fc6b44ba3891e46840994b9d9cfa3c0c25e8f00973313a48e34b938b460ffa5c5cf551fbd2e2602a81ff011d2e160ce9116970710ac7ef4b7782f205dc6c54b738e2a002c3384b61a2fa3cda4ecc9e108162762499c413081224ca5a6c94d1246102c4964b43998e36d40b98e84965f012c080905e962b089c579c4db11a52b8e043808d050128f63108ff480f701ec8788a6280f701ec520840f14792ae671c8e4b0b52394241bc8371a4a08846314ab3897612e479a4aa9807e00f401c8cb09547220448a4a93894e128c5594a7589524812518c14102923702515cdd5030a343a4d1c5a123f52686209911293070c4420a494f89523f7a469c9a31306234c4d08163129e3d42146c28d039927a69008d28932f07cc80b486d877e21b24b3c4c3003e19924a7c4a9132d230e14582f7057918d62fd870d0e9a137c31a81b705c60ae245ecdb505363b2245bc179193922ce9d6879a915f022c85948ab9c1a0f14644420b840a082c15e48a38ae6104ca27489f87260d9a44dcb7328cd21ce2c98872912f14bca0c489388f23dcc28d87e49123040c448488d820249ba445c03901be3f6a443c0eb254d22162528b2e8a9f0c4c2a74881896604c23f2c0e50c6e18cc3f28ffa8d2f4bac1e2869690e30a2c15c48698c3e14c4303864e8a6b0524959437b83f24f4a0eec1dd0a6a40c20efc3ad085d04c68758fc103fe077c1bd86270b464f5c434846b287604c40a883b910e2101243cc5712222519a433c0f30501205e325834e8feb0c643fa47cf9156219c2be87cf122a205c5c088ae8f9f245418c87ce90eb0a648ca401d803a28aa438c01d14e921be00e89e890db00747e6486b803a259a425c01d109521a600e90a08bab00742ea4865803a517a431c01d21a9218600e914290bb0074a0a485b803a400a42cc01d2689215e00e8ff68def007437b4783803a1e0a42ac01d1fc509ce00e827290a700747f943b9803a0ee2428c01d1f69211600e8f76806b007401a408f803a023a0e0c01d0b0a070235fc2210d7d20f60f381f31a5520e61118fec906f088c10f8c5e9067094c10b81649063332c1108eca905b44bca454829803a0eac7f442f9809e0be2379c15b0de5209e0278ab8904b15bc756422f881608ba411c3ad15c50a4626b8290903b180498a46bf83ca1afa3d6c1030f59206e07792aa90330e24428481581da032a003c227000d075e0f281d690230a4c9f4480f8c22474215cc61105710afe30882be901b18448ac480b8c2247aa403c61120f1200e30e908c9003157483e47ff8c024df23fec5fb10151fe630a938c800704f40014363875a4d72104c03f25a102ce2b993cc808300741d78209201900461e283630d2202cc002801100811fde30892b685f3039417c454f8cfa3d4c14291b10a9e0c0a3fac163060d1f667c6887c8f731f843dc90bd0fb11fce03a87ed80e606a2135c1e720da09aa3f5c05700a6122431084708fcb051c0a286368fbb0a2c88747c585aa17d2123c235048e0fca3d8c1ab11250fce1fc83f30ad51eb60b7926e857b184415e476f82ce4ae2393c7270edd1e9e29a8f9e8f43088c0b88aa28ec30264976475f803a4b9a379cfcb09211b4e1a9838906cd02d61e280b48d670e4401f80e5028a1a0a340c03901aa19ea338c621205916b604380850a8d15b68898fde89e70e441cc8f2289df00ec01c8c6c8787186423c91dc86c3163c3ac872508164262117c3b30b1e0f7208bc6210c12214a03fcdb902e6332a03dc4130816293202dc1af039d016600e808f1fee0824327404782da4ae2020c03f078a0e4483f401d80b6007440e885d1186011c02088b7008b15c49c24041803a010457988a2808301140238041003a2174109801d118615dc186913a808b007440e4041808e0074020804504ba20043f28af3114606ec9c3886e808f007441c40439dce32f41138eba806f05cc0b38c8c803b016c01b8837045e016400e807b008a01fc02187ff05023aec1b0885b1d6d) (ReplayFast.packedGroup 6 0x3eae7328df5030a34ba5c5cb8b060906d610281b49daf03e42164eb98aca157c2004ca39d72328a74bc6090c9d399e0708e969caf3cdc8b68ef08e8f1d1c26f4e559cae39540f78e669ceb3b5c8494b679f563eb45b349c989aa134c2b2855f139137fe0a281391bfd37ce6f98e749f3f039406b8d509f2b08041464f81807601c27bbd1af0b5d0a3614681d29917322c641818d194d375e6eb8e291bd206347574f5d81de41da6ebcdd702fe060c70a4c9b875e47cc29f48418312061c67f4589993639c21e8c3d1108216227a6c5ed05c13ace53383111439379e06d80e71a6d3246648817f190932a66548de69c4737a475781911a45380e06f80e11dd901fe03f8e889ba7380c63b4c39a07e30e46e98d7a9bef32240b98d689b8315c42b989269a8707bc0f48eb29a6b34d47114c619b82318262ccc59277a4f0262ccd4302ee05d46b38c589a87350c9af8b4298ff05dc0ba8c7e9a6b34d49da8df69e9704fc0a28dae9baf375c0c38e4e9d8b3d2c0b4816718e539bea1a8e889c63301c2b54db59b6a3ac2701cd5902e633ca6fdc0d701ba31a26f8c173197937667188ea699fb3a9c66981731b7d32e60b381751c8d00de01b8f4c95ff31dc55c8cb902ce33f23b9caff0ee5210e4218b3e9b83038c6e04ba5974a376481e4de182da05bc6654dd9974a059c6e9c1731931371609c81451c0134c670b8df90b52383268dcd311be133de68d8cf70302374a67bcd0d02fe33da6a0ce031a82062c71f4db798ee2ae40bf8d5f16c216a470b4dad82d6059c6db443b88763b126acccbd19ae16a46694d0980f201d42484cf39b4e37142d48dbe8ea31d44684818102fe33ca688c241274d33b67378ced1a2206146eb4d13840a424a676c18102fe33fa5e9cbd31a2606040bf8cec9a27344c0c58dd880b303b402c4d1b9bc2346c0c58e2099fb369c2d48dc496c32d8471c4cc99d4e36fc0b38e4a99732ae463b81671b7d326e6d381671c7131de7ba8e70854f0a9c8494c71993631dc63881771b45326e7348c9b02f235fa654cdad1ab233f263bc17302ea32e254dcc77153637ea64bccc9195123164628c971af100de7ae803702d231c264bc173192d3d9e48388f5062e2322146c28d1f093c167828e86851b0a3415b4dcf8be6373a769c8591f093b468b284009bab012c6ea4d59830e3562651ced11da63ad40f88ee2987712543be4a9b82f2328a3bec77d153630ec9f78d6a9ebb00dc6b64f4b991e05cc6b74cc9a75633240b98db698ef05d40bb8c7698fb02348bc478794d62b742b887870cc923160b3816918f9199e3338b1d118a2c5c0b38b1a9d8b3b1443e4f498b0e47ca762c2a91d893cf647e8951062624425fcd22517f13cd60a28f9484ab15642b382549e5715642b382529e4736c40b38e3e9e0b39a42d48e809df7156c85d4d638aae506a654ce871b1a05e46544d6184964d3a5a6c5a71df524ce6b18d60923f169c5a68933081e247a77fcd8d195205b47134efba49a486a77ac23521613b860ce8adc9d8b055c8344af78992132c57b436d8ade17ec1b691dc87730ee41ff424984924c6a75fc55b27a9047e14c811e950b2a145764daba5e24bba557caaf1afa360414b8d8295eb2bd46d58db105363b1272dce5b1b0d36660a0928695eb36ac14c82971b3129ae53593af15e9396e73a829b1cb5226609f88989b573afc6d5829f1de934b6027804d009234b2756d135040208ec84985f4997732ec7704dd5809e37526c9c1f303da364a6b0cead1ac204ec6c04a078b4e28242078a06934f148c4d34ed19da63b4265dc0e319753b8665d80e701be328a5e5c5a91cc5229651388a511a52c8e061824d16462fd45fe8b1517953b661d0904a89e70e2c2794e639cc6346a72fc1f303ce397a6e7c11310a133ae0258cea9a1334240c28dce99cf06246734ded809637b2698c0e31a6137ee6fd8d869daf01dc4304df19be234c26b1c13f1ac5395e0f681f31cad37c60738df09da707d40f681f31d723b02768ce7b1d73078c9048cb09cf707bc0fb8eb89bf735fc2d48d8c9be7399c2d48e7a8d3300f426d8395243103263408699019137b6027804d1be533ae026804919d533a60258ce89bd737b46f5829f1bf52abe5578299053639626f6c299053637b2735cd371c72062c6fc4b619ce205fc6fc4ab395662d824eace6b13a933a60248ce89d9f038406a8d529d9b00ec9334ec383ee34aa538cbff14e12b7656e8aec9d5b050409f81371bb5300660085f49d4b0e441b34e978d421a4c97b4ba780a22e9a735ce6b030205fc66c4e6b9ac2062c66e4cbb9cd603740728cba9cd7326c0708e6a98c3318468980d5193531966328e9701c2036c62e4e979946035468d4c6581ba039406b8c64802f0e3c00b4e6f9c52348c0c58de89cc737840c88ea29a6b06140c38d349c63354c0c28e0c9ac7051409c8d629a6344b48958d3095bb146c56e42bb827e0aea711cd131bb206447374c6181ba035c6304e1387520d64005853106fd27660f989d89abf392c753817f1c1927660a0919105e1275666d8d6b030a357a4e9c5a713a627644ea4df181b2346a6e9c1851ba537560248cf49b9308845794dc181b2037c62e4dbd820204b26dace17030a35726d6c189030a384a6b3c189030a359a6c8c185190d35c61808674858f013c1634d2b8736)) (q (ReplayFast.packedGroup 6 0x4e8c0b58177191932fe65f937f1ce541ce0198380947728ec18d89b286db148c1b645df8426177a836ce89199605a4723506194d64eca4bec311062a25f2319c5f90c65417e30a861d14b5417612883249f4f3e9c88050558c4643e43ec9060a09b1444903504b86221dda4fcc31f063227e2821c60d2831044e0908112908f211c48a4ec59e36381c2258f1c86c315cc1b04e458ce64b92303c61f0c0e470a5bbcec516ed38c61968c389c4f17e48f191009b1b160ca0c8ae70b6238c26bccd7902d605bc6c64d799af205d47134dad9c8a36b4743503f82ae3b6263dc7010b4216149328c7b234a50c27aad26d17711ec66dc8e8902ce391a3bbc7b10eed3b8e7aa8f70994f3f9c3c891b496f32f0c5bc8173166531ee9328b1b274d22f645e8ef696ef360464e816d1c352d0e5a18b77194e05d463d4c77957231dc0b48d589d831234139409fa28e02f404f849a8193012406443bf89360efc7dc4e7b997e36a40b68e3a83e339ec0f88ec103da3b8a56ecaed15ba491275accf31d6a356281ece1d031a377281dcd17031e387279ec09304b63cf2780c03b215e1eb2725c1e903e63b523d0c7a11e0136fe6fd80d51a4502de01c81f3044602da669c1af101932ce13c943083e307d40f84caf9e5632cc1264c75807600e463a4af5955e12f457a442d8116020c216455398ea154c6574ab3956640ea3d0ccd31dda36fc78b87a11c9502de07380b708263fb279ec1f323992ace5598f3ca0772acc7555037840a0a32819c5eb0bde194a41cc1f3107140b62e085b726811e863d690ff0f41223e7de82c0816f039c0f980b6909341dc1fe482b903600b49874813911e20ac42487ff10252a462b88a90a03b358c9b350138aba158c2e74f3d9d5e12dc7534eb3830205fc678499b9ace338a18ed01313360c726c8cca71b22319a566c673218d12b653a8acd095a2ada403c523100d266e809831f064225ea4c0d01d13360c8418c89809337266c18a8a668c173cf47598f3d06320c7c4fd45318a62182a547c577151d202e40590299862252a80ec951266e234218ec8fd063a2342809c99b12a20c6c50e500f847a3e526fec13d1bf940360fb9166a00f236423c88ce9bfb05246ed4677828a04e46fe400b80164fc433b50039236241c18788da9ffb15c42ba88da9cdb25c44bb88dc94a70eec2134a058622294a31fcad3140a0c6451d46398c7e18e2560d0b9120625a418989168817102c5604d338a3624520dac1b52195347668e80e301ae34ca68ece6d01b23472761c1491d853fee09d8de29ff32b8c8bb4ff795a624222e3c5c30b8e0d3a4bcc32112f13fd618b831d11e926ee2fc90ee86f30de461a48b991e226ec4e741df9172077a7f9c2211cb13fc62058aea9f8f022c8a04faf842a00d27c9c2c528c93e2e084941e9b6f16d46db4f498b0a3f1a79dc55b0ac21742770c51328493afe25290a71631388e6e18cd502e63aba6f8c5f920a937467278cd502da370a560ca9f08122b026e5cce504b6368260bc59f182e479226ec55f0ab213742e54db78b7e15aa685ce0b1c2e13dc6fa4d0580164fc47c94c9b9b9634140c28e1a989f0ebc1d585ce988716842024c17875e0eac2e94b9581860e541c48c42867f0f1419f4b219fce4cea58dc27504f6023a00fc01f09812c5e1af84ea803f007c8614ae58ac20f0475f91370ba11f163788c4e8f633d5488146fd8dfa27923c3cb2516362c5c58f87b11641155e60b8dae80b3014402c440b8aae102c2078a86840f0ca410346f9890e122c00d44618ae23ebc8da4207865a11842f787c515560eac21a85a724221be406184d109a617ac1868475040e315c59b836f072a2e543c38ae5178d2e565ca918d16f9081e2d38aab0756157c2b2845f040e468a5d2c4d109a6169c5a694248f8b169c23084310bd6156426984891935118619584608aaf104c205407d80fa369a230c5a7091219d423083af0912169c21984310aae14fc7a48a290649155e5d284950c4a155c05087c510812e967118ba501d210cc7f98cec974b3d7c7f88d0b086a357c5d2891e9a17169c7af842699eb03bc95e4ce786a60e241bb4c1782e63302562cdf11b4d0a9e1028245054d217624d83c110b92aee55d8d0b030a374255dc18102fe33d2515cac5157628ac0c38ce68aaf457c0b244619b6e122c8288e23091236dc2d38407061a11d495e842701de11848758ee109663ac46ae81891e751186213843108660eac82e92f91f16155c2ad8c17096611827c5c42721d64af404283ab20ba4be47a485570ab6424c7c585f508c311848d14ff388ca1f12770cee1169936de6db8ff188ca10cc3e24e2389123fa26dbc4891fd234c47118e57092a0cac6db4e238656388a7f4c5a70ce93ad60b68ab89c47061c63b4ae5867a193a0f8c1f103ee32c41608eb48dfb2bc45338a1d0dfa2b92420ce23108251a27f1d15d0d371a6c7eec6a71b7936de63b8ab91b6e060c22f8e569dc33b843c3401181c20042416c58d10593f369df93c09ceb0a2c73a4a71827e29c2562c1611589313e0a08c4e952712a45494fc18ae25142340c0490d013eee09b919697f32fe475c4dbd826e36f273dc1f31cf53ed60a99306879315cc1e4426b809a09aa1e6c5730799202e30b880a8d6317f43584fad83de3fe2423c58b108d102e55b840b152d) (ReplayFast.packedGroup 6 0x494018802f0052074c1928979092610fc22081f91b02032c10c8221109636dc25a8381288907e6102941903a1074e00186750b4e1ca42c2832d04360224092802903c602148ff92a11ac609343c481f9086a10fc6308ceb192637f45e98751007e387a001c6750e52000c19289791b02124c21f84411b1a074c13782218b3e4e946418aa923fe10d46498dfd1b02169c31385f520d20b4c04190310b8616e465d878919e2360c1bc8fed0442031c41b437998c233c4832426fa74a320c55491ff086a324c6fe86750b4e0de41e7826f0b7216fc51282210096204c0ce8ddc844332ec9d28c8304424094661426f8b4236042d3856b1922170c2128789144a4de49d28c61155233c48328fed106e096c13780af196932462d085cf1003151404383a310010de61bc84b4990707cc0f68ebc86f3111c55491ff086a324c6fe8d81274a0a4431481e120d20e140458083197615140678a25196233c41108689097a330a001c6750e52000a1b4ce5f1d163fb21b2c12500ea0de401a40038f06161410d85a723fe0cb46b1824d28d63bec21a843f088206bc10b8c931b56073c6fe85110b86136429c852f1f7a32ec1b280310046212c25a8381079e37b400193a506d23244661803902d23c2c7f681f31c75000e64e8c8d190628b40f980029987330c0b48e3e86d34fac1b44365997647fc6fe812500ea020c61a80350f120dc41a88ceb145a4e9474187511a8200fc1c983651fda4fac0f98d389d07067461e4e8189a60eec8834e7ba3fe33b2394c72901d23ed48ff8cd719d9349e22384b48e5341e4394867499af04243a547298e522b9e0428089246d1ca62c2872909a6167c9a78083024a11043138f908e5316148ff87290776168421f84410a3e3d249a782492272404c0438ae68e5312d48ff86290e5247fc7f88e7b1f1a022c0418d26998b03dc9894ca599ae3ac40b48e5099273314652817702d6324a73fc99d142d326664c906c9cf70784730c62905c139665e08ba902d22cc2724c24d1f12094a719c0f128590ad6085802f2526093422182b51b552da65b48bb302ce2e6a1ffcd631df60ffa639cc731cf522965d088a4945b18fc891891506320c44516442188423c5a6d4c615239218da210cda91dcd0d961c88365084138a638a8e130ce1388679794169c3f0e4c7f64da98b523c7a6c2cd851b51326664c94371c5132660b58177193136be73e8e3d02d233021bfc5d30ba20e8c2cf837e8aaf36bc40f855728ba3be22abc5571cf936be73e81751b5d207e40f8e7c9c374d1c63f4db19b62330c0b98e808f8750947d887c2997332e40b78e2898ff01fc63f8cab02f2363a6fdcdfb1b7e32aa5a0c1e9168138660b58d7a98f3103c4fc4b4182762d02567cc79159d210e4218bb2918b231477f4dc78ba617342d084289b7725e48414d6f8aba40e252bc5a114ae1742647c38d07263c92079c0f3269d31ce639817102f235ba639cc7302de323a641cc8302ee05ac6404c83990605c46e347498a0a1d22447c88f04a1367e8ff8a3c997f16149e5441b878a106a45bccbf275222da6c1cf0b1e1132766cf8d8319390e167e3838520d1367e0b58177191d36167108175276d22de45b8e729b0705c470d4ae795ce15126becd4b1fda12f40b5803f1c911a6650b92ca8443395464f8e5904423fb2137caa918c233ac34386990db64e84138826f106e096c65a81691c6528961cd83931e190da67208e5f04e21b6c36c87070d1e0da46508a251c3d28267898a091e2935d691782488daf07cc36b4d4b9a9635fc6c28fec9acb32d46cf81731cc1352e7348d4b1b0511b6236846f0c4a0dfa6a6c39107163c826a5c03b1fd9333e66781731b75284e2d38e931fda2ecc6db40719f2e01c409d8d64940b03c404f49f993f228145094d478472092c2b54d27817a00b41bf403d807600f46be4bff97fe3c8c79983951e4d227602780491a76352c6938d47113a353263cce1918f205a46ba4e1982e6059c64946d783ce1b5a6c2c03b007e36126bfcd7f1c3135ce6b98e869c83362475083931d1936261cb83911d1d2ffe1cb8f2c94e329c45ff8d889b2b4d5476849899cfe3a0a4bec03b007a36524bcc97d131225e26fec1471bf933167418cc51c813fc6019802f06fe022c0924c85990a37726c4ce77028205146c44f2d87220e647964f29a33a349a791c39307363ca2784c3931e1133c6025804919e13c2e1cb83911e153a1e7918e809cff50047204d8197422ee245bc8b71b0132166b28173190933160b48cc49ca7327c7f98e689c4335bc0b58d809aff05bc6bf46999cd2394c73f8e590d323a1a6d6c2050395282e57a8a0a9b0f13fc2d2440b88163fc26b9cd8702d605d46b94d879c4205bc6c34d799af236b269dc04f009234ea763c3970d1136a671d8da902ce39ca6d9ccdf02ce341a504c4b9096e3a02503ca071411284e4fc8a1284d703641354a0b9b660a6c7634a07940e282a846c4412111420e8418e46a113054c83450839bc236e283fc39f2691268625089a128cd3c5678a84bd1d0941f61a185ca96432c84a25446184ca1182204c4092881228e28d88a2940718542fc8b7492f30c644bc48b991720c7c18c89b492fb26244be8a0293130c6c188831f131128ee23a8f9a92ef28ec4bb831f12fd1d1e2b78746a0f302fca2c80c0991b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c64c407b892a30e2038c0d128b2033a01bc5d322fe1742004c389072630fa001c037092a01c40048fcb216e0664001849d0cea124c085815f01e211fc28b80e900f64434046809d25d901ee03d8cf3157205bc210408d8a8e152404684ff1835057e33a8fcb216e420c6dd824d0f42182c85c8eb5081e1524273915713f212cc8b784448217101c90890830c7e182c2b690b8811b31045c984b480f70a9485c940880e30024038910d00e200240788003065601ec28b8fcb216e0ce42e9939321b2167c899854509ce111203dc0f1035201d47e590b700f64c6489b8585005600a404e920d10c6093c26881ce80f703c40d480750a2e3f2c1928585047244dc0158029241a285c431407180e200dc24a8009000625e419c908280e300dc0048d6300e20ce49c94071801242dc01b84951f96000c42d905100ea42dc126946b035e073c10b8d630b0a3bec19c8cb30eba4c7c2888e49006a0d741b88a2d210500de195800880173f1c8284009892a000c004810b1871002601b80030012002c1f580f5263201c41228d610cea1f0a005c00900160c94038c675069d002e00480370776000c10d800b069e091411c824b1d021f0c6a383f50f8603a421b85891992039c40f883119da4b84219860d087a29c40e3853f1b2e2bfc7f6400b8cea002601b83bb0966000c2d385a10016108c1f6842507ce4c6489c80bd14f2086c2c28c1b005600a42f580c316d22af434c803f18fa124495a8fc9039e04d40318ca3172a0022005c0370b42002c1a793930649002e01b85a109660f3c001800b220a0c944bc8d1b1b0a01c46b981f31eaa361488285a7017e03049f2802b0052020c8ba85b90b06074409989891af225f46788ec3204a2aba005c0370966000c2d09367077635d410d85a7079e0cb46c280711ae626a40f980e701d209c4a2286db0dc21bb439580711ae6039c6c281f30b4e29e4005917514e20b9c03d860b1e16107a03dcaaf1b0a282c57a816b052e38b201bc495006e000c61c808d084e023401b834f00060c3424e8325048a33243e184930816281c03d8a851a8e18542fe904b050a16944e9854b28e5023601b8003187200dc1a78325048a44fc10d85a7096a111c001808d17ce03d49068c091b2e50ac9858387073e18340f88a71113a16247f6923b1a3a036469084031a29023601b834f064a091489f821b0b4e12d40018d1b272a157c046845f08ce4b8416c8a71087a34b46cb858902be3fb40e3ccc9191e3532046c037069e0c949ca85d3227e346c122821b0b4e12d40018933011a116c21984311baa0a448558d970a02305c0f1858906d208547f6408d8ba618a40468471006634143a48f4d088900de24a80370ce901c60388d7f02d605d46b6400984e23fb436d86c3009e01240048d3b1e5233820afce5503e6364c0f681671c5501c67348da302ce38d201bc4b5088e000c0388037261603d4085c32d0ef900de2da85c30b7e285c9a88acf006e2ddc462839b03e6100a038c00300e212d422f8a7108ce111c1968d850efa35cc89f84932256042c05f8979018200ac4c4808503960b644be8d2d02be1b5c0f78eb682bf0e5c7638af52565042e6b9912b0efa117c50b846700a6169c223821b0b0a4b8421e881105b234b408585b11aea1a649c48c34821735cc6bc8cad17fe352c201898902be35f4305407180e2000c1968d73092612d40858ed90efa44fc6ea912b086210cc9328d85090e24cc223849d10220a4461a81c712f2030404281cb12fa2f4c4ea875119060e4498b92b30d5a36f46f541c78efa027489f8dd52256169c10d85850172093c00d81c703c607741028d7909e6352c0ce8aed0c161bf4316862f151e4404869878515ee279c55b8a690b3a2a5a038c00300e212d20afce371b4901c6196877d227e35cc8958d850c5211c468284450bda183417082c11efa365c65f8d7903e22ffc4bc8cf1131218c4038410b8916057a001c49500050236192858506fe4ce2001c72923fe000c04690b71f96054c989812520a201cc0758031005e042c0f084b3077610fc22081f9237e0b8419586270702151c1ff8dab09e2074a0fcc153024a00c42ea84dd288a4f9c84641e1811a000c39484b502a604940858029005e00c49898073216e47fc28f862910960cac3ec844305c211c430682b523ee1d240e9c9791d96010c78f8af31e1d0236001834f064a1ca4046843f088210d48ff8ced03a6078416982db0bea135c26985590ace223a0f0c3f707f20fb42f19129048e42ac29f8ca518ee2b74152819d20cd074e06781e1010a1e0a046c003069e0c9439485850b4e086c1a791ff086a10fc22081d3011a01dc042808903c61e9c6e381251712520c102803100522aa442580cb070231845e981f9044337f433b8ffb1ced07e66758fed03f208563a88389157507e63a8838907263a620e9c4410f06074c0f085a107da4e4a0f0c4b5019e18a4041906883a71e0c220843f0926161499481d304a2388485582151ade0eb42a286271f2241a41b28fc683a731843c18441087e124c21a85850b4e086c8ff82351dea3f442cf84b50c520a44834838508e207840e7813506fe33ac26c835117a6074c0fc8271107a061461b41f98db61c1c3a88ea519ed074e7208e5f1fda00fc01c8ca080070ce433a87290006023403b80850112) (ReplayFast.packedGroup 6 0x252c4a88a7702f90e0e0f79242812302d43e387c907060244428451fa3fe4a640bf8501971a12f45c744f3975e289c15088d289e3454424a92590f910fa612a80c309a20fa2273c0c306be248c4c088be89bb030c2688b2917a23724614449383f62ecc06f8b1c890f4a7c58e445b967e2d4425e8b528883030c1af855909ae080c867442183f62efc0738bb28013002406141e597ba07945f84383849202d431580c3007e1a0c7ff868f188a4bac59841bb84aa030c1af84d1117e2f4449288f703762332151c383054607b45e64385870a1fec5e04375809e01245a7424981860e441c98c44816b02d4124815b20a2092419c80b50492056c86f855f0ab2174412480b509a2134c2f590b7135a40ba124c0b5086a0922175c0d9167d092612482eb16f2199c1ba855f02fa134c26a80b5091226142b28a751eba1012175c2eb0493134c05a848906ea0eac2af9347226e483401480990492195a20fcbf5173605ac5d9437586ea02d4244841f016a27242108b7914ea05f2210c0b5083e272489f84210d2a05f453a8bc316aa06145c84421983a107e05a82eb091202d40748bf90969102e53a8c5486eb10d405a42eb892a199a124d2b50ee502d650b80b502a6414405a85ef0bd609242108652849302d42f585ef0492102c3284249816a107c043807310dd02d650b84d109a602d41ba82eb1ed60924819826d03bf22840ef426d81860d7c2f792591d7222d423592db08922a9c544826d25222cfc0c38b548493285c12482ea87d32ebc5dc8b1d162a2f121bac0b5142e17bc2af856505d63dac8a8869500f2015c5878449080a21dc906925885d717cc2f58931016b125405a424985ee3dea05aca170c56030c2f785eb05fa194481982491cb208d41c9892f06ea014c8ff801d020e215414a809125b6111c1c284830e6e1cc4378868f07d20d0c1758bf318162c9405a8bcc87d340cc45083e910450dd617e94832065092621282fd206617ac2f786510ce6431457d8a65142e18ac2f984d109a6135c22082b9223a521c10292d90436150c1c3812100ca0dd45828a23090e09245e0884317662ed40a4845a8493030c01f824924fe05ac8138b9a890f030c01f8bb9180a2fd4124902688b7030c01f920f1cbe07cc93f4441a18a2bec2b38559245e049401491bb0e1d10962f585ef05fa0cb43284423a3fe520a210c34b1a31107e1a585ef0bd650b4328440b89a2134c7e590b70b2d0e160a4814717690e0e1518bf286bb214c5844249828e2ea40b58c20848f3d549368b9702de2d8a11acba11b022c740b88b96817f030400d80030c22466416290e4805b04343a5401b800628a40608003003603a425a84930b4229e404380f5288a03f46188249070200b405f41d399ba05e462e401b8182006c24a8337193103f617988708037000c51480c1000618441c28495087e10d41c181d308160aac00d85f5203a50647c38bff19260ccc6fe82351976091c0f98295186212d407e835d07ee00fc01c87cf19a232dc27b8ccc81fb07cc17386ef19d6107a00dc00301820e1424a84350706074c2058c93066637f409182050b7216c40608247066608d40f98cbb0006169c14a82e70dde124c5148c310dba15ac25a82711922086c29c947f0036028c07e440b866621c21c1c003070a102c15580c1092a10d464981d3066637f411a843f0c22091c2fa81f3052a28a416d8c3105ce12d41c186ef07da37b4630841f98d61d42205c0c103a60ccc438800283a703040e9440387364dc21c2c0c121ce000a060c32b01810ace51791c111a5071e2af855906820d147e590b7038d09ee00e85650ace09ec24a82b3019e02aa1bfc55f0ab21734a1585d0856712cc96d41f18abe15640f8427d8abe156413e85cc842b01e403b89e282d32f1c5be816702e62eb4a2e8b3681830ca410a8675042a000c19180c1061a12741599319092a05a2159c4d109a614fc0be86751556509415291a720c2267c30a887284fb22c42e84215818215642af8329065a17342e88fc9075a085404284b308510856060832d04fa0c9c2f985590abe0ca42e680030ba23f2410592db0bc50306195832d0652125400180c105660aa415791990006184421a85f5087e08521bcc3ed084d085667680e92702000c14a8daf106208541bc8d5f072e39321bcccbb15520d7616d8629256612d41fb8dec86a304ec0a28de881830d441ae832d220a125400180c1017e00a45148083026633b21b4c58309c6487c2e943658ac615747c54215828a08520f8c45f03e10d7624a8e3086a30c8c00142b59c9631ba148c20722e909be6b4818519c905a659b8bc702d22eb2123cc8d274908d664e86fa842b04ec0a48de283f33f3c25a41f1989e33ea0f0cc9b03c234540c58dda83c306040bf8cee83bb496c58e8bb902f22d8a0e3c9e30b9901ee01580210052085c431400380060cdc03d8495038e077483c8003198a32620eec07b23fe000c13b931303ba03a424a8cec83bb01ec0e3800304ee4c4c0e9c4951931071e194800280f7000c19a807a811b125404e407b800601ec61d8495011a19d404ec7b1197238646c7408d84f24e9a03dc003064a0d0c120807a800702340018e330139057e6d98d16821737340c28d06813b125400182c9011a03a41998cec811b02341998002811b000c19884950006)) (q (ReplayFast.packedGroup 6 0x194a4382b9084501961c2804109a6134429f85111e5626a48a881b7040a0a8403284d10082134c2a283a304361084124853f0b4e030c01f850124ea2eca123c04109a6134429f85a7018600fc2f984d700060ae4a4382050436151492583a3083e091c0278fed03e649fc5da4247a4f62ef210fc33303fd080e48a88d5062e258a0ffc0ab038e10d42b3855903fe13541a79263049e080c98c81de8407159c2ac824f0abe17342688aab24422b7c5748999064202420ffc04109a207c6269853f04fa0d3a055c32d038e07c402080c10abe15942b3855909aa17444978fc9092a07fc98c8203003b00749c080aa8407010413e948309a907fe2b3855906462b9c12841f18082030426884d30a7e19d426a41c7942e07c40ad855f0ab2071c62781ff20a2173a0ffc041216e278a0e3c1c7142e07c402084d109a614fc10f81fd26123caa0e3c1f1008203040e3804109a2134c29f834509a907f62f984d109ae0f4c0e841f1942e48940ff8b950b6a11d402080c306be157c2f984d10ab2135c2f5824703fa3e1433a8ca3189e173c0f89239063a07440e78f2b18fa12cc90641fd942e16d40ff9225172a11d4020855f0ab2057455885bf189e07c40fe8bdf063a1104901820305f50c7603185590abe173c20385a7093a0104061803f0ace17cc26882bf049e000c98c842507d22c8c24384dd20ca0c74a38817c8b7f497c10fc0410ace17cc2ac82bf049e000c90e8bfd18522f6c88d821f1191091e26a8495048d16d60ff804101820cb426a4543808219d226ac0410abe15642e6924e83ff010450b83af13c607fc26984d10a7e07c496785e288e7498c2cb4169808205a4927433f966a0cfc5d543d388823e1219ecbb916960624612416b978e30b40b58bac855f01042af855907a507960618c4b166e079400840b58ace156405a9263055e417205ac0410abe13442ac84d30ba214fc55640598dce17cc19d82bd0649010626a80590c92402402040598082402402080750046016405a833d0602480c3da8125053d010602c84d502b64144020434d88e63092020c4d500b217bc2f585430b6a0d34020864e8b6b13542da833900b116d602c854302b617bc2af85590bd6193c2e88afb0351150e02c83470a8513562f585ef05fa1944339805920662bec86281a888e7030c2688c5316662c545ec405985fa402402c435d80ea11ca048c0c317a2136c614405989aa0bf42f980590b6a0ae4174809106ba055c76045b586ba47fc2da41eb8b7e07dc0f58be08b7f30440f48bee8b6b135417e923086bb0bf426a8f3100b22dbc2f982bd06ba098c05a86730b4b05f426884d311fe240448392171206164c444435d85fa4024048848f09aa17bc2f582fd0c9e02441d7835c8b3b07bc766459784aa15b606184d1185a315c59b8b1517b90a7e6168b7d053e2f722a1c0b50c92192c4608aab251e030c1af84d109e328bc4ab44d5812213c421a864900b217cc7c285430756134426b84d503a23cac339921089ab030c1af809109e219142f5864900b217cc21a8f851946134c26a8715130a150c33980910c9201645b78645172a0eac05a862b018600fc95e8cf52422034c1ba83e91e6a0e0c7668b6a8a87024421a809109e2030c1af80590c9217cc26884d71f0a1c54247854303a2073c7958085228e17cc7c292a101d200a409987728a87024427886450c9201642f98f850ab2157c2e780b516de23dc48188fd242e104c62445399fda147e10f8223163d13c627885ef0bd64012278c059102e0242243c13f02722d7a159c0c306be13440278bd50f99016604884350bde17ac17e8059056622a41a1864e85670acc04884d309aa016424489850756101c2af8565090e127433991a2890f11d405a817d09a210942698fe112aa252c49f8963097e18742ff909a884b1e5c3ce867d0cfe12fc9fb42b38bde17ac17e864f20de0bf42f982bd0122016415983ab0ace1564247905d263231ec90642b38bde17ac327809109a2134c4d6820505650e0e09f838280b317bc2f582fd00b20cb43274383828a2daa02cc09105fa0ebc3228487070613c404885ef0bd612542478059084913c604882fd0c8a0acc243c55f09a215642698f31040a17444d64383816a0bf404886450706134c26a8489130a116c0618bc718962f745be8bad182607bc35992b8884b2f1c62a818916b50e0e17e80910c8a0ace05a862b0bde17cc2f58c0116fa304c7d889d883bf159c2ac825101860d7c26882b2816f157c2f58d0326323444a18409185fa40cc26884d303be0bf450b80b71ed604248198511070a02d4061835f09a213c4632849524b20a844918383012102de50b8425016e0bf42f990331046081415c81ff23fe178a05bc2fd0bd617bc3288337016d116e2a08a2285e30ae48ff9230854325248108950816f09242b385f3084a285c17e8385206602d4268855909ae14e43a782f104a6121ca4382b90a3e2efc5da86e5175e0a845d987ef016d0bc621282fd0be6285c81984d109ae0bc4a439105057247fc3b942f18a720bf42128a172066159c2ac824f245e0a54178806580ca2ed40f98bb280cb48bc94c812100ca116a178c42104920bf41c290330c56030c01f8501176a0bc43778fdb160a01345d84501a53205fc280801d0132116e0c0845a8a7302d426884d31292) (ReplayFast.packedGroup 6 0x240be83850ace156412984930aca126c7b5925d012212a44c08bb903122d2a048c0c3007e314c6078d2b1899019e032801d043e001c2b3855904a6134459184dd0a3e234c004834d000a10d44c080c3253a12e454c4065803a0cb400280090082157c2ac85cd178e10d462a8c5718a212e4289401d800e001400480410aca159c2ac801d04a6019408c8435093649647b5898106790196268801d008207c200ec007000a00240208565003a046421a849b1ed609b200ec005125e007414a80410abe134c268853f0ab2174459e800902fa001c05b8511000a159424d8f6b06fe10141b885ef0be617ac6008b3717ba2fc489186be803b010426984d10a7e001413e8422800f00142f985eb001217bc8a88fb8800b001400380f700c9001e003856709a2156400e825300ce07f459184dd0a3e17cc0fe82bf12f2049a033c0b700cb0e9c00240598ab2157c2e7804109a2134c55584d5054a315462b8c2d27620c64586401d800a03c403240078656001600e80ab03ba001400380410be6134426980591e623e145b7825511fe240448288c9120e024428a806720410166002801d01560d240ee8007055e285c02c8f310b2d02ae194800480c731545e384b918a1007600293a7001200140918279008219d40244007808239fa002c0c3007e159c26885590176018c00e825303ba124c0fe821f1646137428f88d3000e0e541b780ab09b6169c58f8b6504e204fc36c80052475001e28f8bdb16f62cd488d81ed000e04fc8a78bea824f1344469804109a6232446c88d50a2a446a00ec0bb024615642af85cf0a860072091c0f500c902ee0318041003a046426885670be6156426b80bb04a60774a4382bf037617cc26b84d1290e0afc0ee80c306be134c2f58a1722d22dbc7b340bb80ca02de02084c680c70cb400ec0090abe15642f58063016e02ec2e6801d03fa340c79540bb80821344269853f1162171a05bc0bb0012018c05b885f09a902ee020800900c63f24102808502fa01942b3855904a2217c8e082ac80cb002404f40638abe15642e8804980823b8462a8c4b09762f1a00ecc570082030c1af85f309a2134c51782bf053e2882004c009003a03dc23f87d6803b02ec004812300ca10d4024801d02ba018c1748041086a049c22d8063226a0a5426884d7223a0e145ca80c3007e05a42e4921d178a30442a081fb03d64aca0b4c041174a48cc152827b2461018e13180630b9205a20aec0bb003a048c00480650092498c1a4815d24c60104061835f09a22e9413c84f082bb4c642b6412380ca012400e800901860d7c26884d7092a057421a816b226a44741009131024621540768ba707620fdc067416b8be60bc20b4c5f30572010490e8bfb0b49057600e80bb055e0d2400440bb8082000c02480090be6134426b8495046a447415c834902d5019e1138b3480cb019c004804900ca098c2f980bb0b920d247c28f3116de169205dc0670012012400e85f3017605747c28f31252615b20aec00900ce285c02cc0fb00b102ee2f5931904f2340a033c0090092019400e82af00ce0d24798406781860d7c80d8065008217cc26884d3057e019c5b787b3120a23fc4808a270a2a07ec1c18b7b17b61674608406780ca0d241574065808217cc26884d70006077488e82be809300241a080090082030400e8049067610d4373834300c70104061835f09a248cc517895880b30eac42b40498012016424a801d00121b9c02080c100ca0f6402480670af609d410d8127172a116c061803f142e20a409a815102ba018c6e787871a4a1a0a032c34302d1012602080c1003a00242af855900921254032907d2439012602080c10abe156483e80c3017651743738041243a0cec5bd8bc518922eac5ed8b5718221dbc02481ef0d6501960618b7b178a0cfc624401d80120cd426984d1001201042e2801d1152267429f9221092a09e49d3823509cd007600480410682267406088a909a613442e2922106760e144a4830d0a22098c06189510aee41243c6902b0daa4e3c00e88d10372019411680111895019610788e6803b010437388a909a6134429f85c5048215ec0f24009838e00240a9905100ca007412340ab8082134426988d31676269c4d24065838e00240a99051003a071c00484350ab2157c2e6804115560a9491992631f6a077a00ec1c70012010426984d10a7e0ce40a9855f0ab241442e84009838e10d40ff80ab038e01042af84d10ab201941248675070a169c2e7812700120a84127931909260a8c7c384950aca159c00e85e2855b010426884d311a6236c46c88d50bf23efa151c0c3007e134415182b3164614e426e424f8ab2157c2e785a7018600fc1af85650ace086c795824f226e454404c8375055a0bac5d98b3f01b2284a156c4d303c64f4c15642eb818600fc91d8b9b03022d12150c5590abe019402080ab03fe092433a85cf024e00242d38385038e0a8498c849504690a86061803f04363cac89b91510132107c1ba8b2b1fda48ec175424980ca07fc05581c70082159c268855909a60b8c931824f048e4c6459184dd0a3e234c12488db11b2235445390a48493159c2ac824f09a2030c1af84951149091e020855f0ab2173c33a421f8ace156412780c306be1344279406583fe02ac0e380410be6134426b81190492108410f8385048e))) (q (q (ReplayFast.packedGroup 6 0xd8c19f85b325ca08343c98d290356086410d8fad053a0a5c2f340cd872e0524342407d81d23262023c07d008e39c40668df9032239ac71c83311dca04ec0c68ef101d6012c7e5832b2626145c07493431dce369c7778cbd1dda380c14c888d00763b0c04a83970d423bcc7808693106249f4975821b1dd2110e8728b9880fb011c73880cd032239ac075931301d201f20c8c0471ce203346fc84951de206448f88d3688830b5413e443b89fe0fd48b942a9855207aa212c3a30e92141483940cd8656109471c82ad1b4e0664773875b1dca1eb435186f10199109621282c91dc910960a69307197a0ab46d3832b1dce439c24a817905323bc4172c8fd09522422066c14105c60a6406682e6844f1aec1728732834307dc163414f8d22404424040d187ce4242023c199008e2d846fc8187092a3bc2023c0471de206240c18d37149e38e2023c199008e0ab424a8588808f034421d804708ce3bac22382c9019a053c1568da6829f3bbc1c6804f029e068444c414f9dde0e34099c103203d033616c82b4808f0334099808b008e3bb49a18226808f10ec777839701ca0334099814f1dca4b6c6d3803b0106022421282d91daa0ad402686871fb61a443508047044f34dc0c080d1892a38e2023cda7084a032c0158099014232f45628e3924fa011c9e8821b1d760a540e540cd88763bbc21281990052041c08685891c72060469b80cd01a20fb41fb8eed1dd60e5c02782c905ba3b940838da701fe00bc11382c50c1a4a1c0f181cf106103460868e39030234dc01480d088770664164843b1dca4b2495a8e39005203fc08382d90302369c2c48ed5056a34dc02680cd01a20fb41fb8eed1dd60e2c6cc40cd81a6039406683ed1dd910ee16481511de206240c18d371c72043484282d105aa0b6413e80e9197a03746d382b51de23b9465e8ac500763bac02784250876069c80b86b920e20e3c1c48ebb1de64d5c774443b830638e40c48d3709763d747764425828e051409c813f1dde3b946fc82751b4d00162c28004884704048b1829b26b104be0978629091611ba0bec4bb09723bf2079c97902f9019e03380f28843213483a8852883f1f4415f441782320ab471443df87be1c948a6440b84261dc435a830a87f718840f543f38bf218549fc43e992422a245458a3f0f022a321f2c4a906262dc42a787850f2e3d62052d0a3014a03421ecc62103f907760ee88e111e20c5c463831311be23cc47388e30952474c13d88e911ca15dc30e90d283bb077447988e716e223820eec78511e2238c331416b83ba05aa1e9c57f0cc102d605a89470c3225ba10bc2171f5d05f60be900287630ec46c58cdd031e35aa1d8c3b119c606046bb43b18312060c66d43a7a3f60ff42d18984870b3c1c73e81871c010e0e9b0834e86970d2c6eb437f92f205f2135c37b05c102e643081b1017209420cbc26b032d0dd62c88460814b02940f6436f9c3602721b2c0b71c850d369fd8764869741dc4204349a78a504a1a2c3b30e3e46aa1a1c75903c90d061568c3880f7333c7484005800a01ea19fc005230d0cf6002935083f300140fc433b800a0d9200dc005003502fe00280be81e70014079431d800a422218ac0050fb10bee002905485e3001481642ed800a18e2175c0051b6d0ba60028f48858b001428742c3800a10ea15fc00525c50ade0028498856700145f242af800a2e8a156c00523310a8e00283f285430014a1c429f800a0b1213ec00510f909ee0028a2884eb001496b4271800a443a136c00526990956002844284a70014965424f800a0f92124c00525a9091e002915e848700141614235800a47ba116c00521d9089e002919a843f00148d04215800a4622107c005233d07fe002878883fb00143ca41fb800a3e420f8c005283d07b6002856a83d700142fa41e58ae2510a0efc5ff14d9077618c8321130d074e00287dc83a33f4c0e48647056d0736086908508d604ca0e3d08b04ad06ee18c84170bae1774909415f8efa03a40af41b98afe15f4466417d9fea232c18988c882d729fc18a89ae82d30a2c170415d93364eea093c127278606240c38cf8824f355475440c39b62030c64b4123866e0cb46388c970b522a6c6d84119800a3e4a061c5a918e102ee57f809d1a2230e205bd03d0306061c6e640b58c2a489a055c1d31a2d024600292e080cf090c9d34065800a190c16240638b36177a02cc59b164101260568dbe808304ec176401d8afe1b8a004c1ef17d9001e0f78890800b001403a87ed000a001c020821500ae015402985ef09a2134c5878d090892220c43b887b10fe145494e8ab4800f00140288053092a1dca002c007000a33140048337000d00260328059003a001400480410092048c23980628093157c2ac85cb009101960038341000e0cec02c801d0012019403385c90a85019e0208063a466018c57640658082001c19d8059003a002492c8aed068648ca02cc01d000e0024020855f0aca134426985c5115214ec1d183fb0bde11ac205817c803b10d40024007800a00740a9905100ca001400e80070012157c2b285f309a2156426b85cf086a126c85b945b00ce073404882b906960162048c5430169019e1918f2a80cb001400e80b726250076002806724c6007426b855901860d7c003856700ca094c867843509a2074414a81e31f0e) (ReplayFast.packedGroup 6 0x169c213892d082e24ac30e94670942226c4d0879b1e6e0bdc03c86010332038c3ac826308ea23e40f28d710a223b0c0be44178c12103c2448416881f349c24e87bd0f7624b4207893887d7019c1f5842688cb1194311819a8917322463481851955121e040894688e72dc43c24081928a0fa40ee8081127a17fc2378941121e3034467858504f211cc4a18673206a3f1449f4473810224f42ff8b7f0f2e19f482b40818afa243c0ee8c0d0102233c8e988fa88df24ec4a283e909521efc3e0840f881e3cfc7ef440f9406104c2b9858d0e7a1d9425f84c30b5e16ac1cd814701c607d487d43fb858e1d921b5c40f0c3612948d44361858a23d20fec28b07f5068e2fc8479034506962b9875906c234cc9e441a3893e423a00fc1dd0346007c4e741a3938a0dac25189c2803f11cc4e281fd0bf2007c14a836b138611e430c8809100a130425f81a3034a11bc3c5874d0c6e3dcc0fb8a7288df11bc0fe4473938a07f42fc801f06d6270c3a0873f0e9a19f47b990a527c6144423989c6803f0dac4e181fd138a11e44da81dd0946067400f89ce86d7273c1b589c488e73f4c4b9436b93a207f41b587970cfa11be85e89be86d707f458c89c1110224542548fe083fb273423789cb139e27444e284a903fa0dac3c28f3f28ce3f8455189c283fb274417e8623139e15c42c689c50952270420781fd051626d43008473122a186c8f488b903b911ce4e089cf13a227142548473138e51e40ee4473939e181c4df847528a511be4e689cf26ee271c2ff89d10c12476448a8fc5137d06c614281b088d705bc74244699dc64382230c4a921010bd617a81c510e111762508f7322423f8222dc92912162334606892682fb37cc0be8c4688a7158c2ae836581de07fa187c30f0eed006e00d83648843006c21042178036085a05cc01b01710efe00d83be88a3006c42e444f80361d7a1dcc01b077110ae00d8b1a87df006c7694273803630d20e0c01b105102f600d81c0811f006c97d4075803621b2039c01b10c9015600d885880a7006c1f7405180361bda01ac01b04e5009600d80348047006c04740219c2237a425e8e0c803701d403981a900460084028805302ca33b400d867500ea008c0128073035200840b2832d017a01543be43ff87d60cf202ac0550249006e3f9801b004600840b2401b8036014402983d7865a33b200dc02500a2014c1eb801b14550f5e02a802500ea008c09292650ef90bde2c68f7682d322cc7ea4079885619a202bc3d7272d015602a80530c460bdc0b440258fc21144011802100ae0594028805314560ce40128e150316393a02bc7e9089e1f542c684510cde1e5c03a807300ae008c010805100a601e43db8165003a153c3d587b5064606a467683370cea1fac05e842f07fe12d2228c7e909521f22227c44f00ea01cc011802100a2014c0d481651455113e3f9805700aa114422787d288a31fa424e805100a63f843cb867d092a33b433987b8889f167c89444498afe2e040ee43418682375a220d0470cc908be7e08727045d105e20b8a3c87bf04440b243b1a7ea3c721c4c61523ae3f521b2c61110b207aa181c211062e329c18142ff86463f4c307906305fe3d121aec18919bd0d4e2588599018e0f7a19fd05705f31e14163cf3f0e890b0e3fb81ea855728dc153ca3915da28043c0890485470b74220429d828a038c4cb423b9cfa38f40c18f068363058c5c540a381460a8a0c8c0eb262505de702817f1d09057e51582ad076101de7128e4302ea05dc6bb8c95055a03a4515404986ca387472182ad0312057a020d0d711860b0c566403f85560952013cc63023500960398021017a009c6918c6900ea008c01f812519ca05cc3da80251a8a1f8418987b6804b00941938d3e807f00941798d3e804f00941988d3e804b0154697805319fe04ec0f48027004a00fc67286af1b7900fe932802500aa014c69781e919fe015c6a7843718d200e401f80410092037c19a8046809304ec95940418072009402a80531a5e07a467f813b086e0124959403f87120e346a484391aad009603a8023004a01dc14a80411a52072c01f82451a8a0a64234403f80ee0a5401280411a52072c013805500a634bc0f48cff0276015c6a7843718d200e401f8ce51b7a0a643568d450476011c06f888b058e0e246ae936b1a91010614a829c807f0a541ae4027808200fc14a805319fe015c6a7844d1aae111c17180251a1218ac3118e97004e352421c936b13d101060298cff00ae353c2268d57088e01d4020403f80a633fc02b8d4f089a355c2238075007e01060cd862b032100fe0298cff00ae353c2268d57088e01d403c8d530922015c6a7838b00a601541718cff1a5e07a409d84370c56188c02082e10dde0a2c3d181b11fb5009e6a9805300aa33fc02b8d4f1a5e07a409d8437007e009c02086ef262e06c617c8de7066a348a013c03f00ae353c6a9838b00a633fc171805505c20a2c69781e902760084013843703620a5c6948f971cea3b3c6f3823d18d106c602b8d4f06a600fc1c585ed00aa34bc0f4805319fe04ec03b84371a8a0a7469481b11d5a0a9c26c8de718d21a0c1e29086853b01d401185088323014c67f80571a9e11346ab82e300aa188c170845d0bda193c145828308a2356c2278453027634bc0398021004a2d645ae876b257a)) (q (ReplayFast.packedGroup 6 0x41940648f9708f2005ca2883db00ad01be09e844d1e1e3c7c1c780390096074477381db0da61cd438186ff0dea339c40c84f509ee14841e78edd03ae01ba0edc04b1e3e3c3c226813d03a23b9c23a838f0072076c37a872f09065024293867b01ba0d1c74441db83a23b9c1c7803919ce206427a84f70a2a14641e78edd21f6075e95180d51a8907461c7803901be07d4341867b21f61b2437a86d30a2a339a0dfc3ed031a3c7209fc0d701d2351209cc2310d9a075a09acef903d207cc0fb8edd1dce0acc78f4125809e10dc9528f10820f08fc2729486820b0e341c98f1106b23c3a04cc7f7040246fa04bce67229501ae2d388ae80d3013c1c6829c801300245db8339185500260048b8702fe061c5cf84951845017604c881480130b240048be300ba307c26784cb180607a40ed86cb0d9201ac0348c1480d7300c0048be303d2133c26581db0d96017460f86d10e7601ac613809716da4394360810500c22f3a082c4cf09920a6c0df409780ba307c60184cf099600245f181e903b61b4439d806b184e041c0a58097182a049401fc3a910e200fc10284e90c464bfa04bc4cf099600245f181db0d961b2402e8c1f00d31334264889e8013017460f84cd09920b3416b82df1806002412a8c1507260d9c385870500d6309c16182cd0012052c0838871024900261668c0305be0b5c02e8c1f16da439403486eb0eae002460a806b184e50fc12b8bce80d7132c264863103ee0e6c295400980ba0b3416b82df21ca2db46018c1f099a13241c983670e161bfc36386a5001101a65b68c0309921a74360800980122f3c160860d03d50176218805d08660a7a02ecc030866305403584cf099601a40a8805d099a1324365868d0d921ba4369836705de30641ca862b08c64bcc613406b83d207dc0f78be3184e2f3c16b82df058501a60ed8be305ae0b7c0f54061a6d600cc962405d80ba2edc09f8147028a04e45b68c1f180609d45c3405d80d2133c26584c900ba307c0a1813d02922db45c38c03059a2f8c0ed86cb0d8247fc14a82b103a10176030805d00d2133c26684cb00d62e1c09b813b16da300c09a8be303b61b2c36081e5173e041433c8097012a2d240748b2683cb133c264945b0ec6079209ac06b170e04ec601813716da04d4167831483cb0a540e8c1bf179d01ae030805d00d2133c26684cb03a22d2403580ff021a041c5cf8b6d012e050433c8c030d960b340ed8be280d701ac0348135099e133426591e705a23e3c2238c1906ee1c5c36781db03c907460358069026a133426580eb17ee479c1688f8f088e30641bb87170d9e07440f2cbe3059a0b5c601827d02822db20e8c4cf0996076a0d2c2f106f105f601892a882ab254c0be827b02aa187449d415582aa25344a9858d02fa24444a8827b1276290c00e879711a219f40e8894920920c340d241d192a605544a8894d0b1a24440be801d282106960be895102aa25342b891d30516252440381d315d905f648881dd11fa25440aa8045129905564a9891112a2055457685f90c2a05f40d28fc3205106960aa895115da17e430a817d05161e5c7a9867d1866234419191d3101625220bec95111fa182c9c541558ce618ac4a88155127612bc30e866d0f2e3d4c33e854f186623f4468832328c6123c17d4155a1b62bb2059c0b3092625c2059c1d1016605f40aa81a5054e180419f8aec834b07440aa80b302fa247c13d8943109e30c44b04155834a05541bf81fa82ab06940e8891f02aa30c40f2415582fa0554a3041e58f361e5c3ac867d03ca3d0428d8202834b074430a85a7016605f448f8573034a1844111830d04f630c417a828b08de3ecc427880712aa161c0e484ec844718442c785730b4e3d04995828b0f1a12ac0f5875908de18940f282ff169906960be81d10bf20cfc47e81fb061a05f40e886150766163c48f857306260554a3086b105ee1e6c131871f0eb2079428d92c10dbe24542c38627079206940568d6283f707440be858f0ae612c499541d1816605f448f896f03f607442d3896f0a22148c4ae8d9d044623747bc81dc84471d9c33e8f4104463f4c7fb4223986239b20fdc0b312de05f42b993c90ed21d9c33e8f4115a215cc186896f1fee09ec8e9828b016a18d44ae41d18bf2163c2b98fa30f1a1c7c3ac83c7104a16ac1af904d12b90556258817c816705f41d9891f07f602cc23a848906a619641d9858f0ae6254c4a3849f211e12fc2ec87430aaa1c943ac825881670fec304817d123e124c4a980b3093a127c4a383d9147a0a2c0fd40b392a618242c7857301660dc40aa89470c4211c40fd82230f1a2d1c332895d061a26f486488dd055a0742111c6210c1215cc3ac84170b5507ee2b9890923fe46b422283450f1902ce1d9858f0ae60f7411787230e42144438e867d0eca02cc1e58b470cca16bc1af895d0446340446e415586e625940aa878d168e46b44ae85311211055630f86090b1e15cc2d3871f0eb202cc2d5835f0a221114326865303f635c40aa449382fa0ecc48f835386a6077220bc511082d0fee0be891f12e22544252858f07f611d424480790c3a25121fdc97112a218241fd91bd11dd105ea36840f853e11c212cc25903b905f60be893682d309940b4417d927205f449a892d217a1e1479f84a9284d05f649c858d081e1ef43dd891f0ae6) (ReplayFast.packedGroup 6 0x14601d90fb0c560142021c02f000e010a027c02f00123c6c003838d1e22010e1f393f2805f002478d8027005e3c7425b8f1709723a240038e07008606fc8f88e468087001c7039335031a391a018c3a5009d00be0048f1b005e0e1c1cb93431e2d00be013800900623c440218f172002125407580091e36001c703844d002e36e409b803b1c8e03a4665802f00a60ea478f8b2f00fe0232029c02f002e36e40038e07009e040409b804b02da4a1a027c1e3011a0564011404380123c6c0038e0707da44fc9a18ccb074a010a018c0270012001c703804f1d1240049b78030809f0fdc885402f800e381c00b8db9026e3c3c1e28096804f002478d8017000e381c013804f1d8a1134788806900a6005c6dc930d110e00ba034c04f0012001c7628d4500d2381a027c027009e002478d80071c0e005c6dc81370902015e7ee872e809f002478d80071c0e005c6dc8101026e0e5c1c9839b020a3c5c7878f1f06de113c09686a90d3a4b148228fba804f013c0048f1b000e381c00b8db9020204dc02584471d8a1134788811b0d42015c9618c6b004e3c5a02bc0071c0e005c6dc8101026e046c352873900123c6c2268f111d8a111c036848500ae3a240378ef9281207a404ac4251db901be0378f1f00ff07d41a38ee680df001c70383a317d23514034c18b0115015e0cc80091e36001c703844d1e223b14737817f07ee41ac723400980ae3c740038e070012061c74440098012015c02fc00727e5015e0038e0700ae056c24a8e47031607646a24057800e381c744817f0115014e074807e80a300ec9438fdb00061a8497e404f800e381c00b8fe31b71010e1d6806e802f005c0218ddf1e2d010e00b80071c0e013c0218e46809f10d4003804f092a3b12027c017087e3c3c7da8ccb078a0fa400b8153009e10fc21a90511e2e508c66580071c0e3c6c09e8f0f088e06a40758d4500a2125478e405181aa12dc1ea841a809f391c00b80071c0e010e0c5931301d6351200bc0071c0e3a2400b803182fe391a00bc495002d009e0688f0e802f001c7038e89030e3c72008c0dd027e332a003c0111d12001c78e93f50306391c164838280230ab47d28f17000e3c7400b8d4507aa004478d8db902860e5c0a68fcb216e06a402980f7004e332a00bc0171b7203a48f8802f9bc2391a013c04705920b6476e82b504b6032200bc011002e111c78d8fa51e2e0e5c0038f1d096e36e401381331c8d009e00880071f4a3c6c6dc81431e2e0e5c78e84b7002e111c0a69307199647c40a78fa51e2e03840088f1b028600ec1cb80071e3a12dc00b8447086e351404992eb1e1e0b240468688802f479c4768e47000e3c740c78d4501d62fda008c433012100260758516800f001c0a682c91df21254017800920164ad46dc803101fe043c0a091611e22013c00b8f170716010c01380111995010e77c81e903e607dc0f78edd1dce3c7c04c8eca804f0384943401788be066c232821f1d2d002600480171996035407080df1a8a3c5c0d28ee6802f004400340099e36002466582ad092a391c6dc810305923be40a4802f002e3c44027838d250e07cc0f7808d1dce3b2c787900f09b2009a00bc4951c8e040c00380f105923be40a4802f029a4c3400b8437250e078c0fb88451e3d00261648ef91e36052424a802f1c8e001c0a680091e22119c00b932525b600c407f8db922923c5c04b83c51e1e0494046928680130b2477c8f1b02920e3401c804f00123f6c35084951c8e452c1568db8801312547238095005e0b2477c8007029a07cc0fb808d1dce3c7c00480511e2d00be00382ad1b72391c6f0801181e211fa004c6971e1d001e16484951d12004400390011c8e06046a281a5069d001e0048e8900ae010c9648e4700be402c0718db9256a3c440178029009e0b2477c80071d960b640488815101a0ad478f838f1131017e74492c91c8e06046a24011859202b478880091d12015c0218ef9028a035c78d801701ca0fdc952882b227e4b6c7878f17199601a402f801081cb02b478880d71e36005c744800900ae010c21b92db00d1035e05680d71e21038e1d092a900624ad206bd2c91c8e0e840048e8903024ad40be8d44815b010c744804f015a4b2472380d71b7200ec1648ef903024ad46a2802f0052043c16e81eb102a011c14e8835071e41144068f1e81af002496d40ad80124b6c78d838d1d12013c02b8043059201a66dc80691e35023677c81ef015901a6744803b028e405c77c8e89028e069c11382ba80133a2402b8043088e117c2338f1b1e22051c027838d055a36e401d82c9011a332c0048068815b04d476540099e360e340278e89028e40040568e891e36400477c8db9028e011c00481f311164dbc350914b1c8d02b677c8db900763c6c1b18f1f281207dc87d408d88be119c7888e8900ae010c0469001245635149a381811c8d023678d838d1d12051c2239018811712547234069a3021a2202bc0e501ba035c78b8ccb24563512021c2ad011900ce31582950005005e1cb810522923c5a004cd45086e3a2477c8047185e002405681811cde0ec4723810d256a3c6c16c8edd1e7a086c02182dd002e3c4499284670112052c146803301160fc48728381259a301c27f84e503d900ce01982c50395005e79e8225043a096c01c81f3028a038c1c680690d02)))) (q (q (q (ReplayFast.packedGroup 6 0x19d403f804701820cd4230419f833625bc4b68c0d1231066e00f89f30b1a00744f8416782ce250a0c7c2130b3619aa0b3c9dd15b2059c3c28f6d0fea296a0b3c16714b505f6254911482ef16340dd416795b20c6487a83e88063074c018827b016900c64b581dd09b200c44b78323052a25c42bb85ff0fce1f8c2c8880f051606dc31a836d0ffa1d1c3b48149072e20ba02fca4b00be29240b68a45000e291c30a801f1f4e4ff202fc16d148a001c523817707d2017c5258a490bf2185400f93fd0f321d347b98a4080bf292402f89151862059a02fc16d148a05f4525817707d212bc5248007148e17e430a883b107e3f843cc874d148211e40c7805f213d063e1f48a41149612bc7f0879d0cfe3fac485417d8a22292c0bb83e9149205b45228007148e17e430a817d122a007c1b98fb30f2e19f43cd87250b3212bc06383e10a9a3e820bec6272062142c9ba801e82ef292413d816782ce27da0b6c16d1492242c0e989f7063e290452584a9149227dc300882c82db291c52485f91496185452084a916e900ce0198e4482270a3c0894167863e242a0aec3390015035e25384a901ad05660ab81c0816f02dc0bb8e428207322c0ac818302050566643817f1929054624a8a0882330c8c87381190b0a158c0fc832304f215846b18cd70935046619181c521ce05440a98339272a04646594151864609e487380070b0a0544a078efb02b2404c0e481c5011a126c25a8c3110010566191827902a20bcc1a7810f21ce001c2c2821b0b860d94630808d02b20b6c16241599eca088414a85a719622f4c80a81e082a309e40e481c5000e1614162862704a6054489b85ce82a34aec2a241279a7a3b0c093414f829e2bc42518ada829f12a42578aca804f009c829414d86b600920a5c79b0f3a1d6433f9443097e14449f04143952612b2095c151025504fe50f84af142904f63208248826b0a14182413380060674742412b8c460afa092c58d069a16aa08ec2470935046e11e886682330eb407c8022821f4b6c87340db9f3e3a8c06d8d1e820b1844154400d801a473a081c18719010406250847914c103fe2d885b903d903960cf923a80fb01f467640e388564e4a070c34900350266304809881b30a64872804281af264454340d59d3a395c15240d1a0fe101421340cf969a257c15240c9a776359c66c818702b902b619a8033017e09fc05682ad066e0d2a056c0ad066a09e49b18337065231fa056c335006602fc0568a2b055a0cd41948337013902e603b815f02ce11aa056c335006602fc13f80cb1eae0ef424d4099a5a61942046c10919ae20ca02dc05b281d01fe33a800a80df074c021c08d02aa01fc48385f91212185402183cf0f5e1ecc03788fb08f2128484d84bf0982025433480978b36077204ac5f90f321e5c3a6867d217a1f92037c04311022404483807f121223dc85e87851e7e01ba046c15500fe241c2fc89090c2a010c046888112022dd47d188210a361e3425b8342811b055403f89070bf2242444d88fa80ff0aac003807e8117182425984891b3e28f45b98537023101fe155890302aa182447b807f0f361e743ac867f121223bc2888413055612a451d84be80ff0554484804328ce23ec440890100df0b947f04043920e01bc47d804311f2242447b808b055601fc0aa88ff05f22d1a045c8f7121223e459c815480ff15f448485990c421824275853702aa1224329835f094a103ca2b83710e361c848ef406f808623e448481551f661e6c3cb871f0cfa23dc0d1857d168e515c1558b1711fd010e48180b311ed001e33980068083249c0598968800f2844020804300820c9400340418c224764020402f864a00ba020d1ed008101b606785a103fd010e03685850ce64ddc019946321b609c402182930e0212d41a48217017101b633982fd0c4614f474b40078ce60bf4019834f216e3f2c0ad8517011e41440698d6f28d603cc00340418602184433986230516010420f826a8083188c0204069820221d201fc03f21c901461fc805080cf17ec095405f8c2e224a02bc0df1071014e2ad8ae480a303b40ff404f89120aba021c48d091e008a019c2fd0ce6188c2104031a89a25ba017c0f30015009e229824e802f06cc3a4401183d206ac14b88950ed9002e003800b00223a22005c0070016351406d80d501b23c5c6658ee7002e019c2db83ea802f017c005c0e9000e332c06f8ee701c23c5c7e582f12691001e0048f1b004e002c78b84b71e3a0e5c0038e07002e36e40808137009600bc223844d08f23c44018811b023a0a5400180431df200cc7c04043804e00240059001000e381c00b8db9020204dc018811b1e363c5c25b8f1d1c663784045403380120b8c0f480950ca900c60048f1b000e381c017844d1e22002c78b8397002e36e409b803b00961a847ed80311df2108c0f481f71d963b7478f81ad0e9100c60038e070096005c6dc803b026e002478d800b1e2e0e5c3508fdb005e11347888447004e12dc78e806f200100be0038e07002e36e434d80071c0e005c6dc81370202002478d802700163c5c1cb84b71e3a046c08e8295000618ac02b8482801700c4017800b000e39ba018c02f000e002478d8e0700863c4422683cf002e36e40278e6f01f24fcc0808137009601440188f0f10321c4437a869d0e5e046c08e80330905) (ReplayFast.packedGroup 6 0x15f4494403180020164018800112d600044b88041808a00ca018c03100810116021804503b9000630e803300f20004141828b00861804189854a800309c40004079800201e4169827080f3000400389690b1a27f43cd8759095e188c17e861d01160b842f68155124e163447784130a2228ec03c408b85aa09c2040c28b0c460bf4031c10f05c10046012812107dd00060aa861d006607742cd8fa90f2e19f43cd902b00b2018c00082a512da4cb402191d3101e30c44ac81b7019e4e3a000c4a10c3a00cc0ee859b1f521e643a680590022010c1f28777000225a2008c4790c3a474c00889690c6630c406740118786256c618801080c7187401981dd0b363ea43cb8059088e018c2a7804300df0464407406382aa128430e803303ba166c7d4879d0cfe1e5c7a9879b1f3a084c02c844712da11e403789270fbe1f6c2d3821b00c6097c13081e7097e130420880e480df084c183830b061a010c08c80fc80c70604260405980b2018c037808112de25ac0c981dc810301bc031805902aa00cc0408317011617e443c82a481030164037806312da05a44b4406f82aa02044b8805912d2018c01994670f2e3d4c475806e81030204019806300b2022c4b5803306060a0c138408b862e0f4c3c28b7102a90206073803300c602044b8805912d21f6c315815528ce1f7c4ad822b00dd02062ee803300c6084402c815501ce25c44b494670f2e3d4c040830903a603ca040c15501ce25c402c896928ce1e5c7a98ffd006619742ec8063042216343cd8555010223ac0214081a8ce1e64396879b0eb21c7c2c684a10fbe1f6c26c85d70bb618ac14a83010102115c22c868b0c0a11d423d847706ae1c24303836712c6249c47783cd0a3a1a0a040c30128ce1e6c3aa85db0bee020423a844d0c0e258c8de87748103519c3ce867f0f321cb425088030981018e02c815511b6235c46e857128ce12844668413140621e446c814b01e501660aa84470066001c05a808101161f6c3ef897111b625b402c892703ba160423c84a10b36440c187913d031e018c6d487990bca0a241438779076a0edc3968f730cf23fbc0fb86c480b312842ee805903b9022e04080070066022c4b7844911b1022e0408447000e02d40aa80330bf211e404588dd0fc61f9c108857f07a6389c251878b0f1e11043a6867f073218dc26081f70b2a5202045c5f9037211cc3304081888e001c05a85a702aa00cc4c580f30942020418b88d90f521e9480388cd0bf2426c44284bf098202546188fe104050206079830d21ce05544c5800712da022c2ed8c3112c6020422e895b0a2210fc821408b82aa001c4b6847901e60c3487381211316128407e8447016a022c2c181c31862258c2c98fe100f21e64203872d08aa0dc41b989370b420eec1dc843f28ea028c139408b92b602046188962810317ec28a845c8067055448e80331232246c48590bd0f0a3cfc254871900670204019890c8103246c485857d020202042cc84a50cd21e6c3cb871f0cfa515c5a3835f09d6244a019c0810dbe00cc24381fd011500ce04085a100661e1479f8097045100ce48d890b01022d1c01989128203020436f86130c3a186c2438915091214cc7cc4081922e02040808918810305b448d80810826211a080c58d123615c436f890b0202121c24486211f320d8428886010165040648d889b01cf180403740b3965a415a020d1d312b90006000804106262454569890b010302cc073888101010106000896315a6169c020892711022514073c10102a900762d38040800313d400e800115a500762fe839d15a500064b1801d0002246a00ec9630a3617ec4ad85fd0086474c46d817703b900066e081550fbe1f6c28d836b08ba1854254894f16ce448c3fc812507121dfc3cb879d03e60e3407384bd02923d4c35b8535000223ac0cb40118c2a169c2b885f9002200749fc862b061a0c4c101804323a60a2c067863512a90046008801d8f323f52008c51b0ae2163430a85f90e1a1d4c3a684fb09f213f431993cf03d20e340a482e3032a0fcc00e8125061a0c4c00880e700864e3c29a828b0f4a418c3e541958a3615c430a8b6682ef18542ba826516cd05a60ee85750b2205a410d817708b5064e13285750436164456889710bf20f4c3c687590b5e24a40bbc41302a904a62a78797062615447f28f58818b05dc0cd81291fd20312094c5710ade2c4c53f8afd02c6474c15589830c36069458340c5833605dc0d1800b018a0c7c18c82ab1502474c53685ff04f6059c82f84af21a503160cd85a702ee068c005826904ce098c5898a7f02c60c4415591d305e6203c1a78199018a2c1c535853f0efe394412d91f11ab903160db8afd0426196c45d85910b4e189c0d293fd032a1e6c3cb879d158640ac7ce8aef1ea61adc2d18f710a1a177414381d509be138413085110a4a0d5406290eb02ce12bc0948192834b178430e8469034a059a0d1c591061a0c8c15581a3162629fc20a8bc902c6186c0b38f69160e069624e84b102622b0a0d1c81d270a1e145408f3f129e2bb20bbc9f10ae2007c0bb89f28337066c4d888d915da25d42c8819d02fa104c4c7419f86520cb4023419b833e068c58983210336099410d85a715da19d403f804701820dd419a8ae317ae101c55982070921068e0cf821b02d6066c13285a715da)) (q (ReplayFast.packedGroup 6 0x863438387006a0b9c177829908fa35a40ab8e10803307dc0f48e17209e37d2009c001040203c4080833700ba00646fa81e9009a0cd46f480131912037401c8351000202b467f884119da008c34190170d1e4c74010934b1ff200fc70b85a707560e7c7088d0b0c6214b2010c021115610c4704403f81f63fe421485c10b6e0f8c136947f0469008e02e800106520cdc1978335007e38349a58e1700460e6c7084023807e3834100815900464394603403f87320e4470b8e09007e2e62011c0fb1082080414080231c1a1dac11a401980023e1c19b832f06f621a48fb8295066a0ca4873805d1bd2004c64480dd007204041a8801903ee0b9c37781a11c1601b421b88411d8640fc708406d81da3d5c1fb834a80333e1c70b80cb0a5e006202ec00102020cdc19a805d00f207dc036837b1f0e05fc0659361003214bc72840cb835a36d44208ced020e413c7c182b680db040403c81e9066e0cd47d58337020201e40f481f71dbe000410080ed050216f40364079866a0cdc08083510002042c811829505ce1bc4301802b065e0ca47ca805d0096004c10080ad030a01e414080cb086a03dc6fd848b1aae170401c80cd1bb101e619a80d301da03ec03c8fd8821701740258013066a0cdc08083510002080405683290016042c5eb8ae305022e9c06980fb00d206142458dd901ce00e408781a700f310d403c410f86a21aec35e8c5f262e36d42748d488217160c07bc05d0096004c19a833702020d440568329001601a407b8dfb02163f640c2848b01ce00e421a92b31aae01e41cd934b1b69042e194833700160a5407940f784fe01b202ec013066a0cdc08083510002080402e80f181da0a04078858300d903c607686030056032a02ec335066e32ac01c8001015a0404194832f1bf6348c049805d1d4e03c40fb81e91d6239940d691f70e9200fc74f86971d2903c619a8337195600e46fd805d1d4e348c049804b000202b40808329001601a46c780f11d6203dc1cb83911d5610e474a40f780721a0c959868f052a4bac5cc8e9481e30cd419b8ea7195637ec01c8101065e14441cc8f97086a419a02ec04b015a0404194833700160cbc19a934b1d6207dc0348d8f086a3aac833839b1f2d008e1c3839707320e440118e111b6a38240ab844280270cd419b805d26c633b2000c33700020ca400580fd01e500060808329066e002c0568001002603dc0788297101e010a078d36101e103de0098101000202b419483370016203c08782970085004e16c81010002051410d80ad06520cdc0058d43055a03dc08f8d9a8003086c0808329066e002c19783351cba0a5c0f7800105aa0b6416e8e65021609f488f8eab0d820524362400182020cdc19a8de9027639740f7832900160a5c10d80ad05ce1ba437586a70d8206f400980010259043e6f781851a5103de14b82e70dd61a7436080f6821739747328d8f155e071c88f40f7837a447c009926f1b4103c66f7817f1c5d02b60568329066a0cdc0788c9900ba02749d3880f1cf502b61948335066e03c464c80ad01ed03c607882ad26c20cdc19a8103892a2102080c337065e0cd40808557055a042a080c32f066e040c66083351cfa017469f81811c7a0cdc1978335092a0402081c32f066e0cd4081810b0202046c19a8337065e043a08dc45f00b1040673e8f0704760624080410f9cfa2e7478184b91e0e4e0469f8181092a38f2081c32f066e0cd4081810b9c0239f4a42817f26c238f2081c337065e0ca400583351cfa037408581a70d721a3c081821b055a4394079410b828e3d2c6e282a31e05040e93e80b11c7a024c080d3611a7d03e60ab803481ef080408d40f1866a0cdc1948c7f22120272073c26f1b1d0396288852327b501e603c8d2281c303a405b80af0ef9035e05782ad032202da057c19101d20c340578c99066e0644074830d015e0ab424d8efb077626040ce810301ae331a057c0a102120592042c44b1d8d016e0748383014219d424a805b092e41ac0658f5d079e51d404280d301aa36c463a88b7015a31c40f985a720b205948c593c5190a24cc088804b01c203fca358c9703960e6420e8fed015e4aca070c55d2026086400b8e4905c2463c991405b81421254070849700b5038606a860a80b70e0c0748675015a12545a1805b01d2028482c816523164f1408883ef01ca503c8518453202651d43a48e6080b70e0c33a80bf015a03a45a180a10286125c06a80e101ca503c12e8453202606bc9e2936b19a6081402d9475112e4bd2072c4a912ed038605080cb1eba45d450440d58bd20382067c14502923aa205ac5d30caa0352028c0511ead019e39f867d0e821d3403390a51615025e42481428013016404b84950de609c404b81d30c1204ac24e815b035203c407580d3086a001c3158335066211d419c832b05a631cc67580091172182c5708ac11706106402382b51f02372a057c0af0636154a04bc097278a056c0d480eb20a20e9c96f86f30656074c19c800907a227e204bc0970de618ec30483be812f056c0d480f1086a3d0c0a18dd080e701cc07c809680af012c01c813b00ad016e02d9036812f03dc0758a56812b30f4759810a80f3355c25e8d5280b300042434045943a26dc4fd8a1f181a25ea018c00104f6121a000c00112e201642238033006201bc02181dd270a) (ReplayFast.packedGroup 6 0x180402f90570f0a3cfc870801e808327ec7db8a1e8067182c00e8033008227ec50f81630962283c4408a190c36164c7e18f1924250106019860b003a430c020878514d23cfc2588a4d11023f0c48a404182c6430c3c28f6d026900ce305801d027e430c3c28f6d008200cc52a4041a1861e147b684af1c1e29a2019c163026900760218033003a01043ff81dc80830554003896d00660a1402c8971095243f43cd872503ba11a40b08f5f126e42fc493401d808225c40aa803300860a1402c84a9003a3d7c0b0846903b90056039801480df01bc00a411982320052087d041002903fe07f801481a3169c068407f8b4e01fa071c0e30029001e003801482170da400a4005800a005201bc0370029041e0fc8014817f02fc00a410594ae0052080c5a71dad03ee4d1801481f3407400a40f78b4e06d2078cf3b002903b6175801481cf51ac00a40dd85d2005206cc5a71529014e029801481a7310c00a40cd8b4e4d2205ec0bd0029032e2d385ac81674e5400a40b18b4e455a056c5a7242902962d3917a8147169c2a340938ce60052040c5c3002901e62dd801480e316cc00a406d8b420052034c59f0029018e2c2801480c3160c00a405d8b4e10ba028c5a70a9101362e98014807f279c25389db110227d44f989e713d6275c2b885f90b16146c05940358c7a04f2011c339024500660828cae802b006413d8015004625ac0aa804307ca00ca011c27b002a01340118a3513fe1e0450d402384f6017401f8ac1002a180401180350966005402887ff0f0a29f452882c714c5017600a8b0d21ba058c1838fe70f22014451a84a9143501468608014809b09ec0268b0d002a27bc4f083e51371013613d8ac1007e0bf4138860909123e6c02883251a26013451e8d9f1dee22f476482d7146204e476d404d84f60c9430484891f3609c431484b3009a09ec560862923fe3e3418e842d00e20172028c03f0c12122486d827104f62b043148035096601448ff8f8d063a10b4038832d00bb27840a8809480a300fc01a84b30c1212247cd82710c52013638a8e1305aa11c201ac271052618242448f9b04f604bc1a48a3d0ce2367c2288217005a0e8c38a803509c60184128403f84f62b0433a803f000601fc0ce832b1d5d008e00a80230f0a3cfc7b690e10fea29f2011c01527c6415c4c640198032008c564403f95d600541528a911375008e00a8a6302aa2bac0b184af1ea1006600a80231862074c1628059054a184c00c803f15ae1e0452c403f833a00542fc84a308f2427c54f40199e8e005485e878f0cfe15f42fc801915ae00ae251909c8047016400a8023146a1e044ff4023802a008c56b83e514b1008e251801521861e1479f8f6d1c1e43dc53e402180020d3a00cc65f002b2ba400a84a91621005600c827b002a12cc55f89ed15d229ec4b48ac11709005653d801904f628cc0108abf13da031c57480230936058400a840a8047156c2b08a53014a10246a84021962200647af813102c22c0c53d8fe10f2e3d4c13d8a33158204d200ccae912d227b45888ad50942187453d904b1466440c3cb8f530042006407e8c3106f500865888ad5095e2b5430e89ed12d20084519904b14f500864b4802109ea27b42cd8ad50c3a19b453d879b0f2e3dbc8158f531356006440791d3010206dc57c9061054a15e454e40219606189c56a861d0cda1e5c7a98a7b00420a2c179801900c5008653d89ed15aa1874519904b12d100664b483231ec626aa00ac19d12d1004e0068fcc801f2abc2a9817306b9003669e82990191000600682d505ba08b419a833700020804006800f102a3d5c009802b015a4dcc11f80a3004e2acc0aa4013805203b437c939c801f040419a8337001e0034194800b015a0cbc15680d91b1d003e19b832900160404056832f001e045406c400f801e06240c08337002635ec24a8dc280270ab4006400f866e040400682d91a5e02b4194800b03d2047c1568ce4801b000410080ad02020ca419b800b066a0d44009821b04ee08f411f82330032012c1a58015030a01440068dfb19da122c6da803903ee003c0d6837b05a60b6c03480e7021200846a7838f1f2e18c413e8d568043141c054814c801f07dc01c804b06a23eac03480e7001e353c0108d5707363d82010c15710d5003e01c900d255e1a44007400d803200540c28337066a004c13b834b000208cc11f823d04f2086c0808351015a0ca400580511bf633b424580211f5607a403480e7004601346ab8d4f03d200e4025838d089a2d04343800c804306b482782b6802b0cdc19a801304ee0d2c00c8001047e08f413c821b02020d4410080ad0652002c6558051007237ec6768d23012602c434887130d3e1aac4468d8f00423ac40118eab007e04b400a804d1d3e0e34413837703d213d41bd8e64809b01341fa8d86809b042411f81f0807f111c83d83a308760fc41504023875e03e2010c04b03ee317c2018ea702b23aaa00cc337066a37a40008013047a322406e8039047e09dc10d810106a202b4194800b0696014421b8cff012602c4348868f0dda1ae40d38019035a37d40f4802080330cdc19a8001002608fc13b834b00a233b411982b7066a0cdc08083511bd202b40008013047a322406e821b047e09dc1a5805119fe024c058868f0d72069c34886ed086e00e4194800b0032))) (q (q (ReplayFast.packedGroup 6 0xc4002400d800a0004191880f21ce04647da86290031001e0a2813b019e05046f282a31b15001600e80130c7e007400988b90c1600340078007000600cc8f88339095200147eb89f8800b003c00980f300c6007400683310656001c001803323e20ce47e590b7066a516c1dd810501a6005406e8005021e216ca11801707be392499182e080270034195815c801f0034007851701d63f2c85b808f0be20cac19c833500660074005802f0c1622e46b1849523f6004a007c00d0672284400683390656002c3058335008e00740018fcb216e00cc198819923e222e4062859100262b842548e9d02fa101c007401393f20404997400f820a47ec2d180a2801b00cc24a8001006a00cc00e800d001e1d2c66b802d01d204447e68d350192210417680f3007605d4199821b19d234f40098933092e4d1c0f9801f1a36398c0118d9513f231e42068fec804708dc7f480fe801f003400080350066462c00e8049004601041b78b430102125c0078dad008a029c1ef82ed1fd1003e00e80350666000412680f3001d0126006803500660074a378111021231fc19982ed00b501060068001006a00cc8c5801d004631fc5a18333092e01047e69059014e01146d6800f801e007c0ce84a91ca625fa00fc01f143901166b1824d183648b2020c01d01e6182c6b184a7080227e2011c0350066462c8ff8f7f1f9a0224079940d0119003600080350066462c00e800d008203cc0228049009e358c1268efb00463dfc19d80891836073a011c02318fd013e66b802d1a6a03246548175179501260199347001a0124019806b1efd012601a8041003a2d0c30584a90c7d0116020800d006a00cc00e80e9015e31fc7ae802280830034000803500660074020946f01d204247ae80c28083003401a8fcd011601fa006c001006a00cc00e800d23fe293c82c802d0152029c63f8c71168603b4073809301f603cc019802d149e47fc01a801d05b235940248041003e2bb44f2804528422bc2024c19d0952129c055825b13b5003600080350066007401f80f300c602345708049019232a4420817902ea0ccc04993b9001a34f43059347055618c407d8ebf13f1012603180e9004e03e201fcfcd001651bc19980930212016a01ec079004d00d60328035065201746308327065a00f40278049061a00cc9e2819f1082348c21b8069003e15c4332878f0cfe01c475784a309520b64732825b007e277a038cd8f1cfa0504277862b204e0e1c20c84c508ea0e3404c8e9e80d30194193832d007a3abc0348065007a0cb47578049064e017442080710952129c1928033278a043410b8497029e2b1c58982070262419c55980cb042901c600e8041143a383c7f3879f00d22bb47ea8af080d31fc40a7406580ba0cb401e804f006a0074711818918d205cc672405d865a00f4027803500660074527805d00bf388c0c38df680bb00cc7ae803d065a012402e8eaf033e00cca3784971eea017c1039175014a10cc04b85030239017e00e804f006a0cb467e819f0066293c01e8327070a07cc6f4804b1956037c75784ef12663aac559808480bb007401a804f007a0cb4711803d064e00cc527832d147a51bc0888329009e012401a801d00ba083c0298ab3003e053a029c3ad00a501766e986550756014e077805c809f00cc24a8033021251bc8ff832d108101261968033092a0c94031803300920434000918b278a00d410b82510122203419280630066012408681f100d24f1482c80050002013499e918b006a085c1288091087a013c0448daa809f10cc0e6404980660c94024803d108101260318027016601b4835403d892a00ca01ac32d006603a40168102806701cc0198053093a0124039803523fe03a41eb403580a6127402483250472092c00e80c100be00d401e804f07fe12d2027c08300a500f6083833d00e2045a01ac49d00920074060800700be1274024801d018218ac192805304820914039804f15fe03a468d8ced00ca00d45388047103e10dc664807703e610640ce8d8f007a39743e28684810702b438a405f893a017a03bc01d0082007c50e81b115e1014e0398053093a00ca029c07300a600ca02fc32d0091014e024832d00e6007461c801d018210d4508404980a60074024819d00ed0126039804f009247fc05b809500020ccc00e8e1d1ce639a40b180e9193e00e406f80770006024c02f80930c56377409d804b0ae251244b3404980e6013c00e877d00ee06740998e1d012603a404a80830ae2259c20380488107058c0ce805f950616340be841300bd01de039801d0082007c50e81631c1e01dc7f380030f3e2bc47ef809280e70ce419580538016013e00e804f00e600747a189f90c16129c02988b92216031c6878171140a319a039c0070005014e019801d009e001c05f404f803a2b842c6860b033a05f4209805f06320c445064049800206740038f0500160b541764041803e299a019cf430082126c1e085611e8600741928329009203a404f8245226e057c515808701060454193832d01c600cc00f80d9143a299c72d8bbb02c606246864049803a010e19683408083007402080e901ae1df2020c01d0172010430584a713f1010605c903b03060122019c2450936027c02980f501762acc0278290803f007401980410c02007c1428129286615f454b401f94d2) (ReplayFast.packedGroup 5 0x8400282951fd2000c00080bf033a005c19d93c52316335c084946f055a00940118ce918c202a401c843501fe001a00ac32b065a006400a801702c2001413d8011000606742308eaf0946053c0b389df14be26542bf8df08023188c0084019800a0a2c13880c080230b14002400d800a09ec24e80c1001a006400d80bf1f9642dc19a84b521ce01b4008401b80060014501807f02ce0c640b591d303be226a00cc00d0182001400c807f13160c6407e91d3150203940db902114dd0066002827b018202fc037898b02b90036060800504f6000c0068b13154a2b6c23c84b500560eec3a186d50eb230c458580671602228c036806103da03f4037820d036e262c7a789b2801b001413d8003001a006452e8167093a000c002819d02c605ec87e89930f3a19fca1e806e8033000c002827b001a030425a819d134202fc0368fcb216e0cd4873801182a630c48288339006d003624e8aa107d200ac7ad90fc80070074002800d002e4f1400880031fd20ccc000832d006600fc66b8121017a2602001c00d0022005c9e28aed000a184414a884128de03a4050936102220424123805f1956011c6c78de9003604dc0258fbb04861a8473e81f3111600640018027007a206c0858e92800700d475392c50006362200cc3870a523ac410580530162028c2818e8a8023005c9e2918b15da00147e590b7066a0ce419894230656002c00889810052029c05480a11ac602f43bd80d123f60064028846d02863a72006c495003e00c419c800d000a0304198800b23720cd485b8fcb019a014455c8d31005a05bc0c587611f6a3392018c0c1017e3fa424a8030803f03044c0800b00fe0ce405f4007824e32a2001c003002e101c0018019001e10d42188433000a0d2413d8c31058a4afc8ba8985013e025c424807b20b6036c6c880c904860b6c00383c502e6007a00cc0190011000e24a8435001e000c060803b018202fc7f4809c80770cc487240359ba60132019c00f01aa026c0508c58806301f4007402f9e0e335470a8f371e720e5c02b402d957205c46ac401ba78a001400d83df05960af2011d3b91b22061c0c48c5a803f3a4463682091d35005e24d8017003e006402c801d14560cb4070401984f6001200bc00504f600141dd83c11f960cd400c941306fa007402a85610ad2044c19c83310656009407882b9002e06b40e180f6803f00746eb4019877622b400c401d800a184404840199f8e414451580191f1e01d400240199f8e4144515801900b20ab440840198ab6158419e8fc720a20ab4021877c802f395c55c818d1a6100561918004800f001c6ff8e7880270a2c13580fc801f)) (q (ReplayFast.packedGroup 1 0x9ec004801521ce0ab40a98c3120a23f2c98981911f6a0cd41798003001a0d241c083fd15260ce405a800b008e032c0174001802a001417990e70022) (ReplayFast.packedGroup 0 0x1e001400a90e705e630c415680010c46004a000c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28865 : (runProg 6 (evenMask 217) (s28865,get4 s28865 0) p28865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h95 h96 h106 h109 h110
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s28865 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4186 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R Z5337 u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2027,(R Z6490 u64 64),Z2027,Z2027⟩,⟨(R u57 Z2953 57),(R Z7247 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z167 68),Z4606,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1231 u87 87),(R (R Z5585 u93 93) u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2264 u42 42),Z6748,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3341,Z7447,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),(R Z4794 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1433 96),(R (R Z5862 u126 126) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2646,Z6917,Z2646,Z2646⟩,⟨Z3620,(R Z7722 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5108 u93 93) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1815,Z6174,Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z7071,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4260 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,Z5403,Z1088,Z1088⟩,⟨Z2056,Z6550,Z2056,Z2056⟩,⟨(R u121 Z3028 121),Z7301,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4689 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1310,(R (R Z5705 u102 102) u126 126),Z1310,Z1310⟩,⟨Z2407,Z6785,Z2407,Z2407⟩,⟨Z3417,Z7474,Z3417,Z3417⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4840 u78 78) u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1520,Z5978,Z1520,Z1520⟩,⟨Z2675,Z6944,Z2675,Z2675⟩,⟨Z3680,Z7798,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z767 15),(R Z5181 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1853 68),Z6254,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2835 117),(R Z7106 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R Z3907 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4376 u93 93) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R (R (R Z5525 u93 93) u102 102) u112 112),Z1116,Z1116⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6642,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3092,Z7357,Z3092,Z3092⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4729 u126 126) u127 127),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1340,(R Z5749 u127 127),Z1340,Z1340⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6838 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3489,Z7520,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z560 4),(R Z4872 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1646 96),Z6046,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2714,Z6995,Z2714,Z2714⟩,Z3760⟩,⟨⟨Z895,(R (R Z5224 u87 87) u93 93),Z895,Z895⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6330,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2901,Z7164,Z2901,Z2901⟩,(R Z4015 u78 78)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4478 u102 102),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1155 u31 31),(R (R Z5567 u93 93) u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2223,Z6719,Z2223,Z2223⟩,⟨(R Z3180 u64 64),Z7413,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1391 91),(R (R Z5842 u112 112) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2585,Z6894,Z2585,Z2585⟩,⟨Z3551,Z7640,Z3551,Z3551⟩⟩,⟨⟨Z599,(R Z4895 u78 78),Z599,Z599⟩,⟨Z1724,Z6106,Z1724,Z1724⟩,⟨(R u117 Z2744 117),Z7038,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3806⟩,⟨⟨(R Z966 u87 87),(R (R Z5294 u87 87) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2003,Z6406,Z2003,Z2003⟩,⟨(R u57 Z2922 57),Z7196,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4044 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4199 u87 87) u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1015 68),(R (R Z5356 u102 102) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,Z6506,Z2032,Z2032⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7271 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4654 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1254 57),(R (R Z5673 u102 102) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2271 106),(R Z6763 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3355,(R Z7452 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4798 u78 78) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,(R Z5867 u127 127),Z1472,Z1472⟩,⟨Z2659,Z6924,Z2659,Z2659⟩,⟨Z3637,Z7742,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5113 u93 93) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1822 4),Z6202,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,Z7077,Z2806,Z2806⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4286 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,Z5408,Z1097,Z1097⟩,⟨(R (R Z2078 u102 102) u112 112),Z6562,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7306 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4697,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1320,Z5719,Z1320,Z1320⟩,⟨(R u15 Z2411 15),Z6791,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3424,Z7480,Z3424,Z3424⟩⟩,⟨⟨(R u15 Z500 15),(R (R (R Z4848 u78 78) u102 102) u127 127),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5990,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2683,(R Z6958 u64 64),Z2683,Z2683⟩,⟨Z3691,Z7806,Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5186 u127 127),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u68 Z1860 68),Z6274,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,Z7118,Z2878,Z2878⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4395 u93 93) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,(R (R (R Z5530 u93 93) u102 102) u126 126),Z1121,Z1121⟩,⟨Z2194,Z6666,Z2194,Z2194⟩,⟨Z3097,Z7372,Z3097,Z3097⟩⟩,⟨⟨Z304,(R Z4752 u78 78),Z304,Z304⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5798 u112 112),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6846,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3498,Z7528,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4883 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1650 96),Z6061,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2718,(R Z7015 u64 64),Z2718,Z2718⟩,Z3775⟩,⟨⟨Z908,(R (R Z5230 u87 87) u93 93),Z908,Z908⟩,⟨Z1947,Z6350,Z1947,Z1947⟩,⟨Z2905,Z7176,Z2905,Z2905⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4498 u102 102),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1192,(R (R (R Z5571 u93 93) u112 112) u127 127),Z1192,Z1192⟩,⟨Z2235,(R Z6730 u64 64),Z2235,Z2235⟩,⟨(R Z3232 u64 64),Z7424,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4778 u78 78) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5848 u112 112) u126 126),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2602,Z6902,Z2602,Z2602⟩,⟨Z3581,(R Z7666 u64 64),Z3581,Z3581⟩⟩,⟨⟨Z654,(R (R Z4899 u78 78) u126 126),Z654,Z654⟩,⟨(R Z1738 u42 42),Z6122,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2751 117),(R Z7052 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3828⟩,⟨⟨(R u4 Z978 4),(R (R Z5302 u87 87) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2010,Z6422,Z2010,Z2010⟩,⟨(R u121 Z2930 121),(R Z7201 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4226 u87 87) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),Z5369,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2041,Z6526,Z2041,Z2041⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7286 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z175,(R (R Z4671 u112 112) u127 127),Z175,Z175⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5689 u102 102) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2293 u112 112),Z6769,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3375,Z7465,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4819 u78 78) u93 93) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1506,(R (R Z5871 u126 126) u127 127),Z1506,Z1506⟩,⟨Z2666,(R Z6931 u64 64),Z2666,Z2666⟩,⟨Z3644,(R Z7753 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z723 15),(R Z5147 u127 127),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1831 4),Z6222,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),Z7083,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4298,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,Z5412,Z1102,Z1102⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6602,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3072,Z7321,Z3072,Z3072⟩⟩,⟨⟨Z249,(R Z4706 u127 127),Z249,Z249⟩,⟨Z1328,(R Z5723 u126 126),Z1328,Z1328⟩,⟨(R u15 Z2421 15),Z6798,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3430,(R Z7488 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u91 Z535 91),(R Z4854 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6010,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2694,Z6976,Z2694,Z2694⟩,⟨Z3726,(R Z7831 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z845 65),(R Z5191 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1865,Z6298,Z1865,Z1865⟩,⟨Z2890,Z7131,Z2890,Z2890⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4402 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,(R Z5538 u93 93),Z1125,Z1125⟩,⟨Z2207,(R Z6686 u64 64),Z2207,Z2207⟩,⟨Z3101,(R Z7397 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R Z4761 u78 78) u112 112),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u91 Z1377 91),(R Z5806 u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6861,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3506,Z7567,Z3506,Z3506⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1659,Z6078,Z1659,Z1659⟩,⟨(R u53 Z2729 53),Z7024,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3783⟩,⟨⟨Z915,(R (R (R Z5234 u87 87) u93 93) u127 127),Z915,Z915⟩,⟨Z1982,Z6362,Z1982,Z1982⟩,⟨Z2909,Z7181,Z2909,Z2909⟩,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4538,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1208 u32 32),(R Z5577 u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2239 u105 105),Z6736,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3237 u31 31),(R Z7433 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4782 u78 78) u87 87) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5852 u112 112) u126 126) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2610,Z6907,Z2610,Z2610⟩,⟨Z3586,(R Z7686 u64 64),Z3586,Z3586⟩⟩,⟨⟨Z660,(R (R (R Z4903 u78 78) u126 126) u127 127),Z660,Z660⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u53 Z2755 53),Z7058,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3837⟩,⟨⟨(R u4 Z986 4),(R (R Z5310 u87 87) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2014,(R Z6446 u64 64),Z2014,Z2014⟩,⟨(R u121 Z2938 121),Z7216,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4134 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4238 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5398 u112 112),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2047,Z6541,Z2047,Z2047⟩,⟨(R u57 Z3002 57),Z7295,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4681,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,(R (R Z5697 u102 102) u127 127),Z1300,Z1300⟩,⟨(R u109 Z2336 109),(R Z6778 u64 64),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3382,Z7469,Z3382,Z3382⟩⟩,⟨⟨Z461,(R (R Z4823 u78 78) u93 93),Z461,Z461⟩,⟨Z1510,Z5962,Z1510,Z1510⟩,⟨Z2670,Z6938,Z2670,Z2670⟩,⟨Z3651,Z7760,Z3651,Z3651⟩⟩,⟨⟨Z758,(R Z5174 u112 112),Z758,Z758⟩,⟨(R u4 Z1837 4),Z6242,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),Z7089,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4310 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,(R Z5416 u127 127),Z1110,Z1110⟩,⟨(R u106 Z2177 106),Z6622,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3083,(R Z7342 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z257,(R Z4719 u127 127),Z257,Z257⟩,⟨Z1336,Z5739,Z1336,Z1336⟩,⟨Z2461,Z6819,Z2461,Z2461⟩,⟨Z3470,Z7510,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4858 u78 78) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u95 Z1642 95) 96),Z6030,(R u96 (R u95 Z1642 95) 96),(R u96 (R u95 Z1642 95) 96)⟩,⟨Z2704,Z6982,Z2704,Z2704⟩,⟨Z3732,(R Z7847 u64 64),Z3732,Z3732⟩⟩,⟨⟨Z877,(R Z5204 u87 87),Z877,Z877⟩,⟨(R u117 Z1909 117),Z6310,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2896,(R Z7136 u64 64),Z2896,Z2896⟩,(R (R Z4004 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4414 u93 93) u126 126),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1132,(R Z5555 u93 93),Z1132,Z1132⟩,⟨Z2215,Z6713,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7401,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4765 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5814 u126 126),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,⟨Z3546,(R Z7587 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z589 68),(R Z4891 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),(R Z6097 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2738 117),Z7034,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3799⟩,⟨⟨Z940,(R (R Z5261 u87 87) u112 112),Z940,Z940⟩,⟨Z1995,Z6390,Z1995,Z1995⟩,⟨(R u57 Z2916 57),Z7190,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4598,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1223 96),(R Z5581 u93 93),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2248,Z6743,Z2248,Z2248⟩,⟨Z3319,Z7441,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z378 68),(R Z4788 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5858 u126 126),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2634,Z6912,Z2634,Z2634⟩,⟨Z3594,(R Z7696 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z669,(R Z5074 u93 93),Z669,Z669⟩,⟨Z1803,Z6158,Z1803,Z1803⟩,⟨(R u53 Z2759 53),Z7066,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3858⟩,⟨⟨(R u68 Z999 68),(R Z5329 u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2023,Z6470,Z2023,Z2023⟩,⟨(R u57 Z2947 57),(R Z7237 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4190 u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R (R Z5338 u93 93) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2028,Z6493,Z2028,Z2028⟩,⟨(R u57 Z2955 57),Z7251,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z168 68),Z4612,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,(R (R (R Z5586 u93 93) u126 126) u127 127),Z1235,Z1235⟩,⟨(R Z2266 u42 42),Z6749,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3351,Z7448,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),(R Z4795 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u31 31),(R Z5864 u126 126),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2647,Z6920,Z2647,Z2647⟩,⟨Z3632,(R Z7726 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z709 15),(R Z5109 u93 93),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1816,Z6182,Z1816,Z1816⟩,⟨(R u117 Z2780 117),Z7072,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4266 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,Z5404,Z1090,Z1090⟩,⟨Z2062,Z6557,Z2062,Z2062⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7302,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4690 u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1311,(R (R Z5706 u102 102) u127 127),Z1311,Z1311⟩,⟨(R u15 Z2408 15),Z6787,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3418,Z7476,Z3418,Z3418⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1537 96),Z5982,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2677,(R Z6945 u64 64),Z2677,Z2677⟩,⟨Z3682,Z7801,Z3682,Z3682⟩⟩,⟨⟨Z771,(R Z5182 u127 127),Z771,Z771⟩,⟨(R u68 Z1854 68),Z6262,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2844 117),Z7108,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3910⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4380 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,(R (R Z5527 u93 93) u102 102),Z1118,Z1118⟩,⟨(R u106 Z2182 106),Z6646,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3093,Z7359,Z3093,Z3093⟩⟩,⟨⟨Z281,(R (R Z4730 u126 126) u127 127),Z281,Z281⟩,⟨(R u95 (R u91 Z1368 91) 95),(R Z5750 u126 126),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6842,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3491,(R Z7521 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z561 4),(R Z4873 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1647 96),Z6050,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2715,Z6998,Z2715,Z2715⟩,Z3761⟩,⟨⟨Z899,(R (R Z5226 u87 87) u93 93),Z899,Z899⟩,⟨Z1931,Z6338,Z1931,Z1931⟩,⟨Z2902,(R Z7171 u64 64),Z2902,Z2902⟩,(R (R Z4021 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4486 u102 102) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,(R (R Z5568 u93 93) u112 112),Z1182,Z1182⟩,⟨Z2224,Z6721,Z2224,Z2224⟩,⟨(R (R Z3181 u46 46) u64 64),Z7420,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4772 u78 78) u87 87) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,(R Z5843 u112 112),Z1394,Z1394⟩,⟨Z2598,Z6898,Z2598,Z2598⟩,⟨Z3563,Z7641,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4896 u78 78) u126 126),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R Z1734 u42 42),Z6110,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2745 117),Z7042,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩,⟨⟨Z970,(R (R Z5295 u87 87) u112 112),Z970,Z970⟩,⟨Z2005,Z6409,Z2005,Z2005⟩,⟨(R u57 Z2927 57),Z7197,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4045 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4200 u87 87) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R Z5359 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,Z6510,Z2033,Z2033⟩,⟨(R u121 Z2976 121),(R Z7277 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4658 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5678 u102 102) u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2272 106),Z6764,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3357,Z7461,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4814 u78 78) u93 93) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1473 u31 31),(R (R Z5868 u126 126) u127 127),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2660,Z6925,Z2660,Z2660⟩,⟨Z3639,Z7743,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5114 u93 93) u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1825 4),Z6206,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),Z7079,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4287 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,Z5409,Z1098,Z1098⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6565 u64 64),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3052,Z7309,Z3052,Z3052⟩⟩,⟨⟨Z225,(R Z4701 u126 126),Z225,Z225⟩,⟨Z1322,Z5720,Z1322,Z1322⟩,⟨Z2418,(R Z6792 u64 64),Z2418,Z2418⟩,⟨Z3425,(R Z7482 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z506 15),(R Z4850 u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5998,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2690,Z6960,Z2690,Z2690⟩,⟨Z3696,(R Z7807 u64 64),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R Z5188 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),Z6286,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),Z7122,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4396 u93 93) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,(R (R (R Z5531 u93 93) u102 102) u127 127),Z1122,Z1122⟩,⟨Z2196,(R Z6670 u64 64),Z2196,Z2196⟩,⟨Z3098,(R Z7387 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4754 u78 78) u93 93),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R (R Z5800 u112 112) u126 126),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3500,(R Z7530 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4884 u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1651 96),Z6062,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 Z2721 53),Z7017,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3776⟩,⟨⟨Z911,(R (R Z5231 u87 87) u93 93),Z911,Z911⟩,⟨(R Z1948 u46 46),Z6354,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2906,Z7177,Z2906,Z2906⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4502 u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1203 u32 32),(R Z5572 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2236 u105 105),Z6732,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7428,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4779 u78 78) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5849 u112 112) u127 127),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2607,Z6904,Z2607,Z2607⟩,⟨Z3582,(R Z7672 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z655,(R (R Z4900 u78 78) u127 127),Z655,Z655⟩,⟨(R u106 Z1746 106),Z6126,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7053,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3829⟩,⟨⟨(R u4 Z980 4),(R (R Z5306 u87 87) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2011,Z6426,Z2011,Z2011⟩,⟨(R u121 Z2932 121),Z7204,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4122 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4227 u87 87) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R Z5371 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2044,(R Z6530 u64 64),Z2044,Z2044⟩,⟨Z2999,Z7290,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z176 1),Z4674,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5690 u102 102) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u110 (R u109 Z2323 109) 110),Z6774,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3376,Z7466,Z3376,Z3376⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4820 u78 78) u93 93),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1507,(R (R Z5872 u126 126) u127 127),Z1507,Z1507⟩,⟨Z2667,Z6934,Z2667,Z2667⟩,⟨Z3645,Z7754,Z3645,Z3645⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z5163 u126 126),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u4 Z1833 4),Z6226,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z7084,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4302,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R Z5413 u126 126),Z1103,Z1103⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6606,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R Z3073 u64 64),Z7322,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z250,(R Z4714 u126 126),Z250,Z250⟩,⟨Z1331,(R Z5724 u127 127),Z1331,Z1331⟩,⟨(R u109 Z2438 109),(R Z6805 u64 64),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3456,(R Z7500 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z541 u79 79),(R Z4855 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u95 Z1639 95) 96),Z6018,(R u96 (R u95 Z1639 95) 96),(R u96 (R u95 Z1639 95) 96)⟩,⟨Z2697,Z6977,Z2697,Z2697⟩,⟨Z3727,Z7835,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5192 u126 126) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),Z6302,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2891,Z7132,Z2891,Z2891⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4408 u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,(R (R Z5540 u93 93) u126 126),Z1126,Z1126⟩,⟨Z2209,Z6702,Z2209,Z2209⟩,⟨Z3102,Z7398,Z3102,Z3102⟩⟩,⟨⟨Z334,(R Z4762 u78 78),Z334,Z334⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z5810 u127 127),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,Z7576,Z3530,Z3530⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u1 Z1663 1),Z6082,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),(R Z7026 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3787⟩,⟨⟨Z916,(R (R Z5247 u87 87) u102 102),Z916,Z916⟩,⟨Z1984,Z6370,Z1984,Z1984⟩,⟨Z2910,Z7182,Z2910,Z2910⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4546 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1219 96),(R Z5578 u93 93),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2241 u105 105),Z6737,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u96 Z3308 96),Z7434,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5854,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2611,Z6909,Z2611,Z2611⟩,⟨Z3589,(R Z7687 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z663,(R (R Z5059 u87 87) u93 93),Z663,Z663⟩,⟨Z1782,Z6142,Z1782,Z1782⟩,⟨(R u53 Z2756 53),Z7062,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3843⟩,⟨⟨(R u4 Z987 4),(R (R Z5311 u87 87) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2018,Z6450,Z2018,Z2018⟩,⟨(R u121 Z2943 121),Z7220,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4142 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4246 u87 87) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5399 u112 112),Z1076,Z1076⟩,⟨Z2052,Z6542,Z2052,Z2052⟩,⟨(R u57 Z3010 57),Z7296,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4682,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,(R (R Z5701 u102 102) u127 127),Z1302,Z1302⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6781,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3412,Z7471,Z3412,Z3412⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4824 u78 78) u93 93) u126 126),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1517,Z5966,Z1517,Z1517⟩,⟨Z2671,Z6940,Z2671,Z2671⟩,⟨Z3671,(R Z7762 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5176 u112 112) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1838 4),Z6246,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),(R Z7094 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4373 u93 93) u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,(R (R Z5417 u126 126) u127 127),Z1113,Z1113⟩,⟨(R u106 Z2178 106),(R Z6626 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3084,Z7343,Z3084,Z3084⟩⟩,⟨⟨(R Z275 u78 78),(R Z4721 u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1337,(R Z5742 u127 127),Z1337,Z1337⟩,⟨Z2463,Z6823,Z2463,Z2463⟩,⟨Z3471,(R Z7511 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4869 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1643 96),Z6034,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2709,Z6985,Z2709,Z2709⟩,⟨Z3756,(R Z7852 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z882,(R (R Z5206 u87 87) u126 126),Z882,Z882⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6318,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2897,Z7149,Z2897,Z2897⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4416 u93 93) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1135,(R Z5556 u93 93),Z1135,Z1135⟩,⟨Z2220,Z6714,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7405,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4766 u78 78) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u95 (R u91 Z1385 91) 95),(R (R Z5816 u126 126) u127 127),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2576,Z6885,Z2576,Z2576⟩,⟨Z3547,Z7594,Z3547,Z3547⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4892 u78 78) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1698 65),(R Z6098 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2740 117),(R Z7035 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3800⟩,⟨⟨(R Z941 u27 27),(R (R Z5267 u87 87) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1996,Z6394,Z1996,Z1996⟩,⟨(R u57 Z2917 57),Z7191,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4600,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1224,(R (R Z5582 u93 93) u126 126),Z1224,Z1224⟩,⟨Z2249,Z6745,Z2249,Z2249⟩,⟨Z3321,Z7442,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z379 68),(R Z4790 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5859 u127 127),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2635,Z6914,Z2635,Z2635⟩,⟨Z3595,(R Z7711 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R Z676 u46 46),(R Z5081 u112 112),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1808,Z6162,Z1808,Z1808⟩,⟨(R u53 Z2760 53),(R Z7067 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3859⟩,⟨⟨(R u68 Z1002 68),(R (R Z5333 u93 93) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2024,Z6474,Z2024,Z2024⟩,⟨(R u57 Z2948 57),Z7238,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4197 u87 87) u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R (R Z5339 u93 93) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2029,Z6494,Z2029,Z2029⟩,⟨(R Z2972 u42 42),Z7254,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4614 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),(R Z5660 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u42 42),Z6754,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3352,Z7450,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),(R Z4796 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u31 31),(R Z5865 u127 127),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2649,Z6921,Z2649,Z2649⟩,⟨Z3633,Z7730,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z710 15),(R Z5110 u93 93),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1817,Z6190,Z1817,Z1817⟩,⟨(R u117 Z2783 117),Z7074,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4270,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1092,Z5405,Z1092,Z1092⟩,⟨Z2066,Z6558,Z2066,Z2066⟩,⟨(R u121 Z3039 121),Z7304,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4691 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1313,(R (R (R Z5707 u102 102) u126 126) u127 127),Z1313,Z1313⟩,⟨Z2409,Z6788,Z2409,Z2409⟩,⟨Z3420,Z7477,Z3420,Z3420⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4843 u78 78) u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1551 u78 78) u93 93) u126 126),Z5986,(R (R (R Z1551 u78 78) u93 93) u126 126),(R (R (R Z1551 u78 78) u93 93) u126 126)⟩,⟨Z2678,Z6949,Z2678,Z2678⟩,⟨Z3684,(R Z7802 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z773,Z5183,Z773,Z773⟩,⟨(R u68 Z1857 68),Z6266,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2857 u87 87) u127 127),Z7113,(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4386 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R (R Z5528 u93 93) u102 102),Z1119,Z1119⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6654,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3095,Z7360,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4731 u126 126) u127 127),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u91 Z1370 91),(R Z5751 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6843,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3493,Z7525,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4874 u78 78) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1648 96),Z6054,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2716,(R Z7000 u64 64),Z2716,Z2716⟩,Z3762⟩,⟨⟨Z901,(R (R (R Z5228 u87 87) u93 93) u112 112),Z901,Z901⟩,⟨Z1937,Z6342,Z1937,Z1937⟩,⟨Z2903,(R Z7172 u64 64),Z2903,Z2903⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4490 u102 102),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,(R (R Z5569 u93 93) u112 112),Z1186,Z1186⟩,⟨Z2225,Z6725,Z2225,Z2225⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7422 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4775 u78 78) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1409,(R (R Z5845 u112 112) u126 126),Z1409,Z1409⟩,⟨Z2599,(R Z6900 u64 64),Z2599,Z2599⟩,⟨Z3566,(R Z7642 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z4897 u78 78) u127 127),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨(R u117 Z2747 117),Z7043,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3826⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5296 u87 87) u112 112) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2007,Z6410,Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z7199,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4046 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4206 u87 87) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5361 u102 102) u126 126),Z1023,Z1023⟩,⟨Z2035,Z6514,Z2035,Z2035⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7282 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4666 u112 112) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),(R (R Z5679 u102 102) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2282 106),Z6767,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3359,Z7462,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4815 u78 78) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1500,(R Z5869 u126 126),Z1500,Z1500⟩,⟨Z2661,Z6926,Z2661,Z2661⟩,⟨Z3641,Z7746,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z718 15),(R Z5134 u102 102),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1827 4),Z6210,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),Z7080,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4290,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,(R Z5410 u126 126),Z1100,Z1100⟩,⟨(R Z2081 u112 112),(R Z6566 u64 64),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3061,Z7315,Z3061,Z3061⟩⟩,⟨⟨Z228,(R Z4702 u126 126),Z228,Z228⟩,⟨Z1325,Z5721,Z1325,Z1325⟩,⟨(R u15 Z2419 15),Z6794,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3427,Z7486,Z3427,Z3427⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4852 u78 78) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 (R u95 Z1636 95) 96),Z6002,(R u96 (R u95 Z1636 95) 96),(R u96 (R u95 Z1636 95) 96)⟩,⟨Z2691,Z6964,Z2691,Z2691⟩,⟨Z3719,Z7810,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z840 65),(R Z5189 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R Z6290 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),Z7123,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z3982 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4398 u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,(R (R Z5535 u93 93) u112 112),Z1123,Z1123⟩,⟨Z2198,Z6678,Z2198,Z2198⟩,⟨Z3099,(R Z7391 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4756 u78 78) u102 102),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1375 91),(R (R Z5801 u112 112) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6856,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3503,Z7554,Z3503,Z3503⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4885 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1652 96),Z6070,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u53 Z2724 53),Z7020,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3778⟩,⟨⟨Z913,(R (R Z5232 u87 87) u93 93),Z913,Z913⟩,⟨(R Z1950 u46 46),Z6358,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2907,Z7178,Z2907,Z2907⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4506 u102 102) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1205,(R Z5574 u93 93),Z1205,Z1205⟩,⟨(R Z2237 u105 105),Z6733,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7429,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4780 u78 78) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1418 u27 27),(R (R Z5850 u112 112) u126 126),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2608,Z6905,Z2608,Z2608⟩,⟨Z3583,(R Z7677 u64 64),Z3583,Z3583⟩⟩,⟨⟨Z657,(R (R Z4901 u78 78) u126 126),Z657,Z657⟩,⟨(R u106 Z1752 106),Z6129,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2753,Z7056,Z2753,Z2753⟩,Z3830⟩,⟨⟨(R u4 Z982 4),(R (R Z5308 u87 87) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2012,Z6430,Z2012,Z2012⟩,⟨(R u121 Z2934 121),Z7205,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4230 u87 87),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R Z5383 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2045,Z6537,Z2045,Z2045⟩,⟨(R u57 Z3000 57),(R Z7291 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4676,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1288,Z1288⟩,⟨(R u110 (R u109 Z2325 109) 110),Z6776,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3378,(R Z7467 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z440,(R (R Z4821 u78 78) u93 93),Z440,Z440⟩,⟨Z1508,Z5954,Z1508,Z1508⟩,⟨Z2668,Z6935,Z2668,Z2668⟩,⟨Z3647,Z7756,Z3647,Z3647⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z5164 u127 127),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u4 Z1834 4),(R Z6230 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),Z7085,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4303,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R Z5414 u127 127),Z1107,Z1107⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6610,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R Z3074 u64 64),Z7333,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z251,(R Z4717 u127 127),Z251,Z251⟩,⟨Z1334,(R (R Z5736 u112 112) u126 126),Z1334,Z1334⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6808,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3462,Z7501,Z3462,Z3462⟩⟩,⟨⟨Z546,(R Z4856 u78 78),Z546,Z546⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6022,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2699,Z6979,Z2699,Z2699⟩,⟨Z3729,(R Z7836 u64 64),Z3729,Z3729⟩⟩,⟨⟨Z859,(R (R Z5194 u87 87) u93 93),Z859,Z859⟩,⟨(R u53 Z1877 53),Z6306,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2893,Z7134,Z2893,Z2893⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4410 u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,(R (R Z5552 u93 93) u112 112),Z1127,Z1127⟩,⟨Z2210,(R Z6706 u64 64),Z2210,Z2210⟩,⟨Z3103,Z7399,Z3103,Z3103⟩⟩,⟨⟨(R u4 Z335 4),(R Z4763 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5812 u126 126),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6882 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,(R Z7577 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z586 68),(R Z4889 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1666 1),Z6090,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2736 53),Z7028,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3789⟩,⟨⟨Z917,(R (R (R Z5251 u87 87) u102 102) u112 112),Z917,Z917⟩,⟨Z1986,Z6374,Z1986,Z1986⟩,⟨Z2911,Z7185,Z2911,Z2911⟩,(R Z4036 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4594 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1221,(R (R Z5579 u93 93) u126 126),Z1221,Z1221⟩,⟨Z2242,Z6738,Z2242,Z2242⟩,⟨(R (R (R Z3311 u112 112) u126 126) u127 127),Z7438,(R (R (R Z3311 u112 112) u126 126) u127 127),(R (R (R Z3311 u112 112) u126 126) u127 127)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4785 u78 78) u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1422 91),(R Z5855 u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2613,Z6910,Z2613,Z2613⟩,⟨Z3591,Z7691,Z3591,Z3591⟩⟩,⟨⟨Z664,(R Z5070 u87 87),Z664,Z664⟩,⟨Z1787,Z6146,Z1787,Z1787⟩,⟨(R u53 Z2757 53),Z7063,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3847⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5312 u87 87) u126 126) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2020,Z6454,Z2020,Z2020⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7226 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4250 u87 87) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5401 u112 112) u126 126),Z1079,Z1079⟩,⟨Z2053,Z6546,Z2053,Z2053⟩,⟨(R u57 Z3011 57),Z7297,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4683,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1303,(R (R Z5703 u102 102) u126 126),Z1303,Z1303⟩,⟨Z2401,Z6782,Z2401,Z2401⟩,⟨Z3413,Z7472,Z3413,Z3413⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4825 u78 78) u93 93) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1518,Z5970,Z1518,Z1518⟩,⟨Z2673,Z6941,Z2673,Z2673⟩,⟨Z3672,(R Z7767 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5177 u112 112) u127 127),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1848 68),Z6250,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),Z7096,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4374 u93 93) u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R (R Z5521 u93 93) u102 102),Z1114,Z1114⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6630,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3086,(R Z7352 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4722 u126 126),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1338,(R Z5746 u127 127),Z1338,Z1338⟩,⟨Z2472,(R Z6828 u64 64),Z2472,Z2472⟩,⟨Z3472,Z7512,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z555 4),(R Z4870 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1644 96),Z6038,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2710,Z6989,Z2710,Z2710⟩,Z3758⟩,⟨⟨Z885,(R (R Z5207 u87 87) u127 127),Z885,Z885⟩,⟨(R u117 Z1913 117),Z6322,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2898,(R Z7151 u64 64),Z2898,Z2898⟩,(R Z4007 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4418 u93 93) u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1151 u31 31),(R (R Z5557 u93 93) u126 126),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2221,Z6716,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7410 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4767 u78 78) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5838 u112 112),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2581,Z6886,Z2581,Z2581⟩,⟨Z3548,(R Z7596 u64 64),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4893 u78 78) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1706 u105 105),(R Z6099 u64 64),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u117 Z2741 117),(R Z7036 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3801⟩,⟨⟨(R u91 Z952 91),(R Z5282 u87 87),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1998,(R Z6398 u64 64),Z1998,Z1998⟩,⟨(R u57 Z2918 57),Z7192,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4602,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1226 96),(R (R Z5583 u93 93) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2259,Z6746,Z2259,Z2259⟩,⟨Z3331,(R Z7443 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z384,(R (R Z4792 u78 78) u112 112),Z384,Z384⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5860 u126 126),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2639,Z6915,Z2639,Z2639⟩,⟨Z3596,Z7718,Z3596,Z3596⟩⟩,⟨⟨(R Z678 u46 46),(R Z5086 u126 126),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1813,(R Z6166 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2761 53),Z7068,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3860⟩,⟨⟨(R u68 Z1004 68),(R Z5335 u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2025,Z6486,Z2025,Z2025⟩,⟨(R u57 Z2950 57),Z7243,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4198 u87 87) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z5352 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨(R u121 Z2974 121),(R Z7256 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4650 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),(R (R Z5662 u102 102) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2270 106),Z6761,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3353,Z7451,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4797 u78 78) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u31 31),(R Z5866 u126 126),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2658,Z6922,Z2658,Z2658⟩,⟨Z3635,(R Z7731 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z712 15),(R Z5112 u93 93),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1818,Z6193,Z1818,Z1818⟩,⟨(R u117 Z2786 117),Z7076,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4278,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,(R Z5407 u127 127),Z1093,Z1093⟩,⟨(R (R Z2077 u102 102) u112 112),Z6561,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7305,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4692 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1319,(R Z5718 u112 112),Z1319,Z1319⟩,⟨(R u15 Z2410 15),Z6790,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3422,(R Z7478 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z493,(R (R (R Z4847 u78 78) u102 102) u126 126),Z493,Z493⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5989,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2681,Z6952,Z2681,Z2681⟩,⟨Z3686,Z7803,Z3686,Z3686⟩⟩,⟨⟨(R Z784 u32 32),Z5184,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1859 68),Z6270,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2859,(R Z7117 u64 64),Z2859,Z2859⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4388 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,(R (R Z5529 u93 93) u102 102),Z1120,Z1120⟩,⟨Z2189,Z6662,Z2189,Z2189⟩,⟨Z3096,(R Z7361 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4751 u78 78) u87 87),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R (R Z5752 u126 126) u127 127),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z2507,Z6845,Z2507,Z2507⟩,⟨Z3495,Z7526,Z3495,Z3495⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4875 u78 78) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1649 96),Z6058,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2717,Z7009,Z2717,Z2717⟩,Z3763⟩,⟨⟨Z903,(R (R Z5229 u87 87) u93 93),Z903,Z903⟩,⟨(R Z1945 u46 46),(R Z6346 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2904,Z7173,Z2904,Z2904⟩,(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4493 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1189,(R (R (R Z5570 u93 93) u112 112) u126 126),Z1189,Z1189⟩,⟨Z2233,Z6728,Z2233,Z2233⟩,⟨(R Z3183 u46 46),Z7423,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4777 u78 78) u87 87) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5846 u112 112) u127 127),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2601,Z6901,Z2601,Z2601⟩,⟨Z3568,(R Z7651 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z653,(R Z4898 u78 78),Z653,Z653⟩,⟨(R Z1736 u42 42),Z6118,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2748 117),Z7050,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5297 u87 87) u112 112) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2008,Z6418,Z2008,Z2008⟩,⟨(R u57 Z2929 57),Z7200,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4047 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4218 u87 87),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R Z5366 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2038,Z6522,Z2038,Z2038⟩,⟨(R u121 Z2981 121),Z7284,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4667 u112 112) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),(R (R Z5687 u102 102) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2284 106),Z6768,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3373,Z7463,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4817 u78 78) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1505,(R Z5870 u127 127),Z1505,Z1505⟩,⟨Z2665,Z6929,Z2665,Z2665⟩,⟨Z3642,(R Z7747 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z720 15),(R Z5135 u102 102),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1828 4),Z6214,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),(R Z7081 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4291,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,(R Z5411 u127 127),Z1101,Z1101⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6567 u64 64),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3067,(R Z7319 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z248,(R Z4705 u127 127),Z248,Z248⟩,⟨Z1326,Z5722,Z1326,Z1326⟩,⟨(R u15 Z2420 15),Z6796,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3428,(R Z7487 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u91 Z529 91),(R Z4853 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6006,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2693,(R Z6970 u64 64),Z2693,Z2693⟩,⟨Z3725,(R Z7822 u64 64),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z843 65),(R Z5190 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),Z6294,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R Z7127 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4400 u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,(R Z5537 u93 93),Z1124,Z1124⟩,⟨Z2204,Z6682,Z2204,Z2204⟩,⟨Z3100,(R Z7396 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4759 u78 78),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u91 Z1376 91),Z5802,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6860,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3505,(R Z7556 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4886 u78 78) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1658 96),Z6074,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u53 Z2725 53),(R Z7021 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3780⟩,⟨⟨Z914,(R (R (R Z5233 u87 87) u93 93) u126 126),Z914,Z914⟩,⟨Z1977,Z6361,Z1977,Z1977⟩,⟨Z2908,Z7180,Z2908,Z2908⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4510 u102 102) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),(R (R Z5576 u93 93) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2238 u105 105),Z6734,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7431,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4781 u78 78) u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5851 u112 112) u127 127),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2609,Z6906,Z2609,Z2609⟩,⟨Z3585,(R Z7681 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z658,(R (R Z4902 u78 78) u127 127),Z658,Z658⟩,⟨(R Z1761 u102 102),Z6130,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2754 53),Z7057,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3831⟩,⟨⟨(R u4 Z984 4),(R (R Z5309 u87 87) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2013,Z6442,Z2013,Z2013⟩,⟨(R u121 Z2936 121),(R Z7214 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4233 u87 87),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),Z5387,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2046,Z6538,Z2046,Z2046⟩,⟨(R u57 Z3001 57),(R Z7292 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4678,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,(R (R (R Z5692 u102 102) u112 112) u127 127),Z1299,Z1299⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6777,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3380,Z7468,Z3380,Z3380⟩⟩,⟨⟨Z452,(R (R Z4822 u78 78) u93 93),Z452,Z452⟩,⟨Z1509,Z5958,Z1509,Z1509⟩,⟨Z2669,Z6936,Z2669,Z2669⟩,⟨Z3649,(R Z7758 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z5172 u112 112),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u4 Z1836 4),Z6234,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),Z7087,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4306 u126 126),Z35,Z35⟩,⟨Z1108,(R Z5415 u126 126),Z1108,Z1108⟩,⟨(R u106 Z2176 106),Z6618,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3075 u64 64),Z7338,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z254,(R Z4718 u127 127),Z254,Z254⟩,⟨Z1335,(R (R Z5737 u112 112) u127 127),Z1335,Z1335⟩,⟨Z2459,Z6810,Z2459,Z2459⟩,⟨Z3465,Z7502,Z3465,Z3465⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4857 u78 78) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1641 95) 96),(R Z6026 u64 64),(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨Z2703,(R Z6981 u64 64),Z2703,Z2703⟩,⟨Z3730,(R Z7841 u64 64),Z3730,Z3730⟩⟩,⟨⟨Z864,(R (R Z5201 u87 87) u112 112),Z864,Z864⟩,⟨(R u53 Z1881 53),Z6309,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2895,Z7135,Z2895,Z2895⟩,(R (R Z3996 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4412 u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,(R Z5554 u93 93),Z1128,Z1128⟩,⟨Z2212,(R Z6710 u64 64),Z2212,Z2212⟩,⟨Z3104,Z7400,Z3104,Z3104⟩⟩,⟨⟨(R u4 Z339 4),(R Z4764 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1381 91),(R Z5813 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,Z7586,Z3540,Z3540⟩⟩,⟨⟨(R u68 Z587 68),(R Z4890 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1672 1),Z6094,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2737 117),(R Z7030 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3794⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5257 u87 87) u102 102) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1990,Z6382,Z1990,Z1990⟩,⟨(R u57 Z2914 57),(R Z7187 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4596 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1222 96),(R (R Z5580 u93 93) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2247,Z6742,Z2247,Z2247⟩,⟨Z3317,Z7439,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4787 u78 78) u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1424 91),(R Z5856 u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2623,Z6911,Z2623,Z2623⟩,⟨Z3593,Z7694,Z3593,Z3593⟩⟩,⟨⟨Z666,(R (R Z5072 u87 87) u127 127),Z666,Z666⟩,⟨Z1789,Z6150,Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z7065,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3854⟩,⟨⟨(R u4 Z990 4),(R (R Z5328 u93 93) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2021,Z6462,Z2021,Z2021⟩,⟨Z2946,Z7235,Z2946,Z2946⟩,(R Z4162 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4258 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1087,(R (R Z5402 u112 112) u127 127),Z1087,Z1087⟩,⟨Z2055,Z6549,Z2055,Z2055⟩,⟨(R u121 Z3027 121),Z7299,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4686 u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1305,(R (R Z5704 u102 102) u127 127),Z1305,Z1305⟩,⟨Z2406,Z6783,Z2406,Z2406⟩,⟨Z3415,(R Z7473 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4838 u78 78) u102 102),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1519,Z5974,Z1519,Z1519⟩,⟨Z2674,Z6943,Z2674,Z2674⟩,⟨Z3675,(R Z7768 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z765 15),Z5179,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1851 68),Z6253,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2833 117),Z7097,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4375 u93 93) u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R (R Z5523 u93 93) u102 102),Z1115,Z1115⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6634,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3089,Z7356,Z3089,Z3089⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4726 u127 127),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1339,(R Z5748 u126 126),Z1339,Z1339⟩,⟨(R (R Z2475 u46 46) u64 64),Z6829,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3488,Z7516,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z557 4),(R Z4871 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1645 96),Z6042,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2713,(R Z6991 u64 64),Z2713,Z2713⟩,Z3759⟩,⟨⟨Z888,(R (R (R Z5223 u87 87) u93 93) u102 102),Z888,Z888⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6326,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2899,(R Z7162 u64 64),Z2899,Z2899⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4420 u93 93) u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1153 u31 31),(R (R Z5558 u93 93) u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2222,Z6717,Z2222,Z2222⟩,⟨(R (R Z3179 u46 46) u64 64),Z7412,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4768 u78 78) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1387 91),(R Z5839 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2582,Z6891,Z2582,Z2582⟩,⟨Z3550,(R Z7632 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z595,(R Z4894 u78 78),Z595,Z595⟩,⟨Z1712,Z6102,Z1712,Z1712⟩,⟨(R u117 Z2742 117),Z7037,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩,⟨⟨(R u91 Z958 91),(R (R Z5284 u87 87) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2001,Z6402,Z2001,Z2001⟩,⟨(R u57 Z2920 57),Z7194,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4604,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1228 96),(R (R Z5584 u93 93) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2261,(R Z6747 u64 64),Z2261,Z2261⟩,⟨Z3337,Z7445,Z3337,Z3337⟩⟩,⟨⟨Z387,(R Z4793 u78 78),Z387,Z387⟩,⟨(R u96 Z1431 96),(R Z5861 u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2645,(R Z6916 u64 64),Z2645,Z2645⟩,⟨Z3613,Z7720,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z706 15),(R Z5087 u127 127),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1814,Z6170,Z1814,Z1814⟩,⟨(R u53 Z2762 53),Z7070,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3861⟩,⟨⟨(R u68 Z1006 68),(R Z5336 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2026,(R Z6489 u64 64),Z2026,Z2026⟩,⟨(R u57 Z2951 57),Z7245,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4182 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28865 ok28865)
