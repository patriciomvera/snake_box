import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s22652 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144034161180262490) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 9371927891819419615318) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 1153022670414479392) (lf 14027432081) (lf 14027432081)) (lf 16712114405)) (node (node (lf 81605370651179753903570950) (lf 8043744273325080887326) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1107989974287270038) (lf 1022425977131155478) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16980353243) (lf 1153042464039993412) (lf 16980353243) (lf 16980353243)) (lf 2089087)) (node (node (lf 120409073901723) (lf 981880382318608430) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094107697) (lf 1044959920468590648) (lf 4094107697) (lf 4094107697)) (lf 9076870068535266394278) (lf 3391803)) (node (node (lf 10805821584) (lf 1144052852273938484) (lf 10805821584) (lf 10805821584)) (node (lf 15638077641) (lf 6493974567954688507918) (lf 15638077641) (lf 15638077641)) (lf 8523735119) (lf 86870478651422))) (node (node (node (lf 303109) (lf 918821190502809630) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169894) (lf 9298276025712291807322) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777861) (lf 1153035864554209312) (lf 1777861) (lf 1777861)) (lf 17114783959)) (node (node (lf 1140973581) (lf 9298194927933650157598) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665754) (lf 1022420480244023328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1040463) (lf 3383707)) (node (node (lf 14832607393) (lf 9371873826633658515502) (lf 14832607393) (lf 14832607393)) (node (lf 1613893) (lf 1022425980218163268) (lf 1613893) (lf 1613893)) (lf 15638257833) (lf 3260743)) (node (node (lf 11275640994) (lf 8412697184591615311930) (lf 11275640994) (lf 11275640994)) (node (lf 8043708269824413548682) (lf 1153035863346249742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040730801) (lf 119855827861548))) (node (node (node (lf 1187975) (lf 9371729702649489375262) (lf 1187975) (lf 1187975)) (node (lf 8781505959233624260750) (lf 1022408384273760268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972895731106496662) (lf 7231970450385677025328) (lf 972895731106496662) (lf 972895731106496662)) (lf 141303956283625)) (node (node (lf 14026940557) (lf 139646432870444) (lf 14026940557) (lf 14026940557)) (node (lf 4094074925) (lf 1130506871569350692) (lf 4094074925) (lf 4094074925)) (lf 729169) (lf 3260687)) (node (node (lf 4228128799) (lf 918836583665713204) (lf 4228128799) (lf 4228128799)) (node (lf 118210990497987) (lf 140754334384208) (lf 118210990497987) (lf 118210990497987)) (lf 1958125) (lf 3211625)) (node (node (lf 2751782949) (lf 8043744298613848326220) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 7010555464011580047382) (lf 121509793800333) (lf 121509793800333)) (lf 958547) (lf 117656804573236))) (node (node (node (lf 10403045515) (lf 9150422816960100646942) (lf 10403045515) (lf 10403045515)) (node (lf 11363716799950966136868) (lf 1022408384407977998) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241869851) (lf 1153025970560024632) (lf 6241869851) (lf 6241869851)) (lf 2072827)) (node (node (lf 3825475609) (lf 1035945568885194796) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 140754334040102) (lf 12819325103) (lf 12819325103)) (lf 59930430971941) (lf 3309863)) (node (node (lf 105014166282383) (lf 981902372551442484) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973286983) (lf 1153011673955860492) (lf 5973286983) (lf 5973286983)) (lf 8389501029) (lf 3449251)) (node (node (lf 15637749925) (lf 9372081008709192351820) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 7010609509406131847194) (lf 113813078204559) (lf 113813078204559)) (lf 2023603) (lf 1135019264605519877)))) (node (node (node (node (lf 155659) (lf 1144039658134208517) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 9298194958719975735382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1794259) (lf 7969840204539308245024) (lf 1794259) (lf 1794259)) (lf 2007269)) (node (node (lf 96217938927759) (lf 9298122870339612098590) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 140754333909014) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 1153042464845299792) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106302)) (node (node (lf 12684894363) (lf 7600896323561772761134) (lf 12684894363) (lf 12684894363)) (node (lf 1441185969646010416) (lf 1022424880169648188) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 66527500755045) (lf 3350935)) (node (node (lf 11208532131) (lf 8412634134196832010298) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 8560009904213916385294) (lf 5302231115) (lf 5302231115)) (lf 2089199) (lf 927828393717252126))) (node (node (node (lf 188423) (lf 1026907583170314270) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 9372063007504822370404) (lf 97318524510351) (lf 97318524510351)) (node (lf 2007237) (lf 1153018272636338212) (lf 2007237) (lf 2007237)) (lf 2023639)) (node (node (lf 2214731789) (lf 9372080983420424912926) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150620029098) (lf 1022424878290599968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8523571287) (lf 3260681)) (node (node (lf 14832607373) (lf 9298122879135705120814) (lf 14832607373) (lf 14832607373)) (node (lf 11953940561512800755716) (lf 1044959921273897028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 136904835899593) (lf 3490125)) (node (node (lf 15302197413) (lf 9371927876426256826426) (lf 15302197413) (lf 15302197413)) (node (lf 51132727140421) (lf 5903651740395191353366) (lf 51132727140421) (lf 51132727140421)) (lf 15906513073) (lf 138547525812268))) (node (node (node (lf 1646737) (lf 981871586225586206) (lf 1646737) (lf 1646737)) (node (lf 11879702697) (lf 1022421578413490188) (lf 11879702697) (lf 11879702697)) (node (lf 1108003719927611542) (lf 1153024870511509552) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956185273)) (node (node (lf 7674638256168252850316) (lf 1116994970222805036) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 1022435873675477028) (lf 16980091067) (lf 16980091067)) (lf 6241853473) (lf 3211543)) (node (node (lf 34636696870927) (lf 1135009369000722484) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393151171) (lf 140754334449752) (lf 118211393151171) (lf 118211393151171)) (lf 1941675) (lf 3391851)) (node (node (lf 3288670245) (lf 9298122895628379537484) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1153024868766679062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974899) (lf 138547525812276))) (node (node (node (lf 13624369291) (lf 7896125284738862252062) (lf 13624369291) (lf 13624369291)) (node (lf 12819308711) (lf 1022425976594284558) (lf 12819308711) (lf 12819308711)) (node (lf 121510733373595) (lf 8560145037491505184828) (lf 121510733373595) (lf 121510733373595)) (lf 2072701)) (node (node (lf 50031738740763) (lf 1035947767908483116) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866527) (lf 1022425978875985968) (lf 140200551866527) (lf 140200551866527)) (lf 107598678076771388835266596) (lf 3522861)) (node (node (lf 105014031999119) (lf 1026940568519524404) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047028805) (lf 1153042460281896972) (lf 7047028805) (lf 7047028805)) (lf 8389500973) (lf 3375485)) (node (node (lf 8560118009301034123428) (lf 8486484171881704013902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416656526) (lf 6493992592248802672672) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1859795) (lf 981897977524863054)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135033558995271782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 9372081014206750490710) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 7231979448788838760480) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 113811198697611) (lf 9150566932148176764958) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639529) (lf 1022420479841370138) (lf 8120639529) (lf 8120639529)) (lf 16980353229) (lf 17249067257)) (node (node (lf 1810587) (lf 9150422825756193669166) (lf 1810587) (lf 1810587)) (node (lf 1597507) (lf 1022435875286089788) (lf 1597507) (lf 1597507)) (lf 66527500738633) (lf 3522881)) (node (node (lf 1351717) (lf 9371864826031473524794) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 7010555459613533536270) (lf 13758980291) (lf 13758980291)) (lf 16040911055) (lf 1116979578067157022))) (node (node (node (lf 1237127) (lf 1144001175226777630) (lf 1237127) (lf 1237127)) (node (lf 131404458762415) (lf 9372081032898448162936) (lf 131404458762415) (lf 131404458762415)) (node (lf 5973401623) (lf 1153024869706203172) (lf 5973401623) (lf 5973401623)) (lf 13872496543863466164280)) (node (node (lf 5436088337) (lf 1135002771930857516) (lf 5436088337) (lf 5436088337)) (node (lf 9224227823600260169882) (lf 1022438072430329888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8523571231) (lf 3195149)) (node (node (lf 18144022454287) (lf 9150566940944269787182) (lf 18144022454287) (lf 18144022454287)) (node (lf 15369576645) (lf 1022438074980466758) (lf 15369576645) (lf 15369576645)) (lf 909421) (lf 3277145)) (node (node (lf 10847144907794660253702) (lf 9298194943326812946490) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59929625468941) (lf 6125039690877872898070) (lf 59929625468941) (lf 59929625468941)) (lf 17248690353) (lf 963865986829303854))) (node (node (node (lf 1006739467) (lf 1134993975837884446) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 1022435872064864268) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 1153035865627951152) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 9445854497302812360888)) (node (node (lf 10256777027746147745798) (lf 981896874993221676) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228341791) (lf 1022413883576811558) (lf 4228341791) (lf 4228341791)) (lf 1859683) (lf 3162395)) (node (node (lf 2080563215) (lf 981896874993221684) (lf 2080563215) (lf 2080563215)) (node (lf 7896134315035445444742) (lf 140754334482524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958059) (lf 3482023)) (node (node (lf 7046832169) (lf 9371927886321861476428) (lf 7046832169) (lf 7046832169)) (node (lf 5436465223) (lf 6493974574551758274586) (lf 5436465223) (lf 5436465223)) (lf 2023669) (lf 927843786880041018))) (node (node (node (lf 9887797105876965343236) (lf 9371864810638310735902) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16577405079) (lf 1044959917650018318) (lf 16577405079) (lf 16577405079)) (node (lf 9224362949183415074970) (lf 7969930291925018607676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14020088513050138345532)) (node (node (lf 10404369013426501148682) (lf 1035953265466703916) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 140200551768223) (lf 1044959919931719728) (lf 140200551768223) (lf 140200551768223)) (lf 9003056068993060733092) (lf 3309873)) (node (node (lf 855771900802154638) (lf 1144034160575987764) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490512069) (lf 6936651389728249266190) (lf 13490512069) (lf 13490512069)) (lf 1941709) (lf 3473789)) (node (node (lf 3959808043) (lf 9371972923417646891086) (lf 3959808043) (lf 3959808043)) (node (lf 44535523156041) (lf 6789194540624220913696) (lf 44535523156041) (lf 44535523156041)) (lf 2007157) (lf 981902375571374166)))) (node (node (node (node (lf 1597579) (lf 1144052852877934716) (lf 1597579) (lf 1597579)) (node (lf 34637904994319) (lf 9371972930014716657754) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728709) (lf 8560145022098342395936) (lf 1728709) (lf 1728709)) (lf 16712130791)) (node (node (lf 7600842263877932630150) (lf 9150611968144450551838) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16644513960) (lf 1022408385615937568) (lf 16644513960) (lf 16644513960)) (lf 745503) (lf 3260675)) (node (node (lf 1548449) (lf 7896125293534955274286) (lf 1548449) (lf 1548449)) (node (lf 13624729795) (lf 140752723607612) (lf 13624729795) (lf 13624729795)) (lf 15638257893) (lf 3227973)) (node (node (lf 55528894341157) (lf 8043744288718243676218) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698537163) (lf 8117423154432903200782) (lf 14698537163) (lf 14698537163)) (lf 16040714415) (lf 9060122668))) (node (node (node (lf 335889) (lf 7895990176750040891422) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 1022399588180606988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 6936804530807277813808) (lf 119311441649815) (lf 119311441649815)) (lf 141303956299993)) (node (node (lf 11879456911) (lf 119852807651372) (lf 11879456911) (lf 11879456911)) (node (lf 8389107771) (lf 1022408385884373028) (lf 8389107771) (lf 8389107771)) (lf 8523472927) (lf 3326221)) (node (node (lf 34636831121431) (lf 9371972905825460846638) (lf 34636831121431) (lf 34636831121431)) (node (lf 56630687948871) (lf 1022435876628267088) (lf 56630687948871) (lf 56630687948871)) (lf 909355) (lf 3375461)) (node (node (lf 15503515811) (lf 8486430127586663841868) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301381) (lf 7305631311597431685142) (lf 121510062301381) (lf 121510062301381)) (lf 1153052362329948336) (lf 1144009971924451374))) (node (node (node (lf 9597722763) (lf 7896044219945569435678) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 140754333827084) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885001) (lf 1153049059767681072) (lf 16711885001) (lf 16711885001)) (lf 1024123)) (node (node (lf 117658348609670) (lf 1144026463994478636) (lf 117658348609670) (lf 117658348609670)) (node (lf 8523341855) (lf 1022425978204897318) (lf 8523341855) (lf 8523341855)) (lf 1892579) (lf 3195173)) (node (node (lf 88521357615247) (lf 1144026463994478644) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486466157489704943750) (lf 6051252709085342334988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056363) (lf 3252619)) (node (node (lf 12416524455) (lf 9298194953222417596492) (lf 12416524455) (lf 12416524455)) (node (lf 5302181903) (lf 8560009910810986151962) (lf 5302181903) (lf 5302181903)) (lf 2007219) (lf 1116994971229945914))) (node (node (node (lf 13758505101) (lf 8486430102297896402974) (lf 13758505101) (lf 13758505101)) (node (lf 16577454231) (lf 1022405086409916438) (lf 16577454231) (lf 16577454231)) (node (lf 8389369947) (lf 1153040264479834172) (lf 8389369947) (lf 8389369947)) (lf 9445872513900345131228)) (node (node (lf 12550627467) (lf 1144040757645852716) (lf 12550627467) (lf 12550627467)) (node (lf 4228358177) (lf 1022424879901212728) (lf 4228358177) (lf 4228358177)) (lf 128108608413863) (lf 3473717)) (node (node (lf 270367) (lf 1117019159478976564) (lf 270367) (lf 270367)) (node (lf 14027399365) (lf 5903651735997144842254) (lf 14027399365) (lf 14027399365)) (lf 1957999) (lf 3408255)) (node (node (lf 12550758563) (lf 8412697199984778100822) (lf 12550758563) (lf 12550758563)) (node (lf 114912858316945) (lf 1153018272367902752) (lf 114912858316945) (lf 114912858316945)) (lf 8389566565) (lf 1144031962157006934))))) (node (node (node (node (node (lf 155653) (lf 1035953267681312868) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 9150611998930776129622) (lf 33538393350157) (lf 33538393350157)) (node (lf 941365585509941392) (lf 7010609512704666730528) (lf 941365585509941392) (lf 941365585509941392)) (lf 2040053)) (node (node (lf 81605370723237347941498886) (lf 8412679154799943008286) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107986675349635222) (lf 1022435872735952918) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810651) (lf 1153035867104346182) (lf 1810651) (lf 1810651)) (lf 8523735103)) (node (node (lf 981886983952621706) (lf 1116988373152989230) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094107681) (lf 140752723574840) (lf 4094107681) (lf 4094107681)) (lf 9076843046387410583718) (lf 3440955)) (node (node (lf 2617548835) (lf 7600977394952135344186) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 6936696425724523053070) (lf 15638143177) (lf 15638143177)) (lf 8523735087) (lf 783713205641134110))) (node (node (node (lf 565253) (lf 927828389891768350) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169870) (lf 9372063002007264231514) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2007257) (lf 8117540257918819696672) (lf 2007257) (lf 2007257)) (lf 2089207)) (node (node (lf 2214731791) (lf 9371981904228622581790) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124558541550600218) (lf 1130506871300915232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 647199) (lf 3178761)) (node (node (lf 1548429) (lf 8043744282121173909550) (lf 1548429) (lf 1548429)) (node (lf 11953832472922519257092) (lf 1022431477776384068) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16712016101) (lf 3293511)) (node (node (lf 125355601207458) (lf 8486484160886587736122) (lf 125355601207458) (lf 125355601207458)) (node (lf 1679437) (lf 1153040261392826382) (lf 1679437) (lf 1679437)) (lf 15906709713) (lf 125353386082348))) (node (node (node (lf 1384583) (lf 837756396002246686) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 1022413881831981068) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068054) (lf 7674692308155511570480) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141303956283577)) (node (node (lf 11879587985) (lf 963872580610506796) (lf 11879587985) (lf 11879587985)) (node (lf 8389107765) (lf 1022424878559035428) (lf 8389107765) (lf 8389107765)) (lf 729121) (lf 3293455)) (node (node (lf 17044242358287) (lf 981886979388424244) (lf 17044242358287) (lf 17044242358287)) (node (lf 127007083520195) (lf 1022438076188426328) (lf 127007083520195) (lf 127007083520195)) (lf 1941731) (lf 3228009)) (node (node (lf 3288670247) (lf 8412679180088710447180) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1153018271696814102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 958515) (lf 119855827861556))) (node (node (node (lf 11476787339) (lf 9297996769550045495326) (lf 11476787339) (lf 11476787339)) (node (lf 12819308723) (lf 1022413881966198798) (lf 12819308723) (lf 12819308723)) (node (lf 104576584816600607743361050) (lf 8560280143281303289912) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2089211)) (node (node (lf 5972959257) (lf 1117010363385823276) (lf 5972959257) (lf 5972959257)) (node (lf 12819325087) (lf 1022418282294476848) (lf 12819325087) (lf 12819325087)) (lf 57731139018789) (lf 3375405)) (node (node (lf 87421577519247) (lf 1035945568885194804) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047028807) (lf 1153018271025725452) (lf 7047028807) (lf 7047028807)) (lf 7315693645) (lf 3539321)) (node (node (lf 12416589993) (lf 8043744299713359953998) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416656582) (lf 1153024869035114522) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2056419) (lf 1135019264605519879)))) (node (node (node (node (lf 548875) (lf 1144039658134208519) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651596) (lf 9371981935014948159574) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728707) (lf 8117414157129253093408) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 113810124972175) (lf 9371909846634584522782) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639449) (lf 1022405086678351898) (lf 3825639449) (lf 3825639449)) (node (lf 16980353229) (lf 1153042465382170712) (lf 16980353229) (lf 16980353229)) (lf 1153061709118619838)) (node (node (lf 14832378011) (lf 7896044228741662457902) (lf 14832378011) (lf 14832378011)) (node (lf 1441185969646010400) (lf 1022425979681292348) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 57731273498697) (lf 3375425)) (node (node (lf 11476967587) (lf 8486421110491804434490) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 1153009475066789902) (lf 6107537483) (lf 6107537483)) (lf 1958095) (lf 963857190736281630))) (node (node (node (lf 319495) (lf 1035914782559272990) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 9372081021903331885156) (lf 105015240155303) (lf 105015240155303)) (node (lf 1098999269854691524) (lf 8117396144929766834212) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2039929)) (node (node (lf 3288473613) (lf 95661001654316) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150620029082) (lf 1022425977802244128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6107619359) (lf 3293449)) (node (node (lf 990895282853200012) (lf 9371909855430677545006) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13758931139) (lf 140752723673156) (lf 13758931139) (lf 13758931139)) (lf 16712016073) (lf 3457359)) (node (node (lf 1368103) (lf 9298185936127558189114) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 6936669408524805292054) (lf 44535388872717) (lf 44535388872717)) (lf 17248886993) (lf 139647037456428))) (node (node (node (lf 1646761) (lf 1026907583170379806) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 1022424876948422668) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 1153025970023153712) (lf 1777753) (lf 1777753)) (lf 141303956054201)) (node (node (lf 1812127763) (lf 1135009369000722476) (lf 1812127763) (lf 1812127763)) (node (lf 16912982202) (lf 1022438072698765348) (lf 16912982202) (lf 16912982202)) (lf 6241787937) (lf 3227927)) (node (node (lf 2080595983) (lf 1144016568389681204) (lf 2080595983) (lf 2080595983)) (node (lf 127007486173379) (lf 1044959922884509788) (lf 127007486173379) (lf 127007486173379)) (lf 1958115) (lf 3457387)) (node (node (lf 3825541157) (lf 9371909871923351961676) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 8117423158830949711894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 811059) (lf 139646432870407))) (node (node (node (lf 7453250302387237781643) (lf 8043699237328807100446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819308695) (lf 1022431474152505358) (lf 12819308695) (lf 12819308695)) (node (lf 1126020867820241098) (lf 1153025970828460092) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 14020088513050675347548)) (node (node (lf 10404224882845061103626) (lf 1117012562409111596) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819226783) (lf 1022431476434206768) (lf 12819226783) (lf 12819226783)) (lf 9003074085041039229124) (lf 3408175)) (node (node (lf 7010483411371519295630) (lf 1035947767908483124) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5973352521) (lf 5682272792713718054926) (lf 5973352521) (lf 5973352521)) (lf 7315497005) (lf 3391869)) (node (node (lf 1400875) (lf 9150566958536455831630) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 6936714450018637217824) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1859763) (lf 1117005966346223694)))) (node (node (node (node (lf 1138823) (lf 1144040758250029158) (lf 1138823) (lf 1138823)) (node (lf 26941189349391) (lf 8486529214475047567450) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564352197) (lf 7674701306558673305632) (lf 14564352197) (lf 14564352197)) (lf 8523800679)) (node (node (lf 113811198828687) (lf 9298140884738121613342) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639513) (lf 1022424877887946778) (lf 8120639513) (lf 8120639513)) (lf 745559) (lf 17249050873)) (node (node (lf 12684845197) (lf 9297996778346138517550) (lf 12684845197) (lf 12684845197)) (node (lf 4765294659) (lf 1022438074309378108) (lf 4765294659) (lf 4765294659)) (lf 13282128667113555558440) (lf 3547567)) (node (node (lf 29140078338083) (lf 8043708259921224646714) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698520779) (lf 1153018271159943182) (lf 14698520779) (lf 14698520779)) (lf 16040911023) (lf 1134993976576671774))) (node (node (node (lf 1368199) (lf 783713200071098398) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 124805308178464) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 8560280132286187012132) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466033208)) (node (node (lf 5436219409) (lf 1144009971319816236) (lf 5436219409) (lf 5436219409)) (node (lf 1548349) (lf 1044959918857977888) (lf 1548349) (lf 1548349)) (lf 8523538511) (lf 3244301)) (node (node (lf 34636831121435) (lf 9298140893534214635566) (lf 34636831121435) (lf 34636831121435)) (node (lf 15369609413) (lf 1044959921408114758) (lf 15369609413) (lf 15369609413)) (lf 892971) (lf 3359067)) (node (node (lf 11745435815) (lf 9371981919621785370682) (lf 11745435815) (lf 11745435815)) (node (lf 100344827939109294114947140) (lf 6493974572352735019030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1153052362330144976) (lf 1035923580867362862))) (node (node (node (lf 1812045835) (lf 1144001175226843166) (lf 1812045835) (lf 1812045835)) (node (lf 1532083) (lf 1022438071088152588) (lf 1532083) (lf 1532083)) (node (lf 14564384969) (lf 1153040263674527792) (lf 14564384969) (lf 14564384969)) (lf 9445854497302812229816)) (node (node (lf 10256777031044749778950) (lf 1026932871938015276) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8523341883) (lf 1022420480646676518) (lf 8523341883) (lf 8523341883)) (lf 827491) (lf 3195163)) (node (node (lf 4228112407) (lf 1026932871938015284) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 140753059471464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859787) (lf 3391859)) (node (node (lf 7046897705) (lf 9150611993433217990732) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 6789122479731647971354) (lf 44535523106831) (lf 44535523106831)) (lf 2056437) (lf 981886982408585274))) (node (node (node (lf 9887797121270128132100) (lf 7896134291938117009438) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819259543) (lf 140752723230734) (lf 12819259543) (lf 12819259543)) (node (lf 1126020317460381850) (lf 8117504244514963456060) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 114852565098911132447113276)) (node (node (lf 10671579275) (lf 1117018059967332396) (lf 10671579275) (lf 10671579275)) (node (lf 1144019321196232862) (lf 140752723509296) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9003074083391570215076) (lf 3375413)) (node (node (lf 855771350710796430) (lf 1117018059967332404) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14027399367) (lf 7305586271203111387150) (lf 14027399367) (lf 14027399367)) (lf 16980484325) (lf 3539325)) (node (node (lf 11745452195) (lf 9371981930616901648462) (lf 11745452195) (lf 11745452195)) (node (lf 5436465229) (lf 6936768493214165762080) (lf 5436465229) (lf 5436465229)) (lf 8389599349) (lf 1026938371845161046)))) (node (node (node (node (lf 1597603) (lf 783713199668428830) (lf 1597603) (lf 1597603)) (node (lf 34637770743823) (lf 9150621008329054142554) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832836805) (lf 1153025968949411872) (lf 14832836805) (lf 14832836805)) (lf 16712130775)) (node (node (lf 7600842271574581174406) (lf 9298185920734395400222) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1531963) (lf 1022413883174158368) (lf 1531963) (lf 1531963)) (lf 712783) (lf 3416479)) (node (node (lf 1810593) (lf 8043699246124900122670) (lf 1810593) (lf 1810593)) (node (lf 14161600707) (lf 140754334220348) (lf 14161600707) (lf 14161600707)) (lf 136904835916005) (lf 3342661)) (node (node (lf 88253503491431971867082756) (lf 8486466146488078221370) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893197963) (lf 1153025967741452302) (lf 13893197963) (lf 13893197963)) (lf 16040927441) (lf 102263641554988))) (node (node (node (lf 598033) (lf 8486285987109820284958) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 1022401787203895308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118211661586583) (lf 7010591507102250238000) (lf 118211661586583) (lf 118211661586583)) (lf 141303956299961)) (node (node (lf 14026940559) (lf 125351036878892) (lf 14026940559) (lf 14026940559)) (node (lf 33539064504365) (lf 1022413883442593828) (lf 33539064504365) (lf 33539064504365)) (lf 761945) (lf 3162383)) (node (node (lf 2214846487) (lf 9371981913024715604014) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1022438075651555408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811051) (lf 3391845)) (node (node (lf 15503581351) (lf 9150512914241415659596) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 8117288050842128351254) (lf 114912724033677) (lf 114912724033677)) (lf 1153052362061512880) (lf 102263641554996))) (node (node (node (lf 10403029131) (lf 8043618172535514284062) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337380) (lf 1022399588314824718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136354006221000) (lf 7010609525898806263864) (lf 136354006221000) (lf 136354006221000)) (lf 1040507)) (node (node (lf 2214797335) (lf 1026933971449659436) (lf 2214797335) (lf 2214797335)) (node (lf 34638576082975) (lf 1022435873809694758) (lf 34638576082975) (lf 34638576082975)) (lf 1859779) (lf 3227941)) (node (node (lf 105014166282395) (lf 981897974504865844) (lf 105014166282395) (lf 105014166282395)) (node (lf 1646665) (lf 6493974566855176880140) (lf 1646665) (lf 1646665)) (lf 1663147) (lf 3375481)) (node (node (lf 15637749927) (lf 9371981929517390020684) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 1153009475872096282) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2056439) (lf 1135009369739460666))) (node (node (node (lf 112159850864778) (lf 9150512888952648220702) (lf 112159850864778) (lf 112159850864778)) (node (lf 16577257623) (lf 1022407285433204758) (lf 16577257623) (lf 16577257623)) (node (lf 68725718605901) (lf 1153042463503122492) (lf 68725718605901) (lf 68725718605901)) (lf 9445872513900345131196)) (node (node (lf 14698111115) (lf 1144050653250650156) (lf 14698111115) (lf 14698111115)) (node (lf 4228325425) (lf 1022431476971077688) (lf 4228325425) (lf 4228325425)) (lf 131407143297191) (lf 3522869)) (node (node (lf 270361) (lf 1144040757645852724) (lf 270361) (lf 270361)) (node (lf 14564270277) (lf 7305604285601620901902) (lf 14564270277) (lf 14564270277)) (lf 8523735143) (lf 3441023)) (node (node (lf 12550758539) (lf 8486484176279750525014) (lf 12550758539) (lf 12550758539)) (node (lf 14027448521) (lf 6936804522011184791584) (lf 14027448521) (lf 14027448521)) (lf 8389566517) (lf 1035947770123173978))))) (node (node (node (node (node (lf 90119) (lf 1117018059967332359) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 9371972927815693402198) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 7305757417884556427296) (lf 1728595) (lf 1728595)) (lf 16980549861)) (node (node (lf 81605370723245044522893318) (lf 8486466131094915432478) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1107989974287171734) (lf 1022438071759241238) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 139103053766861) (lf 8117540284307098763344) (lf 139103053766861) (lf 139103053766861)) (lf 14093884496544902529086)) (node (node (lf 1319067) (lf 1144009971319865390) (lf 1319067) (lf 1319067)) (node (lf 4094042145) (lf 140754334187576) (lf 4094042145) (lf 4094042145)) (lf 9076870067985174806694) (lf 3473723)) (node (node (lf 2886000675) (lf 7896125300132025040954) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443769540) (lf 7305631307199385174030) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449731119) (lf 86870478716958))) (node (node (node (lf 1105927) (lf 963857187447603230) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 9372081016405773746266) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1810629) (lf 1153040262600785952) (lf 1810629) (lf 1810629)) (lf 16577781975)) (node (node (lf 3288473615) (lf 9298275992726942973982) (lf 3288473615) (lf 3288473615)) (node (lf 94905178115550791936065562) (lf 1022421579755667488) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1040415) (lf 3211529)) (node (node (lf 1810573) (lf 8486466139891008454702) (lf 1810573) (lf 1810573)) (node (lf 97926681079912863791333380) (lf 1022435875822960708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241481) (lf 3342663)) (node (node (lf 125355601207458) (lf 9150566947541339553850) (lf 125355601207458) (lf 125355601207458)) (node (lf 42336231399437) (lf 1153042460416114702) (lf 42336231399437) (lf 42336231399437)) (lf 17248919761) (lf 126452897726508))) (node (node (node (lf 1646727) (lf 927828389891833886) (lf 1646727) (lf 1646727)) (node (lf 3288719405) (lf 1022418279878557708) (lf 3288719405) (lf 3288719405)) (node (lf 9076770979996205891734) (lf 7969840213335401267248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641238713)) (node (node (lf 14027071633) (lf 981886979388424236) (lf 14027071633) (lf 14027071633)) (node (lf 8389107757) (lf 1022425978070679588) (lf 8389107757) (lf 8389107757)) (lf 663585) (lf 3326223)) (node (node (lf 34636696870935) (lf 1026922976333217844) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 1044959922616074328) (lf 118211393167559) (lf 118211393167559)) (lf 2056429) (lf 3309929)) (node (node (lf 3825541159) (lf 8486466156383682871372) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1153022669743390742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974947) (lf 126452897726516))) (node (node (node (lf 13624270987) (lf 9371783745845017919518) (lf 13624270987) (lf 13624270987)) (node (lf 12416606375) (lf 1022418280012775438) (lf 12416606375) (lf 12416606375)) (node (lf 121510733439179) (lf 7231979464182001549372) (lf 121510733439179) (lf 121510733439179)) (lf 2056411)) (node (node (lf 5973155865) (lf 1144031961552699436) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 1022420481317765168) (lf 17114325179) (lf 17114325179)) (lf 107598678076773038304280644) (lf 3440941)) (node (node (lf 105014032031895) (lf 1117010363385823284) (lf 105014032031895) (lf 105014032031895)) (node (lf 5436416069) (lf 7010609501709550452748) (lf 5436416069) (lf 5436416069)) (lf 7315693613) (lf 3187075)) (node (node (lf 15637815465) (lf 9150548944137946316878) (lf 15637815465) (lf 15637815465)) (node (lf 936862535504150670) (lf 1153025968546758682) (lf 936862535504150670) (lf 936862535504150670)) (lf 2056403) (lf 1135019265344110668)))) (node (node (node (node (lf 286739) (lf 1144039658738401380) (lf 286739) (lf 286739)) (node (lf 90673421238057828838834188) (lf 9298276023513268551766) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698602707) (lf 8560136014899087638560) (lf 14698602707) (lf 14698602707)) (lf 8523817079)) (node (node (lf 96217938911371) (lf 8412697169198452523038) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639541) (lf 1022413882771505178) (lf 8120639541) (lf 8120639541)) (lf 1810637) (lf 1148555360443678910)) (node (node (lf 1269901) (lf 8043618181331607306286) (lf 1269901) (lf 1269901)) (node (lf 1441185969645944864) (lf 1130512370738184252) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 66527500755017) (lf 3408193)) (node (node (lf 12013838499) (lf 9150503897146556252218) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 1153011674090078222) (lf 6107553867) (lf 6107553867)) (lf 1958063) (lf 981871589245796382))) (node (node (node (lf 581639) (lf 1116979577059901470) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 9372063008604333998182) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 7010609514903689986084) (lf 1761367) (lf 1761367)) (lf 66527500640313)) (node (node (lf 5435957261) (lf 981880382318559276) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150619963546) (lf 1022431475360464928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8523571279) (lf 3326217)) (node (node (lf 1302559) (lf 8412697177994545545262) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 1022431477910601798) (lf 15369543875) (lf 15369543875)) (lf 16712016041) (lf 3342673)) (node (node (lf 10846892702916925472774) (lf 9371972912422530613306) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132727140365) (lf 7305604289999667413014) (lf 51132727140365) (lf 51132727140365)) (lf 17248886961) (lf 95666571739182))) (node (node (node (lf 109962438246534) (lf 1035914782559338526) (lf 109962438246534) (lf 109962438246534)) (node (lf 97318457376912) (lf 1022425976460066828) (lf 97318457376912) (lf 97318457376912)) (node (lf 8120901719) (lf 1153029268558086192) (lf 8120901719) (lf 8120901719)) (lf 136904835801273)) (node (node (lf 10256524826167014998022) (lf 1144016568389681196) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 1044959919126413348) (lf 1564735) (lf 1564735)) (lf 5973352481) (lf 3277079)) (node (node (lf 4228112411) (lf 927853678659469364) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 140752253116508) (lf 127008023044291) (lf 127008023044291)) (lf 2056431) (lf 3506539)) (node (node (lf 7046766629) (lf 8486484170782192386124) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 1153042460952985622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 679987) (lf 139647037456436))) (node (node (node (lf 1155085) (lf 9150503881753393463326) (lf 1155085) (lf 1155085)) (node (lf 16577454265) (lf 1022435872199081998) (lf 16577454265) (lf 16577454265)) (node (lf 1126020867820241050) (lf 1153029269363392572) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 14020088513050675347516)) (node (node (lf 10404368998033136959498) (lf 1135026961187029036) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325167) (lf 1022435874480783408) (lf 17114325167) (lf 17114325167)) (lf 9003074085041039229092) (lf 3457327)) (node (node (lf 720663361889681550) (lf 1117012562409111604) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7047094345) (lf 5903633721598635327502) (lf 7047094345) (lf 7047094345)) (lf 1941733) (lf 3416479)) (node (node (lf 3154485291) (lf 9298140911126400680014) (lf 3154485291) (lf 3154485291)) (node (lf 1071970524325265550) (lf 6494001599448057430048) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1728691) (lf 1135020364855738446)))) (node (node (node (node (lf 1335431) (lf 1144050653250650119) (lf 1335431) (lf 1335431)) (node (lf 34637904994343) (lf 9150612001129799385178) (lf 34637904994343) (lf 34637904994343)) (node (lf 1777875) (lf 7969849211738563002400) (lf 1777875) (lf 1777875)) (lf 8523800663)) (node (node (lf 6420178585566483398790) (lf 9371927861033094037534) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11511308765289616048152) (lf 1022438072027676698) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 745551) (lf 141304291885304)) (node (node (lf 14832607387) (lf 9371783754641110941742) (lf 14832607387) (lf 14832607387)) (node (lf 13356277955) (lf 1044959920737026108) (lf 13356277955) (lf 13356277955)) (lf 13282196222757367775272) (lf 3178821)) (node (node (lf 29140078370853) (lf 8486430117691059191866) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 1153022669206519822) (lf 13758980235) (lf 13758980235)) (lf 17114718415) (lf 1144001175226662919))) (node (node (node (lf 1630343) (lf 6862972508620426952734) (lf 1630343) (lf 1630343)) (node (lf 105015105872015) (lf 127558583541864) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839052823) (lf 1153018272770555942) (lf 5839052823) (lf 5839052823)) (lf 13872496543862660726840)) (node (node (lf 9731956877) (lf 102258474123308) (lf 9731956877) (lf 9731956877)) (node (lf 4094124085) (lf 140752723378208) (lf 4094124085) (lf 4094124085)) (lf 5839118367) (lf 3260685)) (node (node (lf 2214846491) (lf 9371927869829187059758) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878649893058) (lf 140752723689542) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 909411) (lf 3318163)) (node (node (lf 15503532199) (lf 9372062984415078187066) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114947084) (lf 6936696430122569564182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153052362330144944) (lf 1116988373152940039))) (node (node (node (lf 5033271307) (lf 7527109338470707314718) (lf 5033271307) (lf 5033271307)) (node (lf 1466531) (lf 1044959917515800588) (lf 1466531) (lf 1466531)) (node (lf 16711885015) (lf 8560280138883256778800) (lf 16711885015) (lf 16711885015)) (lf 9187586568371679461560)) (node (node (lf 10256777031044682629126) (lf 1117004865827602476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228243487) (lf 1130506871703568422) (lf 4228243487) (lf 4228243487)) (lf 843875) (lf 3244315)) (node (node (lf 4228112399) (lf 1117004865827602484) (lf 4228112399) (lf 4228112399)) (node (lf 8486466154191170060422) (lf 140754334580840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1859755) (lf 3424627)) (node (node (lf 11342766245) (lf 9298185946023162839116) (lf 11342766245) (lf 11342766245)) (node (lf 5436465167) (lf 6936696432321592819738) (lf 5436465167) (lf 5436465167)) (lf 2007267) (lf 1026922978682372154))) (node (node (node (lf 9887797121270329483268) (lf 8043708244528061857822) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12013854871) (lf 140754333843470) (lf 12013854871) (lf 12013854871)) (node (lf 1810525) (lf 1153035866433257532) (lf 1810525) (lf 1810525)) (lf 141304224653501)) (node (node (lf 12550660251) (lf 1135032458745249836) (lf 12550660251) (lf 12550660251)) (node (lf 4228358201) (lf 140754334122032) (lf 4228358201) (lf 4228358201)) (lf 1892455) (lf 3391797)) (node (node (lf 1318945) (lf 1135032458745249844) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 8117243010447808053262) (lf 14564270279) (lf 14564270279)) (lf 15906676941) (lf 3359103)) (node (node (lf 12550791339) (lf 9372062995410194464846) (lf 12550791339) (lf 12550791339)) (node (lf 12396576851988690042896) (lf 7010555469509138186272) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121131109) (lf 1035945571099918422)))) (node (node (node (node (lf 106663500660870) (lf 86864908615710) (lf 106663500660870) (lf 106663500660870)) (node (lf 34637770711055) (lf 9298194960918998990938) (lf 34637770711055) (lf 34637770711055)) (node (lf 1810649) (lf 7969930276531855818784) (lf 1810649) (lf 1810649)) (lf 2040055)) (node (node (lf 7600842271574514024582) (lf 9371972897029367824414) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638710399003) (lf 1130500274231050272) (lf 34638710399003) (lf 34638710399003)) (lf 1040471) (lf 3514795)) (node (node (lf 12684894349) (lf 9298077843139431333934) (lf 12684894349) (lf 12684894349)) (node (lf 14161633475) (lf 1022435875420307518) (lf 14161633475) (lf 14161633475)) (lf 16712016103) (lf 3211591)) (node (node (lf 88255274378863047984037892) (lf 9150548933142830039098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504387) (lf 1153029266276384782) (lf 14698504387) (lf 14698504387)) (lf 17248936145) (lf 119852807585797))) (node (node (node (lf 335897) (lf 9150368773764572102686) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 1022405085738827788) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116066455) (lf 1153022671488221232) (lf 135804116066455) (lf 135804116066455)) (lf 136905775456441)) (node (node (lf 10805715085) (lf 136347495333932) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860085) (lf 1022418281489170468) (lf 68723570860085) (lf 68723570860085)) (lf 761937) (lf 3211535)) (node (node (lf 34636831121423) (lf 9372062977818008420398) (lf 34636831121423) (lf 34636831121423)) (node (lf 98531217785703672605851654) (lf 1044959922079203408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 614443) (lf 3424613)) (node (node (lf 8486285992611741450374) (lf 9298086866831360507980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 8560009908611962896406) (lf 121510062301325) (lf 121510062301325)) (lf 1153051262549885104) (lf 112159246352436))) (node (node (node (lf 11476770955) (lf 8412553054010376405022) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950966136882) (lf 1022401787338113038) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 7674692312553558081592) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 3825410071) (lf 1144027563506122796) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705583) (lf 1044959919260631078) (lf 69823216705583) (lf 69823216705583)) (lf 1859747) (lf 3309861)) (node (node (lf 88521357582479) (lf 1117005965339246644) (lf 88521357582479) (lf 88521357582479)) (node (lf 4899528773) (lf 6936696424625011425292) (lf 4899528773) (lf 4899528773)) (lf 9224444023323630321834) (lf 3408249)) (node (node (lf 11879653541) (lf 9298276018015710412876) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 1153018271965249562) (lf 114912858300559) (lf 114912858300559)) (lf 2023651) (lf 963882479503720524))) (node (node (node (lf 1171471) (lf 9298086841542593069086) (lf 1171471) (lf 1171471)) (node (lf 855785096216887446) (lf 1022413882503069718) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8389369933) (lf 8117459209618201296958) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345000124)) (node (node (lf 14698373275) (lf 1144052852273938476) (lf 14698373275) (lf 14698373275)) (node (lf 4228325409) (lf 1022435875017654328) (lf 4228325409) (lf 4228325409)) (lf 135805189808295) (lf 3277113)) (node (node (lf 270353) (lf 1135043453861691444) (lf 270353) (lf 270353)) (node (lf 15638012101) (lf 1153006176531857422) (lf 15638012101) (lf 15638012101)) (lf 7449927759) (lf 3473791)) (node (node (lf 837765199679471754) (lf 9150566962934502342742) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448465) (lf 7010591498306157215776) (lf 14027448465) (lf 14027448465)) (lf 7852564533) (lf 1117012563415990362))))) (node (node (node (node (node (lf 548871) (lf 1117018060974129252) (lf 548871) (lf 548871)) (node (lf 90671650296583557193433100) (lf 9150621006130030886998) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1761491) (lf 7674692299359418548256) (lf 1761491) (lf 1761491)) (lf 2072821)) (node (node (lf 96216999387275) (lf 9150548917749667250206) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989973884518550) (lf 140752723296278) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832853197) (lf 1153040265822011472) (lf 14832853197) (lf 14832853197)) (lf 1153061709118619886)) (node (node (lf 10805797005) (lf 7527109347266800336942) (lf 10805797005) (lf 10805797005)) (node (lf 3825606689) (lf 1022421581634715708) (lf 3825606689) (lf 3825606689)) (lf 1908841) (lf 3522875)) (node (node (lf 3422871587) (lf 8043699252721969889338) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 8117288046444081840142) (lf 1663051) (lf 1663051)) (lf 1958119) (lf 837756401169678366))) (node (node (node (lf 122887) (lf 981871586225520670) (lf 122887) (lf 122887)) (node (lf 105015240155307) (lf 9371981942711529554020) (lf 105015240155307) (lf 105015240155307)) (node (lf 2007261) (lf 1153042461624074272) (lf 2007261) (lf 2007261)) (lf 2023655)) (node (node (lf 5435957263) (lf 9372062969021915398174) (lf 5435957263) (lf 5435957263)) (node (lf 105016045559963) (lf 1130507970812559392) (lf 105016045559963) (lf 105016045559963)) (lf 6107619407) (lf 3227913)) (node (node (lf 1810621) (lf 9150548926545760272430) (lf 1810621) (lf 1810621)) (node (lf 11953940559313576148996) (lf 1022438074846249028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15638241449) (lf 3457357)) (node (node (lf 15302172834) (lf 9298140900131284402234) (lf 15302172834) (lf 15302172834)) (node (lf 51132458688525) (lf 1153049057485979662) (lf 51132458688525) (lf 51132458688525)) (lf 17248919729) (lf 138546786959367))) (node (node (node (lf 1384593) (lf 963857187447668766) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 1022420478901846028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270018969750) (lf 8117414165925346115632) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141303956185305)) (node (node (lf 14027202705) (lf 1026922976333217836) (lf 14027202705) (lf 14027202705)) (node (lf 68723570810925) (lf 1022431475628900388) (lf 68723570810925) (lf 68723570810925)) (lf 6241853521) (lf 3162391)) (node (node (lf 2080595991) (lf 1116994970222805044) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 140752723837016) (lf 127007486189767) (lf 127007486189767)) (lf 1941707) (lf 3359083)) (node (node (lf 7046766631) (lf 9150548943038434689100) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 7010609507207108591638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974931) (lf 136348502523956))) (node (node (node (lf 11476885643) (lf 7600977379558972555294) (lf 11476885643) (lf 11476885643)) (node (lf 12416606359) (lf 1022420479036063758) (lf 12416606359) (lf 12416606359)) (node (lf 121510733439131) (lf 7969849227131725791292) (lf 121510733439131) (lf 121510733439131)) (lf 2056379)) (node (node (lf 1269787) (lf 1026940568519524396) (lf 1269787) (lf 1269787)) (node (lf 105015911243935) (lf 1022424879364341808) (lf 105015911243935) (lf 105015911243935)) (lf 107598678076773038304280612) (lf 3457325)) (node (node (lf 105014032031887) (lf 1144031961552699444) (lf 105014032031887) (lf 105014032031887)) (node (lf 5973286981) (lf 1153024868095590412) (lf 5973286981) (lf 5973286981)) (lf 8389501005) (lf 3219847)) (node (node (lf 15637881001) (lf 9371909873022863589454) (lf 15637881001) (lf 15637881001)) (node (lf 8781587041621250719886) (lf 1153042461221421082) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056371) (lf 963883579015348302)))) (node (node (node (node (lf 548883) (lf 1117019160485757030) (lf 548883) (lf 548883)) (node (lf 90673421238059478307602444) (lf 9372062999808240975958) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134467) (lf 1153024869437767712) (lf 14430134467) (lf 14430134467)) (lf 8121147495)) (node (node (lf 113810124955787) (lf 8486484145493424947230) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524279119897) (lf 1022418280818081818) (lf 66524279119897) (lf 66524279119897)) (lf 2072797) (lf 17249067261)) (node (node (lf 1548443) (lf 8486340039101441851438) (lf 1548443) (lf 1548443)) (node (lf 1441184869865881632) (lf 1022431477239513148) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 66527500754985) (lf 3473729)) (node (node (lf 8338730055520019054755) (lf 9298077849736501100602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 1153012773601722382) (lf 13893214411) (lf 13893214411)) (lf 17114718439) (lf 1035914784774340638))) (node (node (node (lf 1171591) (lf 1134993975837818910) (lf 1171591) (lf 1171591)) (node (lf 105015240155279) (lf 9372081023002843512934) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973401671) (lf 7674692301558441803812) (lf 5973401671) (lf 5973401671)) (lf 13872496543863466164312)) (node (node (lf 3288604689) (lf 1026916379263352876) (lf 3288604689) (lf 3288604689)) (node (lf 9224218816401005428890) (lf 1022435873407041568) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6107553823) (lf 3178765)) (node (node (lf 18144022454295) (lf 8486484154289517969454) (lf 18144022454295) (lf 18144022454295)) (node (lf 13758963909) (lf 1022435875957178438) (lf 13758963909) (lf 13758963909)) (lf 9150634525732254580904) (lf 3178841)) (node (node (lf 10847144904496058220550) (lf 9150620990736868098106) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132458639373) (lf 1153006177068728342) (lf 51132458639373) (lf 51132458639373)) (lf 15638077617) (lf 837765197262700590))) (node (node (node (lf 1138699) (lf 1116979577059967006) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1022431474018287628) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 1153030368069730352) (lf 8120901705) (lf 8120901705)) (lf 9445854497302812360920)) (node (node (lf 84023517438318590189256710) (lf 963882476215304236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341807) (lf 140752723410980) (lf 4228341807) (lf 4228341807)) (lf 1585317652275527712) (lf 3326231)) (node (node (lf 34636696838159) (lf 963882476215304244) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023109831) (lf 140752723869788) (lf 127008023109831) (lf 127008023109831)) (lf 1958091) (lf 3285391)) (node (node (lf 3825606697) (lf 9150566957436944203852) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 6125039693076896153626) (lf 1695823) (lf 1695823)) (lf 111830139851395718072385586) (lf 918836587625283642))) (node (node (node (lf 9887652990688889487364) (lf 9298077834343338311710) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416508055) (lf 1022438071222370318) (lf 12416508055) (lf 12416508055)) (node (lf 1126020867820175514) (lf 1153030368875036732) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 14020088513050675216444)) (node (node (lf 10404369013426501148690) (lf 1144034160575987756) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 17114325151) (lf 1022438073504071728) (lf 17114325151) (lf 17114325151)) (lf 8707908163813707907236) (lf 3244337)) (node (node (lf 855771900802187406) (lf 1135026961187029044) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7047159881) (lf 6493929531958414721038) (lf 7047159881) (lf 7047159881)) (lf 2072813) (lf 3441021)) (node (node (lf 3959791659) (lf 9371927887421373104206) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 6936723457217891975200) (lf 1712209) (lf 1712209)) (lf 9224480056518695862450) (lf 1144027564110495822)))) (node (node (node (node (lf 1597575) (lf 1144050653854679160) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 9298185953719744233562) (lf 26941189316623) (lf 26941189316623)) (node (lf 1810643) (lf 8117423164328507850784) (lf 1810643) (lf 1810643)) (lf 17114800375)) (node (node (lf 7600770206283894702214) (lf 8486529181489698734110) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622825) (lf 1022407286104293408) (lf 16711622825) (lf 16711622825)) (lf 1040475) (lf 3162371)) (node (node (lf 1319053) (lf 7600977388355065577518) (lf 1319053) (lf 1319053)) (node (lf 13624713411) (lf 1130531062436134972) (lf 13624713411) (lf 13624713411)) (lf 13282196222757233557544) (lf 3195205)) (node (node (lf 55528894308389) (lf 9371873833230728282170) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893198019) (lf 1153024868229808142) (lf 13893198019) (lf 13893198019)) (lf 17114718383) (lf 1144001175831429150))) (node (node (node (lf 204817) (lf 7600842271570151194654) (lf 204817) (lf 204817)) (node (lf 7010555477762724118670) (lf 1022395190134030348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 1153022670817132582) (lf 119311441748119) (lf 119311441748119)) (lf 13872496542763149099064)) (node (node (lf 10805715087) (lf 112155286732844) (lf 10805715087) (lf 10805715087)) (node (lf 4094124077) (lf 140754333990944) (lf 4094124077) (lf 4094124077)) (lf 8523538463) (lf 3293453)) (node (node (lf 18144022421519) (lf 8486529190285791756334) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 140754334302278) (lf 1630279) (lf 1630279)) (lf 909387) (lf 3408225)) (node (node (lf 11745419427) (lf 9372080998813587701818) (lf 11745419427) (lf 11745419427)) (node (lf 114912724082829) (lf 7010483406417541988374) (lf 114912724082829) (lf 114912724082829)) (lf 1071986469257216176) (lf 1135002772669693998))) (node (node (node (lf 1812062219) (lf 7600896314765679738910) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 140752723214348) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043081) (lf 1153042462697816112) (lf 136903762043081) (lf 136903762043081)) (lf 2056315)) (node (node (lf 14429708439) (lf 1135019264605519916) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 1022424878693253158) (lf 8523341871) (lf 8523341871)) (lf 1876195) (lf 3277083)) (node (node (lf 88521357615255) (lf 1135019264605519924) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486466157489772093574) (lf 1152999579327774732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056395) (lf 3539315)) (node (node (lf 11879653543) (lf 9371972922318135263308) (lf 11879653543) (lf 11879653543)) (node (lf 5302214671) (lf 7305631313796454940698) (lf 5302214671) (lf 5302214671)) (lf 2007251) (lf 1035930177937129530))) (node (node (node (lf 13758472331) (lf 8412643126002923978782) (lf 13758472331) (lf 13758472331)) (node (lf 12819161239) (lf 1022401787874983958) (lf 12819161239) (lf 12819161239)) (node (lf 6241869901) (lf 8117540273311982485564) (lf 6241869901) (lf 6241869901)) (lf 141304224522429)) (node (node (lf 14698143899) (lf 1144039658134208556) (lf 14698143899) (lf 14698143899)) (node (lf 4228358193) (lf 1022420481854636088) (lf 4228358193) (lf 4228358193)) (lf 57731273252903) (lf 3424565)) (node (node (lf 2214846481) (lf 1144039658134208564) (lf 2214846481) (lf 2214846481)) (node (lf 15638012103) (lf 1153003977508569102) (lf 15638012103) (lf 15638012103)) (lf 16980484301) (lf 3383707)) (node (node (lf 11745452171) (lf 9372081009808703979598) (lf 11745452171) (lf 11745452171)) (node (lf 14027448525) (lf 7969786161343779700768) (lf 14027448525) (lf 14027448525)) (lf 8121131061) (lf 1117010364392734806)))) (node (node (node (node (lf 106501) (lf 837756396002181150) (lf 106501) (lf 106501)) (node (lf 91276186993368266130636814) (lf 9371981937213971415130) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16443449541) (lf 8117504229121800667168) (lf 16443449541) (lf 16443449541)) (lf 17114783975)) (node (node (lf 1187857) (lf 9150620975343705309214) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665770) (lf 1022418281220735008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 712735) (lf 3547567)) (node (node (lf 14832377997) (lf 9371864819434403758126) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 1022438074443595838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15638257865) (lf 3227975)) (node (node (lf 88255274414891845003001860) (lf 9371909862027747311674) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504331) (lf 1153030365788028942) (lf 14698504331) (lf 14698504331)) (lf 17248936113) (lf 119852807585799))) (node (node (node (lf 79791760605869320014184452) (lf 9297942726354516951070) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715618958) (lf 1022407284762116108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270019068102) (lf 7010609521500759752752) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 136905775325369)) (node (node (lf 11879456909) (lf 138546787024940) (lf 11879456909) (lf 11879456909)) (node (lf 68723570860077) (lf 1022420480512458788) (lf 68723570860077) (lf 68723570860077)) (lf 761889) (lf 3244303)) (node (node (lf 2214846479) (lf 9372080992216517935150) (lf 2214846479) (lf 2214846479)) (node (lf 98531217821732469624815622) (lf 140752723771472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 109412288176133264657432618) (lf 3457381)) (node (node (lf 1384489) (lf 9371873843126332932172) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1153009475603660822) (lf 130306155323533) (lf 130306155323533)) (lf 974965) (lf 113258757996596))) (node (node (node (lf 13624254603) (lf 8486340030305348829214) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950764785700) (lf 1022405085873045518) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6241869907) (lf 1153024871048380472) (lf 6241869907) (lf 6241869907)) (lf 1007675)) (node (node (lf 5972893719) (lf 1026938369496236076) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705567) (lf 140752723427366) (lf 69823216705567) (lf 69823216705567)) (lf 1876069) (lf 3227943)) (node (node (lf 105014166282391) (lf 1144027563506122804) (lf 105014166282391) (lf 105014166282391)) (node (lf 5436416071) (lf 7010483400919983849484) (lf 5436416071) (lf 5436416071)) (lf 1941613) (lf 3424633)) (node (node (lf 12416524453) (lf 9372062994310682837068) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 1153022670011826202) (lf 114912858267791) (lf 114912858267791)) (lf 2023635) (lf 981896878013235276))) (node (node (node (lf 81604190059559036492267526) (lf 9371873817837565493278) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1107989974287270054) (lf 1022418280549646358) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14832853197) (lf 1153042463637340222) (lf 14832853197) (lf 14832853197)) (lf 9335178535360133824700)) (node (node (lf 102815008776331) (lf 837765192095268910) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228259873) (lf 1022438074040942648) (lf 4228259873) (lf 4228259873)) (lf 9076870068535266394310) (lf 3359035)) (node (node (lf 10805829777) (lf 1144050653250650164) (lf 10805829777) (lf 10805829777)) (node (lf 14564335817) (lf 6125039686479826386958) (lf 14564335817) (lf 14564335817)) (lf 7449927727) (lf 3539327)) (node (node (lf 33538393350181) (lf 9298140915524447191126) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432137) (lf 8117396142730743578656) (lf 14027432137) (lf 14027432137)) (lf 16980582645) (lf 1135026961925505114))))))
set_option maxRecDepth 524288 in
private def p22652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20340264c8d8cce0b2a623c0bb0099310e0f782bf054530be2c6823c92f319842478c9892e7103418d835092ab0364143477786360c5421547758cc6187c2c786888e9b19843038cb08e97030c0c042df85be129c4a342df85be15bc4be474788123232393c1e30abf031c026453f8e261c1a16fc8bd05be1ddc3b482bf0cbe157c6178d0708fa255216fc1ef057e197c2a286ff0e4e25fc29f884f05be0a8c0738caa8a7f14fc4b680f70a8e151462147278e4e15142a086230d0d088e12282228a7f1bfc0f782bf0e4e15142a0853f109e328c6a082cd12fe188c344453f8a7e1d344bf453f83de197c2a4874b059a0b74481853f0b023564049895c8a7f1d1c1668d610abe15242a0838b095a14fc4ae84d50126355a3a5c1ef057e1dd468f868512f2160c2c084a9120634d44ae47278abe151c2a0872712fe196c2538947188e25b42d285710ade15b44aa88bd12fa25cc1c582bf03de11ec25684d3185e25743b887690ea21ddc3a586ff0a7e160c4818d411a72213a6a0c2df1945334e1a784fe8d0b1dd437f865b0d0a172414f4c478812151c2a2848308d51c9e393868f12f91c9e25389470e4e25b415c865f0abe151c2a28541191e0b34176890303e2311c37f87770ed219c423a8d40988f197c2a385450546039c621c40908e5310666b87688e9b15142a082ef191d14f632f82d101d23594150853d0e991c9e3938d60985f197c2af8671057e22f2393cd670d1e25f425389470cbe157c2a48541057216942d3856d0ce222f416587710ed207bc3a887770e4e1b9c37f8d65109e3104122890305e208f411c809319ca25746b18cd3040230ba620cc471886082c1d58c41083613046224d6788f211dc4be857712a935961688ca29ac70fcc6b0c57112a9357e05c80969abb154c2f484709ab7078c14c4d598af215ec6abc241037625e26aac3f707cd354e1628245061935461be804c9a9f0e4c204847f08e135363338c95055e325c12b8d129a970fdc1e146d18eca1b42354c6a9007d3256333855b03f207ec64a46e389f214ba350c6a10dc535262b885b29a8f1d2c29f4d458b121a1a6a1c58d04713506204846a9a7f18843434d118cce17b412b8d1108e51dae333846d0bda0ac234dc69b0ed534f61298cfa9a7707d42ae4d3981260fa269bc0f51a351cce3bb87329a6b2594699c34f192134c6303848f0cf934be16486670c0e123c2b7867e9a5b19642b482c5048a19c41868d2b8ed61db43864d2981ea343617186671a1933d6333825319e9349624883c89a37199c12982e3055533b6333825305551f1e205801c894f129c0fd81f90ab6199c3e38ced12da03f46494ced99da125c4bf4cf181160932677c1e5049933b6253855119a3199c1728c8e894f199c677897f1a4a259466884a712da346c1cc825712ba12d442782e919e1129e2538d2512ca33bc4bf866719d933462538d2512ca33bc4bf866719a225b4676c4ab109e0ba434685e119d933463338d2d094e33bc4bf86670bbe34a2253cd2512ca33bc4bf86670a9e16544ae84a7096a25b4427810105d233441584d258cce34944b6840d1a56153c696c0fd08e534ae677897f0c42199c6944d259a4a213c677897f0c42199c257895d0b2a34a6172868c9a4b094c677897f0cce0ba46764d058c52035c1434cef9a0a199c12982b119de213c25880fd12d933be3338d0519dd111e31482868883111c2ef84409a0b34946824d2787360e5c00e4d2581ea12944274d238cb619ac690ccf91a3f196c309857b0d0934163338d05195712e425884b712ba25b465589649a3b13642c8834f0c4a141268dc39d073e1f1c00e4d1985da1a2268bc4d909ba06f268ac6a10e8e14fa689c39f1a230e7400e4d0f872a0e4400e4d0d84a60ac2685c4db09ba0072683c5770aea25f468389729a131d443934d078bf219b2682c2e3109d340e20384449a03196c3424cff84a6199c17181f519d933f626b86050ae613b267dc62901ae0a0267ccceb0ee933de2f6844899eb0b8c1544cf3881a18a406b844899e304041584cef84a633b607a82b099d71ddc3b446ed8ea21bb237ec03f0dfa1aa63a786a899d30c541a94ce583aa3392078c40d08d903be078800901dd339e31480d89923189c6484ce58312068a671c03506320e3c1a84ce186e20dcc1e14cdf806607640264cdd806a0ddc02646d98ece1b623a6c5cd08c51ca61c0804c8d3b1ca429f869d0e99336e2cc83ec99b310343328cab08e60e741a94cd78eee1bfa66ac0d702e5334e1f98389076933462f684729927324c2394caf89a617f42b28cae999f035c2214ccd89ae13aa665c6cb0eb21afa664c6290bdd331e0c882430411331620487118cca0e4c238469f8d3e1c42661c37b0c9d33063388533053d32fe332840d073211aa65ec665195532ee26b833309e532e62fd8569058e19b265bc66704a60aa2656c2a10b8632b265ac7790e031db43804cb384a20a7a658c48f0cf132be0cc84e8995b0a8c299866c99570e6420684728e9314fc3bc876d0e9132a62f985670cd9329e2268611194b17dc14686329947197407482a2994309142c182d706121a1464fc70b193b1ddc3ba4c9b8ad20b143384c998c0e19fa64bc4710bda0aba64ac4711927104400e4c9189b2164c0dd850486b30c641ac4c8f8c461a32646c48108d5) (q (ReplayFast.packedGroup 6 0x197c621473b8cb2326a151c65f0545139626984e4833b00840ce419f8042067a0cdc02103350c9601183248647008c191432780460c9a039c01f00e501be00f806e80e3007c03840d180520342067c029019d035601480d481a700a406940cd8052033203fc02700fd020e01380828103009c0404085804e02120d7c02b035d06b601581ac8653008c19441b1805606c219ec02d06790cfe016833e867700b419d47358eda1cea008c74f00211ad63a786b48d831d3c36047218e9e1c8238fc7590e851c663ac87188dbf1d6436f46cb8eb21b2a389c7590e3d1bee38986fa8dd31c4c374472d8ea2351a38dc7610ebd1bde3b086f68e131c2438d47258e121cb238bc7090e491bc639a87448dc31cd437846dd8e6a1b82369c7350db91ab63b387168d571d9c36946978eca1a5a2e7c7570b9d00fe356803e8d4b1aac01f46a38d4a00fa34cc6a3007d004634c8010853f197c14f42a18cbe0a82152c65f054919ae32c866a8ce7196433946718cb219c2654c6591951118e32e846289cf134c27344e989a613a26bbc0351aed1a2633186889abf00bc6af49ab89b226aa6b3c3f71acd2b762b88adc87cf19841f34973806a25ca6a2c6631a8934fe3318d3e99cf00c46734c998cc23262698c6611a6133a601a8ce881e3199407841bd806606f21aac03506a90d4e01a835286a300d41a84357806a0d5a1acc03506b11a2e331868a8d0f198c343468d8cc61a32647c663191d11be332846e88db199423642b18cce0ac2239c66508e511ae332846a88e3199423847478cca1d1a33ec6610cf9063e26e818e863f136c18f4099805e026204ec02f0139141626c850481b300c406c409b805e026a04ac02f0129025e017809689db135c27644f189ae13c2281c4d90a05140626c850089ff136427f42a98cce0aa2155c66705550ab633382ac855f199c1574cb98cb232e2277c4d709dd13ce26b84f28cff198433f467b8cc219ea33cc6610cf10f7601783dc9a9f19946a7472f8ada1cba6aec6651ab9345e0198d1696c3080c0ff8b608d2f1a5c0084d7b812a018c032c0650ab90c6e1aa84db063617ba6bcc55503f607e42f7840f881e00726b9c5550aa601ac6854c5f981e317c1838c4887bb02ec1ee8d729aef0c641a94d758baa17743274d7380ca025a6b8c02f006608ea634c4d9037631a26b7c565033208226b6c25305c63412669c4a5092e224a661c61b0b16136428e8cd289d7180466184ea9ad7186c30184550ca527b6250849713d935a61cd808f00d5359e2c5838f07d1358e30184090bdd358614b804c9ab3187429682970ca1355e021801503492b762c583f70b711c1e30184590c9d1bfe383871315b91a1632c86848d431a8437f4d4189a61ce437984e704b6141c14486509a6b17e42b0866d8cb219b2690c4d918d11a2630b868899d71be4373c7510dcd32ce0bc8ab49963091455d4c9f993e0c2a337c6590cdd32ae0f88cb298d3147430c89aa98cb14745a4c5870b692d0630186508d0b19b46758684966f2cdc634472b8ea21caa59bc4e318c92c363b9869f06112c1632c8d210cd91cf60cc873c95c3094412d4add8efe347a39fc25b0e7e1d4437c473d8bfa134c2b2824503da0b0427382090dcb1cf43b086e48f3709143cd4ac186d62a2255bc1c115b92a26655803e80eb00fc655807494b316340fa82e104811a262c486889357161c28047b199ae1c2a3cdc1ed04411cbe26b86010a4613aa363c455087d1a9e3a8873e8ba7198c333822f05e515363ac86a7007d0f9e69a89ab0a5a15342e985b907ce2c3232bc73d0ec21dba115c22b0379179e39785db8eca1b1a1f3c54d0aae00bc01a83e70bce193432b879b0bb51d4e3b687530b9d1e6e5a08b3707a629d22edc5e5006200d42ed84450fce2d242198b368caf00c454445d3935614b469a85af160a174c0268b4915ea17942ed85590a9a00c40178033006a2a2453a8ae104762cdc222821708661ec22e9cd350f3626ac5608b050b5e141c04f80c1018a02ec2fc856109a6195c57a8b49156e296453a80e3003e014401385d30cd61dc43a8873f09ce13940e4820106ce00fc0378cab8d621a922e9c5f90ac2134c32b85e50ba611d4215832109ca1cf43b0876f060a19b2582c5af0c9a32c40628b0519562bd2658c64d0a5a179c0264cab860e2ada2f3c0330062176c2f38282991b124c24a849713cd2d5658d8a01093627ba58dc49d0942278a58bc03100660a1a3aac7610eaa173a37ac76d0de91aee3b286ba958326ac3cd852d09be199c16581a9162e232c4a4819905822b0258bc667059632c445f82b516351ac63b386b0961b2b546558ab695ab030c02649ab8f3634d42f185db0a9a174c2da85b30ca2078c0638ad5009a337c01a85011356204256ac0c70ba6176c32881e30486013466f854d0bc6176c28080350bf215842e986510512198c32b866713561f5c40982b905a60c24695866c93572d5457084f7166d1e6e69a85db0a9a174c64689ab0a4616d42d9865103c6031c0268cdf15aa199c58d82c505721e6a56ac54d0bc6176c28080350cce20443ed8ad5056e1ea256acb1715aa13dc5864d358bb615342e9852b0b66341e1bf864e9357323433389ab128a2c6a4d5cc8d0cce26ac47a8cb1856e2c6a4a2c2c305722512655c4c516811b6e3ac86da9947) (ReplayFast.packedGroup 6 0x10f6302867e885303ec00e44198b2a323a209c49d13310c6e1bb86e284f70a64315845101a109d60148b77005a00ac5cf8b8f04f613e427d84fd063609d4327863f0ca109d65398a7500562e3c0168b9f04f613f418d84f9083210a45d18275036a104c0c484f0885300ac5c7826f172a09ec13b8b9b0eea10f220cc02b171e09bc5ca8a7314ea00b45cf827b09fa0c6c27c8ce508522e8c3da84191c4d10a60158b8f14e629d40168b9f04f613f418d8275082a17ba18dc02d173e00ac5c7827b09f22e9c304826f19ca2e5440a8b8c84f700ac5c7802d173e00c453a8a7304f609d41378b95063610e421d8d6b174618246728805171a10a45d3431b972a00ac5c7802d173e0c6c301860919ca2e344028ba7102b10a42118ba2900b076c402431b805a2e7c64d8b9500562e3c53a831b00960dd41bb8d91174606243dacba7173a2e3427887b4900b0ddc29744298c12180c3da842917391b8e0ed86e28f6b18b42718804887b00ac5c7802d173e13e40dd8ba70c5a205416b87b4887710ec21e85ee831306240d04e5d84ae07e41544e5b89e6078466645a9817e031c1e345a18b5216842ae4173806200bc0b94e59820234440808767056134462f68d108ecf156c0fc81fb0ecd39360ef81a898cb34846328e5903ae393272cc5870a3a16ca2dec6c10dad16ee2de85410b7519ae3358d8f0c5d395e6c786329a2311cc1cf8d109cab103421f4e53869e189421f4dc98c3a3722728c48b1931393e2408c989b93199c6e44cbb8c1232ea720c565051a0664720444181ae1102726c0c70499392e6808539053d2b861468ae09a7f162469f4de79bce3402724c1e10351391e3d883089c8b07bc14f4e4386661cba18fc32b063d390627386310e6b1cd43ae4e3f818a060271ecc9d1a0138ee2fd82bd0cd938e607e8d4e9aa314b402646cf843a06b231fc64d0c7e09bc28046c58e2e1b121e6c43901b10f161e685470789001600280708b4702dc6a8459b8b46166c2ae43eb8e2e1b3a1f2c3e507d538de2c7868c9c6b1a9437082469c670c8c38486b88d17188c177868a9c63125436a4e2f8812120c07b846c9c5b15042a783c89c3f046c62b4e1b99ae33de385830a982f13146284c1386c6153220fc62901ae33dc68242858c4e164c0dd850084fb0a142f0827c8827104c20f85ee9823006403d436b86d6305470d8c1306ca304420d84bd182d380e05a8e029c37387c70d4e2b831a069270dcc1906d230441b58e1a9c5309c413385ee9c4f09d42f74e218da61ada1b5c36b18260dbc7104e2588c21b5270cc0511c31388e35886bc9c43306470fc5ab183538766f986be9c33020470c86bc8dab032c07680cf0d961b5270dc4211829386635880709c2f03b436886ae9c2b016405a80969c2717ac2ee82829c2317142e58e0f9a02383665a829e9c170e642394e0983ba0692703c61d04fd252609b80db1bea032c35f86cb019d22fe4a482b7117d381616082b51195380e02c807a9c0310342214dff83ce0a626fec71b0c6137862c583f70ae237842db81e70c920a626fdc497124537e663884c51811139632b84e49bef032c0664df580ae02026f9c6cb019937c6313850492ab2cbc56d84f71689174e05c822f0ba625526f7c6d30d4937b635286f10a2d37ae0f1824c9bd3103c2214c9b86e2326a6f3c71b0ef5066e0c1819a9bcb020402b8a769bc3078c1fb858b1bc1378e2fd89689bc30e3c1f48ddf845e02e41264ddd858a0ae416188b49bb7199c1298cc88e63094c3984d199a3208f26ecc591037214126ebc6f704b937560e686a89ba717cc33742a184a20ad4150473185c207d415845e78d521cc2228c5e708a11cc639884509af335e41544dd184a60b846e04dcf83760a1a6e6c5670ce134b616a8d2c9b8307d46e08d8a9b971544158476585721d926e4c2530bdd371e2c88625069e13fa6e2c1990bfa139a6e1c2bd0e9d1d4631185970ea1370608a82b09b7f349c2ae4dbd9af20aba6d2c5911b4936de2fd85691b6d36ee1588115055136e630c85049b6f0b1c3394ca18b0a3282156c1fb055936d62f98d7a9b670cac2154d4d81fa35326d6c0fd1b5936c615b81ef054536be38d87029b5b0e4c24384709b570a3412e4da98ac217e43354da783f207ec3e34da5869e0f8a6bec3931af9368e2b482c50cd93686204842a99f333e43364d9f831a06826cec0bb0479348e18a835088ff11fc691838308b5366e3368d9998820a826cbc4070855021e0fb8087047936561918709007d14a624683c289d714a42754d9380c202526c8c60308b2194a6c7c69b0eb936362fa85090c61362e0fa82a89b130944150409d80c20272691c5751a45361e35683229b0b0e646c1c409090611aa23fc40908fe0ccc2154d8180c2025a6bfc39308fe11aa3a3c3990e8d35f623f840908d535ee23e8d638ace19aa6a0c5751a81351e2ca8d3e9a4b15dc6924d418c12348e1998ccc9a3302dc0264cd98ace11f46914cc1881a11aa656c5950d0d32ae05c809a994307b439643e58a9e0f9264dc31506a9325e284862e992717f46a04075803e01d2621c659198125560178d7a8edb2c5c4aa47678cca324a3b2c65919591d8632d8ca089d7135c275475f806a33623acc667192d1d5e3328d628ea3198c68c474f8cbe32aa115c03304551d160f18ad48e87))) (q (ReplayFast.packedGroup 6 0x368c6208e448b97335c2e54f698b2213fa2e5c53b0b960a7a7b3c39908dd3d9628382890ca9186630c84fe9ec70e243964f618dbe06ba7afc5850e593d7628382849eb700cc01a85049b97094c1728dcb19a13cd61728f349eb30b346474f2f84aa3cba7abc2eb1b9d0a8e16781f105450f16190806d07893d5620685ee9ea715f468a4ae183de0ad41048ceb15c1140e31385029ea30a1450f4f4f8b320e642ae4f4d856a2b827a5c1bb04fd3d2616683089e8f1b9c1054e47856e391c7224f458b2e0bb46474f43871e0f227a0c863056e20ba62dc62513552eee05f807a87432e0c0a88bb4862f0c5c1d04b87970e05445dd4b71827604fc5b84c3b856215442ad868d0bbe11ca5fecc5b18760c145fe4f3f8a3618642804d8b85c2362a79ec8a7051a214a79dc035069a007267dc25319f635b40ec81bc9e73153c2394dcf8c4e373a79bc031005e05c23b5c76b0ab611ba6afc2391abe090279accb70aa2323a5fbcc4505f22fda799cd0f0791396e66885511a5134463b38d11056113ce2798e5b034134e62cc8d389e6307d417382b09e5f07cc0db818e9e5b34d43b48cd7193a17e42b08d9b0546172429c8d009e5715842fc84e69e533c8c214846f1e4f0e7c00e4f258372063a791c411073a11aa790c2b5033239147358ae09e3f0b0412281ed1add3c3e3b485391e1d3c76648828506a30ddc1a84f1b81fa094c1574eaf81ee11ca374c6e90ee533e667c8d009b8738ec6208dc29c8b094415d8e449aa314ac6a84dbd8cce36f26bcc6671af11d2632d87489d470d747574073838201ca0e3c1c71d4539062fe8e409e2b0ad478a471986de1c62780c0a11e01176e0a185da8363071c0d84e11892e104a29ac5351c2111fe304847e9dff0de477f4eab814e3aaa19ec3690679066e06f819a9c33028470c45a383ce168a6c6c60f1b193c661cc846a9bb3189c6ec422b83ae08aa13ac02704e939de05a8e769ca30bbc20c4e378c3e38da691c5771ca115161b88d2287cf15141f34ce986e233a278bc599012609023a4c4d50e92347a570c5f715c13c561678e4704653c4e29f87730cdd3bde30b8ef69e2305fc0264f0f99ae0a7a298c5310a66383a786c1e30099304660883348e831ab43a04f0b82c63602784c02901be15320cec1c709c6060c0ce4f078c0213b2782c58b0b6e151c1f4471983a603942a6400780461c642a6800706453c0e2a8855b07d93c061d78e189d3304c474c4eff81820eec026801706691ca60f2872880d301a4033855c9dfb18247754efb80ba01ea77cc58b071e11ee2b8855c8767159c1c5847b07653bde3488d449deb0b0c1468d351b1e3632779c0f91a153bc61c483b29c3b0dcc1a945db9d52032c70e40098d76176c0408009019908fe024845a846f08fc2a88236887b15cc21e4d8b84a6362a777c15b08dd3bb63588ed49dd715b42764ee9808e0602773c3ad1dcb01447724cbb8aea32ea0d8c21d03613b9605080709c63060c0d6494980ae028c06d812f1c622522771c37f00993b861ba804c9d57015c75541b189ee06c276fc6bf010138ce1d58e331dad3b76200833481a303441f5833e9db70ddc1aa4ed98776100a76bc0ad075601c276ac05300e13b4e3108e209da3079c0264ecf890611ba766c0a107560f5470c4ecb82ae0362764c05101420202763c12d03013b162918ec38ada16d213cc27304f217ba344c6910d113b061ba83509d7f05a406c426d84da098c2f74ebd881211b275dc79700993ae61bf845a9d6f10542118e28982700b46094eb580260132007c00f00120ebc71980709d670ebc0384eb186fe03142014eaf805a0c4c6ca405f83ce14ba02ec05d00be1572756c21d00fd06260ea81889d570f4c0404ea9828637d219ec31309ee0cf2753c1671b2519f6303867c9d4b101c224471d86ba0c4c19d83230d5a1c72710c5950d1908ce15a82cf0e9d08a62f9866c841f08a4119855c833710cc067407380e638840cd4207840e14cc1074ea380560d8c27b86a51d431b740d74dd58042037c014836f1ba9067e0e08183033d3a7e0f381df09d93a762018e9b8ae20f2a394c0c70e513a6602b807e9d2b3a54572830715ed3a5e52784cd14a13a56181830515c53a4e2618b449d2301846854e8f806200cc7094e8d814629aa745c8031a3e2032740c5dd0bd605840ae82869cfb39f4594836516792ade7408ab715993a2605a805901293a1e0548e8580a601ba704c4d709ba3822245c48b06693a0e58784cd16213a060e681c7157139fe0118021158539f61b68369164539ee05480b1149d39e659e84cd168939de02c80989ceb2ce455784c115592ce626284c3167139ce02382989ce3012c14c4e6f81421aa2736c4d709ba13f2735ccd70de539a62718aa89ccf036c0674e65805a00a45404e63953e132457f4e618bba17a42214e5f96a6389e5a3862d1605364604583e89ad70a344a94b439ad613342658b429ad72cec2648b389a0f135c26e81a583c20692378c6f10d492e9e06085b897372d1c59f84cd15692be61dc870986f20cd2194c5dd0bd6136426e828105060bac0de403f807e1c24194481582ba0a02402cb01060e2bc23dacabd09c62be23bacab115fe0c1c57746e38182100a31fc5dd0baa0e0468344fd83be069227dcab516060c1c57944f180b6342a228c68f1a89) (q (ReplayFast.packedGroup 6 0xc480bc407202d406620690178c52112280ac621081a404a804c39920113fbe0228ef708b63f563108407202535562c58035005e0e3c6aa4c978c1e325a678cd3919e133ee69c90051fdd186628e861884af035c1718d0d04ae07ec67d840f1fa9088e0f68222a02700c401a84488eef04043bb4f398c5209542f74c3b890632fa396c6031bb50ec60808c3b0bc217b479c43a787620e9c39650118c3a1d5a770c30505fe31aa767c0351dc122467678891094a288a767c4970932229a3bbc3991d9d1a861698e448a7332443bb8f1c844b08cc3508f1e843f089429c821ea01f0afc0f782dd201b160c28047498af607bc2b58748a01709fc0b28282a01316541f650078dee14ea802c37306a93f3e0dc8df09eab035c7ea4f0f8736023c1f64e4b80ee0f2a2e5c65f0cda1dc43b485cb1d89383626c84d70a5d1a163b886a71b8914160f782bf05a6140634285010b863832280cd010b7e1a121a8c2511c950c66282850106320d42777c56d09e5095e12b81f9056138f62c18d531a561c2c2df8e3c8b9b080451e45c78cca3d522e0c5cd0b8e170415c853185a612162988fcf1e1e19b21c9c393090a3bba1fcc3f91b213fce2b582089f8b0e3c7f94f399e721a32695cda31a56354a7a7c2cd04fd3d2e62684e3185127be25189ee8ebf3ecc67983750ebd3cb6250899286930d241f14cef9a923d0c56e80bf19dd37661a78da51bb2349a1f0c55b07c20902762c1f11ebd2cde59b8c2c9b070b4c7964d2382f234b24d1c5d90ba23d2a4cac4a511191bc630085890c2e13aa28ac6f10a29217e1ba8354836f3b144d181b710be348c1cc84a31329348e7628d83134515de2bb8d2302460f2a762c1b70932217a705c11b08551c9e349874689d715b42918ec509d616cc39386509bd301840814cd587023b424d9c28d0bee18c24d8c3991fdd26be2b7868f0e99120624080f71d79266e30e8654836f1f5c4d981b71336124c25989a3132a262e204890f81ee382a0dbc1b713661f5e2c482ee836f06dc2568fdb134514a62b6838f06660fdc29447478ade1d321a2c1f31e9d06de4ca87d71ca218a406b89b302e2243c0db83451315110607b8cbc868b101c2218455135e18345e087790d3636d44d884970e8e268a0dbc9951ca226cc2468cbf092e268a0b8c0d70c52166404982eb19aa05c47e29005036e06cc8038de90882110c03383450bda08f43a28280a00f01341ba837f07c94016175841f1a0a3c5c1a481f71f613f160498599018a030c7e25003868a0f92800c40708aa110a7ffc6170d193f36028807e9f0317fc33c4c6185fe3182795c6950b6913be28384ee9a970e3c6a547598eb212247c0401180221b5c0754db79b6e0b1c0cc8fcd0edd35261fb858b1a91195e79586571b513ff62838cfc9ff70e2c3964ff999fa06242804ff7891e10f27f6cd8f1a693ee62b28fb89f0b19747c24d3b8cce34ea7a7c6651e9d34962a98d24991f15c464740ff8aaa03fa792c2551e4937162b28dc48b4700bc2d144fd831a13f23acc489059203f415785d91fda1d6213dc0df04f51cfe2b28dc503321cfa7fac5710b691cd62b285091b8a1cd46c6461f86fe100a27fc61f09fd3fce1fb83e29aef330465f8d769fe31a8414f4fef8126336a34ec3890d393bc61f98ef09fdb151c33f4feb894627c27f0c0571fc13fa60f8829e9b330ae46cc866e9fab18947ea4fa18c0e3e827f3c4891f5d3e862478fa09fcb0ad412d4fe3862a0cd2064c08b01913f860a186d49fbf11e423e88d09b7f162c6df4fdd89063af27b1c5671ec5158e38d853a89cf17d42b184e69fb7120c7d74fd9885a1b527ebc4811d793f561a784489fa7215c6e3885e9fa301dc1ca83c89f9f14c467c4c41853e31043394fcd8dee096a7e5c031005e05aa6ebcdd70edd3f2607b8f668dcb1b946b74f698c4e3da2707c2dd0b0607c47074fc7881a376a7e2cd390ab608f27e1ccd70e713f067d1854f19813efe0fb82409ebf0e347af4ccd8ada33327dec1b704fd3c9e7918f2708d53eee64e8cd71c9511ce07d839f08e53d4e26a8f529f7314246e24fb787263302789c2bd1e253ed63118fa885b70b6c6e14fb38c5210346674fb184aa00727d7c0f701e13eb631085ee8eab0a3430687549f5711ac08a84729f5316243464fa781fa32f27d2ccd71c893e8e310868c97830b5c7c84b9197ea2f0409b8b908d072d3432d82e31a1a31fc0f586830e593e862b7867e9f3f14646e34cd585d633527cec093046d3e6e1468f7a9f33159c6e14f978b160fdc2db45358cb614d27cac2c91a6d3e4e0498d669f23160c6804f8f87ee34e27c6c62713553e2e07e87308eab0b043b045cf8bb2093c33f82b3053d14ee381853a8a6b14d42e787550a7e14ee3bd8e4a8a6b14ec29a4f898802337a789cf130e9d34ee2c68d3a9f0f075c1264f8589aa0e347a94f838726121c6604f8181fa325261dc2e9020230ea7bfc0f71a9d3d0e2b883f71e85323e1fb838f078d0bbe1778c8e9efb16546684f7b848a3c527bcc2c91b1513fe2c784fe8d3b1a747784f77859e0ad41468e1b04653dd631082f09ee7188421f42f18b2e0bc43464f71808200727b7c2d1059e21027a3c5691b4609140f68f470ee1331e28c828489db15b42db8cc709d93db628489da81ff177412982e31a1a03fc58b8d0a9ed7) (ReplayFast.packedGroup 6 0x2c3c0908aad02fa05ec6f6429385020c3c74784d7033e17742ea85070ca218b432a844b07de16c414980ff135a0ae435284cf0e6e1a6c338856708aa275c50283f7093627c2352c4d70aa617a474a8fab1432124c22a8a048c5b135c8224293833e0c3c149433988fa19c2149c5dd0a0e175432884d70b6222742a985e90526060481384991f562862149c3fd1fd5067e28388710502135c19c8a290be61364513850f0a1a0c3c2ee85eb048623dc1628da30ee61a7c0cf81d71ae209fc3168f48833f135c19c830f14523a3c14085550bd6067c65982cb1de60ac20cfc281061e0ce426b8a2909b2289c286850f033e093465982e10595067e26b85dd0bd6092c47b82c51a2e3d3c26c84d7144e24e42bf82430be6202c40488f7049a15a46d181ed013e2c343b88293051a1b9c37686a504121e6c369819e9ae3090c26c84d7144e183c2f9880b101217742f5824903ae23dc49c827f0ad20b146d18f4703da15fc16687710ede34ac37386ed0e3602a4104879b0c6632940cf82931bdd0ce6187828109ae13642b08d71067228b465982b304521dc43738e27049232c449d8f1f0e59389e26c8339145a141c1878d711d1e152c2a186950b66389c0638ee29967135c26c872d051a0b0c57b43398a120c3c6b8822b0d2a0ce465988a68673141c2a1854b0b66142426c84d709b6035c5078e09159e138c5958379066a326c1fb8b35067227d2659c12d0e9632ca6d4cf6d13bd35c628388718a86152c795430f8a0e152c2a1830f0b6a21c434a4cb191f6142447c48718a0e150c2a5830f050216dc1448cb11b820c3c144828110e232c62a585551ae2157c3dc82450f5521c643885070a86152c18785b50c9616dc6b080c1017617a42ea842b022235ca438c5070a86152c1878cb10b6e0a0402283ff1ab221c46d44d5988ea10a482048718a96150c283830f0b6e0ffc1fd8379009239b41408cb1051235640c08e6910e205e443f876f0dee1dc468485f90ac2128c778885309c60b0c1304871937e128c4384d598ee234242a585430a0e0c3c2db83ff07f639b41408cb10bf2158414480ff1dba35644ac8e8313213b764af89971d070b0c12886729ab3158477884e31bba0b2c55f4cb18a0e150c2a5830f0b6a16dc14084d7101a32c43258d591b83135c26d83791dba35826acc4d712ee17ec16182890bd215542f585d5085611d4088866f0ede1dcc37b869f04ba09444d680ff056240cc166830a9963141c2a1854b1e560c3e1878d5a961b135c121824b127223dc6d182c50ee61a7c18482cf05aa26b407f889c902f204c2848816861f090c1448281061e157e2ee85eb09ae1f344068b1705860b345868d34861f141c140855f0c9616c4658804904860a246f58d590bf20c3c6d18d3505862302187c5eb0ee61a7c6e088c1058a0c3a6e0c7730d3e17ac161830f86120c3c1668e8316863704165504b959213345634d5989ae25dc47b82c30bf6368c3b9869f061e40cc8258e829963141c2af85b104860a2414084d71ac21d141258cb112ee23dc49c82c30bf6368c7bd8773135a1a7c07f9033061d32c632582810aaa17ac6588d591c273bcc1574d599bba4132658c2810bf2158414485550bd60acc165866d0ee61a7c7798f490561157e2a585430b6618fc0638d608503141c2a584d70a8613642ea8a2b103228bc2848a31050216cc2da8d590c7e157a140ccb1130108ae2ee85eb09b21374140822b1c2539a67348a96a043045c0828d729963135c51584d9145e1424518850719624084736904711fa0b0455f504d9d062a82810c5d50bba195481085b11c12413482789b7056a2c3c2628aa0a09b382426b874b01fe26dc82382b5157d408640c84d71456152c2a185b706fe409c81880c5009a060481080ff127e26dc11288fc9bc340941414cb189ae13746f081a7209a32c4165505388ee2892828c1691ae532c626b80ff05c2413c82388fd127e1d2c658504d8bba15542f584d704fe339416582b10212413a6f0ce6d1bc24134165904f89ae03fc454904702f22a5a826c5550bd6042415882ca9bc3135c51584d9145e39b4134904d02323782826c1791152412e07f82ca9bc3135c26c84db152e2a6427184f715522aac1b88ce91bc20cd2824c2bb157d411e515819911f9411623a8479208710a450c504188f211f44e84e4b8aa6150c725442989ba136c214503f84a20af412d503d8cee2bba81dc199159940e65678af30402295a81bc1db1a2d40d625d8aae885310a46ae503382f22272818c0b7102b17742f5818102c22052817c329030140b606380c5100a2aca814d0292057043c0918d72854f17ac2ee827f054e0184805902105e540a62ee85eb045e08b413f50279d2a2a8454f830115350ca62a5855505d60ca40ae823ca04b057c0c04ff183de094418382fd1fe235ba675c2510bfa07bc0cc8d6f19d6096a811cacb09c62c9a68cc54b0aaa346468b50218a9615540d9823a9bb7135c6ed501f87023832396c97f12ee14244bd41fb8e5a07ea6edc4070c12376a798c0c31bd5311e1bf8c469bfb37f43b74d6d8ad208a269ecc27098a3222396c0ff04af101c39641fb9ada0b8c69e81d90c52094c58b80d701ea39c47398f310562095c78881fb013205aa339cdd70ce5407615c867099933ec46644c8397420f64641501b806a)))) (q (q (ReplayFast.packedGroup 6 0x3fc4d6872d05270a3478a419f8092136426b80470a5e044c14980c3018e2acc02484d909ae011c2978b3d0996067a149c04909b2135c023852f0a96150c2db8e7320590a0654d81ff1541067e2478b4a8227044c34a8281033e2d4a140c1131bfe0a02089c11310320a4c140854b0a860abc3248d51017e2e9a157c11313022064149819f09e2048c2aa85eb162a0abc15a89b682270a4c140819f0aaa17ac238810d0f9a157c404835b02260f3458a4809808a0ffc6ac81251695157e14b854b0bd2135c2a185d5024a157c2db85b51dfe192c215455f8512090c05f855f1ac11f36140829308e20a5c2f484d709b61754295864d024a10ac77f833506b602fc0898d5119ba00bc3e68d5505861fbc5878b0b07a6299a238cdff0a96150c14c81e31e550f36157847086ef135c26c81e707990d6e2a585430b6e19242dc4113817e044c16587311bd50a4e149835b06ed1ee65238b0907562c3a238c2b9058a23321e6c37d0a5d0dde140819f1cda37fc165837708e10d6e0cf8281052639b41ad43779bba2c521adc377059623f46ee835a86ef0b2c23882c506b72c543248b1885270a042aa85eb052601047398e6d10123bcc157835b20720a04736819f09ae192453b8acd04022bc21adc041017235ca149c293079a0a04144819f09ae13644048deb0f720d6c1228a8f12710d6e26b84d909ba2bc452181e7206e0694297837706fa0e0c00f80a915a22aec1ad838115d22b9c576802b03822bac18980e30d460eac6c34a8f8aca24fc49d893d058a2a3a3dcc2811bd6067c26b8e6d16061ee449c89051aa240ea581c281052e067c26b824516062bc42958ca29607067c39e82450f9a3544578480990120f32149c5dd0bd60b8458b8292951f08a46c78d8c879b0f34546c731021e362a52eca3d1536080454b43cd879a0a042aa85eb14ba33d415780f9151a2a3c6f58a3d1542080c54d4a8f81f20604546c4dd09b63dc252ec1190502067c5598dff0c922ad21e6c281033e152c2aa85eb0a8629743d583cd01fe0ac4418826b02322acc53c8a8b1bfe050c3248d5114be02ec05c85b894bb17ac2aa82af079b1eac7794295951a2a3c1838a8a8503067c1408295079a3a3c52e4ad78c1e3bd253bc2b305961cc453b8ad714561cf449f4ad7997217ec3b88f470d4e371449c4a7792ee260448285f91e8d29768138127024610a452e8ad711f929763ba84fb0aa6135c2a188050b9a2bc455d8a430b560f2457583ad13ae06644ac45cd860e173454b46fd94ee297409b8a8a879b0a540cf83cd0dfa2acc2d68ab48dfb1bf41818b010b5a2c0a438c3831c190f361e682ca8a2b075c68b43cd8a2a08ac747819f0aaa17ac43882b11a1a0f341268ddf017e35ca1e6c5e909ae136c2ea804b03ca049c09180d920562d2c52a842d19560f3c7a18335165210ac1d783cd0e3a2cca438ce8f1de514560878730852b136426e82950a2a075c0de8871059604243984871852a145411582770502067c2aa8cb708e2377437ecb150b5a2c62238c4d711fa11c44c045158bd60a542ee827f0a2a08aa194cddd11fa0adc4db42959d1e046414a887116410a560cf828102320ca426c84dd0d2a2c8437e852d05290ca61948af08dfb04645908e8f0dfa060402480471a311bf608c8b210aaa17ac7478105055e0bcc11a86fc96433a3c2ee854b0aaa17ac13f828302be409405b823b1c260bca586c049008e3832532cabf15ca080452348718a96135c2a184d90b7216d41c080c503b63544297481595de2b2c1008a52900b2b8c55e820114891cde0e581cf157511c64db904720910ca65808acd162a09640ff88c0861f297c532830314cd0a06140854b09ae150c26e8e09034a3caa14ac32903790a06140854b0a86341c70485b685030a9c1408294854f17742ea86550b56194a14ac19f054e17742ea82950ca216c440242a795660a562d785ab09f5067e0f4819e85030dfc74785dd0bd6031402681d51bc209fa0f4c4d709ba069a0e3ce8f09ba136c153801c833f17742ea8507061e067c32881c70b620a040f48295018a40ba0f4c1b303d10a562ee85d50a0e0c3c0cf8651038e16c481382811d1e0b2c149cef30e610a062ee8507061e17540cf81c70ca216c4149862b050220542a985e9204e043c093847115ae21c414a873695af23bc23c8774852b007c26c820103322b8c14a8a9a90e32af455d8307152d205674780c50f97205481046fd822e35ca285cabb09c62b9a14ac0e103a625ec3e5829502fa142c37e44cf87760cd20e3c293033e17742ea8507061e1954315854b0a8616dc11584cf0c5a382421081c6901305e407f88308e6f17e40cc89050da70b147a341c78a96150c28385b71d1e136426e81c703ae06f4352c24b0099071e3da85071cfa08ac2ee85eb04fe14540e3462d89b2136c21c83548a2b030c81244cf8bba141c18785d5033e116432a41c783a639fc73480e1099e00ac0e38ac7158a02c427b8514838f138c0c18b23164202c40e344cf9572138c56b4293833e17742ea8507061e195422c8281061e3a3c26b819f0bba1754283862d1016202432a862b0a9617ac2a182930b6e090c47b82c50e761dcc34f84cf06da1a9413f82cd061a0c24058817b03a637b2352c4d709b213740eb8ca3049606f2267c50715f62cec0e9841b1cfa) (q (ReplayFast.packedGroup 6 0x14540cd8a4c8a2b133c062807d0a2a1b0e01a8d728a2b00d427d8180810b18bc03e880c810701f4317881701060214406450b8a96150c2db4085810a135c26d8379066a0e8c0cdce19025a38fa042c4cf010a290c08280a5099e28ec2858a3902863aa435f86cb0335142e03e850a82af1b743614085899e01f40ab8a3b00ae085c04280370e320202042c4cf074e294c062808504221454520821d1492409451d821700ae28e440cc461086a1b520abc3a7066e17742a585530bd238fc235815702b60fb43468804810b133c03e8a3b042e015c04287198d7e1b2c0cd850b1471085e0628149028629248128a38836316ac52b419b8196066c2108a508107135c26d8aad06f2133c19a8a3d0746007c02880a100e21acc35786bb010608440d890371532085c2d78a9a83632acc0d88421155d06c61b186df004e1c6454f8e6d152e07347848a7904d609bc55281b11531205e31784bd102e109455848178c5e01f41f7880d822e046c2a984d70a86136c1e48335008a4082405c5610bf22c12267c4d709b60de4267480985ba02fa402c0bf0bba17a426c8ce90892323458d47cd967e13045a3442f8f9a10bc2188a808f9b2cbc21a8a828f730f541ec8b2c80df388c03747b5806200d422247ab9fbe235a3a9c7fb08f22042387c5e90baa10aa317c62f164e150c2ea87530cfe046438747538aa6150c31787ab0796292c5938753152611842f4846b09ae13740d38ac3097e2aa408c8b09040a3f7c47647ab8c5e2c9c08b870e8ea718bc59381050e1f12fc554462f883a2c94261862e8d0b00bc748467989b2136c802462f82362aa22e6c1d7045a345a2d4c053015601ba117c22f1d4d1436018850d2041157e082850a8a1b05743a5450b806235ca27dc0f31a1513c62fe85fb11e913a605180af14c513460ed901e88e311c4097813114b5122e0178033048111c653c814314bd117e3428d34879b07bc620435b86b62aaa1e3c36306c22d121d3c4d709b62be21adca9909ee2aca157cb5315be13dc59a429596a62cac2718ace838f15542f58e12833f05840c041139b8a3f0c72240bf82261c9c08985430baa0abc05f867b0cf204840f440bf855e067c1d385ab022617a42a185d5091e25e405f842b06fa048c1ad40bf822637fc747854312f20b2424784d709ba069415780bf0bba152c2aa85eb09b60e0c70681db0852116c13f8283038e035c8128295003a0bcc3ba823b00b20f1c46688ef01d220c21e3c80514ba17342658aea874f044c26b854309ba2bc424789790592069c56683a7078e08040918a54878f112c5a58a3509a2135c26c87ab11f623dc47c88c1119a10a42fa860f04a223bc317875d08be1d4a1d3cb4b168a04642648ab2855f067c15785ad0b62044c2478b4b0a8625e459e84cb02322aca157c747022506ce1c181b283d3152c2a185b50b7213ec0f3901e83670794706419f8226150c2ea81e90226067c2a185d5036616c433d81270cf106ce0cf80bf0226150c0d9835b008a012c12689791ce240a20d9c55309ae150c26c83c7036636a44eb41b38226141c2a1854b0b66067c70480bf09ae13641e681b3049a3de415786770f720e9c65884e3040a292a1d3c8f7056e26b2157c4d7055e20342148a1908ee294c59d83ab164d0abe1d390228367150c089819f0bba17ac2ea804303c609240eb822b04fe123c33f82c905e6402c828419f8a0e044c2a585430b6e067c15781b3091e136451681131962159440b855309ae150c26e85d50cfe10a4164872d034e288c4da85fd033207bc56584771b520fdc1e589f506423e1439c84e88367044c247819f0a12136408985430a960abc65888170aaa135c26e85d50cfe0b240db872d034e08947908199051a24ec16682d11576201411c88a305fe39c40d98f1114b90abe2a181130baa07a624781230cfd067e089848f017e07a40cf84d70226141c2a1854b145223dc2db84d90baa19fc164811d135a1cb41468f7b12720abc5778ab120660bfc1758b1e855f135c40684291432154c23b89d7077615da0cfc4d70a96150c28385b7022616d40cf83f709b20ffc26d83531452289c23882af15d213dc5688cdf15c60a3439642af89ae23dc26c8a27101a09141008939149a13dc1578a4088e3135c47b84d9144e203455d8ac5048a13dc49c8ab9055f06cc026419f89ae136c4eb870909ae23dc0cf8abb147e2b0c10183af157e19dc565419f89ae23dc406819f148607fc523867714a611dc821419f840208145738ae5075e40f205fc54b09ae150c26c84dd09b60124023809f034614bc0cf80bf0b6e030420080c507fa0cd473f82af1016289c47b8a2913e22974286850f02f205ec81986a90d9a126c50280d301ae28e453e820114f50abe26b84db00920cd426e8047034639a428583071ce61ed205fc04909b2135c023852f09ba044c0d1854b0aa6150c05f80c70b660abc658835b0b5236a41d390230cee0f342718a4b040a2c221e6cac7147e0eac56143a7874e138c1d48ac6874f292c1d68b2286b7154c26b854309b6122c1e48334855f012426c84d7008e14bc2a1854b018e16cc1258d17017202fc061824309ba044c0d184d1144e23dc49c81ed0afe0abc5198a97147a297c54c8205043a2a8418686771a4a1c3c55883a713ad0abe26b84d9049624e451482432066) (ReplayFast.packedGroup 6 0x21403f83210bd2175401c85cd1c16297a01cc3270b5e08ac7308679010e02840428037007600e404f807f033e0c3c5578a9906b62aac1898433067e0344391800d1d41067e04380a1010a027c2ee85eb14f2067c52d422b84560c9e04380ad01562bac0508a6b0b9a0214556809f0bba17ac0cfc19f050d08ae04f807f0642154c1bf822b064e3ac42468e9c864f01fc19380870156028453184e915d229f41e784350e3a0ebc20e8aee864f021c050809f04560dfc27d830f8b621454539422b810e02ac0428a9b042f16c455a417780fe0c843874087810e293401a8a39010a28f401b807f064217a426c84db0baa046c0828a53147610ac1ba8d0b06aa013c23081471fb1021e51c843500fe0c4c51c8087149e029c51b86851476032c1e881470791021e0428a3d00fe0c4c51c80370076021c51b80a5148616bc52a81051476032c10b80cf0d921ab41158289061e138c1934087810a28f403f83131472027c3428a3b01963b1c1e483cf023601fc19085530bd2150c2ea83cb1d6210aa042c03b00fe02a405183c7010a39ec51b85af0b9a295452084e9149a0c4c27b808714721a1451d80cb025e05dc19f83eb1ccd05de27484351499021e0548085014628dc0178e91010e021405483c7014628dc2e68a411cf616bc52a84e9149a13dc03f84d709b2382451f84e30b4605a40bb88968b4728ec2ee854b0aaa17ac26b84d914920ac409981b7112e02343468809126d02162d183a7010913ee01984fa879300dc01d83c88b470f1c05183a70b6229ca27dcf0d045513a61ef84d909b638721e4c3c9019d0cee189833a899f00dc06643c98d9a1c8419d43c789d21f341d3c02f00b2342a19ac1bf03a2073419a407f8c5e108403f4377897e2cea19ac4d709ba068c55d422f817208ba041ceed0d4501fe041862f00fe0e9c59c41bd8a96155426c84dd03b206f466f8269018e3672187ca3f1cda29120cdc1d3039a2bec7368ac6810f00c4685407f810618bc03f84cf168501fe03f84db0c5e135c1be83350106154c2a183c90b5e021c57684c915dd021e041807f0c5e0df42a184d709b60cd42a983c9010e00c4187819b078d0c3e6e08376833705d41838e62810f18bc03f837d09ae136c19a8d070a86154c1e4830f010e020c2d787cd0746136473087531936066c1e3c5ab168d0c3e2d787370392070c55e8f891571066e0cd820109922b2a0cdce6500ea0d8440640878f72020a03fc0830c5e17742f485eb09b21b0c1bc84cf00fe00c4043819b013e02bc054804d146e290c2d185cd03c60c3c13f419b8c5e1b0c267837900fe021c26d84dd0062007402784d7066a0e8c04184d9033600f4071868714da2944736826f0b4601c45648adb12aa1acc0c18f6083371b0c03f80870106066c38c84db09ba18bc018801d009e135c1bc83350746133c04184d91ae602ec2d1804d078e06fc26b880519ca13ec3e5802d165e20362648b30900b17742f5827f1cda13ec36e87cb8d461ac403884c314a1066e018862f099e020c0ba85dd0bd21364135819b1ae6168c187c43f1d7d066e342810f061d021e31786c306f2136c26e807f0062007402784d7066a0e8c267808309b2069c043819b078e0fdc674419b89f6028c01387b91dca1acc357854d0d76038c343826b04de2c7456d813d1d59021e018854b037e2adc0cd804d04ee031c043407f8d86135c26e87cb034e020c26c862f1cc2326c1e387531cca133c3dc862f099e13ec04180a309ae136c1bc83350746152c26e80511dca1acc357854d0d7606fc55b819b0066084400e804d00fe031c04381370e6e09a453f47cb8f961b0a38cc6850e311f2e041862f099e13647308c9b078e1ee438c80830152007c26c862f06f2398464d8e6509ae136c19a83a3099e137401780bb003a013402781bf0f951f3605780a914851f2e3a986a30d6201c43dcca510992294a1e3c3c7165e0dbc599475381c6036c541471994da132453746dd805a00ac56c46c39686020a343c0e301c22bf227dc021003e28fa0cdc1bf1a2e2ada042c0b11d19020e317819b09f6020c81885dd0bd61a1c042850b009617346ef850d050d1a1e05b837919be14567408180888b0584346408389f6066c041811b0a86175408c8105088a045c33f90210d86157a27dc62f033614542d584fa833718bc3438421155e2ab4212819a8d0f10841d39035156113ee04184fb156918b66b48d0a89f718bc21084fa8b470f7c67444fb8c5e13ec28a862d0b4629ca316c4d706fa175406285dd09b2194c29780430f9514561be808489f713ec3e640858aa6135c2a184db066a123404244fb8c5e13ec1bc84d709b60cd40628d750a96150c26c83f70b6a33a4539802f0a2a1d1472f850d085e27922afc4d9005e00cc5348a7114de298427b87528a2b17742f4818102ba112227dca73016e00bc2a583cf0bba060427d815d088a1a1c402444589063572042c1170791020e3178083010a18bc22284d9079e33a43dc44458c5e133c03e855f0c5e108426c83cf19d20e9c21785530bd211ac2ee844500fa408424a87f0810b13641e78ce907b22aaa041c62f09ae136c041808515560dc419a83a30a2a0e9c2678ab1147a38640a88a790c5a40d228ac4d919d201f42a5855307d1066e2638ab0810b18bc26b84db010a0de426783350746))) (q (ReplayFast.packedGroup 6 0x184c16b8a8d10750d2e42681fb12c50d1e2c88df10696024c175824103ee07cc00e42ef8ade326213fc89f03f6281a105cd671d123d0a045c407047901b624c849500da3d14045858f1c6e0bbc66882cd041620dc42b89af10fa11e451a88448417163c17784d90c461264249827f04161144444420b8932124c7a2858f05de136413f883919a2216471b82cd08f228d4423408b80da3d1431184950932022c2ca8cad1c42394466882cd107606dc34788a108f228d4426408b8fae21e2036c06d0926125c5058499114607ec0db820b059e022c5178479146a25ea108c0d7017f18a4800408b841601b424984971416126445181fb036e18a424a89f31026181c045858b0d2613ac513897b044a23e2045c497041601b42498a0b0932228c0fd81b7145a25ec7cd88f880db082c0368497092a323424c887f0422022c05f81fb132e23744fa8f9b12bd02fe2b7869318c9022e0fd8997059e27dc23c8a3512bd01b610584970932124c05f827f111601b405f827f111606d404583470c4e16447ad834f009a0ff46c843e181a6332c76441b5836a14847c6434f8c4e16447ad834f135606e4693430d861a1ec43a7434f8c4e16447ad808b06960e6c7d880bf04fe272c27c851d0a32281450785070ab6155c1c58477017e349c0c781910cae139c50887390c0e1ccc66b85ef080a118c0738d0d133e08cc4b3408b8c4e16447ad8f691f9e37c40ed851f1a4e0fb4045804c84ff189c2c88f5b1a3a0d3c6e381b9047a1794207839b1b4a0fb4031859a847b371c68e81db03720d3c31385911eb6376421f8d27188e0fb2105c4950932125c249820b0c4e09fc2c88f5b047a24ac4208d1d069e035c0dc8f0f081e112211ec591050a32440dd8d330696222c175823d01260f842d783e884ff125424c8497191a21fc3f7892105d6035c64881bb0b26373c1a68fb1011a3efa105c93b1416204c451817113e507e62fe81990aee293451c82ff1f4a1bca0abc3b102ae06b2036c8e5071e0fdc69c892b03f228440368f7f140107e66b3808f0ff2162c1c783f707c6189c1a38d3907f202fc3308ef91f2a07f40dc89ab0a420132036cd67011e162c1c783f707c607b453e87f9017e0b142b484790e761dc43b986e70dda1a7c105806d191e326c18a86271f62087c167899f0cce07e477c421f80fa0c2410f828903560a0c0b4827e94fb0e3c1228f8f1255197632e8ffa94f70ae41698d010ef21c0434d866f14ef170c6214a7385860ae44a04a71819605140754a6d8156070c54485a894d7246412288ce94cf2d9c1008c3094c7198c7d64a6181ba03322bbc2b71fe11246248857694bf19747624a5b8bf636da528c06703f1293615d8cea949717ec81f4a49806240aa18cc54f0631291626e8f3887f30e3c1fc43e18b320f8219dc35d067502461cd809094830b146b643cd85c20f3251fc1c11c6112e634784b88763028c74c42e985d20ec251dc0a11f9928e61288fe4946f19647b1473f8bfa1cfa51ac5fb1e2528ce32e8f5e9453008c75149b78706079456a49799e820ae4162881e92ab1a6c38082511c7614cc14f49378c2a14c240bc5550561203607e8d108f2f00bc01a83e50f2d20260bc86e4900b17fc33f47cd859210f23dcc0350062186c22a8d028f2f1ee43f784a30f2d1f2e25087ec8f73128425287888e6f01040c041f983f2007223dc85508fa218a1eecfb11a09026e2908b48812f0f7404d80970806018c2c6847a8e53128424a8894841f02e46c98097071e083a041c01f0105033e09780ce8393072410a8e308e47007c05086988e330a5c70346c7880e186c363470f8c5210fa37fc0a91da90c3e15d8251033217f43b786f704bd044e2fe82bb03de0c3c39f82fb02251b9615b8e45051a386a361c6c318360bec60046c3860e3182343c0df019d02460fb809100d51a16170858d03ea08e229ec73319ae14f233cc04d1e1a0794328462f818e1ca478686508c3315b42918f06829f2e0410e8bec827b04f40a78bb28b4709441198e6b1fc91456722819919ae324a280cc4916c6081461444fb8cee2ffa25cc56f0b1216d225bc2511c1d12d62b785ff0d2619ea259c2bd083d12b615c841f85ba107a254c5870c31107e0f8900c882b0afc28043278ade0c9a1f5c1990cad0f360fa82531a6606ec3138f170ed90f1e22686110c650e9e0a38b6c86e3188470043558ad20f32037c051014201bc7e6419f833e013211ec0930b320bac11e82370ab606ec67d433f9b1e18da193c6931f010c3e6e282bb0dc9085e37f8e44833f3d140178035042e067c3f78cdb073208ac40082eb09323aea0cfc0351e8a085c019819f1d760bac20f849b0ff108ae019802f0ab6153c1204217842e08ac18782eb02e612843f384a901ee1fa2187c30f0f1612cc3c4430f896e12e43f3422b806a00cc0188629089217b4206828705d608ac25884b90fd108ae3c484ad0f19085e01a8033005e00c42cc8cdb07323c0c12082eb202e085c25b84b10fe1085e3c584a90f19067e01a8031095e12d440090190ff103461b88fe2814b007c0138e6e810f0b6416889148077105421185ee807300e40428117010e2ab4053803a810f021401c8117042e00e404281171536029401dc3a714bd00e6042807f064217a42ea8087015608ac01c8e0b153500e611580870142) (q (ReplayFast.packedGroup 6 0x2e2113c2270462157209fc13f170d04de09b8b851772050c5eb4137874e2dec09b8bac874f04c40978b7282970e9c0a5813b11e1258e35886fe819f032c067472990b6125442b415192c60542388c40d0e21155e394855710fd1db62f6876c87432dc41d043a781ce0e9a272c56109c9171625285c4819f036c0674723804e1c8a53bc2d71c79299e15c8d8282cf058c6f4409d82ce02721cbc64d1bfd0d261cb8348949b162c7e2462f86fe18ba041c0a90105157e01a855e8ce717ec3394a43989605345ee413d972204f45b78139170104fe09d813f16e901be0378c4a8d8b155c362408785aa021a51acd3d097a12fc61046c382ca0df6361837c8327015c0c94a2d868e2892513c55b031e349a504c2d705a6241a0ffc1ff04062d6215dc2c70576263a4f9cd1308dd27be091823a92c704fc09d8b76817b02f40c043d587aa320a053c0a701662e4a0a8cbbf02a22e2a11ac0ab015a314204ec2350139255605180a916ad254623e847712651bf64a88c5888e311c437e4951986a13dc627494997122f640a18bbc92770bd4625491b8fca11dc3ff48bb88ee23b2457c91d08f2246a11dc23b117521ae022845a872b22bc1ca8b7d026e2eba33ccf4b18b10e56098812f16ed02d605a886f08f221aa05cc0b90cf101ee2048f1880b7016c03d406b872a01aa1e1c5430aa60f0a49bc2fb17e524962a1855307950ab672e82ac8e73079439c4637842a08645bf463586ea0d5a2dfc6350b7e18da47cc95708f2254247bce7108b523d623c847d139d23ce2b984f291cf068471588e691c30ebc00241cb80fe290c5728af10cb62aea0a2c8e10396074c61940b588ee11f444940599e8a188c4798058813305145ea4059816a016404c8e14879310d406583c891e7394474448f1827e2daa003c87d10f221ec4228ad710ed001600380050017008c2a686b3075e3acc0058d94800b1acc00248e789ba17ba271c1ff087d00fe01084e306d200fa470cc2b039a318a46fc0cb14c1075e01981d70099236e218894891a701840b3810280df08740374739805e1ce2463ceb500f522ee5fc8c49060630f240cc147103122be5ed8b8b02862efa445c4bf18ad22062658c5690e7315c28dc4c918a50df661e8bf905fa312a1a9c37d062a034428d835289cb34d42fc84e48477090c11d484d8b263d6a11dcc5f060a0c04600406583ee019411d4847840210fa305c2010c150bc610c806e81330bc404c48298ae2352a409c3750872116a362c49913dd0f4e1e98eab0d8a0cea0e1cc37038630f23d8c0511c650ab6156801c867f17cc161828d067e08a21d3c13502971ec40a583a68f632de40a88ba887ab0f541e88b9e8a0314045b08a66869316541a444eb8c0213aa378c6910de11e8e2fd8cd8882b07bc20a479b85f635ba13fc57b04fd1d962b4900e831700bc623408183160682000c0290012020400086988e2f03041bc8ed88b2f1c5c35c42398e62094c0fa82ed0c46165c1438239048202e47108f0a8e9f094415a85fb126d0c3616782b506190f8e2cc83e28e77267c24989a88e7302e40264733806200cc13e41db8066076c026418d831a069a28ac2510576145232dc2050c17138c21f45fd8bfa129424f8499140117f62fe85ff912a124c44545fd893a125c44045e5840a01ba2a0c4c50986321a245c5490a82122a2e2c4a3093e279a2cdc59110fe126c4454591894a128424e88728aef32345aa45578942125c25288748a43138c1b48dec89f303f47ee44e78a0e114630689b2887f10fc47a8451118e139c23e847911a635f447344e789ce23dc15c82d3093a237c27c87790e021a6c53b852089f3139c47b84971a3e239c47884a1032a236a228c4e708a223da278c1af0ef110fe27388f7087e139c47b849d11be12247d784a51051139e2ab868f117623d416184f9115e139c41482d502f223d42ab84f10a421c34185828d0aed139e27388c701ea139c6e588c689f3139c463859719a1139e2ab84e711ce38bc27c882889cf139c2ab44f989f21a3c47a458f9c360a8227cc2d102f213e42f982b90a421c34185828d117515de34888f28a431c0434d85210cdd155e3118d448a4311f423c88d311ce353c71c80e70eca231a28fc251056a0a7a27ccef711e5139e3478ef711ea23cc23c82b90be619bc3b4853d0fae20a2231c5ef08560c8403f44518f46129441482e3092e3964473444985ca1a2221fc49711cd10166528daf0541044e128811287af1da480e43cd8b2607d417081bb0e620f346af806104810d3e307806c869715ec53d4347893a125c4ff42bd83760d1a13fc2d31a0232d4150423d80a603aa10fc0a11d0905260a4806e835f0af44aa4195881a08f20c9c0cb028603b202ac6150c2601540fd81931f2a28220c9c6130c2a01540fd82e303260d3c129860b0b7e23846d187710ee61bb434f81950e622494695824502ea087c0b7419581ea01520c9c2c511c1015630a861304fe228402a82c306950156309827f11421014398883b0b0618541a785c50b7e196c415834b0ad2368c0f68d2b048a1b4c3b887691a2a02a402a86e70dda08243cd8223032a064c0d783d70dbe3b7a13fc613080a1854442878f0c1a09fc129860b0bfe0b246de44058c2a184c442878f0c1a09fc7798256869f1854309834f03f60b5c67f8924869f) (ReplayFast.packedGroup 6 0x136c22a885f0bba150c2ea8f81016a0dfc2d780c7080618bc05c8a8303ae0f3c018810f156e00e42388d5d0abe000455a80db150d02d609385431f02009401385dd0baa073c328810f1aba116405c8a4908e22d3c0b780b4839f009c09385431f02009409183830e722d3c546810f2056357448d84790fbd04e603f835d06ca2cb2012c12700fe0c843a985b5004e115426c84db10be191c541864b0c1601fc0918699004a2c045598a5515e203840e788e0804b049c30585b50d26048c34c8691004e11542e6864b09b2136c42f84d7066a043c6ae86dd124a00c40128d57123604e423e803e924b043c2aa8d0b1ad217f236ec37f00fe0c842a98e9d1552010481545b58a96150c2da812700fe0c8436e87538246249236ecd07024e150c7c0860b02461b7481c88ba8dbb049c31f460b824e009c305864b0ee918fe0878d5c8c17049c5a745cd8a86152c2db8127004e191c0ffcb4f156a132c59f417782f60732013c02702ed071653485cd0db9009e0e28027159217542ee85ad0ca507160939027004f178c23181110bc6118c0138127024a39b40e2864909ae291a0e5c1cb0c160c1450441c5804e049473681270bba1754327863f0b5e06f4579836715be1d4c015807f004600c401a81c5155e0c145458a3d03fe29b2523ca090b622a6a3a9ccd5017635ca1b3c07f00462c445488753148e2afc5728ad306ce08040158a6c804f178c2318a7f1cda01fc26b8b9b0c92009c093904d141239e432d904a941301fc26b8a089537072c182860b80fe135c5238abf0c162c5235dcaf3060a2c6234cc085153602ac51e40279d2e28f2000c02700fe008c34c86bb00023792059c085155a02cc54d4aaf963601fa45fcddd1c0a22fa53fc12502ed1d4e55080e3162107163a981c494d300b40138a6894f32cec2628ab094132a5c5508a3d0cb62aca0e2caaf01be29e20e1c0450086383209cc139153e037453c413981b6038453f41339412247c1678990825f07140e14099825e04cc04c8bb4826704e40998baa825f300c5e3812f17c12c761de86e296370d741b38b2e9617101c7528ecf088518ce3068de70c65297e52f87049613128424b89ea87a70f4c62846ef8dbe1bba1e9cc4f172631341e98bdc9607288c24a89f495db186c22a8aec945b28b46fc445788ae0132194cb5d06522fca516c4c30982301a33bc677145a2c0a33bc3ef099a19dc2608c089607307c33b8c0689f713ec5fd4afd8c1a0a3412882d31f7633da399c04305321cca28fc7010a3d2be60f7865f1ea50fb6017803507d9197626a857f0cb906ae0d58f3e95db180c32a4aeb8ad22ba612281ed041121362b48ca08f8f180c3e38dc8857b189c42682bc94f7160c53d4ad18c1a3e421abcce106ad15d63048ccc89e715d4199860909e503fe171825301fe2b4430e8b16820304040b98e5895cf31e42188bc888c717742314ae39a6a19b42b4843e95b7141c2df481783ea09320b7c16f04d605b22f5cad10bd6205a423c847187d2b6655d8c2e95ab2f540a38bb48bb702842ed4131826238620e2c1c5039e30d2568c6031b92094c6d382b0959b077c13e44638baa17ac2f484628a832b342a08ab8959b15046124ac98baa177432a4847966e30b44238b648a9f014c02b8b568a8f151c2a785b680d707dc0354ac38c06382a2a2c54519c63a6a478c57111e11c261fb858b1d861c22322c22705e518f6322863d0bdd2aee2a485510b6d2ae62608c20926f2b0c601893717f516f67708c4905f2312a0c9c1930b7a3aa2001c7c71b660072000c00900021a6435f80031be51cee708873a955706240408f1691773f7c45d87aa8a2b15a428a42ef82ee0bba266ca2d1575131e26384cc9333219415b88308b832ae42e0432984022faa177c2ef065117164cc8aaa8b3b180c6d045058af60d1e2b4850486530d1c6a685c5068e170455d8aab0b3a25e42528328899b31dc60584cd18e5175e2eb85df0c9d2aee55d84c3098a321255dcc230982307a2e2ca2d068e26642ce8d850b350ffe20083ff0099167633280f702563314290c59d1575131e26384c9099631c20e6c1cd0a41166e2e2859a958b38a44cd4ac395860bdc17a8bf095872ff41808bf4957b180c6d94a2d897612fc25e8c1c868f28b41a34abb8b4a030477d4a2d9a6e17f2259c1910c310d1e2598347145a284255cc4bb097e3022263cc09098e301a516c4931459266625d84bf184912ce25985c113320b1470888cc9557309c2618c8a933312cc15c85c198ee130c60544b388f212cc4cc849d135112ce23e84790966274415c8aab0d2a390c50c8d3512e214d618788ee89672ae42e082d3057211f423c849d12c2270412885fb1c8614d44fc86130ac227ec2598c6912452ae634a82b9155731e42648c0e955302ec30f49518b3a25421edc3f307b52a0654082a0954b151c2a785b8807f01fc01f8a2915892a4e16b8c9f17812a3e2ba84f2951b01fc1d783a9149d274e6b589d290130b444044a8985d609f22b1c60d05a609442b18ca4812f02ec04b49518b4a1572457c951115d0fb62c583ec950701fc1b4835d16652a0638186f71e990d2e309834a8e930e2c3a446a584921a9253ec2d305ae20d2478ce2d0b6d200e2b88f968e3b0b3c7f445158ac210fa1d3c5650a290abe38e8aaa84630abc40140b9805e))))) (q (q (q (ReplayFast.packedGroup 6 0x53e31b814e85cf17cc33542bf8b160fa215dc91f12b2275c78f88d8855f15a42b388d0854f3cd408a8dca852b205c0e3429181763602000c0010f8d0a3e000863c85170004322428180020d1213cc00112a109b60008520844f000411340658002019212bc0011df5083e000820e812f000404b4231800238a20ffc00114c500ee000803a83d3000475b41e3800240420edc0011991075e00085c683a700046df41cf800234ea0e6c0011f8d01a6000806880bb000402e41cb800209b20e3c0010b410716000843a838700046e441b38002174a0d8c0010ead069e000855c834b00042f741a385ce24f20cdc00104ad05de2b4856711b104e615c8138828b183c148850f0c6104ee2fd85f912a504e629e83d682670b4c42d40b980022b12059cad5026a04ec5d540858c1a37f203fc00104f101ce15a8afc80bf0d641ab404f9e86151201fc7090b7500e61c483da804f102c55e4025856a158a011c5df0ed9002e30288f2800b15a420a40018baa150c2a9807f0642009400280010016046408281170cfe35741e581bc8003001401285430baa009c0128005026601fc19085530aaa137426d8001018a0dfc0828117003a3a746b48e3e8003008c00280010bba152c2a185b30b6e1d2c81084450d29009e08c867e80470014005807f022e008c1d781b11519008e012807f0642154c2a180010266001408b83cb0232071c2ea867f085205dc0f081b3001623e43d582bb14c9002e002802500fe04cc0118b4b06d202e408c8105022e2a54529800b00a616c459d874b0a1a0eac0568ed7025a2a1435786b901961b4439280ed092a0fd2011c005004a000426b84d903660e0c02f81190289002e01280231cda0512002c027004a01fc19080051c96342a002c4d709ba002c283803f009e00140d38a08800b01fc01c803f009e28f41d78001026600940028eb9085a1b7481583cf09d20aba027c4bf007100fe0128039001610a42a185d5024619fc0e388bb007e23e415d84bf154100fe00084d709b211f423b8a2102722872002c0390016141c000807f0642152c26b8543007e2a342db8d5b1c12001473489d3153d0016546807f06d20214265819b149e2bec0708004807f009401c842900fe150c2ea81230cfe071c45d803f155a2a841d482bb11f100fe2ea80250a8619fc26588bf161d002e01c800b097e2aca005c0010266002c0d985ab03d1002e09980250072000403f84d709b2137426d81a315662ab40d9803f070605dc0ed8365075202cc02f81bf03c22a6454f8a97005610a400e804f034a28f452e800b00e60a3c46a41a5804a150c2ea81230cfe0a043d541a3804a132c1bb4039804a04cc0d184d709ba06940e281c30246069c01c41c5804a16c45a741c3804a04cc0d18b4b004639b43ba4023804a01fc1909023004506960128a788347009400084d709b206cc1c1805f0ee905de00088708273142450b41338bc6009423140b9969e009601285e90bba02e400080452026116a05cc0b9004a009e00081c3006a00cc01885dd0bd2135c26c901310d610bc3fb87f30fea1424749835a804b046c0128027083a16c40994027823604e2012c48f0236009c0928127004a135c0e54027827216ac0134139883a39d2013c1250a86049c26e84d7034a00040e381110a9616e4268841d004d04ce55a84c3168d00fe0008b0c804f22fc1b340259cda409a000c07f0642154c2f484d70a86137401f8043004e05dc09c8647000200944028133079616c40d1846b037a00e2000c1770a8600944028177000106f648d847908fa1f7a09cc553007e01fc190813902ee0104022813307da3a7209cc1770a863e04000c03f000201fc19083c3026604146ae8139123611e454687de827300fc01a813902ee00bc03f8b3114de2cec52983130f6104ce08b8000816b0afc1aa403f807e05dc00080b5018a0dfc03f83210aa6155408281171d3a18b471f403f807e0a9c05a403f804a150c2ea80270c9619ec01f40b5816a38240008027016a26dc0de874b02ee01fc19083c3004a150c40281c70a96137426d81c52042045c0b0801d151a3ffc04688bf02662c1a0e2c07f0642135c5898aff16962b2c8118259128a25d20dec027000206f405ac027016a191c28541bd88b21d120bbc11b000105165898aff06022bba05cc5e90baa01fc1908e0a804f1754000807f064217a4705402582320002011c4d7102a10fa000c0b91d1e0004012802702ee150c40281c700fe38240a28647017218ac01184d909b6115442f81c5117e2a8457b8abf162a021407081cc82ef10740134145804a17742ea80b90ca216bc013841d03fd00fe0e3803e8173009401385dd0baa192c32681e31cda02e41bf80c7037a18bc767807f0642135c26c8295046102e605c80270c9607fa05cc0270002192c3268e6d024a01fc26b8b1916a6295c32d8ace816b152c2a185b8807f22fc58c403980fe0c8426b8b1315de2d2c565902309c5009601380250002192c813402580021aec55a400180fe0c840938753024e18fc1938027024e00940008e0909b2136c22a885f038a048c32586470b622a0c01c8a8d0c5623e405a8aad153e2acc51e80ad03a60a2c01f40b580fe008c04284cb158e05dc59e4039821e01fc5588b3b15fe05145298a9501c20eac0414001804a009c704812709b2) (q (ReplayFast.packedGroup 6 0x4b408b8b6314c2176c36486cd079e1ac405284031dca0fc46284009825a313c01f8bdd00122fe4007809f1786032c051802d16c6047c62b86c90d56118402d816118960474077829d189100b60078c4f00122fe401f8bdd013e2f0c06e80a1005a315a050c053103100b601f8bdd00a6007c0078c4f00122fe404f8bc30196028c36686c90d56037401680a11726058462583a907e900b601681bf014e1aa2051c09f178604b45304009801e00240ba8289024e08ea004c0b116c602a400f803f001e03845ee8009189e06fc023804b025a315c0518b931102314420183cf026237d435f8c1307ae3162051c0b116c600fc5ee8053001e038462780a310322f0a051c00f02ea0a2405140b1911605d40078289025208ea01fc111001e313c01f8bc301ba026c5e1812d020e05645b18b9307b210d41f040a786c20d74629841b189900fe0078289013e1b0a004c009007e027c04d40a382d20df201fc00918ae00fc25f8bf88137222c5fc403f801e2f0c06e8c4f025a00fc5c9809b17ba10d41ec80d30d9a1b0476483da813700fc0048c57189e016e5c98057001e2f0c06e8818807f003c5e180dd0012315c627812d02c205645ee84350196034c36486ab002200ae08b8b6280232f7402981488013313c016800f037e04b40088b63003e00ac5fc809f1786037401f8c51046a0d7c35480090d9a237c5ee403f801e00ac5fc809f178600445b183a3189e04b41dc8c4d06ba0c4c0048bdd019629846c386c88013003c04f8bc301ba06fc09681591726028439183d9001100ae0088b630746313c00781bf01c202a42628c51077228a462640118746313c00783bd07823144626801100562fe2008cc4f0626003c096809f1786037401f8011014e05641e48bdc807f0f44627402b81c202c4008c1bf1451003e61e801117f200ac628800f024a2202015cc3d03ce003c01f801117f2077c6148021008e012c66f8c35005606fc0288c4d0cf2016c3718b1d07460efc7fa8c570136163473b8b930146067470e805f06220c9426486ad18a61a8c21c80db1785067662c8c4f0dfa0c4c28987410649016e61e800f00a200445fc812d079e077c0f38679189a00fc6148021008e012c66f8c35005631640df8add00b60fa47018bdd172637d435f87130e3e153419e851701b6038c627862b1786204c62940518e2e162c1dd403f98b20db41b4836318a231346278717062a00fa007cc3d00222fe40f38c590986314c007836908423132007c1bf187a011c0258cdf186a00ac0ef8c29004200445fc8b630152003c02886a30d6212fc62b819d02222f720cecb631d0e049c280405197f2036c1358bc2801f00445fc8b630152077c61480470096337c61a818303ce31640df812d189601445c982711786058c5ee80530986314c1568421189a08f435986af0db61b440ce8501024e315c0078148855b0db41b4836318a2313462783df062a10e47604271825a079c0ef8c2900222fe45b180a918b2036c1388c531baa1b3421880d284e3036c5b180a903ce3164023804b19be30d40ef81bf185200840158421189a0da435486a30d9a1b646fb819d17ba043c280423d96c6014c0548e871d661404037c12718ad01460548c3500a23ab435f86df0d9d0046023804b19be30d40ef812d00220564083815b02122e4c5b1850100dd004608c8c4917ba08740ef8c290042011c0258cdf186a060c0158043025a046c08b8b630a02014c33e88bf053608f400886d706221ad4156821f02c22e4a10ec09f1786032c1d6414997ba290c076c46101d90396624812118ad027e0a48c3d013e046462482731275027e0a48c3d15ea08740af8ce7022e00ec08d827716c6314c62b8c35025e0394015801f02be409471f809f016e31445c98ac11dcd08766258149187a046417a8c4882932bd40a482710236314c25d8c56829305745c9826b189604145ee826f186a087408d811702322d8c6248d1b02920e242804415843a30d4137837c87d302a405183e887eb048462443e996c6380c5c943db820e2d8a1d6c10517b901c61d68e1700e109c606c827104ce108c21b81a487772bd406083bb06f2095c2b68c1087af07940ba83d716c60ebc62684210a350f5e0f281e713dd0f2e362855687870f0c24e89c68787125c25084a5139e26ec220886c875725cc23643a9853a29c21c4ce4d087a22fa1c1c65910990dde2b483450dd208221b3c58919a10d9630d81d684430b4c110435b8a3226ac0c48eea85270b247fb422184a20ad429d86f70bee36aa0f5c49d00a90776555818903ba3e7202ac35b139201544e581eb0fae21a20f5c179129e17ec4678f45123206ae16a8d2a80ab253c1ad89c90bf60b0c02a89850526094416984850c2618344e28c69138d01561ad89c9129e1294434836510d2233c65c8769193a1dc437686e71ba234a448c8a6b03d6154416b8ad11782160c78f89c700aa08840d589c286cb1f7407a8d29192a125c4e0435b929e1c9c1ad89af13950d6e1ad8d2f13090d6e4e3835980e60b7626180248527261448c89c90526270c2b082cf1b86253a149c9c91232261416e89c714d60a4c4a742dd92320d6416e89ca86b31f7437842dd8b060b7400288ce86af101c0d243558b0e14647fc42c78bf632e41638dd6868b15a433643359eba06da180c28d0c65) (ReplayFast.packedGroup 6 0x1a040208043008a041c3c680fd025204740cf82f28253034c0208045090e11a41f68402823b00d40178031179631f45cc843507b21e2c65f878881ab004c07b80f501aa125c3e940d581ee039c79b82cd01aa14fc3bf8013092e347c3fd8033094212743f48d1d0fe1035679b82cd0026125c06a4107892e004a06acdb10f41004e0098128816300d401985ab0a05004e08387d71fde01040698035005e011406a801320120472009c0410026060408180b1025d01f603e8131056a1f6a098c2c300f9035631080d4825f1e2c249878c825304a480d87f88253047c2498800823f36140698041008a04766be8402821b03d407f41078c460b9406e40ef85a61f6a070c0410086011475d87830456122c0e782d30f0d036e0f6865c81a7034c01a802f07aa0f9407087e71a7e036a070c49f092603843c440e5819e204206ec253162d035620387b481a70354069802f006a0f9401880dd0fda03943c48737029603bc3e880fd0fd211e4153813e81df00c4017803507ca1e240a580130536040c80a849f0fcd0396017803507ca037406a8fd50fce124c070ce2f0fd1037606a84950fae128c3c6901509361e2a06ac0d301aa1ee434a40d5805e00d41f280d50aed036e3f780d5092e1fa206ac4831d7a03dc3cb40d3805e00d41f280d30d1e1fbc0208043008a126c24a84a30ff220047f38eba81a712842478607005e00d41f2856f0d2619fc3f587bf0592183411087d0819f00d401985871be102fe01a802f006204da058c02f0062052a054c581068d029e6be840d0cca115430180bf0d8e02e41a984830b39006e60d813517c900665268c9b091a20a200bc0170032006c0fe8050814b12247e440a3835e1d7465340a1988a027e2618bf281370414177409194e6255a03ec7c905721eea03dc07d00f625f416f874c80f702444b6807b012238bc4b6409180fa02444bf809b0d16213a04dc09112fe01f425784ab12ba351c4b240918122240c33484a7128e01f415c82d30962213c17582cb18d5024625389470eca22f203ec07d109e02444b68497092a027c4bf407d813601f44be409b812225b404d8499109d027e728895c81371f5c3348694812338bc03dc84f090601ec251895c80fb1a3c252897e80ef0b64168899080eb05e47bb406f8bee0b046d5406b80ba024202dc84310c206dc40f885d051a1cd202bc26708850146330856f03a5013e03b806a807f182400e832d1ddd00b612281ed06ed00860e28446802300440108119172d00460108b97006a2e7c0198b8f00622ddc13a8b8b01b600b40be8123021e2d5c5be803f0022007c02886cd171a0704354402d82f22e2a010c0211716045c0108b8b006a2e7c0198b8f00622ddc00a804304ea2d5c00f810502362df45d2854f019600b45ce835d06260ebc19187150d2e060c027402d80622ddc0108b8b020a2df4065802d172a00d45cf8043007e10845d1843304f5008600a80430042013a028c043002a0682010c021173a10942108ba509922e8a010c033171e0704010803116ee036c01a8b9f04ea0d740288b5712aa081403a86a3075e1ac45d28e8702222df2028c125174a01442658ba080a304341598d3100662e3c0e0804100860114463817500620e5401a8b9f16ee036c53a83a3145202bc004804100860edc1df824d052a089c7e58978807f0d741b08b9d08422e8a016c03f005a00c402080430f8218a4585403f802a010c01f804f83422e3201fc02d00622ddc06e8259172e0464091810f024e2e2c5ab8b7d072a2e942a780cf0daa1b2423b8962805b00c45bb8035086a2e7a015c2c1058620ba006c427025500260048c57001a046c5fc4009801a2fe40048e3f097a3142007cce704e600ea006c4c318a610744454009801e2fe400484c318a500260078bf9182e00345c98009031500360068bdd0222003c04d400d801e0034073807d02d90036006800f17f2222c57a8427082e01fa006c00d01ce01f40078c4b082a05aa006c12d001e2fe41d886bf0d9600340088bc2801b0034015826f187900ae0078bf90606312425f806e801b30d40078bf907621afc36f86cb025a00445e1802b001a06b4097826b005900ae0078bf9076204b435f86cb00222f0c01582cd06fa00b62de800f17f22bd40f4812710e500ae096800f17f20ec435f86cb00222f0c36f8c35147e312c1358c3d025e0c0c0ab8185030e31240078bf907621af435586b100ae04b425f80eb18ae0a7c094870516c61b9c37f8ff31d0d004606d8df6801f00240078c5300222e4c0c58c51097a387a008c00f18a6027c5e18009002210d4627803506ea3c42008c07d020a003c629812d00220dfc1bd837507a500460048f11020a027c5e18bdd019604b401a8c4f07b2004436680d480231b043908ec91d560cec5b18c5100a23132007c3ad013e2f0c21880df025a032c34386c90d621aac08b8b6300a6004436a80eb02c211845c98c57043e048415b8c48801300245ee8105001e0a240048bdd021e08ea004c009001e012c096802b005a2fe404f8bc301ba045c08d8b6318ae014c027842d1c4900b6015848d111500ae007828900562fe425f806f047500ae007812d013e08745e1802d1726058453086c90d5600ac008cc4b013e2f0c10e80e700a600441d480e4805b003c04f8bc301ba08740df80470096))) (q (ReplayFast.packedGroup 6 0x414c4f041db926a124c49541d59c8611fa0e2c2cb117e01c20e0c899051a212a0abc2b502ad060e0c183ca82cb15240e040ad85d602b20aec5f5192d01ae034806a801f0594007414785b229f208dc391063d045e33b85408217018410740ed892e128442d8cbf10ad02f624b8f2c80e305740ea815d00e231d40628ec7017a2f24065810b022e03b46364117817a2f242108c7915ce1a1a076c15d022e2d9c029811b18f6042c05e8bc90196051c35786d101d9051e05e8bc9099e3aca085c15d038a1b24355815d021602f45e480cb00a603b2038c15d023631ec05e8bc903b62f8c065815d028e118408b807116cd076e082815c83ab04145f141d39c5e15da05ec0bd02bb303c25f84c318f6107463c410b822e2d9a05ec0bd18f212ec0e240bd82ba035c05e815d01ae074c0858be316ce014c0ae843918de10b41e881d518da0cec2cb8ed683ab075420d8c7a821707540858c7a83ab057406b84bd03a738fc63a415d9d960364096815d0d162e5c210811b18da31ec08b8b671e023b341e783d918ea15dc637837f0755071608d8c7a8383154412b41bd83222baa0accd9719d2340a056c593037632440ac8241069a0234026407180a602b403841af858626cc6c78ca8835b39042e4873e83430bec104419f892e26520cec7290932128c4c94185830e38bc41a8185093e242a0c5c5f31cae368a0c3c187030b067448a8185135e244a0c2c185033e24320c2c19d122a16247d182cd03421dcc34f8ddd03160c2c0bc81848317062c14688fe8343062c6da8f83120d067e0ce8915092a242424c8e51106906760cf840d09422424252890f1069062e0c5819d121606844888ef7092e24520d0cfdb1219067e24b890c833b244477b849d1229062e0c58910832f1234105418b906a3bdc2528914830f2434249890a830b38bc41a4183811617f2081c103025505f671f812a82e70af405889fa82e30754566416981ee1d7a071c68f0ea102be2fa860d05a60ad4128828d00e6009479084b71f76050c071870b0eb6065c18489b3015e144471a415981ae3d5a0abc17905a20c2c0d7870c829706447a6414985863fb4653414384a20b4c15a90071471026e70c82228023004404d403f802200fa028c01100a104fe0088456800300440004137802217aa001c011000504c600882ee825f00441ff412980221a9208fc01113e504760088f32822b00445134107802213aa077c0111019039600883dc81c3004452840dd80223b4206ac0111aa1034e0088f10819f00440ed40bf80223532058c01102e1029600886f080fb00443ac404d80223ec2022c0111e4d010e0088f28808300443b34035802235e2019c011081d00c60088d60805f0044693401d8022343a00ac0110039004e026801181a6004471f811f0026005401780310296125c3c64011802a00bc018816d00223e5401a8175002600440698041008a00cc03e84030726010a03ec01100260294021c1070f861ff403987d2806b00443998033864e048425a4011802600440678811006a1f2c00980d307ee00cc3f240358022034c0678043102100ce30987c900661edc5e087790e0208cc3ed80dd05c618743994033806a00cc0178a5913621f6c07787ff0e921ea2021ce3f017e1e4a008c011002a1874021807d0f76038439880dd0f5a1e14691879880fb004430e80b1008601f400980150586035406e80e5059a05ca072c2c30f46202c3e78e430fa9037617180dc81ab004c008861d01a602c4021807d0c26005471f80bf002600cc018878704a61cc4141878305121d843c040bf802a034c019802f00620e5405f81790b56252427b8bb116fe050c5e7407d802a004c0db873101ba1ecc17187a50f1e05e453b4043802202c400a80130086039403e874f092e1fd43af87fa80fb004c00a80110162039412885fb053601f406a40e581c20d2c3e24043853601f40098043094a1e12021c5fb04a2010c06ac6130a6102c601a84a8808712943c740118026005434080d300861a5414c80b10e660b3408a82b900221e1407287908023004c01980311512004403d80e10f5a183453d4011857200bc0088013006a00c43a781af0e1a1d7406a87f7092e33cc3fe41158e660b34069801500261a0434a80b100860a640198031022a2a2417187af0f761f642c18ad10bf6183414683010ef21a6c03e8a930992374a08ac0130f0a1e1c3c882e10f061d543c040e58bf60944306848481c311e423e87c31a9e1ef206ac60d051a32945ef8bc511b60c2a058c02f006204b471f8394802b005406a80b101c203946aa87cf0ade11dc3e9810f1c9d039669780b181aa00540588d5501c3004c34080e101fa03d41e540e1802a004c25087d0816306f407e87db08fa1f3a00ac0e700260b4c08a853f0efe0394070874700260b4c68f80150086068434080d3016216ac3e2880f0f4a33f47908e8a81cb004c07380d501ca0b4c01a8033094a11e409480050af215ec08e8db90ff603dc3c7411d8026039c25080d508fa1294340802f0d2a047470c801082531e0407b87a0823b0ae453382d30ad207bc6d887050a7e1b9c3b9820d045206441e18cbb100d039616987a91b6214fc3bf8d1f01c904561508db10f31038619381150969035606a84a50025035608280130d02035408e82cd05ae038208ec0d50026) (q (ReplayFast.packedGroup 6 0x371c396406b8ade101c24786070cc201cc1fb8fd1019d01960bd8971053611dc24c81470162024c15f89050b5616c41228c54807f19843038117049e101c522856f02f625c415b806f0a5200fc4bd895900d615ac482871d01b61c12005c6610c0e101c522817b12e207bc32f800b064201944bb806f09e625ec047895880cb002c1e786610c0e101c522856f1f42123c26f84210e1e048c67480d1036a04bc08e400b82f625c41c686610c0e1c9c03d8117049e101c522856f091e0adc6cb800b0896114c4bb84d30aca038c482858d025203cc4bd8c910376019479d40f38aca057457c875a81c7297c38e401783ba061c393848f02f6016c07180170419023e2b58477043d005e20386070932051c14d80b1002e016c33080cf01ae02c4079808f02da07cc49e81750619087e26a821e830f1c9c0c341dd8e4e077212cc48f0d020954393825900b6125c071425984aa1c9c697825902f6125c4a142598ade1a04247860702f619840f782d3092e038c02d8961080e045c2e7853f0efe128468f895b094a060c7aa896a84af062472489aa81c705ec4fe807b1446038c3e689a5042e01bc50d41dd9a5e0772039c39100e5095624e849304aa05ec3a382570d26038a12bc74702f61a3c4b842558ae609543a6868f02f61a4c51142558ae61d34347805b02f625c20ffcbf705fe07fa111c2ff0011088649b822104460bf41838c3e849b2d0438380308453126c24a89fc844f127c112c49913f9081e07b80ec83bb252c02d89b4830f283c02d896682e30f0c4ef414790a6016c4534087828e021a0acc6950c423ea20a2c8a7094627d208fc2b90e021a6c38e85c30cdd03b624181e304aa047a026c04d03c5020e1b2871101f60132037c62506a9016e4d7806f06b201bc041805b1a5e125c462405b80b6020c0378f950eaa061470880b1017903a606b80ad01620562037c0ed1f420acc041829300de03a4146805b0bee329c0c38cfd1a8215d40c88189064205144c8825b135223344cf856b08ee1be462d8d09036e3bc406d8997016206120a2c0ed19fa0644302828d00b617dc33085a3028a22cc47282eb01ae045c0b88d9e830f15cc3a6848f0a0e16ac29285270b7e034c22584cc828b07bc32f862b01da020c02d8cfd1a8215d40c8818906623d343798cd71c8a0b347c6814501ae28044958055141607741c5856b1ea6279a0a2c18902e209f4739801280df03b4149875d0dea03a4037828d0bee0ad412e406f8eba1bd403788cc81d3094412780ed0c0a020c3308d2f135203a408bc62906ad03b614680830cc2181c6978117049e094407681a5080e1cea08bc62b0106038c7d082b3022e01b414685f7030e363208bc62b1a5e020c071828d00b610fc4d68f7b1272124c50280b1092a27c2076c2510c4e23344d68735036d03a6249899e8107120402d407d83d62642039c32b0921016e4d78d2f00b618ac0398f3d1062219403e89991eee1b9442082cd1f4204640418607091e03a42e281170cea16ac2d8828511461cd444e8cfd1d3e06240408d4281d318ac79e839705320a140ef88a319fa1cd444e408380b601cc03e89991f4204643158f3d180213ec3158f3d028a2254087846117a501ce03e828d00b63e84159817b0106202403980e911dd020e0bd805b093226a2039c2d10b1d016e252849700fa01cc04187550c1a34bc0c2805b0ae603b202dc62b10ba016c7ae8e4081db020c03e875500e634bc42d8489030a128442b82810085020e03e807301d901f60bc807d010603b6697881e81070b74041407d810601f40bc828d01da3e84164817b03f3125c42d417b9f4205160878fd681db0b4c723408382f203b40a288a301060a4c432414582f203b4302862706b5020e0bc80ed10621e5403e8083032207e467e40838c1e07bc12882c102f617dc7a68ae10df21bcc37d856b0dce335c3b18207054a0514652844f010507e6146860f1062094416085f70a0e18c40c3c75d0dea097203ec179051a17dc17f830500fa20c4122884101da0a4c43282511c8a1c0c66386f70e36228c12d860f044d03b6418889d03f234bc432407d85fe05e414685f70c56125c261849d09420094319857b030e038c244807d01d9061e0c3807d0bfa223c7cf83ca830f21640db85191fa503b6076885881c7038c69789a51342061c4d789a8830f0a3430688c50eaa1cd47208335030d038e1268229044a044c283825712620a140718a1b042e288a12bc24d0452044c28381f9044a06642b28ae10a1201cc12184b91ea224d2114c24d05362854114828d1ef624b412b8e450dca1c0c38d8ca713f23dd416e8a1884af0a347bd892d05a6038c50c424d887e23ac4d788ef0f3e1e74057424185a60b5c0c34229911a08a44b4423d903a09144194235833232bc1e282068457206c6c5881e809f03cc046804e842f0b4c10b422993421c9c50a8809087d04ce16c8132808b17b412a8044844f06447fe89b283af18a40eb422385120acc1818936844324dc5fe82f905fe30e20c1c183111d087e1f9857d0d3908764d48495132d083e1cf8014841b2c24581406b8b3201aa0ffc2f7181107ce47d82451279076e0ed849d1bf502b60568c9103e607dc79d41fd880e07fa049c093011e07f2105c2551f79021e0438f6f10c9015e2f6805683d3105c14741e7a082) (ReplayFast.packedGroup 6 0xce43b48c9d09422f04411881b197a06547c580e7105609fc40f41cb906204fc2b383390ed23274141882d0c1a2f0440d8f8b026106860d081cb014e07b4412862303ee0b34710849b104507de0e780a7103e207402881ed104a028c348882c83db073c053881f081a3d146bf881b103a20841678f98814f07dc7a2840d02f2073c331813f090636140538fdd00863f040738a45059a17c43048ae30ed21dcc66b869f061608246c481ec841322d414688c883ef073c0fb849f118507de7a286230cc604fc168840909063f740738045034a17c4304851515c6366c3b4825119ae07b615188aa839f03f424182e50ed5072e71781a18fae3bdc475882711720a340ab8367118904fe05f82c3058a22e409f8499103906361fd9002827f09ec1598d36817f09ec15980be817b02f410e402399721dc43b787690dce1bdc66b80231c89042e24b849d0395041e65c807a802f042c0fb88e3002e283c083899d0eca249c1a3857b198e281a085c10b03ee280c69a8107133a238c187807a8217041c4ce82b903ed005e0858887002e38bc4fe40178216221c22e8016821708942518d8513c9041e0fb84f913fa11e40858927020e221c0bc8d2d11c5041e27c89fd020e13e400bce51002d042e0fa810b1a52221a085c4f9044d041e24b8a0e81b718241ad40bf890602fa03ec07d10aa036c252899080fb041c06d899100fa103448784a1130501f606d807c820f261c06d84971321036e083885501b6127c02a40db81b6261c083849910a9036e083885502f216247d182cd1dee2634206866301b611cc4a0827b051a0c2c386869b1ba634d423a89891e46033e30480ce820f041c7178986820f394424a8982805f1954020864e805b120c6d0401d92e223bc09a82c304121dc43b787690dce1bdc66b801d135204c4722825d1432008c0c886190505008e0f7856905860684525401d84121dbc37b87710dce008c49a8f1f003a2862011c97111de08243b886e712e223bc104876f0dee008c50f801d026a286456b802d1445008e0fa8d290799007647781350586008c511828d14821dbc3b9871b0d3e041c00e8935048a0c2416a889503f6280430889b30a0e3bf200ec56d039e1cc46638f2f01f2287c017801d0c1e0c5c27789b2820f04d4511828d058617ec0c88260804723bc104861903da042c0c489350d0a1874129858d03ea092c1248287020e34a406c813f004500b647782090ede1bdc3b48cd70ee21b9c09a8a1904ba00b40c689a884bb066416181ef1c8a1e6c5254209997204d20c6c7710dce07b449a8f2f0e62000607c800082171dc437381ed05c224d2016c8ef1432066409a82c30bf606a40c4818d0e320b3408589a905c200b449a410b826a17ec7b5402391de04d42fd82c3068a1dbc37b861d0c0215b429186190caa06440c4828903be292c04089a90cce070c69482e10e621a1452c8023021609720f6c1350ad20b0c1228f1f03da2864259820884bb04d44e8856712e217ec161866d0ede1bdc1478ddb1352094412e825f051a064430c8a22851f286409a8971058627442b385fb0cda0a3c29a89a8851f066c134428b9dee15da141c26900e1056630186090635002e00581588123002c048402b801600aa140c00b117509f6005897884f7002c45f4279801622ba0f3c00b03cd001e005800684eb002c23d42718016334a135c00b13d909a6005869484cb002c515426380161f8a12cc00b126509560058888849b002c4944229801621f210fc00b107d083e00589dc83ef002c50641f3801622920eec00b1441075e0058892839b002c4d341cb801627fa0e2c00b115106ee0058862836b002c45041a7801628c20c3c00b127d05ee0058a1082df002c517416d801627da0a6c00b13c1051e00588fc8283002c3d3413580162892098c00b0595048e0058980823b002c4284117801625ba079c00b137903b6005891c81c7002c43740e18016255a06dc00b131d034600589d8818b002c3f040bb8016235a049c00b1161023e00588ec810f002c41740738016232a035c00b142d0196005889a80c7002c4ea40418082043c07640418082018c1ce84111d5d018e0208073009a169c2cf8665073e01940d381f700c63cc40b74041801601cc2d3859f00d61a44321864b0e96010404388bf1459021e12981c3196e0aac20880e080831d2c33282630396075c098846508ce069c020828a80e703b4005806b0c922aec78d88bf020a192c516406b801601ac2d886910cca18ec321864b0c920a5c01880c101760ff403983651f66395420681cd04ca098c45f8d21046e33a4043872f11ce211a039c06b00620314348864b090604c2035c63b06f21cbc03584fd036101ae348864b0c7601241b98e5500d601cc241846f026203dc0c04073873a0e7c026406b8016199432182cb01de03f412981c3008209a413c818f00d5006e0058fb5003601cc34a8137117d006e00d8141029a2f6a039c073028205345ea4073980604d45f0406f801a045c06c406b863a083a032c59f0b4e01a202dc61d01aa0932028c00b038900fe0bc81aa802f08a44f5849313c9002e4d78017092e1c9c005817b11d6016c45c40178016123c460805b064e23ea005c25504b226bc0ee81870e4e101c24786070cc2005c3a38a450016257c028802f007e01ac4ac80650a0e)))) (q (q (ReplayFast.packedGroup 6 0xf340da877d0d4e00cc01581f31f7201966ed80648173033405c40df83223bf2066c02b03e61dec0668507023a1bdc0198dc7036a1424032814b1df903363bd871b005607cc01084510239032e25080068173001c2508020815700cc01085830b0215ec10f80071a6606d2052c755010d00ce12a849d004100ae08e802b053609f40108033043e12dc24e84a10c2609540038cc3036900ce015802118d206d410b8034805706ec30e80330055027e2f985fb00f5026e0868092813324e40cc8904812b290408340939cb60b8c04a8093092e04044984093812a024c08084971159024e04985f31b461dbc38d8101092e240465381fb1245025604980e311662414520876f0e36329c0fd892a8127024c12c82e9030e07ec24e824c812707ec249824c81230ac46dd82a902121712040c24f0bb2296c7b283ea80e704fc58240578bc2015a037c13f1015019e2ac816480c3102c08d40538c52333a020c09b0da500f6030812a802f183430a80168067094c0d8402b83ae125c0104029827e374a00fc59b1b0a17f200dc8f503ba11dc107401183f60142006c4550515002e04882b500f90006006862b0016027c015822100022d745f98bb5003e02ac01480710c92192c60681ff03a2037c1b784310bcd0006006827b1cba000409b400d813e00ac110800d19da0044037832905ee006c5ad40118016027c015801116ba2fcc5da8bd5013202ac02980cb0b521acc35b86af0d961b8436880cd01d600f41678246802304fc17b8073053a2f42006c00d04f6027c1108b5d17e602e4015809f17e62d7405582211ce239cc14c8cdf037e077c5f78beb042a07243778246801b002c04f802b04420a6c65b8067001a2d745f98bb51a6e00440a9822b04022fac0ef808080230b5c12282d500220082006cd8b0016027c01582211a6e0bdc5ad800d0531008605281c4801b011c0ef81d9012a2fa45c0813d029e1792005c09f00560884005813f05ee2d6c00680210532077c5f4827b040a03d46c5808705aa024a010c2210056002c17b8009001a09ec72e864301ea03e406c803303850036005802b05ee027c54e800d0441006e1028be8801700ac04f8bf3003608840058b5d0042010405cc20117d601be0ef829880830bc45c18163006b00b4043402195460036006803480370884015809f17e6002c0388b5d154618ac324864b0c8630340ff836f003600845c18163006b04ac20b82308043074417882191476080435f8beb0e3e145c26f8e4c8037027c0158bf300e208843248c0d1546190c020863b00160364137826717de008401a806f042a3014281816709ee08dc41d400b80e204b4005863b0082190c06c801b04ce055401a81671705002e09680710016036204fc02b05f201c417f8221013e0504622409f85f20bfc04f402b817200ac1828071044203c463381418c96002c47b40f1898602e2015c0b9187e05e40158d3704f500ae09f802b023902e61108b5f17ea300c0788c1b0c9230640e8864b182a190c020862b0156080c1b58aa7027e050413d808f028a2edc0ae84070171057669b80d8828b007c06f84930bcd03c67da8269183502d607188a7016a126451140e3816a288c0fd8493002d02d60d3826911f601ec65c8771034e03f42418e390ed611bc4ef8387073211f44fa8145169a0e0c0d140a586ce06ec77b81f3014a3d1410f811d09863dda052c0e31dee07cc1b381bb023a17dc05280651e8a0a3410f82330b461c0c0c8871b15b63baa052cef703e604742fb8367037602940eb8f45016a087a071cef703e60d9c0dd80a503ae17442f886091f52047403280b505da087a05ac4d3051a07c411985a30e0a1c0c38d8ca702ba16fc12a81b509c2022c5198006814b073c6be80a5014f120c7ee827d020a043c2e040a59b0a029c05a80870d120b3405280650d22185c30181bb074e047205ac0e3000e0fcc0f9823f11ee187c08e827d051a04c462e40a78906112c0dd85891dee3e8c66080f103e6010c166811d0ab6039c54084050322183c79281b4800f029c05a819b016a06540538229041221d423c813f0cde1dc43738ddb10ee001c42283cd03ed082605a8845080e065405382291b5a219c23e8d630ee2376c7c586e710ee07de41b8f1f104502d605383670169065611485fb108902d62c8887e814f215c05a80a710fe0b3c7a28836816b215c42282290bf609440ca80b510e906561148d7d1fba219c073847d1b3102d611482510bf611e405a8822814f08a409f885705a6125c43a8d7d10ce159c19c84ad0ed220dc64e8cd7108a347c1a888790c1a31a443d402d832a1294008c02d032a0684053813f09063f74087828300e2186c31c8010805b06540d080a7005a09a40f6cfdd039703f4028402d832a0684053802d08aa127c472402d8342180c09f802f0a0e148c21f84e5064200b20d0c195093206540d084a5003906860ca8499034106560e58825032a20c424981a08397072c28a8567104206544188663080e18241998a45151d072e0ca8831039610fc052882d027e068423c8609103a07f4146824f0ce5072e0ca88310396208c6a38691105a022c40e8ad71055072e0ca8831092a06820cac681092e209c0ca88211f0607b441841959062072c0ca81ed893a20920cac1950c2620ac66184a11045065640e813f0ace) (q (ReplayFast.packedGroup 6 0x154014876f0e36329c4ac400f801e00be0058005015a02c40b489bf092a2742007c49300a9002e3eb800e800b00bc00282e30016001467f809b00762f02005c00b000a03d409f8cff01361df43bc86e70d3601142fd813b013e22dc0de8618808b0014005813f008a19bc23a876a808b002c09f8345050219ba021c2d9000d00f616b809a807718540fd8054800b01f4169803d093a015403e800b092e12842528007008600ec2bd800502d22342021c07d0016022c05689bb122e2b44278894c807b127402a84a50422001a01dc9b908822732005c02f03d61a040fd803b02e2002c30980d119861284079400b83f61a0401d817100fa002c07084b701da31a40688217017500ee070807d04a20b4c0058263018a18342fb828d015e3eec0a180630eb618240c884e71dd500be2528006804f04fc09182c1028d008602a849d093626fa00dc00704e2009a007c00f08323bdc007803905da0b940108623005e06840038197007609e400d85f3007d00ee01d8d23093e248a01dc5690272348c0c240218c4600bc76982e51a8e04fc0038043004204c4213840705ca198c03f803c8073003c77b800700723d14311802f007500863118e21005e198c00384070086008403f813104f600f61d088d30165008602186631e8a188c01781970b2a00f42d2802100d20174098817c804309b4010403d9e8a065c3118e210b2a00f42d381b3057e0e6c5dd8020807b011402c8131007a0082022c6090bb2022c1f282bf1e0a06340ac852f03c20452021c08b080e198c7748e3f0e9606041a48049016e0afc782839b019e14ba01cc623005e16540038cd109320732017c02f195900d624c8006801f003c01a80071dee05e47a2803b013e126402180391201010e003849902f2055c1468039126100ee24c811704b201d40ee4035801e0a6c77b802f00a1003e0078034807306ac0d040358b1233440ce40338946001a017c269001f188c24186630812003c30480450349003e24180431fba120c204802f001e1024331837108462912007ccc10ab616247d18663001e09dc1398f73031e06a412b804b1aed00be2048483005e3f740878e2f01b211ac71780071b0a16243468ef7017e0e846c0822f0522027402480470a8e0c64297402f820a3f72015ccff0125009e24c8134804304c40814007804e00ac019800700f6008401a80950ee21b9c1e68627107a3c7c06d8898805700840138035012a1dc43738007005e00e401583cd0c4e01944208f1f007501960108027012a1dbc38d875508a2141c0658dc7010d00ee06d889c807300840138035012a1da464e802f10a618345e08833000e3e2c24b8848805f0d9c003c03b005e21947a2803b004e218442180210072141c032800710b20524249885d03aa216a003c03b1086009c430828d0042101c0398f830052216c3b7871b0b7e26cc225860f092a06dc729800680cb00e4283803b1086009c430802100fa159c0d7833f0c22183c2258859036e101c7298007092a029c42d40398076061401788651086009c430828d0042027c09f80710ee21dbc3b9872b0dee1c6c34f8ca710b2019442e84d315ae06dc7e984ff0b0a0cdc040807d146e00e4109821b0611020601d802f10ca00840138861108604fc038876f0dee027c146871b194e2164032885d15ae06dc6e38f83033901ce010847508f23edc42d40718076009c4308021027e34d46e9885d1a8209d2017c02700421a0409f81310505009e0138449004e1a44028402780e2180c010803b00e6127442c8455005e11d413a8479004e020c42d402f804200ec0398071005e217424e885908aa1874421809103c6020401a4091807607e2017c03b093a216422a861d0c06148c01781f880e7094c0cd81e30bf901c601d886504a6066c0f185fe807700d4038803b004202a424b8505000e36140c140718076008414d805110a609a401181990322186444e403b8c46008409f807300e21a4404a876919ae1dbc37b87710dce00ec015825104ba036c0e082c68077188c0398fa90c46008409f80710d2202543b9869f0ed2335c33181ef059a0bb414f8833047a093c6a9803b02ea28b42d880a0810f20cc41e8ca7107101ce14d8130806701ec015c02b113e00cc2c48021006a32e43b48cd719a221847ac8e448067008401a8cb90ed2335c2fd8569114e1a840398861059a03bc448402b80560a34010803519721dbc38d85fb078e2214019828d004200d465c876f0dee17ec09f8ddb112e06641304033851a008401a8cb90ed2335c3b7871b0bf606dc72282330d420b3441d88a30b1a0f1c7d18884805700d40158051004232e43b7871b0c1e26cc283828d03162b5c3b48cd70dee17ec09f8269089a1624019806510ba39141668fa280cb3bf4304819103fa093c12d40338042216444180df004500ae010803519721dbc38d860f1366141c146818b08962b5c3b886e70ad204fc015844d11063bf40c8818915d2094c41c81f504720b841348090805700ac003802109422b5c019836704d100ce69f803280573e9c01540339bb62272015c02115ae3df46ed819f11390086010802b03e6183401980a501562f0410f83cd036a021c08e828d0e6a0192055c021005607cc30680ab014a340416981ba814b047405c821f004200ac05281f28173047404380b90376) (ReplayFast.packedGroup 6 0x4fc31580ad023200442f9862b004a00246a480051af61dc4684856708fa183400d8c27146a2d4426283fd0046018c1da8067070e14dc0e3822319f1008e00885f30c5600940048d49000a35ec23e801b015a129400385c50ee2159c210810f19020e943418130803718ac09380ac80131294003862b015a183401280110a0e006c002847d0096112c26184c1005e00ec008862b015a009425280070036001423e860d0a0e012c26184c1005e16bc0048023092e0f3c09082fb006100be55c81211911006e56e83f7071e359c0f28cf08023009c00d8011005d00c663f815b02be05845f38bcd174a12747f08037032500be013810b001d009e6c280210049008e2f9808519510006013801d0a4619042958647005e015c0078479027e00c4337876919ae10fc01c80690932008c11980070002026201cc00f0072043402c803f000d00be00785230c821474295852d0c8e16b42d5850701aa00bc029810d0059014e00784790cae00c40868007007e00e404c402f801e158423c813f006219bc3b48cd70ee21a9c098802f1b8a01ec03b849903de001c7c280d300fa032409284c6805f028c03a800f005a08cc0008072804f190428e852b0a46191c2838497005e009a022c04500a6347c03785330ef225a428f89a0808b04fc4b58a13036e158425284a10e9e0114003817313d100be09f8515005e014c4b58a1308be23a2017c2d9007a00bc67f800680a7184c2bd813f19f201bc6f1402f807a00040994027822e01ac04781130e7a073412c8cff04e1003e0078027005d007e246838f07ee20a46778d4906560af476d83e2801f009c045801f000e262c007401f825a007c013c02700a6001c108805c80a7014c61d805a80a7021c02980339fb600ca02dc4990101013e63484550c06365c67486c6804f013c0cd8025009e066c0418ddb013a023403f828d004e06b428385091b8e0222027c4f90102124c04540318bf217ec02b401580fa024416d809280071874105804f002a123400180610062115431a405384d6007424a808680270a5c3018571091a04bc7e8805b0c96000c029807900260cbc1c288291b2e017a03cc48d00f223c406184cc80b712342b8805b0b6601e4716403b8b8a049c1fe838101ba16bc11d40038c061234001400b801600ea017c00b005d003e005800e804f002c013401b8016006a04cc00b0131007e005801e8163002c07140af801602d2056c00b05050076005801c8157002c0ed40a980161cea053c00b0aed029600585fc8147002c46640a1801609a204ec00b04c9026e005899e812f002c49540958016259a049c00b124102460058996811b002c0d3408b801605ea044c00b02dd021e005816c8107002c0a34081801604d203fc00b024501f6005895e80f7002c4bd40778016252a03ac00b118101ce00588b280e3002c46e406d80162392034c00b135901960058a0480b3002c49c4057801625da006c00d1c5e002c012800d042215da006c02500b211540128059001a0f9c032861b0ca6193c02b81e880cb180c01240598016166a006c00d000e00941f38065146a17141bf809700b203640a84059804a0164032c00d1c7e002c034800d00ca2a9466083ca80d3002c006859a80cb0034012874b146a031c02d405988aa1712029c1b91a410036012800d00a6100402d400d804a0034029ca3502fe016a006c0250c060034295845906f2175c215400d9c5e0094201817f001a1712012c00b00b201940128e2f041a0074005849502da11e4014876f0e36101c03680530c1e112c652895e804b002c034844b0942125c03280591c5e08340fd80bd004a256a034c06500b2101c02940658016074c02c4063897e2da202ec00b04d2014202cc00b00b209a40e58fdd00b3002c1e54031815a0a1415e8c911e3a268c29c83430c8e116a000c2eb19fe01440988001133614b42d680d30441000617582970c9200c40698129011200040608ad8808731a430e82eb0c06115420380d7016203a43878ce91586049c088812502d600040468129045a0d04072403d807a010a02ac567000a390c28a40198b163e4c00c83f91a4214747c388028097159c23e82e680930124344810d0bf901261718ef70bf9011e70884ad12450116497841f036d00f601e82408083026c0c2403b833617f201cccff006900be0bd849b02d9003e2498134800b0014007814d0072001400787d70299003e007807d007603f4398800b000a25642fd891f11b232e401f87710ede001c373871b005d00ee005800503ce002c002803b0ede1c6c3b886e713a200d4017c00b000a003c03e813f19fe07ec46c81770576256448f805515d2329c0c8861913bd003e01780070082002c002800f040e124c4e8404180aa00bc0038211001d00ee0058005027e05dc338402f80160014017849913a100be00780219fba120c07d8f230099003e005800511b20a6c005800f000e01dc00289df0be604fc0f783450ed2335c6b2874313a2039c7ee400f801600144ef800f059e008402a80a312b10086002800b0042276c04589bf001e00bc7ed89d0805f002c09f8005059e277c2f981770b95008600782cf025a002c00289df0be613d42bf816913a2079c08f86eb11b21254020400f8016001448f800b000a00bc00789d101ee00ec23a8f67004100ee005800513be))) (q (ReplayFast.packedGroup 4 0x54003401b801601c400b80090142066c0488001003a2bb424c828900fa001c7bd80430125006600b8033092a007200bc00b0012028401080a6801b002405080210091002e00480a1001600146c2801d0926003400b8019021a026a00cc00f0926002423e813f1b9a361400085670b16006c3b48cd70ede1bdc3b886e70c06003c09f806d03de13b400c80648037003c23e813f1b9a1dc468484930ed2335c3b786f70dce0fbc1d983210e5e0194036801984ba025200bc00d0023002410880a0801b3614012400b801202842b8848d07ee20a47e8832b0016013400e400b8012028422e800b03360122005c00f027e00240508e430a2a11e433887710dce1a9c22e80011006090c24683f70016028c034823500ed002e00780090142390c28a84790272001c1088018801307b4028800d000e12940068009001602ba006c011027e006c14d8cff00820b5c24b858303f6003407a801f01fe0abc04f801719f1006e004810d01610026008862b00120144011813f0036007423c849300521dc43b786e70e3600b401581fb00da02542b489b31e3e2ba428380df00c900b6004801b004b00d400e401b80a218ac01287770036127c00340238c22002400d834f0039006e028862b0022002401285f30eee3e2c7d38007005a00fc04b40098022) (q (ReplayFast.packedGroup 2 0x2405080270002004c00480a10016009c00a8e430006005c00d801918d2011200dc4ad0825006601380aa802f002402a80a08007002405080270002180c4cd845900160b3401e8133000604a44014015892e002a007c02700160b4c054400b8032005c00480a10336002c00780710ad2006c2418fdb009e) (ReplayFast.packedGroup 1 0xc00380110001000e252800a8003002c013810b001a003c000800508fa04fc6e68769193a159c00a80270016127468f84a113c602940b980468003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22652 : (runProg 6 (evenMask 217) (s22652,get4 s22652 0) p22652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h74 h78 h86 h91 h96 h106 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s22652 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4648,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,Z5795,Z1088,Z1088⟩,⟨(R u120 Z2072 120),(R Z7443 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2974 121)⟩,⟨⟨Z303,Z5021,Z303,Z303⟩,⟨(R u91 Z1390 91),Z6206,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2380 106),(R Z7814 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3211⟩,⟨⟨Z641,(R Z5200 u90 90),Z641,Z641⟩,⟨(R u32 Z1617 32),Z6526,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2661,Z3591⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5417 u90 90),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u68 Z1863 68),Z6934,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2820 53),(R Z4052 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4909 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1151,Z5835,Z1151,Z1151⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z7478 u64 64),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z335 4),Z5049,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1470,Z6310,Z1470,Z1470⟩,(R u48 (R u47 Z2409 47) 48),Z3341⟩,⟨⟨(R u78 Z694 78),Z5267,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1712,Z6602,Z1712,Z1712⟩,(R u120 Z2699 120),Z3647⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),Z5560,(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨Z1919,(R Z7026 u64 64),Z1919,Z1919⟩,(R u120 Z2895 120),(R Z4160 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4936,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1181,Z5978,Z1181,Z1181⟩,⟨(R Z2237 u111 111),Z7644,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3089⟩,⟨⟨(R u68 Z373 68),(R (R Z5087 u86 86) u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1511 32),Z6364,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u48 (R u47 Z2459 47) 48),Z3386⟩,⟨⟨(R u47 Z715 47),(R Z5328 u90 90),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1793,(R Z6672 u64 64),Z1793,Z1793⟩,(R u117 Z2737 117),Z3794⟩,⟨⟨(R u4 Z973 4),Z5672,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,Z7229,Z1968,Z1968⟩,(R u57 Z2917 57),(R Z4280 u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4976,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1314 u10 10),Z6050,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u47 Z2299 47),(R Z7704 u64 64),(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z563 4),(R Z5160 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1590 91),(R Z6448 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2573,Z3505⟩,⟨⟨Z739,(R Z5382 u90 90),Z739,Z739⟩,⟨(R u4 Z1827 4),(R Z6805 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2758 53),Z3861⟩,⟨⟨(R u68 Z1012 68),Z5707,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,Z7353,Z2016,Z2016⟩,(R u121 Z2938 121),Z4505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,Z5809,Z1098,Z1098⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7448,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z315,Z5027,Z315,Z315⟩,⟨Z1394,(R Z6232 u64 64),Z1394,Z1394⟩,⟨(R u78 Z2384 78),(R Z7839 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3259⟩,⟨⟨(R u78 Z681 78),Z5224,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6538,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z2668,Z3613⟩,⟨⟨(R u65 Z840 65),Z5526,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),Z6944,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 (R u117 Z2834 117) 120),Z4080⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4915 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,Z5861,Z1158,Z1158⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z7511 u64 64),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z345 4),Z5056,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1495,Z6318,Z1495,Z1495⟩,(R u47 Z2413 47),Z3355⟩,⟨⟨(R u78 Z698 78),Z5283,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1738 u42 42),Z6622,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2706,Z3677⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z5565,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨Z1935,Z7173,Z1935,Z1935⟩,(R u120 Z2901 120),(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4944 u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u120 Z1215 120),Z5994,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2241 u111 111),(R Z7651 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3096⟩,⟨⟨Z384,(R Z5112 u86 86),Z384,Z384⟩,⟨(R u78 Z1536 78),Z6382,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u48 Z2467 48),Z3424⟩,⟨⟨Z719,(R Z5338 u90 90),Z719,Z719⟩,⟨Z1802,(R Z6688 u64 64),Z1802,Z1802⟩,(R u117 Z2741 117),Z3803⟩,⟨⟨(R u4 Z982 4),Z5678,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,(R Z7256 u64 64),Z1974,Z1974⟩,(R u57 Z2922 57),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4993,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1372 91),Z6074,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2330,Z7739,Z2330,Z2330⟩,Z3158⟩,⟨⟨Z615,(R Z5167 u86 86),Z615,Z615⟩,⟨Z1595,Z6466,Z1595,Z1595⟩,Z2585,Z3534⟩,⟨⟨Z748,(R Z5391 u90 90),Z748,Z748⟩,⟨(R u4 Z1834 4),(R Z6880 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2762 53),Z3873⟩,⟨⟨Z1018,Z5727,Z1018,Z1018⟩,⟨(R Z2027 u111 111),Z7399,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2942 121),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4704,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,Z5816,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z7453,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3002 57)⟩,⟨⟨Z323,Z5033,Z323,Z323⟩,⟨(R u32 Z1412 32),Z6254,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u78 Z2394 78),(R u120 Z3295 120)⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z5232,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨Z1659,Z6550,Z1659,Z1659⟩,Z2680,Z3619⟩,⟨⟨Z864,Z5531,Z864,Z864⟩,⟨(R u117 Z1903 117),Z6973,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2844 117),Z4112⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4920 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1164,Z5872,Z1164,Z1164⟩,⟨(R u47 Z2196 47),(R Z7530 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z352 4),(R Z5071 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1499,Z6334,Z1499,Z1499⟩,(R u47 Z2417 47),Z3373⟩,⟨⟨Z707,Z5289,Z707,Z707⟩,⟨(R u106 Z1752 106),Z6638,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2721 53),Z3729⟩,⟨⟨(R Z942 u27 27),Z5579,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1944,Z7189,Z1944,Z1944⟩,(R u120 Z2905 120),Z4220⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4950 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z6010,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u42 42),(R Z7677 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3100⟩,⟨⟨(R Z517 u27 27),(R Z5130 u86 86),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1556 32),Z6402,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2507,Z3441⟩,⟨⟨(R u47 Z723 47),(R Z5355 u90 90),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1813,(R Z6700 u64 64),Z1813,Z1813⟩,(R u117 Z2745 117),Z3830⟩,⟨⟨(R u4 Z989 4),Z5686,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1982 47),Z7295,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2930 121),Z4380⟩⟩,⟨⟨⟨(R Z250 u14 14),Z5001,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1377 91),Z6094,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2346,Z7754,Z2346,Z2346⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z623 u14 14),(R Z5178 u86 86),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1599,Z6486,Z1599,Z1599⟩,Z2610,Z3550⟩,⟨⟨(R Z756 u111 111),(R Z5396 u90 90),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1848 68),Z6907,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 (R u117 Z2782 117) 120),Z3877⟩,⟨⟨(R u53 Z1038 53),Z5742,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2031,Z7423,Z2031,Z2031⟩,Z2946,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,Z5827,Z1137,Z1137⟩,⟨(R u106 (R u74 Z2171 74) 106),Z7459,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R u121 Z3027 121)⟩,⟨⟨Z330,Z5044,Z330,Z330⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6298,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u48 (R u47 Z2405 47) 48),Z3323⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z5249,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u65 Z1698 65),(R Z6566 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2693 120),Z3635⟩,⟨⟨Z882,Z5551,Z882,Z882⟩,⟨(R u117 Z1911 117),Z7005,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2848 117),(R (R Z4128 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4928,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,Z5962,Z1177,Z1177⟩,⟨Z2224,Z7633,Z2224,Z2224⟩,Z3084⟩,⟨⟨(R u68 Z366 68),(R (R Z5080 u86 86) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1504 32),Z6350,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u47 Z2421 47),Z3380⟩,⟨⟨Z711,Z5302,Z711,Z711⟩,⟨Z1782,Z6654,Z1782,Z1782⟩,(R u53 Z2729 53),Z3775⟩,⟨⟨(R u91 Z958 91),Z5658,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1961,Z7195,Z1961,Z1961⟩,(R u120 Z2909 120),Z4252⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4970,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1299,(R Z6028 u64 64),Z1299,Z1299⟩,⟨(R u106 Z2282 106),(R Z7687 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R Z5137 u86 86),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨(R u32 Z1563 32),Z6422,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3489⟩,⟨⟨Z733,(R Z5362 u90 90),Z733,Z733⟩,⟨Z1817,Z6779,Z1817,Z1817⟩,(R u117 Z2750 117),Z3854⟩,⟨⟨(R u68 Z1004 68),Z5700,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u47 Z1995 47),Z7305,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2934 121),Z4412⟩⟩,⟨⟨⟨(R u78 Z269 78),Z5007,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u91 Z1386 91),Z6174,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u48 Z2351 48),(R Z7762 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3205⟩,⟨⟨(R u78 Z633 78),(R Z5186 u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1609 32),Z6502,(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2649,Z3568⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z5409 u90 90),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u68 Z1857 68),Z6917,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2806,Z3882⟩,⟨⟨(R u117 Z1067 117),Z5790,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2060,(R Z7433 u64 64),Z2060,Z2060⟩,(R u57 Z2951 57),Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4676,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1090,Z5804,Z1090,Z1090⟩,⟨(R Z2078 u112 112),Z7444,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z304,Z5023,Z304,Z304⟩,⟨(R u91 Z1391 91),Z6214,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7822 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R u47 Z3231 47)⟩,⟨⟨(R Z651 u73 73),(R Z5205 u90 90),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u32 Z1618 32),(R Z6530 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2663,Z3593⟩,⟨⟨(R u1 Z814 1),Z5521,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),Z6936,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2821 53),Z4056⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4910 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1153,Z5836,Z1153,Z1153⟩,⟨(R u106 (R u74 Z2178 74) 106),Z7479,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u4 Z339 4),Z5050,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1471,Z6312,Z1471,Z1471⟩,(R u48 (R u47 Z2410 47) 48),Z3351⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z5277,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R Z1734 u42 42),Z6606,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u120 Z2703 120),Z3649⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z5561,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨Z1924,(R Z7030 u64 64),Z1924,Z1924⟩,(R u120 Z2897 120),(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4938 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,Z5982,Z1182,Z1182⟩,⟨(R Z2238 u111 111),Z7646,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3091⟩,⟨⟨(R u68 Z377 68),(R Z5106 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1513 32),Z6370,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u48 (R u47 Z2461 47) 48),Z3388⟩,⟨⟨Z716,(R Z5332 u90 90),Z716,Z716⟩,⟨Z1794,Z6674,Z1794,Z1794⟩,(R u117 Z2738 117),Z3795⟩,⟨⟨(R u4 Z976 4),Z5674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R Z7237 u64 64),Z1971,Z1971⟩,(R u57 Z2918 57),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4977,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1368 91),Z6054,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2320,Z7728,Z2320,Z2320⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z564 4),(R Z5162 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1591 91),Z6450,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2576,Z3527⟩,⟨⟨Z742,(R Z5385 u90 90),Z742,Z742⟩,⟨(R u4 Z1828 4),(R Z6828 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2759 53),Z3864⟩,⟨⟨(R u68 Z1013 68),Z5717,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2024 u111 111),(R Z7361 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2939 121),Z4507⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1100,Z5810,Z1100,Z1100⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7449,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z2999⟩,⟨⟨Z316,Z5028,Z316,Z316⟩,⟨(R u32 Z1406 32),Z6234,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u106 Z2391 106),(R Z7845 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u78 Z682 78),Z5226,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6542,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,Z2669,Z3614⟩,⟨⟨(R u65 Z843 65),Z5527,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),(R Z6945 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 (R u117 Z2835 117) 120),Z4088⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4916 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,Z5862,Z1160,Z1160⟩,⟨(R u106 Z2183 106),Z7518,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3052⟩,⟨⟨(R u4 Z346 4),(R (R Z5057 u86 86) u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1496,Z6322,Z1496,Z1496⟩,(R u47 Z2414 47),Z3357⟩,⟨⟨(R u78 Z702 78),Z5284,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u106 Z1743 106),(R Z6626 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u120 Z2709 120),Z3684⟩,⟨⟨Z917,Z5575,Z917,Z917⟩,⟨Z1937,Z7178,Z1937,Z1937⟩,(R u120 Z2902 120),(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4946 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u120 Z1218 120),Z5998,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2242,(R Z7659 u64 64),Z2242,Z2242⟩,Z3097⟩,⟨⟨(R u1 Z398 1),(R Z5113 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6386,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R u48 Z2469 48),Z3425⟩,⟨⟨(R u47 Z720 47),(R Z5339 u90 90),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1803,Z6694,Z1803,Z1803⟩,(R u117 Z2742 117),Z3806⟩,⟨⟨(R u4 Z984 4),Z5679,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z7261,Z1975,Z1975⟩,(R u57 Z2927 57),(R Z4311 u90 90)⟩⟩,⟨⟨⟨Z225,Z4994,Z225,Z225⟩,⟨(R u91 Z1373 91),Z6078,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2342 u111 111),(R Z7740 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z620 u14 14),(R Z5169 u86 86),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1596 91),Z6470,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2607,Z3538⟩,⟨⟨Z752,(R Z5392 u90 90),Z752,Z752⟩,⟨(R u4 Z1836 4),Z6901,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2763 53),Z3874⟩,⟨⟨Z1023,Z5729,Z1023,Z1023⟩,⟨(R Z2028 u111 111),Z7401,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2943 121),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,Z5823,Z1132,Z1132⟩,⟨(R u106 Z2164 106),Z7455,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3010 57)⟩,⟨⟨Z327,Z5034,Z327,Z327⟩,⟨(R u32 Z1413 32),Z6262,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u48 (R u47 Z2402 47) 48),(R u120 Z3301 120)⟩,⟨⟨(R u78 Z686 78),Z5233,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1663 1),Z6554,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2689 u56 56),Z3620⟩,⟨⟨Z869,Z5534,Z869,Z869⟩,⟨(R u117 Z1905 117),(R Z6981 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2845 117),Z4116⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4921 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,Z5895,Z1165,Z1165⟩,⟨Z2198,Z7562,Z2198,Z2198⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z353 4),(R Z5072 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1500,Z6342,Z1500,Z1500⟩,(R u47 Z2418 47),Z3375⟩,⟨⟨Z708,Z5290,Z708,Z708⟩,⟨(R u106 Z1755 106),Z6646,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2725 53),Z3733⟩,⟨⟨(R u91 Z948 91),Z5580,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1945,Z7190,Z1945,Z1945⟩,(R u120 Z2906 120),Z4236⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4951 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6014,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2270 106),(R Z7681 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3101⟩,⟨⟨(R Z518 u27 27),(R Z5132 u86 86),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u32 Z1557 32),Z6410,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3443⟩,⟨⟨(R u47 Z724 47),(R Z5357 u90 90),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1814,(R Z6710 u64 64),Z1814,Z1814⟩,(R u117 Z2747 117),Z3835⟩,⟨⟨(R u4 Z990 4),Z5695,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z7296,Z1984,Z1984⟩,(R u121 Z2931 121),Z4392⟩⟩,⟨⟨⟨(R Z253 u14 14),Z5003,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u91 Z1379 91),(R Z6098 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2347 u111 111),Z7755,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3183⟩,⟨⟨(R u78 Z627 78),(R Z5180 u86 86),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1603 u96 96),(R Z6490 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2611,Z3563⟩,⟨⟨(R Z757 u111 111),(R Z5405 u90 90),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1851 68),Z6910,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2784 117),Z3879⟩,⟨⟨(R u117 Z1062 117),Z5746,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u48 Z2032 48),Z7424,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z2947 57),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4904 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1143,Z5829,Z1143,Z1143⟩,⟨(R u106 Z2173 106),(R Z7460 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z332,Z5045,Z332,Z332⟩,⟨Z1447,Z6302,Z1447,Z1447⟩,(R u48 (R u47 Z2406 47) 48),Z3331⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z5250,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R u65 Z1700 65),(R Z6568 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2694,Z3641⟩,⟨⟨Z885,Z5554,Z885,Z885⟩,⟨(R u117 Z1913 117),(R Z7008 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 Z2891 120),(R Z4136 u86 86)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4932,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,Z5966,Z1178,Z1178⟩,⟨Z2230,Z7634,Z2230,Z2230⟩,Z3085⟩,⟨⟨(R u68 Z367 68),(R (R Z5082 u86 86) u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1505,Z6354,Z1505,Z1505⟩,(R u48 (R u47 Z2455 47) 48),Z3382⟩,⟨⟨(R u47 Z712 47),Z5306,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1787,Z6658,Z1787,Z1787⟩,(R u53 Z2732 53),Z3776⟩,⟨⟨(R u91 Z961 91),Z5660,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1963,Z7198,Z1963,Z1963⟩,(R u120 Z2910 120),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4971,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1310,Z6034,Z1310,Z1310⟩,⟨(R (R Z2293 u76 76) u112 112),Z7688,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z551 4),(R Z5142 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1567,Z6430,Z1567,Z1567⟩,(R u121 (R u117 Z2550 117) 121),Z3491⟩,⟨⟨Z734,(R Z5365 u90 90),Z734,Z734⟩,⟨Z1818,Z6781,Z1818,Z1818⟩,(R u117 Z2751 117),Z3858⟩,⟨⟨(R u68 Z1006 68),Z5701,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,(R Z7306 u64 64),Z2000,Z2000⟩,(R u121 Z2935 121),Z4416⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z5009,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R u91 Z1387 91),Z6178,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,(R Z7765 u64 64),Z2356,Z2356⟩,Z3206⟩,⟨⟨(R u78 Z634 78),(R Z5191 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1611 32),Z6510,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2658,Z3570⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5411 u90 90),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u68 Z1859 68),Z6925,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2817 53),Z3883⟩,⟨⟨(R u117 Z1069 117),Z5791,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2062 120),Z7434,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2953 57),Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,Z5806,Z1093,Z1093⟩,⟨Z2083,Z7446,Z2083,Z2083⟩,(R u121 Z2977 121)⟩,⟨⟨Z307,Z5024,Z307,Z307⟩,⟨(R u91 Z1392 91),Z6218,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z7833,Z2382,Z2382⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5207 u90 90),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u32 Z1620 32),(R Z6532 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2665,Z3594⟩,⟨⟨(R u1 Z823 1),Z5523,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1865,Z6939,Z1865,Z1865⟩,(R u53 Z2822 53),(R Z4060 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4912 u86 86),Z88,Z88⟩,⟨Z1154,Z5837,Z1154,Z1154⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z7482 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z340 4),Z5054,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1472,Z6314,Z1472,Z1472⟩,(R u48 (R u47 Z2411 47) 48),Z3352⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z5280,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1735,Z6610,Z1735,Z1735⟩,(R u120 Z2704 120),Z3651⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5563,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1931,(R Z7033 u64 64),Z1931,Z1931⟩,(R u120 Z2899 120),(R Z4172 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4941 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1184 32),Z5986,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2239,Z7647,Z2239,Z2239⟩,Z3093⟩,⟨⟨(R u68 Z378 68),(R Z5107 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1515 32),Z6374,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u48 (R u47 Z2463 47) 48),Z3390⟩,⟨⟨Z717,(R Z5334 u90 90),Z717,Z717⟩,⟨Z1796,Z6682,Z1796,Z1796⟩,(R u117 Z2739 117),Z3799⟩,⟨⟨(R u4 Z978 4),Z5675,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z7247 u64 64),Z1972,Z1972⟩,(R u57 Z2920 57),(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4978,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1369 91),Z6058,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2326,Z7733,Z2326,Z2326⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z566 4),(R Z5164 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1592 91),Z6454,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2581,Z3530⟩,⟨⟨Z743,(R Z5387 u90 90),Z743,Z743⟩,⟨(R u4 Z1831 4),Z6839,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2760 53),Z3866⟩,⟨⟨(R u68 Z1015 68),Z5722,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2025 u111 111),(R Z7369 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2940 121),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1101,Z5814,Z1101,Z1101⟩,⟨(R u121 Z2121 121),Z7451,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3000 57)⟩,⟨⟨Z321,Z5030,Z321,Z321⟩,⟨(R u32 Z1407 32),Z6246,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u106 (R u78 Z2392 78) 106),(R Z3263 u111 111)⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5227,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6544,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2674,Z3615⟩,⟨⟨(R u65 Z845 65),Z5529,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R Z6958 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 (R u117 Z2836 117) 120),Z4092⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4918 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,Z5867,Z1161,Z1161⟩,⟨Z2189,Z7522,Z2189,Z2189⟩,Z3072⟩,⟨⟨(R u4 Z347 4),(R Z5065 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1497,Z6326,Z1497,Z1497⟩,(R u47 Z2415 47),Z3359⟩,⟨⟨Z705,Z5286,Z705,Z705⟩,⟨(R u106 Z1746 106),Z6630,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u120 Z2710 120),Z3696⟩,⟨⟨(R Z938 u27 27),Z5576,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1939,Z7181,Z1939,Z1939⟩,(R u120 Z2903 120),(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z4947 u90 90),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6002,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u48 Z2248 48),(R Z7666 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3098⟩,⟨⟨(R Z514 u27 27),(R Z5114 u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1553,Z6394,Z1553,Z1553⟩,(R u48 Z2472 48),Z3427⟩,⟨⟨(R u47 Z721 47),(R Z5352 u90 90),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1805,(R Z6697 u64 64),Z1805,Z1805⟩,(R u117 Z2743 117),Z3808⟩,⟨⟨(R u4 Z986 4),Z5682,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R Z7289 u64 64),Z1976,Z1976⟩,(R u57 Z2928 57),(R Z4312 u90 90)⟩⟩,⟨⟨⟨Z228,Z4999,Z228,Z228⟩,⟨(R u91 Z1374 91),Z6082,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2344 u111 111),(R Z7747 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z621 u14 14),(R Z5170 u86 86),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1597 91),Z6474,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2608,Z3540⟩,⟨⟨(R Z753 u111 111),(R Z5394 u90 90),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1837 4),Z6902,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 (R u117 Z2780 117) 120),Z3875⟩,⟨⟨(R u53 Z1027 53),Z5730,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2029 u111 111),Z7411,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2944 121),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4727,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,Z5825,Z1134,Z1134⟩,⟨(R u106 (R u74 Z2166 74) 106),Z7456,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R u57 Z3011 57)⟩,⟨⟨Z328,Z5035,Z328,Z328⟩,⟨(R Z1418 u27 27),Z6278,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u48 (R u47 Z2403 47) 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u78 Z688 78),Z5234,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1689 65),Z6562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2691 u56 56),Z3632⟩,⟨⟨Z875,Z5537,Z875,Z875⟩,⟨(R u117 Z1907 117),(R Z6991 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2846 117),Z4119⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4923,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,Z5947,Z1172,Z1172⟩,⟨(R u47 Z2207 47),(R Z7577 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u68 Z361 68),(R (R Z5074 u86 86) u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1501 32),(R Z6346 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u47 Z2419 47),Z3376⟩,⟨⟨(R u47 Z709 47),Z5291,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R Z1761 u66 66),(R Z6650 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2726 53),Z3756⟩,⟨⟨(R u91 Z952 91),Z5585,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1948,Z7192,Z1948,Z1948⟩,(R u120 Z2907 120),Z4243⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4967,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6022,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2271 106),Z7683,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3102⟩,⟨⟨(R Z519 u27 27),(R Z5135 u86 86),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u32 Z1561 32),Z6412,(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3445⟩,⟨⟨(R u47 Z725 47),(R Z5360 u90 90),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1815,(R Z6712 u64 64),Z1815,Z1815⟩,(R u117 Z2748 117),Z3837⟩,⟨⟨(R u68 Z999 68),Z5696,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z1986 47),Z7297,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2932 121),Z4400⟩⟩,⟨⟨⟨(R Z254 u14 14),Z5004,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u91 Z1381 91),(R Z6100 u64 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R Z7758 u64 64),Z2348,Z2348⟩,Z3199⟩,⟨⟨(R u78 Z628 78),(R Z5181 u86 86),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1607 32),(R Z6492 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2613,Z3564⟩,⟨⟨Z758,(R Z5406 u90 90),Z758,Z758⟩,⟨(R u68 Z1853 68),Z6913,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2785 117),Z3880⟩,⟨⟨(R u117 Z1064 117),Z5751,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2053 u56 56),Z7425,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2948 57),Z4604⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4905 u86 86) u90 90),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1146,Z5830,Z1146,Z1146⟩,⟨(R u106 (R u74 Z2175 74) 106),Z7474,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z333,Z5046,Z333,Z333⟩,⟨Z1450,Z6304,Z1450,Z1450⟩,(R u48 (R u47 Z2407 47) 48),Z3337⟩,⟨⟨(R u78 Z692 78),Z5256,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1703 65),Z6582,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2697 120),Z3644⟩,⟨⟨Z887,Z5556,Z887,Z887⟩,⟨(R u117 Z1914 117),(R Z7015 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 Z2893 120),(R Z4157 u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4934,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,Z5970,Z1179,Z1179⟩,⟨Z2235,(R Z7642 u64 64),Z2235,Z2235⟩,Z3087⟩,⟨⟨(R u68 Z371 68),(R (R Z5085 u86 86) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1507,Z6358,Z1507,Z1507⟩,(R u48 (R u47 Z2456 47) 48),Z3384⟩,⟨⟨Z713,Z5311,Z713,Z713⟩,⟨Z1788,Z6666,Z1788,Z1788⟩,(R u53 Z2735 53),Z3778⟩,⟨⟨Z966,Z5661,Z966,Z966⟩,⟨Z1965,Z7200,Z1965,Z1965⟩,(R u120 Z2911 120),(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4973,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1311 u10 10),Z6038,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2295,Z7691,Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z554 4),(R Z5147 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1568,Z6442,Z1568,Z1568⟩,(R u121 (R u117 Z2551 117) 121),Z3495⟩,⟨⟨Z736,(R Z5370 u90 90),Z736,Z736⟩,⟨(R u4 Z1822 4),Z6783,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2752 117),Z3859⟩,⟨⟨(R u68 Z1008 68),Z5705,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2007,(R Z7342 u64 64),Z2007,Z2007⟩,(R u121 Z2936 121),Z4480⟩⟩,⟨⟨⟨Z281,Z5010,Z281,Z281⟩,⟨(R u91 Z1388 91),Z6186,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u48 Z2362 48),Z7778,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3207⟩,⟨⟨(R u78 Z635 78),(R Z5192 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1612 32),Z6514,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2659,Z3585⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5415 u90 90),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u68 Z1860 68),(R Z6931 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2818 53),Z3884⟩,⟨⟨(R Z1070 u86 86),Z5793,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u120 Z2066 120),Z7435,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z2955 57),Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4684,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1097,Z5808,Z1097,Z1097⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7447,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z310,Z5026,Z310,Z310⟩,⟨(R u91 Z1393 91),(R Z6230 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u78 Z2383 78),(R Z7836 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z680 78),Z5223,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1623 32),Z6534,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2666,Z3596⟩,⟨⟨(R u1 Z825 1),Z5524,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6942,Z1871,Z1871⟩,(R u120 (R u117 Z2833 117) 120),Z4068⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4913 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,Z5856,Z1157,Z1157⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z7485 u64 64),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z341 4),Z5055,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1476,Z6316,Z1476,Z1476⟩,(R u47 Z2412 47),Z3353⟩,⟨⟨(R u78 (R u74 Z697 74) 78),Z5282,(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨(R Z1736 u42 42),Z6614,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u120 Z2705 120),Z3675⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z5564,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z1933,(R Z7036 u64 64),Z1933,Z1933⟩,(R u120 Z2900 120),(R Z4183 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4943 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1205 u56 56),Z5990,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2240 u111 111),Z7648,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3095⟩,⟨⟨(R u68 Z379 68),(R Z5109 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1518,Z6378,Z1518,Z1518⟩,(R u48 Z2465 48),Z3422⟩,⟨⟨(R u47 Z718 47),(R Z5337 u90 90),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1797,(R Z6686 u64 64),Z1797,Z1797⟩,(R u117 Z2740 117),Z3801⟩,⟨⟨(R u4 Z980 4),Z5677,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,Z7248,Z1973,Z1973⟩,(R u57 Z2921 57),(R Z4304 u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4991,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1370 91),Z6062,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2328,Z7736,Z2328,Z2328⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z599,(R Z5166 u86 86),Z599,Z599⟩,⟨Z1593,Z6462,Z1593,Z1593⟩,Z2582,Z3531⟩,⟨⟨Z745,(R Z5389 u90 90),Z745,Z745⟩,⟨(R u4 Z1833 4),(R Z6847 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2761 53),Z3868⟩,⟨⟨(R u68 Z1016 68),Z5724,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2026,(R Z7394 u64 64),Z2026,Z2026⟩,(R u121 Z2941 121),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4700,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1102,Z5815,Z1102,Z1102⟩,⟨(R u121 Z2123 121),(R Z7452 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3001 57)⟩,⟨⟨Z322,Z5031,Z322,Z322⟩,⟨Z1410,Z6250,Z1410,Z1410⟩,(R u106 (R u78 Z2393 78) 106),(R u120 Z3292 120)⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z5230,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6546,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,Z2675,Z3617⟩,⟨⟨Z859,Z5530,Z859,Z859⟩,⟨(R u117 Z1900 117),(R Z6970 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2843 117),Z4104⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4919 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,Z5868,Z1163,Z1163⟩,⟨(R u47 Z2194 47),Z7525,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z351 4),(R Z5067 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1498,Z6330,Z1498,Z1498⟩,(R u47 Z2416 47),Z3372⟩,⟨⟨Z706,Z5287,Z706,Z706⟩,⟨(R u106 Z1749 106),Z6634,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2716,Z3725⟩,⟨⟨(R Z941 u27 27),Z5578,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1942,(R Z7187 u64 64),Z1942,Z1942⟩,(R u120 Z2904 120),Z4200⟩⟩,⟨⟨⟨Z175,(R Z4949 u90 90),Z175,Z175⟩,⟨Z1235,Z6006,Z1235,Z1235⟩,⟨(R u48 Z2259 48),(R Z7672 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3099⟩,⟨⟨Z515,(R Z5129 u86 86),Z515,Z515⟩,⟨(R u32 Z1555 32),(R Z6398 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R (R u48 Z2480 48) u64 64),Z3430⟩,⟨⟨Z722,(R Z5354 u90 90),Z722,Z722⟩,⟨Z1808,(R Z6698 u64 64),Z1808,Z1808⟩,(R u117 Z2744 117),Z3823⟩,⟨⟨(R u4 Z987 4),Z5684,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,Z7294,Z1977,Z1977⟩,(R u57 Z2929 57),Z4376⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5000,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1375 91),Z6086,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2345 u111 111),(R Z7753 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z622 u14 14),(R Z5171 u86 86),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u91 Z1598 91),Z6478,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2609,Z3547⟩,⟨⟨(R Z755 u111 111),(R Z5395 u90 90),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1838 4),Z6905,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 (R u117 Z2781 117) 120),Z3876⟩,⟨⟨(R u53 Z1032 53),Z5731,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,Z7413,Z2030,Z2030⟩,(R u121 Z2945 121),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4728,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,Z5826,Z1135,Z1135⟩,⟨(R u106 (R u74 Z2169 74) 106),Z7457,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u121 Z3026 121)⟩,⟨⟨Z329,Z5042,Z329,Z329⟩,⟨(R u91 Z1429 91),Z6294,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u48 (R u47 Z2404 47) 48),Z3317⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z5247,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u65 Z1692 65),Z6564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2692 u56 56),Z3633⟩,⟨⟨Z879,Z5541,Z879,Z879⟩,⟨(R u117 Z1909 117),(R Z7000 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2847 117),Z4120⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4926,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1176,Z5954,Z1176,Z1176⟩,⟨Z2219,(R Z7587 u64 64),Z2219,Z2219⟩,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R Z5076 u86 86) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1502 32),(R Z6348 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u47 Z2420 47),Z3378⟩,⟨⟨Z710,Z5298,Z710,Z710⟩,⟨Z1765,(R Z6652 u64 64),Z1765,Z1765⟩,(R u53 Z2728 53),Z3759⟩,⟨⟨(R u91 Z954 91),Z5586,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1954,Z7193,Z1954,Z1954⟩,(R u120 Z2908 120),Z4248⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4968,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R Z6026 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2276,(R Z7684 u64 64),Z2276,Z2276⟩,Z3105⟩,⟨⟨(R u91 Z538 91),(R Z5136 u86 86),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u32 Z1562 32),Z6418,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3446⟩,⟨⟨Z732,(R Z5361 u90 90),Z732,Z732⟩,⟨Z1816,(R Z6730 u64 64),Z1816,Z1816⟩,(R u117 Z2749 117),Z3841⟩,⟨⟨(R u68 Z1002 68),Z5697,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u47 Z1992 47),Z7300,(R u47 Z1992 47),(R u47 Z1992 47)⟩,(R u121 Z2933 121),Z4404⟩⟩,⟨⟨⟨(R u78 Z263 78),Z5006,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u91 Z1384 91),Z6170,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2350 48),Z7759,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3200⟩,⟨⟨(R u78 Z629 78),(R Z5182 u86 86),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1608 32),Z6494,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2623,Z3566⟩,⟨⟨(R u32 Z766 32),(R Z5407 u90 90),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u68 Z1854 68),(R Z6916 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2787 117),Z3881⟩,⟨⟨(R u117 Z1065 117),Z5752,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u120 Z2059 120),Z7429,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2950 57),Z4612⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4907 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1150,Z5831,Z1150,Z1150⟩,⟨(R u106 Z2176 106),Z7475,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z3036 121)⟩,⟨⟨Z334,Z5048,Z334,Z334⟩,⟨Z1469,Z6306,Z1469,Z1469⟩,(R u48 (R u47 Z2408 47) 48),Z3339⟩,⟨⟨(R u78 Z693 78),Z5257,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,Z6586,Z1706,Z1706⟩,(R u120 Z2698 120),Z3645⟩,⟨⟨Z888,Z5558,Z888,Z888⟩,⟨(R u117 Z1917 117),(R Z7021 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u120 Z2894 120),(R Z4159 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4935,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1180,Z5974,Z1180,Z1180⟩,⟨(R Z2236 u111 111),Z7643,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3088⟩,⟨⟨(R u68 Z372 68),(R (R Z5086 u86 86) u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1509,Z6362,Z1509,Z1509⟩,(R u48 (R u47 Z2458 47) 48),Z3385⟩,⟨⟨(R u47 Z714 47),Z5312,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1789,(R Z6670 u64 64),Z1789,Z1789⟩,(R u53 Z2736 53),Z3780⟩,⟨⟨Z970,Z5662,Z970,Z970⟩,⟨Z1966,(R Z7201 u64 64),Z1966,Z1966⟩,(R u57 Z2914 57),(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4974,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1313 u10 10),Z6042,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u47 Z2296 47),(R Z7696 u64 64),(R u47 Z2296 47),(R u47 Z2296 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z5159 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1569,(R Z6446 u64 64),Z1569,Z1569⟩,Z2560,Z3501⟩,⟨⟨Z737,(R Z5372 u90 90),Z737,Z737⟩,⟨(R u4 Z1825 4),Z6784,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2753,Z3860⟩,⟨⟨(R u68 Z1010 68),Z5706,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,(R Z7352 u64 64),Z2010,Z2010⟩,(R u121 Z2937 121),Z4484⟩⟩,⟨⟨⟨Z302,Z5011,Z302,Z302⟩,⟨(R u91 Z1389 91),Z6190,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2379 106),(R Z7793 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3209⟩,⟨⟨Z639,(R Z5194 u90 90),Z639,Z639⟩,⟨(R u32 Z1614 32),Z6518,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2660,Z3589⟩,⟨⟨(R u78 Z786 78),(R Z5416 u90 90),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1862 68),Z6933,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2819 53),Z3886⟩,⟨⟨Z1087,Z5794,Z1087,Z1087⟩,⟨(R u120 Z2068 120),Z7440,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2973 121),Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22652 ok22652)
