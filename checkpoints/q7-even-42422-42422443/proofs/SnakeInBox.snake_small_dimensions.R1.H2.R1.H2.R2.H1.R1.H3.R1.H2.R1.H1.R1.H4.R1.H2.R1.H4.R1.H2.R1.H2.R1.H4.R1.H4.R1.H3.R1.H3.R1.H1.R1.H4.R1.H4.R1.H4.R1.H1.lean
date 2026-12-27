import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s41172 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067257) (lf 7674584212968361459744) (lf 155653)) (node (lf 95119098552483) (lf 837765192095219719) (lf 95119098552483) (lf 95119098552483)) (node (lf 140750106263712) (lf 9371909854331165917228) (lf 140750106263712) (lf 140750106263712)) (node (lf 16980353229) (lf 891816086956720188) (lf 16980353229) (lf 16980353229))) (node (node (lf 1646745) (lf 3195173) (lf 1153035864822644772) (lf 1646745)) (node (lf 24741897609229) (lf 963883579015348302) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143177) (lf 9150666020136072118318) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 6936804511016068513804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027202705) (lf 3244369) (lf 936852081955291196) (lf 14027202705)) (node (lf 16174686383) (lf 1144046255673950320) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 9371873833230728282170) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927759) (lf 1153029266276384782) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143888236565) (lf 3473789) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 1008923970718318620) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 9371981930616901648462) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 6051252714582900473878) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335431) (lf 3293443) (lf 1153022670414479392) (lf 1335431)) (node (lf 11745435815) (lf 1144009971924451374) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 7527082325669036064814) (lf 1614019) (lf 1614019)) (node (lf 53332287299617) (lf 6493893502061884063756) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624369291) (lf 3457327) (lf 140748628934694) (lf 13624369291)) (node (lf 130304007577741) (lf 1144027563976278094) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663171) (lf 7896125296833490157620) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 76972122685452) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10182836931263069331460) (lf 3277151) (lf 990895278423507004) (lf 10182836931263069331460)) (node (lf 1532083) (lf 1116987273641295900) (lf 1532083) (lf 1532083)) (node (lf 62128917192783) (lf 9150666026733141884986) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1153006176934510612) (lf 1974385) (lf 1974385))) (node (node (lf 33537050976269) (lf 98959536390149) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576115755) (lf 1135039055815114780) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 9150666042126304673878) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164280) (lf 7969822184643240591382) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 188423) (lf 3293453) (lf 8117504229121800667168) (lf 188423)) (node (lf 3825606697) (lf 1144013270459334708) (lf 3825606697) (lf 3825606697)) (node (lf 118211393167559) (lf 9297996778346138517550) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214430691488) (lf 6936651388628737638412) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1171471) (lf 3506491) (lf 7969876242132420296752) (lf 1171471)) (node (lf 34637770743823) (lf 1144031961552699397) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114897932) (lf 9150548929844295155764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 614443) (lf 7674512145478718750734) (lf 614443) (lf 614443))) (node (node (lf 2214797335) (lf 3309929) (lf 936856480941473860) (lf 2214797335)) (node (lf 103916265447603) (lf 927840484519739420) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709085573265) (lf 9150548943038434689100) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 6936723450620822208532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10738647182) (lf 123154228576284) (lf 10738647182) (lf 10738647182)) (node (lf 33539064438813) (lf 7896017206044386557996) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622509769) (lf 9150666050922397696102) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007675) (lf 1153040261929697302) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335897) (lf 3277079) (lf 8560081973902582349860) (lf 335897)) (node (lf 3959791659) (lf 1144016568860000314) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 9371873826633658515502) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 720652910354235404) (lf 1892455) (lf 1892455))) (node (node (lf 5435957263) (lf 3260743) (lf 7674692312553558081592) (lf 5435957263)) (node (lf 62125695688749) (lf 1144037459110920199) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 9372062981116543303732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974509) (lf 7674638246268285353998) (lf 1974509) (lf 1974509))) (node (node (lf 14563942553) (lf 3424627) (lf 972891875030270032) (lf 14563942553)) (node (lf 16577405095) (lf 1144016568389681180) (lf 16577405095) (lf 16577405095)) (node (lf 14832836805) (lf 9372062994310682837068) (lf 14832836805) (lf 14832836805)) (node (lf 974931) (lf 8560136008302017871892) (lf 974931) (lf 974931))) (node (node (lf 15100813457) (lf 783720902222528556) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705583) (lf 8265060173910305767468) (lf 69823216705583) (lf 69823216705583)) (node (lf 14765605018) (lf 846759199962005526) (lf 14765605018) (lf 14765605018)) (node (lf 69826975096895) (lf 792718203121172506) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 548871) (lf 17249050873) (lf 6936768493214165762080) (lf 548871)) (node (lf 12148056227) (lf 927837185984806919) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 9298167914032467279916) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 103360737558588) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1006739467) (lf 3326245) (lf 1153049058962374692) (lf 1006739467)) (node (lf 33538124849165) (lf 1035941170838618119) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996995) (lf 9372062977818008420398) (lf 5167996995) (lf 5167996995)) (node (lf 66527500754985) (lf 1153022669072302092) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 3424599) (lf 8117450201319434911804) (lf 1812111379)) (node (lf 16174686377) (lf 1144050653250650119) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 9150548933142830039098) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 990869989656068110) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944730714125) (lf 3383707) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515673) (lf 1135024762163740700) (lf 1515673) (lf 1515673)) (node (lf 103367511405016791359471638) (lf 9298276019115222040654) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 720658407912374294) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335443) (lf 3514795) (lf 7969840204539308245024) (lf 1335443)) (node (lf 127005338427555) (lf 927840484519739399) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 8486313017503677579310) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 639588119208902668) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 80999653353768227677749252) (lf 3309873) (lf 140748629196838) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1008923973201428566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 9298077846437966217268) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016073) (lf 8117504218126684389388) (lf 16712016073) (lf 16712016073))) (node (node (lf 1237015) (lf 3408225) (lf 107758448312382) (lf 1237015)) (node (lf 12550824083) (lf 837765192095219740) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 9372062984415078187066) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 6936696429023057936404) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 85837127663781805736280084) (lf 102258473926661) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178115550791936065562) (lf 1144052852273938460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882121) (lf 9372062999808240975958) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 7231970436092025864214) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1237127) (lf 3260687) (lf 8117540257918819696672) (lf 1237127)) (node (lf 11879653543) (lf 963872583764852794) (lf 11879653543) (lf 11879653543)) (node (lf 127007486173379) (lf 8265060175009817395246) (lf 127007486173379) (lf 127007486173379)) (node (lf 843875) (lf 1153003977374351372) (lf 843875) (lf 843875))) (node (node (lf 9961593105863934074886) (lf 3277119) (lf 7969930285327948841008) (lf 9961593105863934074886)) (node (lf 97318524510351) (lf 1035951066443415557) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 8855446060660679245876) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 1153003977508569102) (lf 1941675) (lf 1941675))) (node (node (lf 3825410069) (lf 3457387) (lf 1153040265016705092) (lf 3825410069)) (node (lf 103916265447589) (lf 1080962874132037660) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 8855446073854818779212) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419117745) (lf 7674638249566820237332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 53328528777233) (lf 131950321729564) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570810925) (lf 9297969755648862617644) (lf 68723570810925) (lf 68723570810925)) (node (lf 136903762043033) (lf 9372063008604333998182) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050675347516) (lf 6789122479731647971354) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1187975) (lf 3195163) (lf 7674674287159932289060) (lf 1187975)) (node (lf 11745468587) (lf 963882479503720524) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 9150548926545760272430) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 720652912501719052) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 3375437) (lf 140749836894264) (lf 3288604689)) (node (lf 62125695672337) (lf 1080990363466727526) (lf 62125695672337) (lf 62125695672337)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 2072813) (lf 828740403070435342) (lf 2072813) (lf 2072813))) (node (node (lf 32437539397651) (lf 3375481) (lf 1153042464845299792) (lf 32437539397651)) (node (lf 101167016493206) (lf 1035940071326973980) (lf 101167016493206) (lf 101167016493206)) (node (lf 14765719748) (lf 8855401038958056620110) (lf 14765719748) (lf 14765719748)) (node (lf 679987) (lf 140747420975124) (lf 679987) (lf 679987))) (node (node (lf 11476967587) (lf 963864887183458348) (lf 11476967587) (lf 11476967587)) (node (lf 12685090977) (lf 9371864818334892130348) (lf 12685090977) (lf 12685090977)) (node (lf 68725987057741) (lf 846766896543399972) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544365527102) (lf 1153022670011826202) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286739) (lf 17249018097) (lf 792721501656055840) (lf 286739)) (node (lf 12148121765) (lf 1008901982968873006) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 9371981911925203976236) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051153) (lf 17180680254) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 9597722763) (lf 3260711) (lf 1153018272770555942) (lf 9597722763)) (node (lf 103915728511147) (lf 1080977167783411719) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175202411205714526218) (lf 7896044232040197341236) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13282196222757367775272) (lf 7674692288364302270476) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013707411) (lf 3227993) (lf 891816086621175868) (lf 12013707411)) (node (lf 3959857203) (lf 810742494416699420) (lf 3959857203) (lf 3959857203)) (node (lf 936862535504150670) (lf 8855446063959214129210) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194287) (lf 6789077440436839301140) (lf 16175194287) (lf 16175194287))) (node (node (lf 51129237069837) (lf 3506559) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 1117015860944044060) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 7674584207470803320854) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 172037) (lf 3227913) (lf 1153024869437767712) (lf 172037)) (node (lf 1384489) (lf 1035926877187244037) (lf 1384489) (lf 1384489)) (node (lf 56630151012419) (lf 9371756733043346669614) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709890961569) (lf 6493920523659648335884) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 95117487743115) (lf 3211577) (lf 1153022671488221232) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 1035945570965700694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 8486430114392524308532) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579047833768) (lf 990868890144440332) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1252047976952643590) (lf 3514795) (lf 990910671452045374) (lf 1252047976952643590)) (node (lf 33538930286613) (lf 1008901980485435420) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553310987325458780586000) (lf 8486430127586663841868) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074417) (lf 8117288049742616723476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805797015) (lf 112155286536199) (lf 10805797015) (lf 10805797015)) (node (lf 103366643826842) (lf 7895990184446622285868) (lf 103366643826842) (lf 103366643826842)) (node (lf 12691792317210438467608) (lf 9298194964217533874272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136904835801273) (lf 8117414151631694954518) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 598023) (lf 3195157) (lf 8560280130087163756576) (lf 598023)) (node (lf 12416524453) (lf 1008908580172857402) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 9298077843139431333934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709669) (lf 6936669403027247153164) (lf 15906709669) (lf 15906709669))) (node (node (lf 11745222795) (lf 3195205) (lf 8117540266714912718896) (lf 11745222795)) (node (lf 131403384938639) (lf 1117015860944044037) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 8855473082258443518004) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723052202) (lf 6493974567954688507918) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5973155865) (lf 3408241) (lf 1153035867104346182) (lf 5973155865)) (node (lf 846777897163571364) (lf 918836583665713180) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8265082710607389065360) (lf 8855473095452583051340) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445818464107209818288) (lf 828743699457835028) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1297089471455658000) (lf 138546786828293) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12685107373) (lf 7896044227642150830124) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 9372081028500401651824) (lf 16711885001) (lf 16711885001)) (node (lf 141304224653533) (lf 8117288053041151606810) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1187973) (lf 3473693) (lf 7674692301558441803812) (lf 1187973)) (node (lf 11745452195) (lf 1080976069681348684) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 8855446057362144362542) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 6936723446222775697420) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715087) (lf 3490125) (lf 8117504242315940200504) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 1135033558861054054) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523106831) (lf 9298077849736501100602) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 846754801579950094) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270046982567772170) (lf 3473785) (lf 1153042465382170712) (lf 1270046982567772170)) (node (lf 135251876954262) (lf 1144026463994478620) (lf 135251876954262) (lf 135251876954262)) (node (lf 14765555860) (lf 8486511193479468286030) (lf 14765555860) (lf 14765555860)) (node (lf 8389599349) (lf 1153035863748902932) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013887651) (lf 1080958477495304236) (lf 12013887651) (lf 12013887651)) (node (lf 17248526497) (lf 8855364991469339918380) (lf 17248526497) (lf 17248526497)) (node (lf 1567305453124812828) (lf 846773493613166640) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 17181958390) (lf 140747823628314) (lf 17181958390) (lf 17181958390))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 7969822190140798730272) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1080959577006932014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459205866317692932) (lf 9298276000423524368428) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 53332689952801) (lf 140751447810128) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403045515) (lf 3391789) (lf 846767993571999782) (lf 10403045515)) (node (lf 103915460059277) (lf 1117005966346223694) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 9150422829054728552500) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 8560136003903971360780) (lf 15638257833) (lf 15638257833))) (node (node (lf 29139004497941) (lf 3178845) (lf 936852082894962748) (lf 29139004497941)) (node (lf 1482931) (lf 963864884028997660) (lf 1482931) (lf 1482931)) (node (lf 1712209) (lf 8855473085556978401338) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 6936669407425293664276) (lf 17114718415) (lf 17114718415))) (node (node (lf 51129505521685) (lf 94560953008133) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 1117019159478976540) (lf 1531963) (lf 1531963)) (node (lf 118761685827734) (lf 8855473100950141190230) (lf 118761685827734) (lf 118761685827734)) (node (lf 2023639) (lf 6936768487716607623190) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1220741) (lf 3178765) (lf 140748226281504) (lf 1220741)) (node (lf 7046766631) (lf 1116991672560844852) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 8264979110216524578862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441489) (lf 8117234002149041668108) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 918813498284261508) (lf 3359035) (lf 1153024870511509552) (lf 918813498284261508)) (node (lf 26941189349391) (lf 1135024762163740677) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 9371873829932193398836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909411) (lf 1153049057351761932) (lf 909411) (lf 909411))) (node (node (lf 14429642899) (lf 3424615) (lf 17180639294) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 1135002771930857500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595533) (lf 9371873843126332932172) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347177) (lf 6493992585651732906004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87971266216078) (lf 117653515763717) (lf 87971266216078) (lf 87971266216078)) (node (lf 1548349) (lf 9371729710346070769708) (lf 1548349) (lf 1548349)) (node (lf 15101272279) (lf 9372026976508780085344) (lf 15101272279) (lf 15101272279)) (node (lf 1121531562716496056) (lf 7674737329858134196246) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 598021) (lf 3326229) (lf 1153049058693939232) (lf 598021)) (node (lf 15637881001) (lf 1035930177937129530) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 8486430111093989425198) (lf 1646665) (lf 1646665)) (node (lf 15839592612) (lf 1153006176397639692) (lf 15839592612) (lf 15839592612))) (node (node (lf 1187857) (lf 3342661) (lf 1153042462697816112) (lf 1187857)) (node (lf 1071953480082866318) (lf 1135030260326170720) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 121509793800333) (lf 9150666023434607001652) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 1153011674090078222) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805780629) (lf 3506545) (lf 1153042464174211142) (lf 10805780629)) (node (lf 846777897163456660) (lf 1035930175722176540) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8855446076609772716176) (lf 9150666036628746534988) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958563) (lf 7231970434992514236436) (lf 958563) (lf 958563))) (node (node (lf 15100813465) (lf 139646432673797) (lf 15100813465) (lf 15100813465)) (node (lf 16980091061) (lf 9150422824656682041388) (lf 16980091061) (lf 16980091061)) (node (lf 9150593986187843141784) (lf 846754801915494414) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140754468831420) (lf 747682204699901978) (lf 140754468831420) (lf 140754468831420)))) (node (node (node (lf 1253521) (lf 3211553) (lf 936838887815757860) (lf 1253521)) (node (lf 12550758539) (lf 1135019265209892940) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 8855473078959908634670) (lf 14564270277) (lf 14564270277)) (node (lf 1071984270166769830) (lf 7674638245168773726220) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 11879456909) (lf 3457359) (lf 1153040264211398712) (lf 11879456909)) (node (lf 132503030849709) (lf 1117024657909678192) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465414) (lf 8486430117691059191866) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 140747018321934) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269899) (lf 3375485) (lf 140752253075548) (lf 1269899)) (node (lf 1405154423310975000) (lf 1080977167783411740) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 48934106587159) (lf 9371954909019137376334) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 1153042460818767892) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 1144008872278605868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248428193) (lf 8265105209906579554348) (lf 17248428193) (lf 17248428193)) (node (lf 2072797) (lf 140749300523056) (lf 2072797) (lf 2072797)) (node (lf 141304359002353) (lf 1153042461221421082) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 548869) (lf 17249067249) (lf 6936723457217891975200) (lf 548869)) (node (lf 99517145063587) (lf 837765197262700590) (lf 99517145063587) (lf 99517145063587)) (node (lf 140749837828256) (lf 8486511174787770613804) (lf 140749837828256) (lf 140749837828256)) (node (lf 53332690001999) (lf 936852083230507068) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1646761) (lf 3227941) (lf 1153040262869221412) (lf 1646761)) (node (lf 33538124898317) (lf 1008919575154917454) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769540) (lf 9298239972726016966702) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243913) (lf 7674674273965792755724) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7674638256168252850316) (lf 3260753) (lf 140750105329724) (lf 7674638256168252850316)) (node (lf 11879686313) (lf 1135043453861691397) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 8265105217603160948794) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927727) (lf 1153030365788028942) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236557) (lf 3506557) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 1035945568885194780) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 9150666037728258162766) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 6125039690877872898070) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204363) (lf 3326211) (lf 846764695037116448) (lf 1204363)) (node (lf 127005338443943) (lf 918833288956182580) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758963909) (lf 7600869301964008489006) (lf 13758963909) (lf 13758963909)) (node (lf 12986944728738600517712) (lf 639588117061419020) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3178801) (lf 891803991993270310) (lf 1155085)) (node (lf 103915460010125) (lf 1144027563506122759) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 8265060178308352278580) (lf 1663115) (lf 1663115)) (node (lf 16712081641) (lf 140746884104204) (lf 16712081641) (lf 16712081641))) (node (node (lf 12147925139) (lf 3318163) (lf 1153042463503122492) (lf 12147925139)) (node (lf 1466531) (lf 1135001672419213340) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 9298239979323086733370) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 6125039689778361270292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 51129237020685) (lf 98964972404764) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 1144046255204073500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348809) (lf 9298239994716249522262) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466033208) (lf 8560117995003019984918) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 319495) (lf 3162383) (lf 936836689732173856) (lf 319495)) (node (lf 7046832169) (lf 918836587491065914) (lf 7046832169) (lf 7046832169)) (node (lf 127007486189767) (lf 9371783754641110941742) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214430625952) (lf 7674521151578461880332) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9961448974183116652550) (lf 3522875) (lf 1153029268558086192) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1144031962022789206) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 9298122882434240004148) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133264657432618) (lf 666610816484802574) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410071) (lf 3342697) (lf 8560226106682844512324) (lf 3825410071)) (node (lf 101716973740181) (lf 963869282075574300) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595473) (lf 9298122895628379537484) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 747678906165018644) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10335993998) (lf 123151744991239) (lf 10335993998) (lf 10335993998)) (node (lf 68723570860077) (lf 8264952087519248678956) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930391) (lf 9298240003512342544486) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072701) (lf 140747555454998) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598041) (lf 3293463) (lf 1153018272636338212) (lf 598041)) (node (lf 3959808043) (lf 1144016568994218042) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 8265105211006091182126) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 7674566187574735667212) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3293511) (lf 8117414170323392626744) (lf 2214731789)) (node (lf 62125695688745) (lf 1144037459715145824) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898132620) (lf 9372080995515052818484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980517101) (lf 792711606051405838) (lf 16980517101) (lf 16980517101))) (node (node (lf 14564139161) (lf 3195253) (lf 8560262142076933308496) (lf 14564139161)) (node (lf 16577405079) (lf 927853678659469340) (lf 16577405079) (lf 16577405079)) (node (lf 14832836757) (lf 9372081008709192351820) (lf 14832836757) (lf 14832836757)) (node (lf 974899) (lf 1153024868632461332) (lf 974899) (lf 974899))) (node (node (lf 1335331) (lf 810742499852582956) (lf 1335331) (lf 1335331)) (node (lf 174826577149998) (lf 8855355984270085161004) (lf 174826577149998) (lf 174826577149998)) (node (lf 14765605018) (lf 846761398985261082) (lf 14765605018) (lf 14765605018)) (node (lf 14093884496544902529118) (lf 1153018271965249562) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 155659) (lf 17249050865) (lf 7674638256163890004000) (lf 155659)) (node (lf 99517413531813) (lf 963865986695086126) (lf 99517413531813) (lf 99517413531813)) (node (lf 5033746499) (lf 9371954890327439704108) (lf 5033746499) (lf 5033746499)) (node (lf 1576312652513853518) (lf 1044938474623098940) (lf 1576312652513853518) (lf 1576312652513853518))) (node (node (lf 1812045835) (lf 3162407) (lf 6789194543922755797030) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 1035941173053407310) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996939) (lf 9372080992216517935150) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642313) (lf 846753699920838668) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812127763) (lf 3473751) (lf 1153029269363392572) (lf 1812127763)) (node (lf 16174686353) (lf 1144052852743716988) (lf 16174686353) (lf 16174686353)) (node (lf 113813078204559) (lf 9298122885732774887482) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 1153042460416114702) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537051025429) (lf 3408255) (lf 33537051025429) (lf 33537051025429)) (node (lf 2039993) (lf 1144031961552699420) (lf 2039993) (lf 2039993)) (node (lf 103367511432038939215052822) (lf 9372062995410194464846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 7674566193072293806102) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597603) (lf 3383707) (lf 8117414157129253093408) (lf 1597603)) (node (lf 15503515811) (lf 963869282075574277) (lf 15503515811) (lf 15503515811)) (node (lf 47834058006599) (lf 8855247898978539700270) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944727638820388896) (lf 1152999579327774732) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 6936804530807277813808) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1008923970718318599) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688525) (lf 9371864822732938641460) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712016041) (lf 1153035863212032012) (lf 16712016041) (lf 16712016041))) (node (node (lf 1252013892092182534) (lf 3440993) (lf 108857959956542) (lf 1252013892092182534)) (node (lf 1482805) (lf 918829986595848220) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 9372080998813587701818) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 720657308400746516) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 85837127663781805736280076) (lf 102258473926663) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124557991190806554) (lf 6641611587432091074604) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882073) (lf 9372081014206750490710) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775325369) (lf 7305757412386998288406) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1368199) (lf 3293455) (lf 972865486751203360) (lf 1368199)) (node (lf 12416524455) (lf 963872580610506759) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 8486421103894734667822) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 5903651734897633214476) (lf 811075) (lf 811075))) (node (node (lf 9961593105863866925062) (lf 3350935) (lf 8117504237917893689392) (lf 9961593105863866925062)) (node (lf 97318524477583) (lf 1035951068523839584) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849485) (lf 9150593965840568942644) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958091) (lf 6125012664882062114830) (lf 1958091) (lf 1958091))) (node (node (lf 5972893717) (lf 3506539) (lf 1153042464039993412) (lf 5972893717)) (node (lf 103916265447573) (lf 1116991671687872540) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 9150593979034708475980) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014928) (lf 8117360107336654782484) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1297054836503805968) (lf 136347495137285) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 68723570810909) (lf 9371756731943835041836) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272265) (lf 9372081023002843512934) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675216444) (lf 6936696432321592819738) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1253511) (lf 3244315) (lf 8560118002699601379364) (lf 1253511)) (node (lf 11611234467) (lf 1008918475643289676) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 9298122879135705120814) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 8560009903114404757516) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088337) (lf 3391821) (lf 7674728341350577111096) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1117019159478976517) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523139655) (lf 8486421110491804434490) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941709) (lf 1153022669206519822) (lf 1941709) (lf 1941709))) (node (node (lf 32437539397643) (lf 3408249) (lf 140751447769168) (lf 32437539397643)) (node (lf 135252279705766) (lf 1080976068271767580) (lf 135252279705766) (lf 135252279705766)) (node (lf 120960776175764) (lf 9150548944137946316878) (lf 120960776175764) (lf 120960776175764)) (node (lf 111830139851395718072385586) (lf 7674728321559367811092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013838499) (lf 1008900883457245228) (lf 12013838499) (lf 12013838499)) (node (lf 17248526521) (lf 7896134299634698403884) (lf 17248526521) (lf 17248526521)) (node (lf 53332555702301) (lf 936838889090973732) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457101795695841518534718) (lf 8117414153830718210074) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548883) (lf 17249018081) (lf 1153018272367902752) (lf 548883)) (node (lf 6641602578041397330052) (lf 1008901980485435399) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 111063963566275) (lf 9150666019036560490540) (lf 111063963566275) (lf 111063963566275)) (node (lf 53332690051105) (lf 972891875365814352) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 10403029131) (lf 3309863) (lf 7674674288259443916838) (lf 10403029131)) (node (lf 97318390292621) (lf 1080977169327194190) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 8264979113515059462196) (lf 13893214411) (lf 13893214411)) (node (lf 16175145191) (lf 7969840193544191967244) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013756563) (lf 3277145) (lf 1153030368875036732) (lf 12013756563)) (node (lf 3557187619) (lf 837764092583575580) (lf 3557187619) (lf 3557187619)) (node (lf 1071971074416656526) (lf 9150593969139103825978) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114718439) (lf 6936651393026784149524) (lf 17114718439) (lf 17114718439))) (node (node (lf 51131384569883) (lf 3539327) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 1135030259721961500) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 9150593984532266614870) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089207) (lf 7969732112650693017622) (lf 2089207) (lf 2089207)))) (node (node (node (lf 303109) (lf 3260681) (lf 972865486348337184) (lf 303109)) (node (lf 2751782949) (lf 1035926879268028468) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 7527109347266800336942) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345474257) (lf 6936642381429482881036) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112711552835723) (lf 3227961) (lf 846773491130138672) (lf 112711552835723)) (node (lf 1433647) (lf 1035945568885194759) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 8855364995867386429492) (lf 51132458639373) (lf 51132458639373)) (node (lf 909421) (lf 8560280119092047478796) (lf 909421) (lf 909421))) (node (node (lf 1253527) (lf 3539297) (lf 118753564753982) (lf 1253527)) (node (lf 31339638464533) (lf 1035923578652311580) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901283135817486237712) (lf 8855365009061525962828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363537) (lf 720657310548230164) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805797007) (lf 113254932381701) (lf 10805797007) (lf 10805797007)) (node (lf 103366643761306) (lf 8264925065921484406828) (lf 103366643761306) (lf 103366643761306)) (node (lf 12691900403601495359512) (lf 9371981940512506298464) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153058410315186392) (lf 846759199626461206) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 139269) (lf 3227925) (lf 1153042461624074272) (lf 139269)) (node (lf 15637749925) (lf 1035930175722176517) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 9371864819434403758126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15637979301) (lf 7674539165976971395084) (lf 15637979301) (lf 15637979301))) (node (node (lf 13892706443) (lf 3227973) (lf 972874282844225584) (lf 13892706443)) (node (lf 792729753094504590) (lf 1117015861816655968) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 130306960662733) (lf 9150620987438333214772) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1153009475066789902) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3441009) (lf 972886377472131142) (lf 10268893333)) (node (lf 846777897163571348) (lf 927843783054671900) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8855378520966094717072) (lf 9150621000632472748108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464106941382832) (lf 7674674278363839266836) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1297089471455625232) (lf 138547391594524) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091067) (lf 8264979109117012951084) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 9372081032898448162936) (lf 16711884953) (lf 16711884953)) (node (lf 141304224653501) (lf 720660609083113498) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1253509) (lf 3490077) (lf 8117414159328276348964) (lf 1253509)) (node (lf 12550791339) (lf 1117004865827602437) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 9150593962542034059310) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 747674508118507532) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456911) (lf 3359055) (lf 936849883871707192) (lf 11879456911)) (node (lf 97318524526761) (lf 1135033558995271782) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232238784527) (lf 9371864826031473524794) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906480301) (lf 1153024868229808142) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627475) (lf 3506553) (lf 1044953867785846872) (lf 12550627475)) (node (lf 1515577) (lf 963883575726948380) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 8855446074954330406990) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 1153040261795479572) (lf 8121131061) (lf 8121131061))) (node (node (lf 801734203301724323) (lf 1116987273641295877) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12416589985) (lf 9150512896649229615148) (lf 12416589985) (lf 12416589985)) (node (lf 1843421) (lf 936845486160740400) (lf 1843421) (lf 1843421)) (node (lf 17181958382) (lf 8117504225823265783834) (lf 17181958382) (lf 17181958382))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 8117396142730743578656) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1116988373152940037) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1459208065340948484) (lf 9372062976718496792620) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 53332555800657) (lf 17180680286) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11476787339) (lf 3457325) (lf 846767995719483430) (lf 11476787339)) (node (lf 97318390243469) (lf 1135020364721520718) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 9297996781644673400884) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803303) (lf 1153024868095590412) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 83417800140907063963435012) (lf 3244381) (lf 1153035866433257532) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 1008900880973791260) (lf 12550840499) (lf 12550840499)) (node (lf 44535523156041) (lf 9150620990736868098106) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718383) (lf 7674539170375017906196) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537319477261) (lf 94560953008135) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638710399027) (lf 1135033558256893980) (lf 34638710399027) (lf 34638710399027)) (node (lf 135254427492502) (lf 9150621006130030886998) (lf 135254427492502) (lf 135254427492502)) (node (lf 2039929) (lf 1153018271696814102) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1351813) (lf 3195149) (lf 1153029267484344352) (lf 1351813)) (node (lf 3288670245) (lf 1116991672695062580) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 8486340039101441851438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709622460577) (lf 666609716973174796) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 96763331985456) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 1135024762768031830) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 8265105214304626065460) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909387) (lf 6124985643284297842702) (lf 909387) (lf 909387))) (node (node (lf 1761431) (lf 3457383) (lf 7674737355146901635140) (lf 1761431)) (node (lf 93091568025198314593337364) (lf 1144009971319816220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858316945) (lf 8265105227498765598796) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856689) (lf 738671706910261268) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 87971266216078) (lf 117653515763719) (lf 87971266216078) (lf 87971266216078)) (node (lf 33539064504365) (lf 6862999537914772619308) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 9298276029010826690656) (lf 14564384969) (lf 14564384969)) (node (lf 1153058409375531192) (lf 1153030366324899862) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 204817) (lf 3162391) (lf 6789194542823244169252) (lf 204817)) (node (lf 8560118009301034123428) (lf 1080966174076698682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4899528773) (lf 8855364992568851546158) (lf 4899528773) (lf 4899528773)) (node (lf 129757942939812) (lf 6493974566855176880140) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1140973581) (lf 3162439) (lf 140749300285488) (lf 1140973581)) (node (lf 1071953480082833550) (lf 1135030260460388448) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130305886822541) (lf 9298239976024551850036) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 7674593210272011567118) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393365) (lf 3539313) (lf 140750776680518) (lf 12416393365)) (node (lf 12416606375) (lf 1080966172666970140) (lf 12416606375) (lf 12416606375)) (node (lf 5839151171) (lf 9298239989218691383372) (lf 5839151171) (lf 5839151171)) (node (lf 958547) (lf 7674692292762348781588) (lf 958547) (lf 958547))) (node (node (lf 1319057) (lf 139646903238684) (lf 1319057) (lf 1319057)) (node (lf 16980091053) (lf 9297996777246626889772) (lf 16980091053) (lf 16980091053)) (node (lf 14832722075) (lf 936826794463068174) (lf 14832722075) (lf 14832722075)) (node (lf 140754468700348) (lf 747682206847385626) (lf 140754468700348) (lf 140754468700348)))) (node (node (node (lf 1384593) (lf 3244321) (lf 140748494716964) (lf 1384593)) (node (lf 6862972516324592599178) (lf 1144026464464650316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 9150620984139798331438) (lf 15638012101) (lf 15638012101)) (node (lf 1108013067185733798) (lf 8117360102938608271372) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14026940557) (lf 3490127) (lf 990893079400251448) (lf 14026940557)) (node (lf 11879702697) (lf 1117024658043895920) (lf 11879702697) (lf 11879702697)) (node (lf 100949364581849158054887438) (lf 8855364999165921312826) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 7305793436785970806798) (lf 7584211023) (lf 7584211023))) (node (node (lf 1532059) (lf 3391869) (lf 1153049062720471132) (lf 1532059)) (node (lf 11511308765289616048152) (lf 1117005965339246620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232775721031) (lf 8855473096552094679118) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 140747421237268) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773096719422698307588) (lf 810743599498428462) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 103366442483872) (lf 8855401020266358947884) (lf 103366442483872) (lf 103366442483872)) (node (lf 16980353229) (lf 846777891659677752) (lf 16980353229) (lf 16980353229)) (node (lf 17249067261) (lf 140747823890458) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 90119) (lf 17249067233) (lf 1153012774809681952) (lf 90119)) (node (lf 99517413499043) (lf 918829990421299246) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153024871049330848) (lf 8855446056262632734764) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 69825498701911) (lf 972880880249536572) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 7379454317793767374980) (lf 3260709) (lf 1153042461892509732) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1035941170838618117) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9372026949020989390894) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 8117396131735627300876) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1204243) (lf 3342673) (lf 7305793462074738245692) (lf 1204243)) (node (lf 11879686289) (lf 1135043454465704056) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 8486466146488078221370) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 1153035863346249742) (lf 8523735119) (lf 8523735119))) (node (node (lf 33537319477275) (lf 3539325) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 1080981565829988380) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151174) (lf 9298239990318203011150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6789122477532624715798) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335435) (lf 3416479) (lf 7231970441589584003104) (lf 1335435)) (node (lf 15503532199) (lf 927840484519739397) (lf 15503532199) (lf 15503532199)) (node (lf 1646789) (lf 7896017207143898185774) (lf 1646789) (lf 1646789)) (node (lf 12986944728738600517664) (lf 7305550241306580729868) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 42333143965709) (lf 3244337) (lf 7969930279830390702118) (lf 42333143965709)) (node (lf 130304812884133) (lf 1144027564110495822) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 8855355988668131672116) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 1153029266142167052) (lf 16175145161) (lf 16175145161))) (node (node (lf 12147957909) (lf 3342687) (lf 140750105591868) (lf 12147957909)) (node (lf 1466515) (lf 1144008871808172060) (lf 1466515) (lf 1466515)) (node (lf 53331750395977) (lf 9372026955618059157562) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 6493974571253223391252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 51131384569877) (lf 98959536390151) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 1135043453861691420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769431) (lf 9372026971011221946454) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956299993) (lf 1153022669743390742) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 581639) (lf 3211535) (lf 8560226086891635212320) (lf 581639)) (node (lf 7046897705) (lf 927843786745823290) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 7600977388355065577518) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214162190496) (lf 7969669056758351577100) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 9961593089371192508422) (lf 3211583) (lf 891809489551409200) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 1144031961552699399) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301387) (lf 9371909858729212428340) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958125) (lf 1153002877996924942) (lf 1958125) (lf 1958125))) (node (node (lf 5972893719) (lf 3359083) (lf 1153035866970128452) (lf 5972893719)) (node (lf 103915996995733) (lf 1008905279020367900) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579145) (lf 9371909871923351961676) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 6789194534027151147028) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1318945) (lf 123154362794012) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 8855247897879028072492) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622509721) (lf 9372026979807314968678) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727329235005) (lf 1153049058022850582) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 598057) (lf 3326231) (lf 6936804524210208047140) (lf 598057)) (node (lf 3959775267) (lf 927853682350473292) (lf 3959775267) (lf 3959775267)) (node (lf 5973286981) (lf 8486466139891008454702) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 7969714092754625363980) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 3342663) (lf 846777891324133432) (lf 3288473613)) (node (lf 62125695688721) (lf 1080990361923141637) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854107422429315212) (lf 7600977394952135344186) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 1153018271159943182) (lf 16175177933) (lf 16175177933))) (node (node (lf 7969822190145161576596) (lf 3277173) (lf 1153040265822011472) (lf 7969822190145161576596)) (node (lf 12013854871) (lf 963882476215304220) (lf 12013854871) (lf 12013854871)) (node (lf 14564237461) (lf 8265105228598277226574) (lf 14564237461) (lf 14564237461)) (node (lf 811091) (lf 936830091722735636) (lf 811091) (lf 811091))) (node (node (lf 2617548835) (lf 918828890909671468) (lf 2617548835) (lf 2617548835)) (node (lf 174830805049390) (lf 9150503889449974857772) (lf 174830805049390) (lf 174830805049390)) (node (lf 1654938) (lf 846764697520144416) (lf 1654938) (lf 1654938)) (node (lf 14093884496544902529086) (lf 8117396139432208695322) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 17249050849) (lf 7969786161343779700768) (lf 286731)) (node (lf 11611218085) (lf 963865986829303854) (lf 11611218085) (lf 11611218085)) (node (lf 5570617411) (lf 8855473077860397006892) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 140750105632828) (lf 1843297) (lf 1843297))) (node (node (lf 5033271307) (lf 3211559) (lf 792724800190939174) (lf 5033271307)) (node (lf 90673421238059478307651596) (lf 1080977167783411717) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214723) (lf 7527109350565335220276) (lf 5302214723) (lf 5302214723)) (node (lf 66528037642281) (lf 7231970430594467725324) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3178841) (lf 7674737350748855124028) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1144052852877934716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405532684431) (lf 9371909862027747311674) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114734831) (lf 140747018584078) (lf 17114734831) (lf 17114734831))) (node (node (lf 51129237069845) (lf 3441023) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 1035951066443415580) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038389123694614) (lf 9372081009808703979598) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2040055) (lf 7969714098252183502870) (lf 2040055) (lf 2040055)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 846764697184600096) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 963869285229969460) (lf 15503581351) (lf 15503581351)) (node (lf 56630151028807) (lf 9150395804158429397038) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709890961617) (lf 5682263784414951669772) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017446539126980612) (lf 3522869) (lf 828759094768107568) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1008923973335646294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 7896134304032744914996) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803273) (lf 8117540246923703418892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10256777027746147745798) (lf 3473761) (lf 972891874627551294) (lf 10256777027746147745798)) (node (lf 33538930286643) (lf 927837185984806940) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843418129) (lf 7896134317226884448332) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 7674566191972782178324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 85837127663780156267462668) (lf 102263641554972) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 6862972516317008347180) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 8855473106447699329120) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185305) (lf 7674692293861860409366) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1630343) (lf 3326223) (lf 1153040262600785952) (lf 1630343)) (node (lf 15637749927) (lf 963872583899070522) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 8855355985369596788782) (lf 127008023109831) (lf 127008023109831)) (node (lf 811043) (lf 6493947545257412608012) (lf 811043) (lf 811043))) (node (node (lf 11745239183) (lf 3547567) (lf 936845485825196080) (lf 11745239183)) (node (lf 131403519221903) (lf 1080987064797626464) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 9298167918430513791028) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 693632412101591054) (lf 1958059) (lf 1958059))) (node (node (lf 3825475609) (lf 3285391) (lf 1153049061109858372) (lf 3825475609)) (node (lf 101716973625493) (lf 1135006070465789980) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353681) (lf 9298167931624653324364) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014896) (lf 1153018271562596372) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10625756950164750401552) (lf 136347495137287) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570745373) (lf 7527109346167288709164) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711950553) (lf 9298276037806919712880) (lf 16711950553) (lf 16711950553)) (node (lf 14020088513050138345532) (lf 7674566195271317061658) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1384583) (lf 3277083) (lf 1153022670682914852) (lf 1384583)) (node (lf 12550774955) (lf 1035940071326973957) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 9371909855430677545006) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 1153009474932572172) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436219409) (lf 3440973) (lf 891813887597920312) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1117019160351539302) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232238784587) (lf 8855355991966666555450) (lf 52232238784587) (lf 52232238784587)) (node (lf 1941677) (lf 846754799432466446) (lf 1941677) (lf 1941677))) (node (node (lf 10404224881745549475850) (lf 3424633) (lf 1153049061915164752) (lf 10404224881745549475850)) (node (lf 135252279705750) (lf 1117004865827602460) (lf 135252279705750) (lf 135252279705750)) (node (lf 14765719700) (lf 9298122896727891165262) (lf 14765719700) (lf 14765719700)) (node (lf 2023603) (lf 1153029266679037972) (lf 2023603) (lf 2023603))) (node (node (lf 11476983971) (lf 1035922479140667397) (lf 11476983971) (lf 11476983971)) (node (lf 12685025441) (lf 8265069181109560524844) (lf 12685025441) (lf 12685025441)) (node (lf 68725987057693) (lf 936838890701586468) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754603131118) (lf 846761398649716762) (lf 140754603131118) (lf 140754603131118))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952545) (lf 6936804522011184791584) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008901983103090734) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9298239971626505338924) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 990906273875329104) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476770955) (lf 3326247) (lf 8560118003799113007142) (lf 11476770955)) (node (lf 103915460059301) (lf 1117005965339246597) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 8486340042399976734772) (lf 13758980291) (lf 13758980291)) (node (lf 16712016103) (lf 8117414146134136815628) (lf 16712016103) (lf 16712016103))) (node (node (lf 801725406134829203) (lf 3293529) (lf 7969930291925018607676) (lf 801725406134829203)) (node (lf 3959840803) (lf 918828887084204060) (lf 3959840803) (lf 3959840803)) (node (lf 1071971074416623758) (lf 9298167921729048674362) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911055) (lf 5903651739295679725588) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143888187405) (lf 126452897726469) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 1144037459110920220) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 9298167937122211463254) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 6936723451720333836310) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 565253) (lf 3293449) (lf 990879885126254624) (lf 565253)) (node (lf 3288670247) (lf 1080962875541815348) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 7600896323561772761134) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890896033) (lf 666609714825691148) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552868493) (lf 3277113) (lf 7231970450385677025328) (lf 112711552868493)) (node (lf 26941189349415) (lf 1080981567239487574) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625468941) (lf 9150512901047276126260) (lf 59929625468941) (lf 59929625468941)) (node (lf 893003) (lf 1153042460281896972) (lf 893003) (lf 893003))) (node (node (lf 14429659287) (lf 3359079) (lf 140751984590910) (lf 14429659287)) (node (lf 33538661720085) (lf 1080959575597105180) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461164236816) (lf 9150512914241415659596) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419363505) (lf 8560009907512451268628) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805764239) (lf 113258623778844) (lf 10805764239) (lf 10805764239)) (node (lf 846779546229620890) (lf 9150368781461153497132) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103972048137830297584074776) (lf 9150666047623862812768) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153058410315186360) (lf 8560136009401529499670) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 204805) (lf 3277077) (lf 1044923081460269088) (lf 204805)) (node (lf 12416589993) (lf 1035930177802911802) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 7896134300734210031662) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906414757) (lf 8117261023746805940236) (lf 15906414757) (lf 15906414757))) (node (node (lf 13892968591) (lf 3260741) (lf 1153040263674527792) (lf 13892968591)) (node (lf 1071953480082866342) (lf 1117015860944044039) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 121510062301325) (lf 9298194940028278063156) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 7674584203072756809742) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805780631) (lf 3457393) (lf 1153040265150922822) (lf 10805780631)) (node (lf 828761849185206420) (lf 963872580610506780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609906966672) (lf 9298194953222417596492) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818463007429755056) (lf 1153022669609173012) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10625756950164750401552) (lf 138546786828295) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916399665325) (lf 8486340038001930223660) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904298930377) (lf 846753702403866636) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304224522429) (lf 1153009475872096282) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1384581) (lf 3522845) (lf 846766896207855652) (lf 1384581)) (node (lf 11745452171) (lf 1117004866700378188) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 9298167915131978907694) (lf 15638012103) (lf 15638012103)) (node (lf 1108016365787996358) (lf 6936768482219049484300) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 14026940559) (lf 3408207) (lf 1153035866164822072) (lf 14026940559)) (node (lf 11879702701) (lf 1144040757645852677) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534087) (lf 7896134307331279798330) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 882783596854099982) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3187075) (lf 140751984640088) (lf 1269907)) (node (lf 66524279119913) (lf 1008919572671741980) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232775721043) (lf 9150593980134220103758) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566517) (lf 990873288190951444) (lf 8389566517) (lf 8389566517))) (node (node (lf 1351717) (lf 1116987274514333740) (lf 1351717) (lf 1351717)) (node (lf 17248493745) (lf 9298086849239174463532) (lf 17248493745) (lf 17248493745)) (node (lf 15101305037) (lf 936845487771353136) (lf 15101305037) (lf 15101305037)) (node (lf 17114775790) (lf 1153035864151556122) (lf 17114775790) (lf 17114775790))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 828750298675085344) (lf 1138823)) (node (lf 10847144907794660253702) (lf 1135002772535476270) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758931139) (lf 9372080991117006307372) (lf 13758931139) (lf 13758931139)) (node (lf 53332555800609) (lf 5903597691702104670220) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 13624270987) (lf 3506477) (lf 1153024869840420902) (lf 13624270987)) (node (lf 103915728511117) (lf 1135020364855738446) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695947) (lf 9371783757939645825076) (lf 1695947) (lf 1695947)) (node (lf 132506789404873) (lf 936825693676224524) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182728842672787832836) (lf 3342685) (lf 972880879913992252) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 1035922479140667420) (lf 12148170915) (lf 12148170915)) (node (lf 53331750412365) (lf 9298194943326812946490) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 8117261028144852451348) (lf 16040714415) (lf 16040714415))) (node (node (lf 51129505521677) (lf 95666437472284) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638710399019) (lf 1144040757645852700) (lf 34638710399019) (lf 34638710399019)) (node (lf 1108004270018969750) (lf 9298194958719975735382) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66527500640313) (lf 6936804516513626652694) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1613957) (lf 3244301) (lf 891800693458386976) (lf 1613957)) (node (lf 3825541157) (lf 1135006071070359604) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 8855274920576303972398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214430691536) (lf 8559955859918876213260) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 918828891447050372) (lf 3440955) (lf 140749300023344) (lf 918828891447050372)) (node (lf 26941189316623) (lf 1135024762163740679) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 8486466143189543338036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 6936642382528994508814) (lf 909355) (lf 909355))) (node (node (lf 1253401) (lf 3506535) (lf 891820484667686980) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 837768490630152220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085573321) (lf 8486466156383682871372) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347153) (lf 7674584206371291693076) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10738679958) (lf 117656804573212) (lf 10738679958) (lf 10738679958)) (node (lf 33539064504349) (lf 7527082324569524437036) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711885015) (lf 9372063005305799114848) (lf 16711885015) (lf 16711885015)) (node (lf 1024123) (lf 8117504223624242528278) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335889) (lf 3211543) (lf 6936768495413189017636) (lf 335889)) (node (lf 1400875) (lf 1116994970222804997) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 9150512897748741242926) (lf 5436416071) (lf 5436416071)) (node (lf 15570862244) (lf 6789122472035066576908) (lf 15570862244) (lf 15570862244))) (node (node (lf 2214731791) (lf 3211591) (lf 1153049059767681072) (lf 2214731791)) (node (lf 1071952929991475342) (lf 1144037459110920197) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898132676) (lf 9372026952319524274228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 747675609777618958) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 3359091) (lf 1153049061244076102) (lf 14563877013)) (node (lf 12416606359) (lf 1116994970222805020) (lf 12416606359) (lf 12416606359)) (node (lf 5839151123) (lf 9372026965513663807564) (lf 5839151123) (lf 5839151123)) (node (lf 958515) (lf 8117414150532183326740) (lf 958515) (lf 958515))) (node (node (lf 15100813457) (lf 139646432673799) (lf 15100813457) (lf 15100813457)) (node (lf 139100905971885) (lf 9371783753541599313964) (lf 139100905971885) (lf 139100905971885)) (node (lf 1802442) (lf 846758100450377748) (lf 1802442) (lf 1802442)) (node (lf 139104060407996) (lf 792718200973688858) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1646737) (lf 3277089) (lf 7674728330355460833316) (lf 1646737)) (node (lf 1417261) (lf 1144026463994478599) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 9298194936729743179822) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720617126) (lf 792710506539778060) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879587985) (lf 3178833) (lf 1044936275599802424) (lf 11879587985)) (node (lf 132503030849705) (lf 1135039056419192944) (lf 132503030849705) (lf 132503030849705)) (node (lf 100949364644900102929465358) (lf 9150512904345811009594) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 7674728318260832927758) (lf 7584210991) (lf 7584210991))) (node (node (lf 12550627475) (lf 3416479) (lf 140753058463838) (lf 12550627475)) (node (lf 1405189058262794264) (lf 1135020364117164060) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52232775720983) (lf 9150621001731984375886) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 1153049057888632852) (lf 8121147495) (lf 8121147495))) (node (node (lf 10773132748219717271556) (lf 837765192095219717) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 140750106329264) (lf 9150548925446248644652) (lf 140750106329264) (lf 140750106329264)) (node (lf 15101305037) (lf 103360737296444) (lf 15101305037) (lf 15101305037)) (node (lf 141304358969585) (lf 1153049058291286042) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 286727) (lf 141304224751857) (lf 6789194540624220913696) (lf 286727)) (node (lf 11611185315) (lf 927837189676056622) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 69825498701903) (lf 990895278759051324) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1138699) (lf 3309861) (lf 140748494979108) (lf 1138699)) (node (lf 33538393350157) (lf 1035941172919189582) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 9298276001523035996206) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755017) (lf 828739303558807564) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1543675923) (lf 3342675) (lf 7674728343549600366652) (lf 1543675923)) (node (lf 16174686381) (lf 1144050653720461432) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 8855401027962940342330) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 1153040261392826382) (lf 8523735087) (lf 8523735087))) (node (node (lf 51129505521691) (lf 3359103) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515689) (lf 1117010363385823260) (lf 1515689) (lf 1515689)) (node (lf 103367511432038939215151126) (lf 9372026966613175435342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114800375) (lf 6936696430122569564182) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7674692299359418548256) (lf 1597579)) (node (lf 11745419427) (lf 927840488210939956) (lf 11745419427) (lf 11745419427)) (node (lf 1679557) (lf 8264952088618760306734) (lf 1679557) (lf 1679557)) (node (lf 12986944728738600452128) (lf 7674485122781442850828) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 42334217805837) (lf 3260721) (lf 1153040263003439142) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 1008923970718318597) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140427) (lf 9150503893848021368884) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175145129) (lf 7969930265536739541004) (lf 16175145129) (lf 16175145129))) (node (node (lf 810731505810817156) (lf 3375457) (lf 1153049060572987452) (lf 810731505810817156)) (node (lf 12550824099) (lf 810743593928343580) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 9298276008120105762874) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 6789122476433113088020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 51131384569869) (lf 98965106622492) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 1144050653250650140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348761) (lf 9298276023513268551766) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956299961) (lf 846759197478977558) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1171591) (lf 3244303) (lf 1153035864554209312) (lf 1171591)) (node (lf 11342766245) (lf 963872580610506757) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 7896125293534955274286) (lf 118211393151171) (lf 118211393151171)) (node (lf 9445746396616225063072) (lf 675616916227932172) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 81605370723237347941498886) (lf 3244351) (lf 1153030368069730352) (lf 81605370723237347941498886)) (node (lf 91277957880799342247591950) (lf 1144031962157006934) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724082829) (lf 8486511179185817124916) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 6936651389728249266190) (lf 1941707) (lf 1941707))) (node (node (lf 2214797333) (lf 3391851) (lf 8560262135479863541828) (lf 2214797333)) (node (lf 99517816152213) (lf 1035926877187244060) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 8486511192379956658252) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 6936768486617095995412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 53328528777241) (lf 126450682527749) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538661785629) (lf 9150395803058917769260) (lf 33538661785629) (lf 33538661785629)) (node (lf 136903762043081) (lf 9298276032309361573990) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675347548) (lf 6493974574551758274586) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79791760605869320014184452) (lf 3162395) (lf 828752495550857252) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 963882479369502796) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 8855401021365870575662) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 8117288045344570212364) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 3244363) (lf 1153024871048380472) (lf 5435957261)) (node (lf 62125695672361) (lf 1080990363332509798) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898083468) (lf 7896125300132025040954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 7674674275065304383502) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 3252619) (lf 990906273539784784) (lf 1269787)) (node (lf 16577257623) (lf 1008918473160097820) (lf 16577257623) (lf 16577257623)) (node (lf 14832672917) (lf 8486466157483194499150) (lf 14832672917) (lf 14832672917)) (node (lf 811059) (lf 990873288056487956) (lf 811059) (lf 811059))) (node (node (lf 11208532131) (lf 927836090164428844) (lf 11208532131) (lf 11208532131)) (node (lf 12685090993) (lf 9298077842039919706156) (lf 12685090993) (lf 12685090993)) (node (lf 1810525) (lf 936836690067718176) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 828747000140202010) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548875) (lf 141303956250849) (lf 8117360113933724549152) (lf 548875)) (node (lf 12148088997) (lf 1008901980485435397) (lf 12148088997) (lf 12148088997)) (node (lf 13356277955) (lf 9298194935630231552044) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051161) (lf 114355853721662) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1812062219) (lf 3227943) (lf 8560081975002093977638) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 1080977169192976462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214667) (lf 7600896326860307644468) (lf 5302214667) (lf 5302214667)) (node (lf 13282160193960348811304) (lf 7305757406889440149516) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403094675) (lf 3211609) (lf 7969885255928744820796) (lf 10403094675)) (node (lf 1466419) (lf 783720896249823260) (lf 1466419) (lf 1466419)) (node (lf 1071971074416656582) (lf 8486511182484352008250) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 5903633724897170210836) (lf 16175194319) (lf 16175194319))) (node (node (lf 33537051025421) (lf 3473791) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 1080987063388209180) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 8486511197877514797142) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 6936714444521079078934) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 106501) (lf 3211529) (lf 8560136014899087638560) (lf 106501)) (node (lf 8486285992611741450374) (lf 1008905281503756340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9297969756748374245422) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345474265) (lf 5903624713299868942348) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 81000834017453136398098436) (lf 3178809) (lf 8560118009296671146032) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 1035945568885194757) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 8265069185507607035956) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 1153040261258608652) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1252047977019793414) (lf 3490145) (lf 140751447654462) (lf 1252047977019793414)) (node (lf 33538930286629) (lf 963865983540641820) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192721) (lf 8265069198701746569292) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 7969714097152671875092) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85837127663781805736230924) (lf 112155286536197) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103366643826858) (lf 7527055302971760164908) (lf 103366643826858) (lf 103366643826858)) (node (lf 66526963769369) (lf 9150621011627589025888) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956054201) (lf 7969840199041750106134) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 204807) (lf 3178773) (lf 990879885260718112) (lf 204807)) (node (lf 11879653541) (lf 1008908580038639674) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 9150503890549486485550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906709701) (lf 6789095450437302304780) (lf 15906709701) (lf 15906709701))) (node (node (lf 13892722831) (lf 3178821) (lf 1153035865627951152) (lf 13892722831)) (node (lf 96218744414351) (lf 1080987064931844192) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 9371954894725486215220) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 693632414249074702) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3375473) (lf 936857580453101638) (lf 5972959257)) (node (lf 103915996881045) (lf 1144013269854748700) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906966728) (lf 9371954907919625748556) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 6936804515414115024916) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1297089471455658008) (lf 136348502523932) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12685107381) (lf 7600896322462261133356) (lf 12685107381) (lf 12685107381)) (node (lf 15101272217) (lf 9372063014101892137072) (lf 15101272217) (lf 15101272217)) (node (lf 114852565098911132447113276) (lf 7969714100451206758426) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1646727) (lf 3375389) (lf 846766894060372004) (lf 1646727)) (node (lf 11611234443) (lf 1035940073407561804) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 8486511175887282241582) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 7674584201973245181964) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9731956877) (lf 3457357) (lf 7969930289725995352120) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 1135033558256893957) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232238784583) (lf 9150503897146556252218) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 7674692289463813898254) (lf 16980484301) (lf 16980484301))) (node (node (lf 1270030489893355530) (lf 3449251) (lf 990910671586295896) (lf 1270030489893355530)) (node (lf 135252279607446) (lf 1135019264605519900) (lf 135252279607446) (lf 135252279607446)) (node (lf 14497120404) (lf 9371909873022863589454) (lf 14497120404) (lf 14497120404)) (node (lf 2015410) (lf 8117504222524730900500) (lf 2015410) (lf 2015410))) (node (node (lf 12013854883) (lf 1035922481221517356) (lf 12013854883) (lf 12013854883)) (node (lf 17248526513) (lf 8486430109994477797420) (lf 17248526513) (lf 17248526513)) (node (lf 68725718491165) (lf 846767996055027750) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754603131118) (lf 1153024869035114522) (lf 140754603131118) (lf 140754603131118))))) (node (node (node (node (lf 1138821) (lf 9482770506747171700960) (lf 7674674284960909033504) (lf 1138821)) (node (lf 10846892702916925472774) (lf 1035923578652311557) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953832472922519257092) (lf 9372026947921477763116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018337) (lf 114355853836368) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624254603) (lf 3375405) (lf 1153022670817132582) (lf 13624254603)) (node (lf 95119232770189) (lf 1117005966212005966) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679563) (lf 8855274923874838855732) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 846753702068322316) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 3342681) (lf 8117504244514963456060) (lf 1220629)) (node (lf 3959840787) (lf 927836086473162780) (lf 3959840787) (lf 3959840787)) (node (lf 1071970524325265550) (lf 9371954898024021098554) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537319477269) (lf 136348502523909) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 1080990361923141660) (lf 16711622809) (lf 16711622809)) (node (lf 135254427492550) (lf 9371954913417183887446) (lf 135254427492550) (lf 135254427492550)) (node (lf 2023655) (lf 6789194535126662774806) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1155205) (lf 3326217) (lf 87967238963232) (lf 1155205)) (node (lf 3825541159) (lf 1116991671687872517) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 7896044228741662457902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474209) (lf 7674512144379207122956) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 774698310208405636) (lf 3309881) (lf 846773493277622320) (lf 774698310208405636)) (node (lf 34637904994347) (lf 1117010363385823237) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 9298086853637220974644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892971) (lf 140746884366348) (lf 892971) (lf 892971))) (node (node (lf 1237139) (lf 3408231) (lf 120952588042302) (lf 1237139)) (node (lf 64324987297813) (lf 1116988373152940060) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573325) (lf 9298086866831360507980) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 1153009475469443092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111055) (lf 113254932381703) (lf 10403111055) (lf 10403111055)) (node (lf 102816283967642) (lf 9297942734051098345516) (lf 102816283967642) (lf 102816283967642)) (node (lf 12691900407449987383320) (lf 9298240000213807661152) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153058410315055288) (lf 1153024868766679062) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 335877) (lf 3293461) (lf 140748226543648) (lf 335877)) (node (lf 15637815465) (lf 1035930175722176519) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 8265069182209072152622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15839592644) (lf 693631314737446924) (lf 15839592644) (lf 15839592644))) (node (node (lf 7600842263877932630150) (lf 3293509) (lf 990888681353740336) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 1117015861950873696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 9371981916323250487348) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 738668410522861582) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563877015) (lf 3482023) (lf 990900775981645894) (lf 14563877015)) (node (lf 846776247694688404) (lf 1008908577555300380) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8855446076609906933904) (lf 9371981929517390020684) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974965) (lf 846758097967349780) (lf 974965) (lf 974965))) (node (node (lf 1319065) (lf 138547525812252) (lf 1319065) (lf 1319065)) (node (lf 12685058221) (lf 8855274919476792344620) (lf 12685058221) (lf 12685058221)) (node (lf 136904298930329) (lf 936825694951440396) (lf 136904298930329) (lf 136904298930329)) (node (lf 140754468831452) (lf 738675007592628250) (lf 140754468831452) (lf 140754468831452)))) (node (node (node (lf 1646725) (lf 3178785) (lf 1153024869706203172) (lf 1646725)) (node (lf 12550758563) (lf 1117004865827602439) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 9371954891426951331886) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365787996326) (lf 792710504392294412) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10805715085) (lf 3440975) (lf 972878680890736696) (lf 10805715085)) (node (lf 97318524526737) (lf 1144040758250029158) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232104501263) (lf 8265069188806141919290) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 78071634313230) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627467) (lf 3219847) (lf 1153049062452035672) (lf 12550627467)) (node (lf 66524279119897) (lf 1035941170838618140) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106587207) (lf 9298167932724164952142) (lf 48934106587207) (lf 48934106587207)) (node (lf 1675407239156768820) (lf 8560280123490093989908) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 29140078338083) (lf 1135001673023848492) (lf 29140078338083) (lf 29140078338083)) (node (lf 17248493729) (lf 9371873825534146887724) (lf 17248493729) (lf 17248493729)) (node (lf 1810637) (lf 140749300326448) (lf 1810637) (lf 1810637)) (node (lf 141304359002361) (lf 1153040262198132762) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 8560118000500578123808) (lf 1204359)) (node (lf 11342766243) (lf 1144009971790233646) (lf 11342766243) (lf 11342766243)) (node (lf 13758931139) (lf 6862999539014284247086) (lf 13758931139) (lf 13758931139)) (node (lf 53332555735073) (lf 6124958620587021942796) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11476885643) (lf 3522861) (lf 91265773846566) (lf 11476885643)) (node (lf 130304812916909) (lf 1144027563506122757) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 7600977391653600460852) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 990868890009976844) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10182836929063844724740) (lf 3244383) (lf 1153040264479834172) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 1080958476085461020) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 9371981919621785370682) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762097385646) (lf 693635712783958036) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51131384602653) (lf 95666571690012) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638710399003) (lf 1117024657037197340) (lf 34638710399003) (lf 34638710399003)) (node (lf 135254360244374) (lf 9371981935014948159574) (lf 135254360244374) (lf 135254360244374)) (node (lf 13872496543863466164312) (lf 7674674279463350894614) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 122887) (lf 3260685) (lf 7969930276531855818784) (lf 122887)) (node (lf 7046766629) (lf 1144013270325116980) (lf 7046766629) (lf 7046766629)) (node (lf 113812943986883) (lf 9150422825756193669166) (lf 113812943986883) (lf 113812943986883)) (node (lf 1013430876934635680) (lf 1153002877862707212) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 918828891648401540) (lf 3473723) (lf 7674728336952530599984) (lf 918828891648401540)) (node (lf 34637904994319) (lf 1135024762902249558) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 8855401024664405458996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811051) (lf 666610814337318926) (lf 811051) (lf 811051))) (node (node (lf 1677910037) (lf 3228009) (lf 7969930296323065118788) (lf 1677910037)) (node (lf 93091568025198314593222676) (lf 918833285130780700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178595529) (lf 8855401037858544992332) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347121) (lf 8560027921910960783380) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10738679950) (lf 123151744991237) (lf 10738679950) (lf 10738679950)) (node (lf 68723570860085) (lf 7600869300864496861228) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384921) (lf 9372081019704308629600) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 1153035863883120662) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598033) (lf 3227927) (lf 7674638258362913259556) (lf 598033)) (node (lf 3154485291) (lf 1135009369605242938) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 9298086850338686091310) (lf 5973286983) (lf 5973286983)) (node (lf 15839297700) (lf 6936696424625011425292) (lf 15839297700) (lf 15839297700))) (node (node (lf 3288473615) (lf 3227975) (lf 846777889176649784) (lf 3288473615)) (node (lf 1450033) (lf 1144037459580928096) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 9298276004821570879540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1153012773601722382) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416458905) (lf 3391859) (lf 8117540284307098763344) (lf 12416458905)) (node (lf 12416508055) (lf 1135009369000722460) (lf 12416508055) (lf 12416508055)) (node (lf 1522263958621798418) (lf 9298276018015710412876) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 974947) (lf 846758100114833428) (lf 974947) (lf 974947))) (node (node (lf 1843361) (lf 783720902088310828) (lf 1843361) (lf 1843361)) (node (lf 1135011022429913260) (lf 7896125292435443646508) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1802394) (lf 936830092997951508) (lf 1802394) (lf 1802394)) (node (lf 2089087) (lf 8117360110635189665818) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384601) (lf 3178789) (lf 7969876235535350530084) (lf 1384601)) (node (lf 26941055131661) (lf 963883578881130574) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077641) (lf 9371981913024715604014) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1153018271025725452) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3211601) (lf 140749837156408) (lf 14027071633)) (node (lf 11879702673) (lf 1135039056553410672) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 9298086856935755857978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 882783598598979598) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550627467) (lf 3441021) (lf 12550627467) (lf 12550627467)) (node (lf 1515701) (lf 1144027563506122780) (lf 1515701) (lf 1515701)) (node (lf 48934106488855) (lf 9298194954321929224270) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 6936669408524805292054) (lf 8121147479) (lf 8121147479))) (node (node (lf 10773132750418740527108) (lf 837765197128482862) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750106329248) (lf 9298122878036193493036) (lf 140750106329248) (lf 140750106329248)) (node (lf 16980386013) (lf 882808887701962812) (lf 16980386013) (lf 16980386013)) (node (lf 141304358969569) (lf 7231862355198526914592) (lf 141304358969569) (lf 141304358969569)))))))
set_option maxRecDepth 524288 in
private def p41172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8e43e92e19066019a96fc6cf0bc54b7643d88b392ce22ca96dc2530d61251e4a3897d11e922de49188b6a5b316e42cd52d78266021296ac1ed0da14b4e37c87e2a5a31c443a8494992921b0a967c70d0fd94b36373849d25454b2e38882d4a5931e443f652c78866456a962c32706524b0e94585e4a5831b3c2ee52bf8be6177295ec5ef194e4aee24b85dc904b20944bd52b98a3e1ca2415c82b12f21f2295bc27307654ad613986d0a567035428952b1884e1372950d2a112111fa63df87e8a55f09e40bf83b4a55b11348c352ab8e0a1fa290ec4972301479e8f388f2925f1c3c90e4829905224ba92bc32124ae460a94cc6dd25321f8a942d28524894aa63cc859ea54f1e6409d8370a54b0b7c39452a38e1e1b42950c96f13194a7e24f849b00594a763df87c724be4a6e3df87810dfe1f92334c6490cd14a6692f87cca52f09341238658a52b1b8c1e9928ca52746443f149459056251436152918f9e4a3e361897913122512946c80b0fb14a2e25184a100594a2613691aca50f126424a802ca50b1b3c930528382f60ec2940c5f30bbd49fe92e898ca4fb0c841db527b892e179293cc49724c149de3c186090fc523be4ab88eea4eb1b6428f8487014e12f2939c72724e325ec4be8950a4df462c4a7526d8df249ae3df87e4a4d31ba432c5267a0723da40ca8ea2a4cb127493052638f3204ec1b6526182f6179292fd243130d49764b78938858b098c162525b84be0b84162518fa31e1b0a92cc4330cd1242e49d89571215495e36683aea4ab1adc3608729057213f2929c7990276167a3f1c7bf0fc5466e32c919b0cbd494628c8724a49f0d943b7524d8bfe1f5a925c987131223a2924c631038149161909244a48f054491e524582f60eda921c98912f122864ab88a0a4831e3491fc38b0f7148f61be8067116a20ce4a68832a4770c943b75239881e114205bc037053a02da91bc851246b25dc43c523381c6072a918c1110edd48be18d83aea45b0c641b6522b80720c641928126a30f1e5c8c3522988e214142a952278eda165a822c46d08d24112912c03902b60212339c6730da1488e02684110926113a910c249048e0aa290fc1ed04f5487613686d0a4371c5424986d0a433012c1258084a42f043c093521584820de2909c10f02b6049a908d1fd0172483e13486f3241b125c368520b8e861562904c04d08ea0212903d0590e46411a902c0372401480e15191fca403043c1a68126a3ff47f405c86f3055147f601b80b6910325dc44048db92ea236a8fdc78723f31c6c3f751f78dd21f628fac395072e02128f9c47f010947c60bd91d2a3df17cc2e68640a3b717cc8dc51d5a34e1b0425f51cb91e21b0c414894a99a31c7428b4c7982ea05e40164c0da3261794574c4a108a11aee4c488b8816b2e5c6e28ae915ce47540ba8179016a1aec3028d990f3204ec2cf8447005a0c8c3b7482781aa1c74289851708e2111c01682710da20b6426982ff0ab11aee5cb91d502f634648ed80b50bba179c0b387bf15d22b9c2fc91cb0bee370c6a883c519a21b6c8e78979130231e4415882701aa1c744c388ef0a26477c28b91ed0fc6146423880850d7612f417f80a705b209a460651ed84420bec16d51df83ae04cc0e040b5972e47548ed8d7b0e0a181c8ef80b50a3217740bd8d190f7e179c2fd8dc319a225e44bd882b104a261c49487e30c461de43c185a1238e366205ad1d51af6181c38291db02f634640b387bf15d22b9c8f685fb1b860f1466891cf12f231e441588b9130e1f8c3b187790ef61e0c1d48dc11b320974130838b027630341b7859b0de60bd411085c70b921b4404282d1016a076c08151eda3b617728efcd7b02f63464306854f23bd47ae2bf84f8a3bf354428e8b970bd6181c8b385f923bd47a68dd8622a3cf262449351df8c0e1c145cb87bf1b8633448e5897b0fc620944c551db8c1a125c24e85db1aa235ec2f585558c0e14748b3854f8a9e01f42aa51d58f7e477c8ed882b11e6261c8ea85e5090a125c24e8d511af61c1428e87e309fa1e0c0608d9923cb04ec0e151df8bd646cc24b8d50a3b71efc8ed8d1912f233446e19189181a23a48ef87bf12f233446e185f90bc5478e0e281bea3c3147424384bca3bf121424b849d1aa235ec36f80a70a3a12f28c4c6f107b64682668c5ed078a1f343e591890da61b6c3ba8cd1181947761e99196a3b70c841db86cf0bc94766223802ca3af147431351d58c0e464c6bd51d384da0f441d951a78dbe469a8e8c6f107b60ab28e7c7bf07c21c1c13187e923520e9a8e6c6f107b61f628e5c7790ef61e0c6e08d99239316f48e3c13b0b35471642f8967108d470e3cc876ea38307d416f828aa37f11e43d951bd86421dba8ddd18b124d46e624e85dc99a333446a891b7842246d6213865ea367179c2f151b1892e178a8d7c7750dba0f243e451ad86420eba8d5c7bf0fce1fa43ab86b30f9146761d2875d233946a64c588bb92fa22ea8d3c0a7051d469618883a2a3470c8413983aea34317e43ee519f8a3a188a8cec3a70d6e1f228cdc47b0d614666421897511f9465e0bd919586420ec28c9c49d0bc94646361898b231f25f44a3518d8ee21b6c3e4518b9312261a8c4c6dd0f9a0f345cb51878e2e08b433e51858822115a8c1c7930fe946062fc85dca2ff180c243843309f1) (q (ReplayFast.packedGroup 6 0x2352448c94d112122164a68884907f253441f48a7929a229a424c94d1091240e4a6890291c32534470481d92ce207246fc967127d234e4b388d2911f259c447485f92ce217a429c96710a523364b388de915b2334456489f919a227a43ac8cd10e923c649888f090e724c4439492592ae2522491c95712a9232e4b7896c915725bc455455f9196157a48ec8cb1249245e465891c91b3232c46c49079196250a482c8cb122d239e465890491cb232c47248d192462502454c9231151224e4918892910f248c443483592ee20d240dc9771035222e4bb88d090d325dc434481992ea206241bc97511151dde4b28776906b258c3bb476b92ba1daa361c94b0d85157e483855e8923239c2484067906e019a417c83500cd20b64178066904720b403340159046005240fc81f002920864108014903b207400a481b903600529d6c9930fd54aae3df92aa87471f041d143ab8f820eaa1d2c7c107490ea63e083a88f8f1ef43e347cf8f7a1f3a3e6c7bd0f9946363de918c8fd71efc3f54ae9809a2ba29d0c04d27414e2e29c938aa62b09a498a40b781f202da91cc04d247149de3829276a42700e490952178072485a902c15b24094eae0499202845f012c1174453809a114a22bc04d08ad11460268450889f01342274455809a11528c2c04d230902f601b80bc817300dc05c41278072049a06bc04701ad02ee01b80ba817f00dc05f42138076084a8d7c7bd235d4d6e370935aa6d31b9c9b451fb900247ea40cc81900294ea604e86d0a74f437486a879d21614e96818911b0c42447a9d1c6ff0ccd4e862808ae8a73f08b49b9539d8d461eca9cdc04d0b314e66243851d09f94e5e3c087831b39428677c82bd21414e569ca86070c0a35b29cacd770c1236528dfd1bf0cad4e4e7f181831cfd3fa67aa81811fd14e463c585bd0f6d4d0638386ff18f93d9e013849f26813a7e74f8f67032a40d29c7c47308f2104a9c6c181032a39529c5c70f0926144a7bacf750332067471d4f759eea0654758438d8f1a1abc1c687b4a713398479581a320694e1e2e887b2a70b1c3c2a18750a6d71c3c356853f0e95230e46188cd26d520ae3de882aa5ef0e2c97b537b84c64dea9c1c78d26c94dee1f0937aa5ef0f7c1fe497ba5ee25ea9c0c1b10bc94dfe0ef8402a6fb0c1c158537b8e0e261e3de8986a6eb00e401e93748f931ef43e453798d3624e244dc95711354dde83b8f630666439a9bac5cd0ad51f2e3de87caa34b098c8d253738d361e249b053719e6e39b40c48fd4a6df1a6c921c70b0e99261e3e49243130d23e64ab88f8a6db22e472f81891f9522e60c081951ca120ae41588b8a6d7264c94d5369806e00ec17c826905554d9e3668750a6af00e401d831926ad4d961c5836aa6c70e2c20153618e1619da9afc039007a15bc2b885a10bce188a9aec71106021d3249cc38b0f1a1ed247bc93912de23da9adc6a30cad4d662de8596a6af0e2c1aa53558b9a15ba421c03f12ea210c06253538dfe1992418c9671062019a990d32100cd4c96033932503f14d462c881c0a69f243442dc97510b54cb60af932c92bf25f44af876aa69b073499ad33510bd4d2e487885192ee21429a4cbcb077e2f72488c91112ce4d1e43d81d4a68b0bbc06188a91246212a9a1c107025948d645988a4907748d441d534188a6145a99fc5d7267b1534042496192de25843b5533b92ce244299cc877266f25d4421533592ce21ea999c38b0f6d242e3c285851216199247fc8ff266325dc41d532f82c24cb607e8084a65703fc04253298082217409653278ba61eda992c881105d16de2db883380ce20cc4895321a64220c2991c9112643259c480531f908e220e4b38882a63b03d4042531b8b7a166a98cc30b0612021298bc26107860e9a98ac2f926271c4416c5311828605442c3530f847607e2986c40f0ad14c2e3c787130fdd4bf62fc87d6921325bc4844827904e4a1464c4827904e1ba466f49478df6147c361894709f123ee49888faa5f7058c12a92e98202021295ec8cd1185209e41392faa54b0bd416a493b92ae24ea413c39904fa0f0c9858ce104c24c341f08c2d0f864a9436486c70d8a28ec51c92bd25fa26044ab889b25d2332c987817502f20f7c89291230c0a181c6608cb501aa209c18082d8a61f1b1c2f252e983be09f495286d316960f7c200912305be17d4974530d878609f43e18399254a0f7c881530ba54a1b14984c7930fdd4a9637492ff0d8e337c9528bc70dce4afc40b52a5a5fe33849428c9926124bf44bc898911721efc36383c304c24c2c9528cc10f3217940b383a9061e1dba4c3c98711721f963df87e50ec60e8a985d2ff19c21b1c36287070df21c146168cd9196a1cf495952a592f226244c3898112ae255497f8ce1250a32643df86d30d921b1c362878324ee1f8c3f28cb50c0a0f846658c2d01aa205428982d919b2146495253098d8e4c1e2f385dca60b1aec4bc53038e4e4c0616f82d4a57b179c95e8b4aa5ff1b148c152fd8f821b4c3e683c325f71bb45e352f991d64bde4be892891e7262447952598c92496297ac7810dfe1f8a979c27324f94bc62198664a5df109c32b52ed84e60f4c8d6528d8dc64a32975c5eb0dbe029c8f052e9994e029c14652e789261372945c47b01090ed696f83b50bc60c9c194928aa5cb21dc433c97510cd) (ReplayFast.packedGroup 6 0x1b5493954f188c220c2a77c319294953b63cb8717045a19daa75c6c70d9e0aa2a74c6f10fb9539e26384d70da10dbe11e80330082050c970436986de1db41b454e58afe04b2a71c50701ad538602480470381537e9f285b90aa15376089876ea9b71c543cb8676a9b3041c08e54d7820e535608e947f12ad534e18c876ea9a3176c3684347a4621dbc1a381269083018c02f806503f2221c42b88410236533e00580a886c70a141b194cd80c6017c006801129990d8e142806300be01941b18855023a002ca67436380ca22140fd435d86c60d743b754cf815207ec4438840a99b02a4a3ad4750239532e3cc859aa99304240c4811ca98f017c03282bd0112086405693311119531604980b8a98711443498552a98320dc43f54bf8112031405594bda6622112a5dc0bb0dda1b4414b8658a97317dc2b854b7823651fc09654b5864a00b2a59c089018d526ea4d8846a963042c0b7812d10be21aaa57c08b015252b60b7886710711f968c586bb0fc952ae3e094a9124a22fc4c787e4a9531d7c3b394a7a4d647668d483a28273166c2cb813923b149ce93987c6a94b1e341b5528b807a4a2aa51c8cb0f4140a688e91150c3240a2a50c7630745527e085812aa93b023c06250c188d2118c860549b90be04aaa4cc7970cf9525e0f2821aa92b403c86886212195524e3c0929b24fe25528ffc46f23fd524613586d0a91f232c4c6548da376189aa45c3cd29131b743e654878642470aa42d25f0f990c4e18981f70679520e3c6876ea90303dc05f547f90a22172a3ec1f5234d51ee07780be8fd71c1c3f5433b91560ceaa3cc51d1a7d51de3b887caa8eb20fc42a5471a5c251c2a39c70718e151c648985b2a8df08b41b848ff91fe02b2a36c6db0f9951ae67d851d19d90cfe0fa833ea8d307d420a865ea8cf0dfca32c31906a5518e3b187eaa8c30efc4ae545f8f1a4ccaa2ec3d1280d516e3be8960a8b30f643ec5457864608baa2ac6b70751514e13482aca8a309a416c544f85be51360e283faa89709a43684be38db62f8a1abc21106ad0eb61d6876ea8934a7c36854378b8650daa23c7950edd51163758656a85f1dd436e942ea8871b6c6a45441900250fe3c387f0a87b1c6c3fa543b8dba1f1aa1cc789286550de3c59432a7bb1dd49ee54358f0e50ce1c987b6a863084432c4be38dba2f8aa17c3c90f9d0ece13c83b2a85b084432f542b84e64feaa14c3cb284f1dd43e5476b8ed625e2a12c0eb25c74b8c0e554238ee24e32a10c6cf0559507ea0f8cdb077a348aa0fc3cb078a325aa0ed41d07960f1c60a541d99b60f345e2541b883a15a2a0cc4490059505e03c8558a82b0c6c1a954138f221fd29e3d3c70fe90a9615286d0a8230844a07c6ed0cbd5036130940b86220ea2a04c3730f45501e13683aea64311ac12293210a65501613693faa8070814154533f892e4cfaa00c5370bea190a9ffc98310e606aa9fed3f10c494fee1e7922ea7f31a5497753f7a3021b1c97e53f5a4be1f8a9f9c8cd12014fc64948927104a462c3e386b30fc54fbe33f84290ce94fb62d0879ea7d7497c3e453e98e2e19d29f3c1eb04254f96207844ea7c717dc9dc92ef084e12042ec815d0ae14d0e2f4938d0a3a4d0c4c153e18f924c141d253df8e261e3c23984810ce94f761e587cea7b7105c46c8066a7b323e44b653d78dd21f5a9eac9750f3e4f4e4988968a37f1aa48df44238dd6108c32b53d18dd2195a9e7c5d10f6d4f36412896aa65b121c99653cb8a3a45aa9e4c2590d614f1e36683b2a78b22a441753c382b6049a9e0d231024d4efe41788a905dd4ef61088350a40348048be53bb9116105a9dcc5f7276f109c2b453b5903621129d9c5fd084e16e42b452b18dd64ac29d7c785131e4ebc4c653b185fe0bec04253af927624244aa85850cfe16843dd53a3892e17dc2ee47f38e361fca1d5c31107554e362f4937d8db61f1a977c6eb25dd25b628e896ca6cb1ba49265353a60a0e9a9a2c6ef0c021f5a9a1c8290c454cfe2fa85dca65b1ef413183c5252148f6120923ca62f0c141818084a61f20bc45482f0a5e31b6c2f4929ca53316943cf525b84c60eaa92ac2570d6148463c387ed8e321fb2288c6cb0a21480687f879d22e947fe2078452a34b037c9a24947890e251a8cec70924a945fe3de92989ecf00747b3490b8c92242a606c54b267d262601b921092fb00dc8ff49778f7a46724bac78525e125be0268c0c92db1c048bf49678c924e8a4b2c799238d258e0cc938c9173065c45c495d8f8246924abc041268525563249352929b1b9c9be494b84aa4cb24a4c32126c9250e3e09316928300cc987493f8dfa496a49ac15b24010e9e3e083a6823700c408d46658c9219920ffc03303fd07ee01981fa83fb00cc0fe41f9806607e220dc0350835105e01a8416883300d420c40ad805e02b2054c02f015102ae01780aa815f00bc057412d808204b2098c041026104be020812e82570104095411f8062047a061c03f0185031e01f80c6818b00fc06240cb807e032a064c03f0191086602182188437010c10d42178086085a090c03102410876021821c823b00c408e4437808a10da21cc045087110d60228434887b011421e443b808a10ea3f3c7bf0fcd199e3248666913325f444c48eb92fa23aa3b5c9890ed524c64c48934903f253440f48d5929a))) (q (ReplayFast.packedGroup 6 0x1f1c9e6d3cd0f3d55a640087eeaa1f1e3ca8753d58df6192434093d4aacf1c648c15565926225e2ab1c98112461c92ab0c7190fe94d1e4189346a37b1e348de555f8d021e7aaaec48709f1556e33f8724aab3476c5965261a4c205ec36783b68fff1bbc3ff537990224de2aabc98d11961e7aa9ec1df102a100a9dbc21107ae0d429d7c7f71671493618c8baf8f320db23ffc6010fb91fde40693648fb71e843dbc8cb12a51716349870b0e9507660ec85c50c8917fe2ff87da8f4f523c93540b181622cc43d38b2b0f6e2ce43b88b370b9a17f49db47a78f4e2ce43dbc6e901622cc4aab924c8f4f02c459887710eea2cdc59385cd0be6476c2b68569165a109424387f7166a1bec28f87a70f6e1ffc59d8baf166648463c491598d2a1ee25d7cb2d0cc248e43e28baf165d1f1621992770c12263c47c84f88f6f02c45988771166e17343ad87bb27221edc34a8b2f0f0e2ccc2198b3b0c124ebc93b47a7965a02c45988771166e17342b4856d0eea2c9c1a1834b0ede1e2c3d38789165e4f94599843322261f148ac47f7901e1b843518659069a1eea058c0b116761fdc59c8771166e200490852c7882a12da908c7f7167202c459d8771166e1e1c3ba8b2707261ed49e793910d2a2ccc5979211165a115430192c68fef02c459d953d166e1fdca1f553f8f26534aa9ec773164e0f640588b3b280f1fec8fb40b1a80e02c459c86e925fa02c44048b38a86f1be436b85290e4904e613083a2816350dc3b887750bd21b6c59b8b270272262c41280b10f9a2cd41dc86e126b61a8c32c82112a7a0c6c40883930f7615941a941398eea2c9c3b88b3702724bd4599878929a504e64ce899f0c0a181c5978b2d0f1616f48c981790ede0c7409c5437965650dc4c5953f16721dc459b93f916664bd43028b2f0b7a4ee2a9fd53f2aaf2024a03553faa7e2c9c59595478dde5162a9fcb2b0ee650e459b5437a86e2caaa2ec67f05be1c9aa1bc825286e2ce4a1c9407a80e2cdaa1cc809268950de3b880b1166e2cd4a19c42726b550b63cb876ea80f1dc459c86e90ee62c9c944c3d9234146de3c9836a98970844610c2a9055e0c1405c4bab8de646da4ffc9ff01621b545d583b9079a0f2c1e28c1f18722eb410886ed0cbe109c61985ef0f8e1dc461f85cd10260e4ca19876d06a12eae05886d50f9a1f242f385ef0eb61dc43ba8bab2576312462791db0b9a204c1c98c45286e50e46238c4b24ee10cc30493ae975f1e2c2cb49ff81621b544ff83b90f9a1f242f78775079e2eaa4ffc0b10daa27fc2f385ef175e1f243b8877517560c6c6109483189d308618d84270dd650b424b92af09ca137407d91fc975f17bc1e683cb17562ebc3758427267e50b45d94baf863651745d74bab984e4cfc61049ff81621b543e687c728520f343b88bab063627fc9448bb30b9a204c1c983510f76194c2f98568976b084437682a893ff0c6ca038bb481631b54058953f0bda55143e687c707720f343b889ff176a30fc18d9406a947528c4c6553f8daa54fc3b887c7271a179c95d8b2aaa8319fc977553f81622cda4ffc7710eea30b2058d541271a1b542f487cd07721dd4a9f80b12a8a0f34aa389ff1406307c5d6839304221bb41ac865f06a204940918421084a0c74016931704de0aa2aa3c3cd0772551c5d5d289175502c60589547164d555633f924081630ee40588b272a7a0844376865f072655462b3835881632c9c1dc899f133a54f43768211285a15b432c8421084a0e4c09281230d564a2c1a89317063a5544058802c92b7227c4ad554d8dd61374272865701f61aac3548084aa835504a9f86d527725532aa8c2b1055a0814137802caa9b30cc59595458bda0f143e65541aa7e1b54aa395410f8e1dd49dc8c20aa831b54aa39541077217b459391af25122c3aaa0c7cd0f9217b43ba8b26aa7f16f42d086d52a8a5504aa695510eea54fc3e685ed2a862c9aaa9c78d070a48b2a9fc7752aa60f1495d85612a7d554e60f93f9084e4bbc375865f0f621aac104822f29dd554636a85a10b7a5514aa0954d0f8e179c95d554fa3161f8aaa6cc332a863084aa5c775077e1f22aa1c78d29a5550636a85e9271a1f343ab95410df2550aaa2c5d30b7a1684aa292792a8e1be46128c210f061814aa1d54323761f8aaa4d26f0fc5551e18d9482aa8b1b541958775235e1f1c9c685e70bda2cacaa2927b0ae205fc0be803d083a267c587802d064e5172aa2d21724f5550e29485e90c4555063028c37078a2cbaa9fcb272a7a1baca16553d96520f0c587553b861e520aa9cc4270ae150c63769430aa6f49bc3925535816a36b2a99c54f0ab203d428b55318586085aa97c0dd039554b63cb832304560daaa95c4352a53239442655278e2e0b52a92c107023d139e36286cb09c1137e27386c709bd548e08d885786f222dc42b42d185a2512aa90c6630431547e103951d8dda1962002c0050155546e01780e710455466336858f08a5545e4289515832a0472a89c10903020472488c9110b615446240865f0dc253ca28ac8e510c914462888514aa1f1c4c3fa550d8c4245d2a85c6b12a1301fc2ec550782021562a82c0790bb1540e26a8558aa0304ac0088216a9ff1e4c3f854fd88ea1152a25c6f3289553ee2c18fc0a9f305842ec54f78e4645f2a7ac61721f153ce3d886b0a4e7) (q (ReplayFast.packedGroup 6 0x1164a8c876f0aca3c4c2b08fb11efe063419180630212047442793370c9e013401e805f064a00b404a80910cd63b1c22884e929395b2e02f806508b20af40478219018e19842748450ad8b1eb47db54bb863a00b2421c4f3297d195632a96cb1f59195621386532d8a103ca5d8e41007a15942b086551e263ec442196cd8aca3c4c72085611f62068c7d9845927ca537c2dc80ff01ea3e1c76386130a362d9a421c04d00c6017c27485050a0e14043688ec703d20224b638843109d52ee22c96cb1f5a03ec26886530caa3ed42368faf29be1414280809529755b2e23596c98ca63ed2b63c1a3299204747bf8105013e00b2b62cfaf08da3ed228dd6c30112018c02f84a5039a21dc43d9337018a13a428d8fad2d8e030cb628f98ad8f018c02f805900ca116408085530e8e3ed4a78846d08ce3eac7d794df1f515b1615f8fa6ad8706540ce8f131f62158c7d784650ace3ea2b60c0f50aa14cae0aa932aacc7598c20b56bf890e12dab5ed2710e51565606e9594ad775274085949aaa0b4cdc42d80c5001604aa16dc07d2a090b4e16d86cd05a51c6638c871b0e263162b5cc6490dee2512b5bc69529d95ad637487dcad6709a417a95a705595a7e3c6969ead63264c3f456af8eea55bab56c8110d361eeab4bd69709b95aae10381f2ad530f0c5ab56a786425a7ab52c37f24595a8e07b96a1812647f2b4fc38b06d95a7636a954aad371dc4ab75699a72a36fab4bc6f323fa137ab4ac70b0ce95a4e1fb87b8ad2305bc433884eabbf041caef568f8efe16943b893d4ac73118c20484ef2c715a3609f94d8a59f200c96745b5a5c2244c2da568b8dc21962b44c4d101750dee1bd95f3025523464688690822b0c9408a56878962068cb41c0892d0546d637591b4843b0b0c10e56858222498ab41c0db0155593e204964ead031844305567f8c260732b3ec1e5042d59ee01a846325c159e6204845b082d59deadf80aaaceb11cc0425615811e5852b39d5190edd1eae3d59230ace311c4283844eacdf1294298566d91ca019ab35c4d10171574e07d95d2843b198c10e5669866657da158c4812cc90a9e15386c90561599e1958378accb058447f542d805208bc192942cacc756642d856618312594ab2fd5a10425597626c80b8acb703dc05c565981ee47f2b2bc4d10aa1595607384af0155594e04580aaac7b051cb1e56518f225582b27c45d086959360a0934d0259592e12c8084ac93050c122964782560df4af9c8b710c5577e09f95f32bbd591604480db0189590e35196418dc21d32b1fc473089d075643c81d4ac7b041caf5563b812203bc05c56398b0610d2b1bd3a3298958d6129920891fb14c448088fd11a64cdc20b800f018958ce23e863b0bb153c602294f0ac63005c00e8084ac5f11742778530ac5b12cc055562b88fa03fc2a85629801602aab13c78b0f12114ab12c04508124f6a905c47f0c66482a441c065050a53340fd8883110a20f442a80a900160472b11c40f23fe113cb10c7150ced587e1a593c2aa27051ca89561d8696484a04ac095012e1b42b0dc4f30189586616180c2ab23091cac8561790f6072ab0ac4f10189584e15e80c2abb700c4aed561181de47f247fc03701ee0212299c46301c212bc04488ff0a65142628185090da1583e23e86390ab1583622d8409086a105c44588dcac171dc43e4450b87ba53a2166c50b0a1a1b42164c2c9059a1b42b04c1090666046ab03c2850159581603f80810ce21ac2b01c23706f1580623a867115d157fe41795fd916e0de2afdc893043557e60a0810b269a04aa9a5c14b023a4d2c2d855f7847a0de2afac5bd0add535609f8107031a5352af9d47f023957c62ab85512bdf1b9427255ed81360b2406b55eb8332073491b811ca3e704048f955e9859608bc01280d6abcf00d423292e0abcb023c06148b9917238b40c28e32abc70cc40a4811aabc304fcaefc1070255577600881f8abb74b84aecc85502390abe01d8037055d575e970879d116a0deaaeac0f50122574e26a80b8a64b079499255d1803a01a405c55cf8122035aae6c8610259572e49288bf0751572609695c7a69e16c29f9c57b27e5571606d92e0ab83060cae0559f82a6567aae1d33701855706071808b015256fe41d81ccab7b050409655bb817256e60118126ab6f033c28948d191a220baadad3310151268e4d189a7010956ce23b80fb09a215621d2c8bb0749230e1f088c312b9540e07d9502a78b4f1417555b181f61542ad7c2f90e991fe63fc92cea8ab26044bc89230d76515439255ad88fe1d1c0808556ab571be43bd926aab370104acd8ec8906720cc2d853f388d21854277843527e614c2ad4c82f116e4852ad3c6c50d920b62ad2c8e11225568eac895a18dda195aacfc10d024d56761e79194ab37010cac98edeab3323544895597893a144a2cac5950edd565643d81d2ab270d9c927559183ce084aac7c0f923f95636190879706d90ebe1938277075d562e0ac8126ab13197c1298656ab0f14a42908c44ab0b1bcc157558382ba485aab4c7872ad156061ff874907f555fe3a087370da155f60248047038526764cf899d2af705ec930d2c524c155e624b85f50bc155de3869182aaeb553c4b45573909221b2ab8c78d06d955be9f587e28eab4c643a9c7550d8a1d4a4bac64912e955b63869308aad7) (ReplayFast.packedGroup 6 0xcac109802b03d659ca1b1c83f1c8201440508fa908ca3ebc2338fb508c63eb422c8f8f06c6058c7ce83331f4e3e6414294cd10813e9e3a391b52a0d0d8e98f80a11f5211947d7845b1f56119c7da84631f5a11642ec83631f323dfead6844d2da50d8e41f8e4100a20d8a41fc83f1efe02847d484631f5a03ecb1b429786660482028c83f1efe02847d484651f5e118c7d6805102ba05847898f872d860664720894b1f610146905931f107e3dfc0508fa908ca3ebc22d8fab08ce3ed42318fad00be014403284590bb24b5427485050a0e113476396d31f320a5c7208089018a3e9c42582bf115246941758721050a1ac41298f8e852f024ca6291fd29ce0a5c8da52d588b202847d484631f5a482c9d18550a41702847d484631f5a03fc07d8f872d8639024a5c0fb09aa5312421c4b3297d20fe0508fa908c63eb42338fb508b63eac2328faf107e3c4c0ae92d5007248241298f8f049a3e540f282571f320194421850712963b1c42382bd111e085a421c45901423ea42318fad08ce3ed490592d510854c7e0508fa908ce3ed423296c51f5d4b560508fa908c63eb407f80f502ce06ea905c0a11f5211947d784631f5a18ec0b381bc907f02847d484651f5e118c7d6806300be0424905883f0c1a18b431d8fb12bd63e1a905c10902ce02847d484631f5a018c02f80ff01f63e1c720936d2a2e21e40e5483f81423ea42338fb508c63eb422c883f109e4cdc421894b81423ea422d8fab08c63eb402f85071296023c763483f907e544c7c3483f907e482c763483f81423ea42328faf08b63eac02684671f6a118c7d6805f08b2023c96a82b11c82062498f884f10aa4cdc41f894b015612942a8531f8212018c08e52d5821202847d4845b1f56119c7da806304a6096412682571f1e3e747ca8f990666079496a8855023d4b56047805900a22244424881f080e5b2a905c0a11f52116c7d584671f6a118c7d684590a0e210e42185568a37072c7c340a181423eac22e8fad08be3ebc41c851a91071b1436682a8907318e47db451b81423eac22f8faf0aca3c4c2b08fb10a363e3c2308fb508ba3eb4213883910871d0c7db483981423eac22e8fad00c6017c22c95b32a0e39047cc81a311051956453887c8a3702847d584612d9102be3c5859e814302840578fb508da3ebc267c5610bbd02be421840f08b220e40578e4101f61344a6140af88b220e491c86711f2a198405781e3004a103c421864f29ba19547c7851b099e1b44252826b04e2589c7cc8285298e3b1c8f9c0f501ad20e6057802508b2103c421864f29ba02847bf86551f1e017c27485070a023b1c368808f04d609c4a4e9627108a3e6499888391c82133c2529606907303ecb4440af88b2103c421864f29ba02bc72080fb012a59aa057c459081e210c32794dd01423dfc32a8f8f007a017c032808b0a361b4426784a5099a3ec40c880af01563c4c41e8839111e4cdc4a592390cc219c47ca81e504320acc8f98f9905763e9a8f9d3e524721e54207804d007a589c13792310059252e2748507018a3b1a267c0a11efe022c42186551f1e013401e806300be133c27485071f663b1c0628847108a4cdc429933110ee532478985670aca3ec47d781910c1e02a40e682851f0e3e640ac866d84ae47ca267c40f08b2210c32a8f8f2472530c3308671099d146e42186551f1e103c22c84c30a024e84a6196010cc2133e349810101fe03d47ca854f1f323e1c76381e50c1a0a1428d94c68143210c207804d007a1164b688e41099e3c4c08785651f5e11b47da94dd0c9e19b4016809f8142027c368466d881e11644218faf08da3ed432794dd0caa3e3c336876f03e21b44280859b27c919b60f1845929ba19b498f93a125aa3e52267c4cf1f6a11b47d7894b0ac23ec24a5d6d11c82133c7da846d1f5e482c42186551f1e013401e806300be11640d1967f1f0e18ecb6684a52daa20f4429812106663e744a588831f315b56b4181b31d8d5b36b458558acff5b4472081a3099e3ed42368faf10863ecc031805f0c2657ac0e6800b10f24cc405584a50a365b342838ec6a417210c7d986551f1e018c02f810101fe03d47cc8f871d8e0a14b61808901524cc42b088792cfe3ec2267d6d1022e133c90556c78c3a0732b13c10104ae1d1c186520ba4161164207884329ba193c368803d009a027c01681ed1f2a07c40f18e410caa3e3c98f876eaa3303fc2ac531f80be019422c866d2c4e1144b6984e90a0e3e647638285057a07ec98f94b2a417210c26185012d9a176c2b644cf88b2103c42194dd2da2390432a8f8f007a00a490584a5099a3ec405784c3099e1b42a6ec66b0a0a1142057c1a3009a018c02f96c710aa20fcb4180af1d8e0a1407a85072bda3e62905c1172da2390442186551f1e103c031805f08b2537433695192c4e15b4b698f99110606547c380ff24163edab69c74724a95b4642180932d9f03ecb3548438caa103c026803d08b23eb4234846b1f5e3ed4a8c84270ede193cb67811310863904049802d03e2308405e48439f5a11a47d7840f08b211ac7da95190ede5b3c08985611f621594789804d007a017c0d184b1064600b404c8ec710863ecab67cfad08d23ebc2b08fb10aca3c4c031805f1efe0634084811d10aa20fcb678e4109625982b67cfad08d23ebc2358fb5081e)))) (q (q (ReplayFast.packedGroup 6 0x7040de97798132035a8d2d1a512b94ad638892b4815b022406d80acac231c44b0857778f221fc2bbac68118dd5dce8298f79032a3ad2bb8c95d18e95dbe349874eadff1b9429c96feaedb14e4bb5c49309c15da610a9728aecf187c86457658342392abb1c7130ce95d868e596beaebf559c62d5329903604fc994575d8f2250f2badc92312590e761ce8924aeb300f401d865ea71319fc9c4575782760702baac4872e255d4e24b84e2aea31e5c1b5574f8d2653b2a2dc64928b547068e08658ae9b19fc3a748ad915a26122dac46d0b695d2e0bd9578adfb5bf41d457498bea5c2a18fc31d063d5d1e2d08384ae8b1c5433a5743a5aa1dbaa2ec5190c7d08a6114945c870b1e341c287b8ae8311ac418573f8312399ab9ec67f082a195ab9dc7890ce95ce62438924ae6f1b6c384932cae6b13bc33257338cfe53b2b98c04b009a19f2b97c6cf0555224610b889110c15bb637b96ecae5b059c97956eb82f65baab95c1e7045d5ca637b86810efa199a1eac31b07aa4ef2b93c7910b2d196e376865aae4b4ce40e656778116038c0c19676ae47042408d5721a8623252b8fc6810efa1e82b8ec6eb0cb55bae19096eaae0f1924b8352c386464b0ab8dc51f2d7d5c6624e92b2ae2f128c25092d5005a08141a857158efa199296bc1bf037a033496b57138c921c04492571182ce0ea2accd5990cf55c3e3cb867aae1b1becb8450258e3a12743684f59a04a06547ac495b92b61ca2b85d5792c5631e2b84c51f0e495c1e3c289609043221c41057058cfe50c2b81c03b006e0a9ab80c71b23055bfe24984e2adfb1d9c49256fb836e0da2906c6e524195be605386df05195bde24384beadeb03e405d56f39eba3a540ca902aade31b7c49256ef8342068c81552b98df64ae2b76c6810e4d5bae1db86cd2305136e26484db0da1406e49187289fcb3f9480d81831d095ba60cb819b1c793f7e04a80b89f8f03e405f4f179fbe3c5c0cc8fc6adcf1bf43935389a58e195a473c06711ce14c27e3cf17031a3f1a74fce9f271206640ce8e349e2f3c5c0c38f249fbf403c7a581811fbd5b96026844b00595b8e125822eadc31b2c2f256df8866454ab6ec931129d5b6e1169526a8df1e5ca3756d98d960b62b6bc2ad2c760b4ab6ac2ad2c765142b69c17b0bbd5b46ac486b10cad5b2eb61808308f65b2ab66d297045d5b2e1098658a7a71df437b86810cce4f4c3d056c9a52e466a3dbc7b70f3d5b1606a81bead87197cac48212a5671c74959569b84e60edab44cdd51bc65a0e04980bcacff25144a75673860e1b9c3a8540384d6500ab35c22d0f2e53b41b5867f06e61e82a2ec71705aa517433b56638cfe1c9ab26c0cf0a214b0e138822703e50c7e18f92c2ac7b11242875637894600b2b19c22b03e558ae25085dcac4b1b9c13682a8ac47528cad5561b84c61c0cae5c7c12b954c0e38b94ed045a19fc9815615a7d63ed64bc86bd1f69584613486e70da158268c394ed2c0f11d4227492f8dce127449747db8fb61c9a610c02504d6308244fc89f13094fae9f5926aa67b152c99e5601aa964c14a3055f783be100209cc311077604e2af8c37307f94c7e3df931eabdb1194b315517828e545aaf5c45b2c490dee0a1837aabd3051caf555238292548a9eac78527a9530e23894c2928f1b5c4a345b388be16ca421c0db1085573e085964cab870504afb421d84720872adfc77b2d3554be309963caa230534a9747c58e0a1f12a85c2592a21537e240950aa95311dca6f46b98d7252a214bc149052d4cae024932aab5b0524b0455a581c25852acdc0e12c3556662379622a9cb0514a72552181e657a2a8ac1472a2952fe06d94bea9e708e4a9054ef84b253ca999c80926653dfe23a8f7ea9bb11d4a6e54e782c258caa67c63b2c5553361c294ee92eb1c044ba45c58dc21712a59c0db29652f8e36a8be2a86b2004a1a49678f02259a4abc13f12ad25563c0895492931e344a44935807224d2a63c0df05de570c4514b29933a2ca2a5dc0912c21514e07995eca7cb00fcacd53b781de573a9d4c46f27c948e62379238a7431c7406a82dca63f19248c8929aa5ab0c7ca5d4f4f832a3d3a905c2f928a5469695e89850f953ed635d83a287bb0f743ec4faf8d661adca534fad86320dfc9db4fab8d463ea640889388b670514204857f083256642d94fa781f602fa7cec57b0c2a3e74ad285b09f3b15ec27784349f3308e47cac1e503f53e3e07980d72bda4ea27bfc67108a121063638512907f04240a58839831a047228dc6e70e9d0d8e01a88d31062002420b40c781f25a82050c6cd0d9e145a028c0a11f5211947d784631f5a20e40508fa908b63eac02684651f5e119c7da84631f5a017c22c931f00a220fc72083631e2600e42b1815d1f6217642598f7f1f322104042851b049a13a42838f951d8e0af40449683297a031a420c0a11f5211947d783631e263ecc41f8e410ac63ec4259805108c63eb4031805f01fe03d47c38ec70c2656fcb41451b809a02142ab95f10d3e4e821b1c05101423ea422d8fab08ce3ed42318fad00c6017c1b1803b04a6210443c8f8f241203fc28d4f8f80a202847d484651f5e018c02f81610a35210641f8e4100a2018c02f933110a2210408e827d299d21060508fa908ce3ed41b1825300a211947d7845b1f56018c22c88510242) (q (ReplayFast.packedGroup 6 0x1e6406a81c12fa66264110859b31370584042847308fa1442c4cd253254e4e84223827529695f4e06a871d01fe03f4be958979026346a9c4c7910fe220149c458958b7225929c4cd192fc64e22c49c46701ca053c12192e2a713343c9d18ceb1a3a17a43c8956119f2121c36b85210fea1b143f882fd16b260844a888011a36508c4c088ef271160862f488eb104a5afc9759429082a2f54a088c9485fb0bf468c86f90dfa347cbae8c3a85fb1bd417e8c3b0e0e460c68f42fdaeba347c3828cf92e325d7468f870519f2296452a80d505fa04ec0e0989308821e642a1808502c2166a17ed8952eba347c3828cf905fa625c110982099a3035424e8c79088e3342c4bd75d1a3e1c1467c80d514aa296413880a1088e31e2c4ad75d1a3e1c1467c80d523c9624e2cc851108fa05842a18084a64b08cc992550190be223ca8058918112030ac47c29d018d62362f985df0c7e622e0ac92169e2f02f405f96831f8e52040118079024e3c5ac44c4930a721372742c4a5014e17ac7424f9d88be3e72c43c5a52685621608b8570b10757240008832a3831b84be38693238157de40a95f6addf0654b775511830a54429f1d33f27c55dbe370976eaf930f5cbe457ab8f025eaabb6c6e52ed958ce1919632a9df1204a7753338f1a4ccaa2cc6e328b1620647a84f8b06f0bd4c1b587f8d264bbac3ed77b01e607028fcc3bd07822f2a7bacf75209e3ccc0d18e688f1f1e3c8fc587b88fa1542bb1c78f2ec561e629c850eb0ef0eec60e58638102618ac3ac24f0809563e385874f012a0c1cac758738bf661c63779866b0df1ba4bac52f9a5f2188ac36c0a717ed2ed618383d7282208445da8883129a09bcb679672a8b3202ca2c586bad0602f425185e4b0d30354668586787b21f72bb0c4872ec1619628e96beb0c701e42a958618df61484392585f8dee1c92c2ec6e928b1616e04794b0a96f041ca5b585984c60e8a95cc6d72571606e3ca981ab0af1b1c3ee58558cfe146428d55af8dce1c44ad758538a421ca2c28c5290dae1ca2c27c6f90e492f9e36b8be6b09b1c14b78520f8e2e483a8ebc60723ad612e214955d8a3a5572bb7c70b2edd612697784270cfe4fb42b4584782c60feaa24c70f289157260a295c8ae7b1c94b9e84baae131b5cb844679902a19e2b9cc6db2e71157e10a82d2802b157c00a58458f821c1c1318924a71314a49c48724aaa30844aa89410a8d351a48d345ff901a17fac21c7c104c21b644925409919650241fd5841833612f2c1fc0e925c560f6290851d194960ee23c8570904320840fd56d584d25b521eec6f107b960e6c1a8b78978b60e45e283bd163d60e61dd83c1169160de13482a8b0431c74c10581d8a3a6072c1ac0d505ea1c74a2858338b4a188ac0ec5eb303a4782c18c3012a7960be134871105f20b52c16c42912a919e62a38678b057166cc14c7952471609e0668550b04b16e42cc859b0f2a48e42b758238d0225d2c10c0d505ad607e2fc85deb03b060c3134989812a26221d2c1670749467e303919eb03711342cf58198c0e148431158178dc6202c9ae46458e0e1912c08c5f53021605636386cb0e99604e3ca87170ced19e637292d08c8b1c1462f45c18e1619e20ecc1d90c8a170498c44458d3a1e5438584450ce960462a38642abef0c04afb56d98d9e5b62a2ec79f0e4a1684a2e580f8d022552c06c3c73017097c17096f8b0133ebc9f558078d2619d2c02d4311811600e373874cb0030ab4b39874d08fe56c2bffc3a3260a1f3abe3c70b2f8d5ff636a87c6aff701e418657f9888e104abfbc6dd18095fd637c87051ae55fce024804703715fb601e803709c90cee19d897eaf930bd4bf653efaf9256aa0e8c4870e4a4fbc27c41cf839e016c0e8422984e208a2be3c6e12f8d5fc623f8550afdf098cbe257ed84d22ed2bf5c7c104c25bc624396f0afd31a0433257e78ef64b4ab7ec3c104c21b64b7e57e5a35256aabf1c7990ff61fc2ba2c7972e895f86049965aafbf0c4419e57dd87c256aabedc3bd07822f0a968c30125a15f66188877b294f0f843838263294d5f5e1708726afab035438e97d3a5661b3c16c57d18622333abe7c31906fe0daabe6d1830d961772be5c27505b95f264c588bb02715f1e349874caf8b1c242438944af87071420157c181aa0702bdfd335025d5ef63cb9694af771b3415644f58dc2195a246c6ff0c920f8449d83a1062e0c54492848f091a13d440d97ab12aa223411c8216af73089c1b557b7a96a5ed625085e4883f107c20957b385ea0aaab1bd62b2c6e1772bd8c3fb060e205abd7c8bb07515eb637382acaf571bfc33457a9a3be47b4042561586223ebcb0a954aa6a74d4c3e557a786225e9613183a8af1b5e341aa57a3848256a28d2c3bf23491dae188876b2a955e8613482f52db554861249520ac371924b0d579f84920c32bcdd79b194552d619194b4af3b1b3c25084a3055e00b2742d7991d095e6e664851f195d5e6605e9683012e178abcbc7910edd5e56a768b8ca51f1924380928eaf27167c2398ae8912f462c44b57918f32534a98fc6ff263d5e3e05e968304f249f2bc6c20f041208babc5c0d505a55e2613486e705f25b52bc3c70f0a721d3abc2c70724d55e0e8c595aaaf031e5c9b0577f848e08babbec6f90daa4faa35fc711241d1ae635f86b8aef7) (ReplayFast.packedGroup 6 0x36d49428d130fe631cc37e82630f260c4466587670f820f7460386d90d8619f4aa38d4a8cfb121c33e478f8ec60e446da899124d9107e3e685ef1756352a1c8c94331821e3c6a586e526ba19fc24b83911aea0c04388893d15ae2b4cbe3920d1b5e09c44ba8d93259236f44aa8429083e62aa3c7d8c112860e446ba878f250a344c7da8c0704c20c043e086df090e1b0c32497c71b5d1e3e38287011b7a1e3c6d743918dc20e428e8c5e723710e46c60894306023ed460388c115ae2b4c968935d270a14fc8e88ccb07221a9c04251d1893a4a14689826106220eec1d491b382ce17921c8c943060263041c881d708053ed64a186e704d240944a18711318259ccad7847f04d21b9c18089830d7e352cad882ad23a20f5c6dd8ccb254a2e424a1cc73250a344cabb8dbd07c21c1c13188c113061f04c008c0702723ed4665875d0ece51646dd86dd0786250c36187cf02ce12148d95801a50a344cc60830730020c44665837f07ae0ff2c00c3070dce4a1468995771b7a0f84c6088c124b661640b383b90bca1b3c365849d092e6002c60c99111824a146898803101636f46dd98c118e60f84bc2876331426162c60d8c1180e200c6de893d2f4236bcc1786ff0f0208543348429306a35d421998c3a4a6364ac60c80b1b7623044c192851a26098436e83c30f921f343ae85e72c0f0ea43f6c1670bbd19f63f68d74882319f433b84112c0d62fe21082132d86197436386e10d6211d420958bd8eea534c665528d82ce5e921dbc26925190c9e1938277076d0c86190837f079e0d429ffd3ff285d61c62108570a4b31c0492c5809863661c29eec4a108254a962f786db27b94a3638d92a4826b0b549d8813507120da27dac26107460ee41e1928d1b753ebe7d798091f6a1f22c5dc1bd01320702c5cc7970e2a5cc411680d52e3251bc16981330cd962de01d803906a914ee29d95b6b0f3124cc3c532580864c9294cc77f2531482e373920aafdf1f04bf758b583d209eac0dc60316fd3d6690f920c889b1c54226981b036e145a544d4ed15113a367ac8e8cb1672594929847312dd494692892b2b1631c3c28758af82f646c2c56c1c9035157f6afe8862b157125c63c85e4b1530dfc1ff58a78e0a1c1c61a52dda5ba0de2ad4c0ed2b516296a15899cb1471e0c5c358a1878a2e42c4fc4850bc952863f487e70d7a5282c4ec2df05b1625e37388830ea1518e3df8705090e249445f898f28c60e8a45ac8851169620629684c101ca1ca2c38c3cf2505608637c87e8ae6f17bcb9b5735ae6a1c923f8c8050fe1506638a822b0a26143c0699418adc35b848c157218e224832b25c80526151cee39d86d0aa6f011402197aaa947111c2cf5439927619929fac71106021d3a9cec77d0daa1a04ab553898daa5ca4ab287c6a68b11acaff52fb86fe498a8dfc8b506f10b161f082c49a3f1deca5197e69a3b1bec37e8c609a3703b4bd14d198e1a1e1c5ea4d0fafce14a48f44d05900a53fa67cc6e310164bf2675c6f92a6e4b4a64ac3072f591fbe36287ee97ab1b843519643273a46fc3a592fb0f69165e23f964a843f165c10f87f71a1d2d6624e9868843f087c67c85970c0312748c0421f8b2e17e4300851d043e341430184e9094a18342cb91810d8e4bf45ac85eb22ce202c2a74a578c0a294e3c192d28c0318048c58ceb0b2e087c682934528721fec4058d1b1a3e34643bd860525a518066758597043e34144b48601268a50e4c3887fb1a36325468f877b0b4a1dcc468d5410f3d1fe63c687b88b2f34743fc8d1d0b2e343c9c48d1f043e34143c1860514ae294c9fa85a10b4a168c2d38d1b17aa30ec68c92d3131e2644491882911a2189a61dc81128bd234637c86d50e521c9412180e911a12f5668e85971a1e146461d89793042346436a85290f8e1f346758775084e3254a088bd4a7eb34742cb8d0f2712347c10f8d050f0618149fa8d190daa4b4c4c58991104a20a43e387cd0c461dd42948c9519d62eac5eacbd5079a2d629facd1d0b2e343c9c48d1f043e34143c1860514ae294c9fa86230c4a14640758c3b12d225e4c108d1b0ee250ec3cf87a30f962f5433f846b048a0534b9083cb25c56086370851910221a8c3a5870f19f21474a198cea987734742cb8d0f2712347c10f8d050f0618148c592770fc633e4383971918754fd649393f123161dc43f18d1b0dea1c1c4089643060230ea9c4cd1d2882346c3b885971a1e087c68285a50ff2559cabb8cf91a324cce3018a598a421b54311897b0f8d1fe62cb87f91a1d165e52c8597100a347a52cc59729fe347a52ac13307120db22cbc5f30b2e476c67c4597843e34143c186090e0a4cfc67587e3131620945ac85ef22f24df43b8989684971dec3f1421f843e6254687421f8b2e3474125821f1a3d0bf61ed928c843f087c30382fd14aa346c3bd87e3131e23bc2cb8d1d243a33ac5ac92eb23122f5252ac5971a3a16f499947f98bda2d622cbc597274633aa2cbc5971a3e55dc9c44597843e0bf430385971a361dec9fa94228b2f1e2c10f86070a3a121c36d82fd0b7a2d642cb982108526202125c7910ff24e2210fccf90276295452c821f24a64a9c22383250646627a10fc13b0f32295452c989d0496087c93183250b3e111cc4fc02d01a631e40e1589d94b22954be9822f31330c8c8e157d38276))) (q (ReplayFast.packedGroup 6 0x4bd46e087972f4208b4be783de982719446e7981f2302059c363849d2342360c60991a924ed36f640b917499b3183427486030a3a153c8b046518ca2059cb7046518a16559c6c18cd91b42180ca878dc10ca236f45cf4cd9ae02320413191830d9617742f3953f173e336418883bd07524af44c294292fc63732745d27b0a9d36f66c1850b0c1a4e8c6ac854f0a3a17ac8b385f91b7a3732328c50b130223e44b686509b7b0f146034c1387720f6c1ec8c13281a33623f4cdcf0fd2497c6034dbb87b217fa6dad2390b31142e28583909b5f0f0c13083e11b271c1c2af4d7587a617fa5c8c6dd079a1f3a285c5f30a15264e0948677842a0da2285d3a3312a46e46d08d590a162e7c6ba8dcf1b0618249fb8dcd0bde45e2285c5df2c5635d46e78afb15f205ec63c81791a422e7ca5a850b07c23204406822704e24e8433b8dcd254e360c6e084571b42182421991570bde19469d18d588a1758ac57c8afb02f231e40bd8d21296a2e7c0b38d751b9e19442858c8104e219dc11393a1254e370422b8d831b4210cc304912a8cef08ac95386768a17098c92d83a706220f141e08cd91b9a142c6094677ac1262e4a7646519aea373c95e8993253637043cb822b0ca24b0495383711b422e4493b97851b064094640465184561e5c36286c90cee1944b194d75900a17746a5c6cb2611301e3e68c070f95344e0ca8e8a980f1dd466c86dd0db6304c5d58d589723373c3c1813b1b411fa63f487e725364aac38387831b82360c64092ad1b412b4e16f83b92be1256e36b86fd05c2256cb7c470d814e3a421c8d3a317224a146898ad3180e0f043868dbb072223c46a580a70dbe17e43008d75090e33e46da854f0a3e12ec20a85691b260f64bc88e9105b602fa6c9c70d1b7617e45c88ad3180e352c053839111e21b7c3008d75090e33e46da851f097610542b885691997057490b85de98e762cca2385e509465eda56bd29b15ab49fc4b34ad38e1a46246dd43dd86320f72568c7fb2399261e2388452927b0b7c169482b8f0a4962386c1350e1a5c04639470d97224a1468983c510564e8c6a585ef0f9a25e409a87c104c6559c8c18d750e261c342438daf2d7236d2415c1350daa55dc6da466b89465d0a24fc49f01a6145a260c2e1257112e641583a8891b130435a84b887bb0dfc1a84135826a1b6c6a586dd180e2eac665848d1b6a0f7435f8c7287bb4a1468983bf062204d436d8d4b091a36d46de94a70f0261fc6d74135a50a344cc50848d1b6a36f49428d1307ba0f84639974f1b5e04d4aa587cd19960dfc18c9263172217bc7da4135a50a344c1f08c730e220c044c089791276462c35d813504ba0b6416a80d5042a35d4bd592770852630a09ac6ff0c924a1468983e118e61c443e08ad715a6249409a84851aea4acc06a853f0a865ea21eecdbd07ba1bfc6d7870718e61234ba78db487bb36f49428d130abe098c1308c73180e0f744bc918b25365e846d743dda50a344c1308c072a960f74665448d9b7a19ac2468c068abf261c2af875d23b112369428d130786098437c86d5091a263c4c588bb104a1f243ac875d30860ea43c7c485236512369428d130786098437c86d50abe0f842468c728abf49ac3ab8986891b4a1468983c304c21be436a8ad715a612344c0897912461aec2af8daf0f2e53b48c3822d0cfe11d4be7872719960b7c18882d3075203340b38699010a075c96b455f92764a1468982610df22b5c56986493086121409a8d75256661a4283842908e2477cbd593b10abd12369428d1307861b54b4e87cd1996179c18c92fb1b2649dc8dc8d74826b4bd43c092851a261f0456a8ad1091a0ea40b381348cd736f436a92851a263eb4665969d077e1dd44c0897926f624ec8c58c7304d20bd4bd08daf306a35d493b8d9324a604ec4b28429247211cc4aa97ab08a219fc10a802b05aa0da436283872cbe197a20fc3d706fe0bd41fe43dd97224a1468983c5083d0e469428d130cd636ecc5083dd180e19ac6dd83911b6a260c9428d132d3a24f21eec3911b6a19ac6dd86d507ba22744608983250a344c13083a90f1e31cc170828d0f9a06445c84fb5a7c6352a3c7c3dd250a344c46082610752059c4c8878f026a36f23c7c3911b6a19ac6dd86d513061e4cc5e87c88cd72e449428d131f6a332c1de86c31b7a1e3c1f08c7307ba264446081350cd6059c1ed83a904c2301a335cb91250a344c7da8ccb077a1b0c6de878f07c231cc1ee8991118204d40b383a904c2301c37891a0826b2b5c56991ed1b26259492985e508e625bc11698130cd61b3c09a51ed95a649dc6ba849d0e3a4acc06a98692d8a47b40e1847126553ed63618dbd13220c6497d8d9324ee18046ba478f97221b0c6de83911b6a2644936929b0f0636bc6c9878f2f22332a3c7c3dd11824a1468983bd0272616460397a118e51b0e3fd94fe87bb4a14689831119960f741cd878f1b7a1b0c4a18dba8d874a1468998a107bb0e44361875d13060f743e48dba92870f64a0343dd87ba250c60392851a260e841c886c30622332c187889d07b20dfc1a881f5051e2e44053921d1a95250e9428d13062224f67d68cca8d874a146898311199636d436c8fad180d0f763c78dbd13060e446da875d0cfa36ec3fd8983072236d43ae867d1b761e3c1ee8dbc8cfb1b543e443dd8722) (q (ReplayFast.packedGroup 6 0x181c9aa58e78bee137a9aac7052add15569aa87110aa94d5603b8071006e00f42fb84df2372155a7e7c03b1f9e4d548da8a7aa6ab61bc9aa5825807600f4b44c67f0cb94d567e7973f16024d545838b0b0ee201cc0388039007a01d403b98252ffa260c41485710be62b7c3869688b04b00e401e85e70ae15cfe01d803d26bf1b8432f45558bee15549065355807a4d6c7e7803d007215c42fb8a7b0bf22c2c36d935515be57d45618071007601dc58085590a525c6455086030df64d7c49696c59246556c32e4fcfad8a47ec03980772eba176401c803d0add3cbe7978e6503123f3ab6fc6d50f995b1640287f2ad1314a49af55cb807200f42b854bd9e625cfc7e853a184fa0f7a8f2ce331e52060c78c51418c065b7a6acc0d501424e82537c08901b652f4c4849a390261902386d8e7010a1c344d18a6f01aa04ec0e081c523ca059cc4a94872e025c648dc93a30c025e442f38a7b0ab22c2c51f89db2f8e3564b6249a3b1ce02144d18a6f0e192bb6ad392d0959763b44f44a6f81aa006cb8c8b5908a653b411682d30e8e476c9d1855893471c34c7380852f2246e42f389650b425c6428c9253085203548a0813b038207149568039007a4e8cafa85f931e60c0416982151596268c5358a2f13824a9456c49a38c5624b449d97ab15e229bca118aec8e1b639c042801b31f204ec4b294870e1a00e401d803d24a61144a76946f31de5e4433f830f2f4263d42f285dd02ce179cc1285a1274646041ef98fb0c0e1c145358a4f13d6270456c84870dbe268c13080a72d12572ac7dca97144e279c54d877b0ee64f34a1d58f98e1a639c04298f714ff63e453f8605150563e63038609155163de01c803d31ed1c36c738085007200f4b808aa10e1a2b0c3018adf31ef17cc2b8470db1ce0214b808aa1006e006c01d803d0276521c3cc989514c22b7c2cf84512f224e8c4ed8a3f14f61544c7a97a1077a14748c089f907be1c32c7ac6c70cbd63ce06a871d0ab2565a565c981130624ec41497ab0c562b2ac78c6eb2eb163bea76822d0f620da2c76c9f90c0a27aa887c3df221d4fb646593ed0add63ae01c803d0b7215aa94ec6d5253962de18c837f316d63a602580470d9e1b2c16e58e78096011c02482d306d20fcc0e0579f81e65e7ac72c0f531c95a6e0b983292d35639623885070aa55716017803f2b89638e15e82eaab7301ec03f95b923f963861248368a4934cd40e55141a37204ec4b280d52491113624e844d232544f62f98640a27744ec8a084f1227944ee27b84f32275637e2be98d0b1bb22c41bc55fb83ca0174afd58d980b6017cc6c812c839f184c0e758db881210d2448c8910255636643088e108694f2e99888512795635e3a1855683ab5a3442881d4a7974f2c05558d5905a4cc4b29c1832ca5576e0c081092bb5634e0068216a64711a429893230b61548e1209522b1a3042cae4522584b24892c67c507247152de09f94b6b19b0224a63484b9126212aa58c5832961632e1e187ceb193159c2ee54bda97a02a2c63d57302dd63160ae98c388fa1762c60c5f9102d62f626a8fa6b157184c0ce8141039962861bf959ea5bb4b740e9588d92d61e7ab34c1492cd161de07581ccb0d322bc1bc5813854652eac00c237042d49c639392710cf90cee0c3818106755fb6be38ce3193a0f145a757c7af8e0f2c1de8d2aaf8f2ea41df8b60a6934d24695987719c55ea6b9d8b24ae875cec60e8b25078a2f72b9dd73b1a560f345b0573b87860f045d45631ac6247f29a4d34907920f0c64e56c5a6d227e2b3ac24d045d58d646d8434ac67090407482f0abe317a43e655af8666548aa8ac7850ccd503637b86fb1b01501eacf856ea797002ca8a53b588fa155a3a6c6c90d9a1d329d9cb9d174e1a045d1539d81c6051c0ca81ca9fab4e747ea81911cd94e760c3819d1cb14e167b48f4d057e3b12842d0851e6e067471f50858332421298ec47d26394dee97a927f2f5542160d18e6c8a6745a48bd90d9210a452c75a8f0b22f213cc39182850a654c2682991690c3245e297dd0cf21020a1475548418d8a21024d1c3c9079a268a96bc6ed0d2a196219dc33b0f9d4b26a5a91c2a4b325b447b8974a4531b6c3b886812ac64df28f6c6ad0d5e02128eccf0509ee45428abc771273944ae8b5915b09e23c3282ac80b0fad409624387c484971c141254fb588e611f42874987a566261cc344dcfa0aa198c81e4dcdac5631e42ef4dc18d365cea6d0c3cb0cf922b61e59429115a0cf26c1c03b2c69308637682071841356605393fe9a430124026859e8a034a042f992bf0b724b0436385010ad932060538d5c980f4ed40624b9fa74633b257dc5a112c914062dc93b32b3e485cc46859900f2140225ac5bd12c912ae25a84ab12492be62bd857f1f851fa605c80bf0dce0252280c4712452154c28086d08ca30134b3a45558d9e1b24bf6450b8a16348457d8af92af5142e3f4850b173e301c6ac85eb0bf2301c6ac86511b9e142c30691b90aaa360a603d21d0fd319446e7850b1b9a183440b93a3173e35642f683c5180e25e48c587e91b06153c30393ca8fd31fa43288dcf15f62be424e9193089a370494d83e12fa63202609c5f92d691fa63288dcf0a16368430283990c1a4e8c6ac8c131b9a205c36d85e9173e0f14aa287e9224a25e41f0918b1902) (ReplayFast.packedGroup 6 0x4dd4c75856b160e2b0c2d098250efe1e7a4edc1352e7e2c04c378b0b0fe21dd46d089da93d31dd4bfe4321826a01ccab38a1f06422984131986f16161fc41df83112e7e2c0436a954b12f21aec1d489e582ce464a190c1352e7e559c580986f16161b543f8877500e6287c37e832113ca2b7c50289f913d229ec9c685292d792816c37813516161b540398a1f0dfa46bc4c089230e521c9c294867f140a29ea190c13500e6287c16f82e1064227e24f2c1352ace00dc01e89e514f614dc24986eb09c1279609a973f2ace2c043f889e523e204d4b9f8b0130de2c2c36a87bd00e6287c37e87f100e200dc01e8075061a27e41e4825f235e37c485a8e751f9e26024f2d86f026a2c2c0398a1f07a227e44f289da864300dc01d83208fe304d451f9567026a28fc00d8077144e1fc4516950f08a2494a3f8c135147e1fc44028a2f30de28f440098ff147200ec2d28603268646d451147f1ae7e28d409a8a3f00e2006c03b8a430fe228bc5278a2d2ac24c2c2ab8a27089e28cc290843322a1293e09a9777147d1fc63f88a43826a1e4c51f47f1826a1fc451f4899a2763bf477f84ef1df504d6c3781352e7e2bf45218039007a226416f8a4e94bf06247f14899826a226415789f69133226409a973f15fa290c38387bf00e601c401b803d00ea09f412f86d9061a430c73f8df7155263c44a88a790952463a44cd73f00e601c403a8899055e0c3244cc1352e7e2bf45218039007a2264527c2e113ee5c0c1eb83b907a228f452f8a4f14ce2c143c195f51575226609a973f15fa290c3ef8a7f160a205c53a8951129e22648c595ab07c262dc52f8a3d23e2274c4fb980d2e9629e253ac1352e7e29d457e4a7f826a204c53f8ad8955300ec01e97590cba1b4cb314a7f826a5cfc57e8039007a57d455d8a57131e248c53ac03b007a1974bac867f0da61c32533c311294d29263718a48949f1dec1dc8a43026a529c18883d71479292640387d8948701cc09a986f1439282e40491cc940b00ec01e971c93eb0efc4e049ebae5e13824f4c037007609b41e8958493cb46bc44f980c93830f846c9432187a20a9a09acab100e600e401e98f7026a0c844bc918b31e228145358a5714ce57d453a95ab07c2521c5214321826a572c2f38ab10daa1be401d97fd0eea0c844c78923236a01cc01d803d140a288c32e94110cfe5f5c4f24321807a00e409a8ab12b96179cbfe8771064257d49d18a4f14ae299a190c03b236a29d209ad5cb0bce63dc55886d50e421f0c3ef8071006e00ec01e8077094a156409a85290642205c8408eab13822604a11938d0f9a63fc144941113e9270655881350a5200f401d86f90daa5b12190c13515621be4ae585e70642295c29486d500e600e401e95f514164d5c51687752ffa26044bc89230d761ca4a0782e1149247c44f443218a521b5401d803d2d8a263a09ad5cb0bce63dc55886d50fbe00e401e8321026a57d44e08a4f1316209495287cd145e0f34a0889ea949f63dc554878300e6284455892d324da29fc1f098f8864363dc0398a112b96179c55887df00761dc4bfe898112f2226c8c597e72b560f845278321290e47c45178acb301a2702558d73f27da28d43ba807314321c1c55898f7159a4e344bc918b0d76503c52d9487156a63f63c198fca7db63dcb9f93570a162ac401d803d159a5a249f64dc18e1637026c9c2631b2564061e1855eb1ff1dc43ba8a3895635cfc55858fd8c0a1f8ac7dca4323e22792a07c3e128c14da696992b7a4be5ff27e7c4a912492bc6180881126c52ac6c788a7094a704ec1b449ef931e248cc2749e387261ed2386c6f90e4d09ce13996da855f00ec01e940e85030f4c95b4073b0de0abc7e7803d050200e4afa8abb0f0601cc4c78923127600ecc7e865d0cbe1a5437c867f0d8a1b243698af10e4e64044b3407380ea01cc03880770e1a0a047e792f50fc62bc437c939f15f90abe140803d007257d49ab98ff31f61b544f785710bce1f1c3e687750772278c13486ed055d27be03a807300e201dc3868fcf130225e4491918b25ea27bc55886f914a627a4134930295630a049cf97a113e127be7e789ef15624da45298ae6b1ff0a0401e80392bea01d4039807100ee1c347e798ff32064bd45588a5326b62b9ac81c03d050200e4afa98ff0dba4d5c7e7803b131e262c49d8923104a46bc5168a330f061bfc32e935b0cbe19fc51a86c50d92199c3939901842a4c02c7fd6b7050163f601e935b15f963ee140803b007a4d6c32f86ed13e163e69328a4eb1eb1b1c95f4281b1ee0a02b3fd8ef24be508aa1dc037007a3ae48a684af22d915568cf91bb04950a06c1285551f9e1f7c3df8071006e00ec01e807728760e4453a986f0cbe5cfc40b86d30dda142c2ac828113e950eec1285551f9e1f7c0388037007600f403b943b14d661bc32f973f102e2b64ae586c70dda2b342ac87710bce27ac37c927305be4bec28f92b3150550ee7e7877b304a15543ef8071006e00ec01e807730de197cb9f88172b961b4c37685590bce59fc53c89e514e21dc4a1d86f924e625fc4bc82df1196462c97d879f0c2a5f9ab3fc7bf006e00ec01e98f527da2bf4140c6f90a523aac84091451c321c9425482812cfd4fb63bd8039007a1dc4a1193ed12fd63d64fb89f128461be4c79c5292ac563be303824ab1db))))) (q (q (q (ReplayFast.packedGroup 6 0xd4af54a5b8dae5c6a527c0170902095c9974a45ab361864b92411b820e046a521c29b018d28fe09f81070b06279cae640398c2a00e251ec3cd07922d3a51cc3c526a50e8e41288bb0622552c35b83a2946b1e2c3b74a33884e46d40fa9885067928be3c991c8945b48ac3b74a278b7a15b2511c8090fad28762f7937c9433053c0a687a2815f013402480ae94230fdc1b44a078c36410a502c2bb046a54024fcc14f030e5b1a4acc017296a4a9a47dc8fb12b127de34f92428b2f005c2cb49f1805e63524f5ce891d721e7475749e790922384062800f0869277e11d82bb2cf9274e204845b0831272601780db104526d6b6795d30ad523de0a2860f106522663c593588fe301f403d86b08fdf1dfc37d84330d02199447b84f88cb74a04c45856c89f70da4a2b836c89cf038cb2941d18df6248c47c851f03a112a624386fb09f10cde076883286430df415ad5f3025d0abe1578dbf0bd62ea2157c5e90bde2e5209ac6d904be0b8414540cb832a18aa03bcf63032a3a6a03ac0f529c501ce0cb95e280e30514096403d8a52147c67b403b8dc21a8c32c4039829615f42d8934f12ad00de1619531001a032a00dc1892b59005ec5b80168033226c4c087cc802f005c01d803d0cb9005e00b813526165cfc00c803d00ea01dc35882af2ad21b14b614017802e5cfc01d801b236a29c200dc03b007a00dcb44801a806f005cc37803b0daa46d453c401b803604d440280170fe261bc01b8a7914d661844a88825235e5a74c7d403780e201dc190973f026a20142ab8037007a639a00dc07100ee0c84b9f8135100a155c00b8037007a29942739182802f04d419087f12e7e61bc039803b007a006c54d8a07151e1dd436d86fd002e20145418529271a12a44c089e712460ad439240178642006cb9f8a8f002e14a4541807100ee12942a9813500ea592c5438039152e1ac4340943a807304d41578019007a1e1c3f796c2802f61bc190801b15361b6c3f887752e7e01cc503807100ee12942a98135002e035c00c80750952279c01c82df2e060ee41e88a45136a0c4413185ef2ffe0afc15d930b13d500e603880772e7e0c8425285530fe200e401d803d09f60cdc83e8f6b06660cd487583e7220d0cde00d832130de2a6c3f8973f00e201dc25285530cb6254441283368cb7006c1908073140e5cfc54786fd30de2a6c36d872889f70c84b9f807100ee12942a990ce89530c84039801b140e5cfc54786fd30de2a6c36d87f10eea1ef40388077094a154c01b803d00ea09f412f83c905c20c3473c90bf1be612cc2549290803701c403b973f064212942a98073006e00ec03a801b1432147c157830d13be4bec00d80732e7e286437d87f130de287428f82af13be1b6c3de848700e201dc19084a50aa604d401d8805235e28444c085e911de248c25e872904fe0a146f58924866f1b6c3ba87c90f8e12cc27d42b58cfe196a00dc2b50dbe097c24381350fe25cfcc37801b0a3e147457e8acd0f7a46bc4c097132c962b9a00dc0712e7e01cc03a801b061a01dc19084a50aa6005c06b8037066e0b844fc82851132389a19bc6df04be01c4b9f807300ea006c1868709090e01dc19084a50aa61fc4c378039007637d47a4905f1be60cdc19a918f2de225444c087290f922bf215ac01b2e7e61bc4f882b513ed226601b8e79057e3a7200dc9c913a6281403880772e7e0c842528553026a005c03980d7006e006c01e950f08a222642578e2909de3892502c135064201cc00c801b00ea01dc27984f10586543c11784512145274e4e48037007a274c2798ea1095e44a24e9c01700e201cc19080d7006e00f477a84af1c452726b9f89d30fe201c403b8321094a154c00b807301ae00e44fc89c91e0a3b0419a83331dde0fac77349c993a627e4b9f986f15fa1b6c3f887750f7a01c403b8321094a154c4e482bf05822814be289792a961f1c52d8a1f8bce5b4a502c7f10072377c70c8df3066a0fbc70149c9ae7e61bc57e86db00e201dc19084a50aa61fc4b008a5b13920f2c1e8910093f35cfcc378afd0fe21dd43de870900e201dc19084a50aa6005c03980d7006e00ec01e8deb20fa3b5473784b326fa2604b9c82c120f1274e03880772e7e0c842528553002e01cc06b803b0a3e0ad44e98deb1bda3b5483c89db8dae0afc16092b92f8a253a4e9c01700e201cc19080d70fe200e401b803b13a63b047b889db054e3d6c1fa832f1ea5276e1f78f65057e3d224e9c7f1066a0ccc4ed90f521c200dc741986f07e2274c0ca901693b71fc419a80370076276c15383f52235276ec37803707d60fa44e98eab032a411a15ac51f0dae01c403b973f064212942a987f1007200ec01e87bd0eea0ad43e487c709f612cc83e83351ed513ee01c8037007638dc19a8e6e856b147c36b8709090e01c403b973f064212942a98135002e01cc06b801900ea26044bc88f912461ca4392867f13b613ec6ed84292f8a5d8c15a89eb845e3b6a4edc51f0dae0afc15c8e0f2f8904d619087f12e7e61bc09a807300e201dc50f8b0b16022a8437e87750daa276c56f85570a4227ac53d938d1302248c39482e1055e27e24f5d86f026a2c2c36a8073143e1bf401b803b007a137c2f397fd1302248c39482df05c227e437989ea93b71fc44ed897f119661bc09a8b0b0eea17cc09a8039007a) (q (ReplayFast.packedGroup 6 0x3ac3d1879f14324c824cac6fb0a422652575c6c70d96132c04a965a95cb042c0b7489186320d42006c2352a02211c061800b001a2242564c0db2e4a2a3a13ac7152932112406a82dd04ea09c477e802d026e51ba3f5c3e10fd52ade1fe824f06a12abe3c486950f692a5623885072d812a164028dac95070544aff4a6d819e076c0e04a5d84125b32524c2472e5528de1ed87fe946329548ef80d31df9288ec5d8efc942f150cadb4a0b825e4714b2249f3844a1a7cbc049ed88fe15624e3c13b230e08b438b946f08963bf406897ca80331b6c1e685ef0032469a4cbc0a711de226ca34848c932b188cbad8724925f076c0eb808491e31b7c44d88ef014e4752476c2e12dcd22b621081230059125624a8412913b049c014821290e31dd445648098daa521452b45478eea151a403c80927ed0e5e0178035072d1f5e35194308f0f11dc2a9465b8b9a196c8f745f5805e00d424386d70a3e12ea25fc97524fe49da1eac81328bd09b62af826d156e265c2f992bf2c56128c82f426d84da0f548ed8a9487ab0f5499f8a7287ab1c043fb8b030f7a192436d8487097e23b447488ef24ba25144c089750cfe272c9528a3728620f544f944bf8db612fc2f789ca8abf204c2e6945e8a8f00cc01883bf2fbd0f56130825f14ba50ac50d4281b1ea1f5a136c281159209b4577880d04da2bbc140936515910a064e3826d15de0a042f5921d14d90a061ea8af504da2bbc1408a6d0dde17ec2af8a850a8e21bc8c598ef14462baa2a3c28114da271c1368aef005e00c493d87ff02ce0ee40d6428187aa2bd41368aef05022bac2a386011509151e01780350a3a63bc925848c85030f5457a826d15de151c438892d131e0a041dc8a4915ca295c557855f150a2becc0c455f84da1804577454784da2bbc017803511de12342948ae50dc6201c97e4281938e09b4577802f006600c40d68167141627b414091a7113a23c4975919315090a061368aef04c2097c10f8281142d0f5613686c315dd0e5e294848c84db0e5c4f686dd138e0f34017803304da1f244c0889b051e097c50b8261043e260c439803107aa5cb40d643d58a8e271a136c39713da271c1e686dd005e00cc136821f04c20a3c44d89810f9a55141ea426d8eea28c43b88aeb072e27b44e383cd0dba09b4542831b146a2abc3b7878715ea49dc4c588250f9a151e2f683d58bde30345644397925e0f545648397006600c42a38a310eea0efc188833d115625fcaa5969d0db62b9433c8a6c8a8f5f241cb43d5938e47c410f8397006600c42f697c914621dd418888ac872f09b4542802f142e0e5c53686db0a8e2b242f491e111d223bc4c0937d28461d643ba8aeb2fde28c41c983d5043d151e2a38d0515e9151e1cb8a6d0db609b45428a170e1247c410f82630abd0e5e2a38aeb072e510457a4397872e2b9436a86f304da2a1450b87090fbe1c7c24b91f10da2087c12e855f87c2428c2af4547872e2b942a3839704da2a0c38f86f3132a125c2fa94911da92a0e1cb8ae51a0a151e564909315921dc436a826d150a5ff44c089232a8261821cbc3972aee2bd21cbc26d150a0e5c5648fab15d663bc4c58825138e17b4a148bab14610e5e50b8995102a151c0ef89c715060e5c5754a83860e1d4c01a8031150628c41eb9897080a194c1a68f6c95071dec1e58a67043e2a0c1e886532215303699f8a6c925f47c410f44bf805e00d4b7b4397860e00ec351820d0ea6303475083970f7509b685a8a6d0db6312c1368ae5006a00bc019849d23b62b242f490bf130223bc44d84bf0d820a3c4f6892f2c22087c50b89c12ace2bd285fd0b514da17a436d8c4b0f9942d61368ae50a72124c2fb92b0a12717b44e34c4b84da2b9484989ed125e428c10f426d989609b485a4c4b938e4e8c53686d5005e00d42f787cd130223bc246852923b62b22136d3a30772428c10f826d138e0f2c518831b255e1bb462550b5a12627b2851c3c5138d424e1e689c6a103050c58395f32429005e00b931ca0f3005c8f6466b802e19aa328c0170ca1417e00b92c89f9f005c9304c73802e31ca6e6c0171b993dae00b98b89a33005c68c4cd1802e33427b2c01728312f5600b8bd48eab005c3aa4f49802e626a77fc0172891076600b81d89dfb005ca5a4c79802e31e277dc0172c6d3bd600b97b69ddf005cba44ee7802e5c5a76dc0172dc93b5600b970a9d83005cabd431f802e0c7a750c01726793a7600b932a9d07005c96a466d802e19b2737c0172a9938a600b92c49c4f005c9d84e25802e4c5a6fac017265d303600b8c0c9be7005c98c43b5802e0ed26f6c017253d37ae00b92869bbf005c90c4ddb802e4822016c0170059021600b80849b43005c8fa4d93846a09048494d1d979e2fd41e28b1699b3005cbe94b0b802e11f49744b07828604aa582c4f30c2214c48cc964496030f2c9ff4afd894a336201cc46900712b9e06f98e295bf038c9e54ad981c662aa566c033264912a628f84a895971b74c6544118d961042561c7751b4114ee249853a95771dc49c4411b827e046a55ac45b31b52ac6165979e955308ccb3e4aa18f265a9254dc6f91a392a5e2f996d2951f036cc484a8785f608841694a83860e0f44b124a7f8f825bf253dc2692dad29e63de973894eb1efcc264a718eea4692535c6c72f3929963bd962294c3) (ReplayFast.packedGroup 6 0x398ab25c15d2781332e1eb8ccb100a0fac76a85d900fe055c3c9950f287a13eab1bc6ed233538f60cc819d1c7958b618c8354ac4b3a0c1aa56238346396aaf9c1a31cd5425684a884e8cdf5b2433781ef0edd503637c940ca15761c4016505da0ba42ac1998f46a5b732a42948ccc86530ca401652378d8e5cba8dbd7012c2d41c63d6872c9ea7051c0a68f5283d7055c39685d9010611e49ed965f03d646da793c7ad1e4d0ae613f82b914dd3ee6adb8f5ba46e544a79ecf3d1f723d6c19990709e7b3ee4198832f1e792f9e36a86d917cd438636a9563203f1dd433e4fb9a0d23d4c19a90e09e4f120496d4ed19da2588a787d5f31e1e050c7934f9f808a01047dc4f979f2e3e7a7d1d06b203d3e5e0a0814d1f2e1c8c7d1400589660012768c0e91da1588e76880ed01ca398aa09d50f0cba197ca6f86c528253e7e0a0814d1f3d585e3c984faab6b482498c85d8ab471e4cab3958581de0244ac254918b06042cc6c53dbab425642007d6510f22543c0074f11828e3c421b1c1412f7e072a007d2390b3d00161b18005001d41ae121823b048208e48355061811248cca48887905c256d2007c035106220f4259962d001e4f6a002c83d0009407e80f82398462568c11c501f847a09148305007a00e1c8c80f54b393924cdca595601809609240424e4dac8a527472652918c32188486951eda3da4a42afec2452ad1575e07595d6abeb16ec04255f38292051c09f8f84abd7118c20c52e9808e4ba2af1c04b01090dee085837a86b3082c1c78358abbb57748b6846122a15776235845d22b93b8606d80e71dc13b4676880e301d639e2768ce5b01ce402a710ce211da2036c72d49e38f1a278a788c14d02823c42aedc04701de0212aebc0dd1e095746ae8976721a15746310861d21955736127825506a9388607180dd1c411cb624085d88e571cb4359872aab97187c86752718daa1dc493855878e2e5cc2943c7212b0e4a1c62455c3809a11bc04255b7828e072a502c1411409387606f80e51c3956be15f8a6eab5b4ea42b85585a87a035aabdc393102d55a623695d69d770aec15f8ebaaa9b03ec2ac50818216420242bc011300104860a48857024154c63729888aa534d7418095a6aa1b098c25c4009828e544caed88550012235420b55018bb215cca71c95728ff51fcb4654b588e61644a4cc1570bb1425642d95e0956f0e3c55b508f89e25694a948ab4a117039c4118831266e20f4b22851d01550a6e14d96f48473423c11c8243046a425211cd08f211608e4857508f846e0914120908ea12f425c11a90b0a0cf0cc419a9066a923072c99c80c2a91b0914ba0443b8afe539428a843aa90b08f4ae188af1162216c44095dd025551be6488cc507c2309287ec13f2bfa57821d9c3b3005942b685690f30e4643f245cd1e5033622e2a35c50b0a52148469a5469a4de50daa2bd1872c124ea401596c2a6db062c0c78e2ea3cb4db48f2400d857a0032a24c183030238fa51fc4f7147d50ee22e84ef147d452ea1d914b1d6a12b4752514b895e12c48a5543ba28a3aac2599168a83344ac27984ef1e05505e11e824120c5297e52f8e7ea7ff1054246441d883a00b29f6c7710b4a29629eec4210cb94f2e30387050db60f0c130917f0f9a1d7c53a89809fcf17547f353b1a7ba00b29c4c41300594dd61a192129a33414c0d38e6c8ffb1ff468c53658f2e534a2cbc15f01fe165a9abc26926ad4d663408576a6af1bb43685353af26166a9a7c261320136be36e8dae923716ec2b74017808e005a48cc5f1123624644698867082e003c0b7533d83d2084a99ac46931a14cbe27895a52a5210da995c4d101f611dc0ac8fa72ba20834042532581f611dcb2b532188fe635a488c14f12211d1e080874708fe154a3b5c7bd0ed54c7625084a31df946eec0c91bb31dd4c6603f97fa9fcf175c713937e9faf3f9c78f83331fad4c5e04081271da9256e12f852912b54bf62fc92fd0d8e178a90cc529243105960eb8164a5d303cc04252d5838a18aa964c0f101e6100a962c049256f012c1b452b1aafa070c0de80f101094abe33f9436a53f012c1268084a04704ec27d4e618342066c7994e358366100229ec5410a7a0212689cd131cc2408c0d08f2a9a27344c0cb8e34a52354348b5528798e2147c62b52618a5214745bc524b831e3ada921cb8f16ce147c5ba52198a3e2fb27afce971ebe0654816520980fa020c18651f58f164c6a7fec03d28d6344201ec03d19d214846724ff59fc63fd43918ffca3df0354ad351ed8c32185c8b251d5838a18928e6c70f2b2d4726294948ca34b0ef453350df83ae076c83c506f83b60fea7abd06f21be0ccc7ab4d139a263d5a8ccc3e114e144ee25084a30059242e9ea86810eb6242a1d3c26307c20e9a2ffc3b90bfd19ae250866a92f7189c4bd87cc8aef1dfc92e88cb28b619942bb879ea2530f1c5ee51078892104a0b9c32902e60ec283acf5f066641d271acf2b033638d2880c25f12b5406e80d898ea1d70204a0b50bf8dae14a4c2f50b588ca1062851d2b714ad424e34984f484eb08b413a4ed5b07615b21a4c34904253a8613596aa98971e643cb91fe82db022c0c7816c981b095412882a696070424ad74a05940a585a57dc02f01ca4b8257ac1d3266a2c1a2aac6070aa9251e3248433128d0e8e1df83a295df))) (q (ReplayFast.packedGroup 6 0x1b6447656238daa61824e4c03f13912b9e11a8ae6abe70e1cc7054978466525a803c09b200d549609f952486b30f5c1ac4f9584663e529e4c70f30f10d261288348a4531aac106449b89365fe290fc6d72e7923de02088f69d0b09f4742517b828a620a19dc77506753ee613497b29ee31b5cc4041d9902a07624f8c0e313e13c1637b922895bf35e428f8d4e8533216c4ab4095812a0a62100c20115be58742ef4adf84020fa439082010b7a16ec782804715be4f243ca876f0646373256fc2011e0a487c1f5917b15be3c6695d963a95bf3df478c81991da23ae47dc95b71fea21e40db8adf09623dc290fc72101ea54e48044f0584020fa4af942018bbe08040d9962308050806b1192bb04025f8420142018bba1b1c2df82010aca485c70ec34f0cbd0806b1185dd0d9e1b1c95d91b902ea387478282ab0b7e076c929804d0ca2080477d4f05a7ee5b4cbc883de9c3b1c842a7921f1c3a4214b2d904702763c1290fd0cf21b2487cb2d5623ac460264023962b20bd5b5e07a93b4ac470fc4af9d35124a53d862cf847308a108e611c8f60a29b0004ade4f71a2d63dc4a978fbe9e8b45347a290c295cb023c5724fa5857a39ca782cfa51e0953de30f9876a7cf415c0ce8eb6a54306cc9404299853247f2937d16b29ee436a90fce7f03463d3289dc369253e24e282dcc0b05c231da815cf712bbe3efa337c66f05a9401e167921e9fa349b4937870c8d331a648ff46558caa074a7b7d3652b3d3cc636286c905a93ca677e97509e3b3c7407580e921993c7680880ed20853c560a3811c9d67401c80b42f797261b54af942f385ee0bcc04241859e523dbc7598f31030a3c72759ceb303263c527b7cf2920b6065c7e84f299ede3ca47598f5c9edf416c81581811fd537ae3c187e32542162a0d3d6d71bd6069a725c0c71c6538e6127959127ce4e0a717d13b0bc5258e71c89631c5e392c0d18f149c5f06440c68e2e9e5b3dbcb118f2caca71e0c53341ef809607bc20e4f6f9ede06540cc8ea886533a0c1ef832706510836106951cac1f03fcb075549aa921ca2af9cb9516622e4c5ab89f5168951261988b3ca83348ac1b653df82e656740934fd59faa414c75a81831ff1154e23e8552a4ab03fc31d93b4a3b3120492a512ba832476489550519a2a0ef46664f3581c203b477241bba98a06ea71ece3d20a257cc79a5085a10a5dca0f5c1eb29fd4dc623e93de9f9b039407390ce9dc30394770407780ee40c278dd6f51e3139669b894491cb23c822a9c0f50aa5388636a86d716dd387670e8e209ca7066c0cb8e3e9c6f38dc78d8e531f9938deb298e53030638dab29d6531e59417623e84de9e733ce482e56fda67a1b42b7bd51d2157081c85556f59d7206547be56f381ba038c71556f1abbe3d32b75d6eb07fd5bbe0ca8e7eadd7623c20156e9a08e451675581951ee1416e0d28eb3031a3f2a7a2c72322890a6637982990da120ee41d84e69e73416c7a2832f1e7138b6c62856509bd258e4b18e39030e06747164e1d81d23872b72c18903163a6a72cc1951cb13e960a0814d1f495b1e7e28f9b0e463efab44d29f06d1003606f800ca0fb00d4019907c834f398c0d39026ab6b3944b44902aa97b060c0c38ea89d7339fc75c87231d555296037806b0bb13df67be8f4ca7bf43ac2ec4f7d9efa1c8c7b852e584824b8a8bdd16921b21c8c8bd52079c4a0f7a830c29d1f8d402623e8558a0034b940b74f059d5641847824f7784a64f9a71cce3929793d1e0c08f709e4b3d340c08fe29e33481c8094eb38332067c0c38f189ceb0b2c1b44e5b88923bf2718ce5b1cea38c40cd8f469cb7402472d81a11e493a661429000801b050c0064e75832a065c73a4e55864607b4a524e519caa394474a81831fd539560c2819f1ca938f671e8f77032a3aca6f5c19f033a3a420f5d53f03d5332e6658deb033a06647184e6b9d3239aa0f5c80503d54db69b6977a83d72004390950f2d8e07ac0b185d9230611e4362865683d71c849ef96e5100207ac1fd97012b694f7e40083f727be5b9e0d896e0a7bf53e49ef9509236d5b960f587fb2dd60f7a7a5cab106d1394e0c081951ca537ae73d81951e9510766f5841d27110ece1d7817307655b5e820911703363aa2b68c1791df94db603d91b686d756449f3836aa3cb09ac6e64fd183163f42857ce8306a541ae64685291925416e82e83350662416a7d1c31d06a93d867d1906b20b608fc8574e3992c63c740c18e38917322e48f2936d2eca3c520f5d50f03d53a66b748e99032a3d82b63c7ad29bd5426041950883d707ac390862f10021584a6f95a09ca306740c38e50ac97592c3b756c58dda5b42b25c3452c955aae12b92e89cab066c72a56899cce063c7e8567d968a2e4c1df8b56acc72e945ae83bf1695588e73181a320813dbe71b819d1edd07ae40081ea9997403cb118f24868f05741a341ebaa1e07ac40287211996537cad0847929f2611c2ec41eb900a1c8437683f506060bd4a8794df233650c40f59616a8435a5c05c502f8d8e5082788c6c52f7538ce7198f11205e38bc0d38f3092bf1dcc4af988c9c6738cc0cd8197033e38e2719d6f303320674719502f834a5bbc7334f119cbe5bbc7944e6ba05e3cd40d08e6a9e1f3c44787565b8e42490c930852116c5595e2398454854b0a5415256538312) (q (ReplayFast.packedGroup 6 0x63fe890902d033a3a5ac7dcdcd06fe082444858f9970218245ba572fa37205d42b693172b3e484c90b807923be5cbc7e558f7820e5722c7ac5750ed563c63ba979cb1d75fd43f158e7a67252725e1d8cb07960f345e156a9ad5259f6b3e83cd078a2f4ab3ecc0907823452828d67d20a2638eb3e83c50796324a90ccbe1243230121c2c69507093a661e28e989f9744dc1fd4e5f9cbe06447e558e186fe081444858db833a40c2b54cb932d522c6ac6cc3fb0e7e0ffa81bc3fb206e1002c6bc77f1b2d63561578d4eb19b2d141e48b1ab19730245c983c719995a9e3c696a6b1730c1c408840085ef0bdc5c758b7877e3a62c55c77531370c4425c58978ffe53a405f4f85828a3e12c48cb210b4a2c627c2c1511f093ffe01a80331ffd3e860a681411f41403e869861d20213ac686b90d10c2e403a756ceb11d5a185c733573d8a7e5cf2c37c3e124b5615ec2b85e2aba32d7c5a683bb16453cce5ad8ba107862c7a75ad65b1e65346668c819b033e3ad281bc38b102d40ce8199036978b2f145eb83c7192d5256ae8949530de402ac46c6d50db22c8ac44cdaf163162165d48a3d1649620e24b849d0a9d62061de8cfeb0f3567c2b65877af8e32741e28ce2b0df186c806585fa83e2d245d083bf16b527be4f79820b09b03eca6258478646520ac1dc681043d60963c684faa26308b41b442d7a67a0b5a81ac6c92d8539967538e650c3e3ab2819d0330c2e183c81a5033a262184c81955fd82a257f27c6c1431f1960063ee8816afff16bc2d38da8aff70dfc1fd57f9b16a09ec0f88350aaeb5f1c5a751e588ee11c4209420384060d428b8c7e325ea1c143838c58a26f0e241c3808497770f345dd513387860f2459e4a078ef655d43d045498a92281a81bd0372266187489b516fa57636e28b3c5eb1a85414ebfc9052a0ab12748f29054a0931b6cadf4a07940e459c30b861922bd281e824904f0c2a41022a4d801140d15162a485450109459e8b3862122dd414e82991710c2e45e2503d7ff140e412abfcd7f92ff5600630786130c2240fabffc61d0c3e458201dc1f500755fee82b861d22e95fe6307861320995f7e5c98b67168a2d5c5ca8b312f971b6c4fa563381ea61ea951c7332f95415637392a29c3b1b1c365875097d32fa4bcf8cf2817b02f42b28e1c817b15c43298354812f52ec05e8fa7012e144a7e9cf7b1d6e065482b4fa588065dcc0b1838f01091c4e8c1813b0e2646da7a1cffb1d6e06247bd40b38166107232ad63301d21952799d26116d53c7e6a780a718153b3637190549caf395c7998e6903123f4a765cd5d0a3a361a70fcecb05760afc70f4ecb9f4a388a75fcebf05760afc7654ebf9d9a0af47ec4ebb9d763d0c15e8ebe9caf395c78f81831c75395e0ca81811cad5f5e37596c2afa7138c39986d0aee35dc466657cb8e7a1b42bdfd76f24715eee36e979caf6f1c14adf57b3890211f43a7579f8dba0c44bcec26109715e4e3878516af0f03a40718e7caf035e0480780e51ccd5e0607480e31cf53cae79182bb1e555dce240847d0ea5417623c905caecf04ec110c22106d15d961c38402ad634af4b585763808e0134288575b845600b2bacd2c51be55d4689c90390c3244ba511ca2306d95d2e2f69428ae931b6c2f4851d12f55d0620a935aae7f1c440669450ae7b150c04257398dca5e1ab96c2bf31995c968d487ea9187230c63a5625a1be4d8aa31c16709714eb638286df04c204e4a3192bd0ebe4eb2974cd1107c231c224dcd2307c2320a100c49b04024ba41f793d69d133a247aa52e98bf2126a964c13b30f94aeeb928adf0a4234e28a2d72d22893a6636a89c08937080496485bf0b760fb41f392bb1d32538406992e91c4a093c8dc85630ac2126c760962507bd4b2610083ef07ce5ce496480470b7616fc71380d7013202742f2573984020fb4bab572f9cea5deab96c6191ef6065475b5309a6125cb4823861322d55cb6308861f20ad5af636a96bd2dbd4aee100847d0e42541c95d820108fa1c842fb950684730ccc831420184721204100816103b64a7c1f48a52ae4b14a456f50a1a1420aec15f8edea38b47145475413a1623e6c87e8f4c9e4f3da475181891fe1297e52f8f4c840308e410087210b7a5c943ea88170ac2543c7939412ae4b08e4390972529de100ab92d6ef0f2a04ec2cf8d2102f2112c82f571b9db6167ab77c13b03794db60b184029feb17948c98f6d8946035a7a2c40908b610e2744c1951d113bd6b778f4c9dc317942518ef48473080411c92ef0ac21c842a7849b201201a48c9817920bd08e609d82012e3616f49b696c704723b8457597e10bc93b86b1d81c0847308042b18f7d027e041c2b9895710ba214408f832b10b621842df85bb2a02010401885611d723c6c0c48ff503663b8411c8f6d1e894db610085bd0e421f5440b83eb07e25944bae950f26d945768a8915d0e46431ab8ec1891fe95c6e2fb8200a2db52ecb5081c284730fa411c4f6da2da208a752cea5032a3db2b8bc0b92c53025c2f2535190ee21e442d93312c5204b20e5c141039545b6b3d846722d948ce08595bc9d334d44288483b907648ca461cdbf1a2a33344618db09cc7398c74c900aae173bf41b6570381ba0732b7ac77124e529160758a449ed73daca764cd199a2464a50bc70f142d5b4e0a0812e91db) (ReplayFast.packedGroup 6 0x1be417f83912b7e2704c7c8b31274612749b892b2a5d3474cace8bc2a46f38b4842471f8e3e0bfca528ec0a4330ee4c549050a36f0d7c1694f1baf62414238fc2ff102e0b6c19490711cea0bfc9d182db20e20ca438f91b90ac2464c2b1817927464dc4b8c849d102e0b6ca52950924ce396ca6f8f1b25d236e278dc81732223c6a72dc7970e2a1dbc72d850e8e3f0bfc9b8881707220ca42d096d92d32646c38f86d50ee251dc8ab898112fe23bc46591a925762b7c3bd87a30f3e0dcc33f840329da0bd46a38d7124ea48628d4d1690ac65ba27f9d2bb1d1641047f981831d5145e63c187811b1d25761f0972512b9258e4b187d5117145769c9901285e70354179513b8df251ca111c2232a4d44163c1870524ee55bc4c5875d2f5d0bce38e82f328a139be2138e6ea1cb3a6cc6d9122a11b54ec83ac7eb235261ba7e9c42127610bfea2082fe9ebf41d48724ebbb1fe158c3d84e759fa64f9c2b191789cc33dd43ea87b18f623d7a72ad78523520e9a71dcef5202525268c998f88f63398473481971c751c7ec7c9699078a0daa17fc5d305fd0dae681991d1a2d0bfe19482ff0f5a120488294e11c4a1ec41ff8ec1100e550c1ef42ff85fe441419494e107161e3438f836b10220c24585893886d74414194836b037e39548e98ab11291395617f832906d606fc06a910507161e3438f94e101e61e341c588070ba21ed4712960107de52ec9c194cd245622e417b436b85fe0ca41c5878d06d61c7ea70807f1d750dae3c6838b220a0ca4a708a2d06d60e2ca3281790f1a17443b78e251dfa38e49ee436b8f1a0fbc3da42ff87160bfc194908c85ff1e3417f88110f690c1604c830485ff1e34882832929c2201c760817502f20c148ef82ff145a0ffcb7589e3240e0f7c2398479053e0bd49d882f7005654b438f8e550bb64212182c0f3036e39d406b42ffa20a0fbc19494e102f23b043c6880723be28b4a3282ff100e41443c68a2d07de0b7c2e8907127461dbc7138efd05ee58ac7af85e72d325b6436a913a85ff0fbca32807b05fe0c1417b8e4b06d6158432e513b95362b7cb5e5105865244143d687b1080544161c59104a21b597c32e51058652423419484030f4a0feca7088071d8205e4aa1876f07be3bf4b158fcf8ac2568256fcffd15be27049434a23a9c2288a75dc1572f823f3a175c2eb1d76065470f508da9c23a3a7e7c157146213ec22497449d7336446dc95351a2231c4664878514cd0ca619483f729fe05847e7872d06520b6c1fb94e707e61d4c1f494a51d824fdc838908d2326177cc8b856331f23ae4b6c508d82c21cb4a73875305b65294a8481b303623d248ae5071a7465314b8b4fcf87160ca27bece1d20e26422747c78d26391ea601f94b286530ca4a738e8f102211f407f81610f523a3c19494e7102211f407f81612afa0e340424e8f865211f49d195189b830afc161908c92731c3cbb18d4b1f6a1d52194c16112721cb419494f908f213d26a5c6c70d961d2a49cc32903b605844088939036606c47be881102c21d4ca9483090ca23704c124939865220440ed81612afa41e42e887548653352c49c848102c21cb40ed907106521ea60d8913a8653352c49c848102c21cb40ed87a920e255f4527808504a6076c403957d07fa17943b784a309423f7c91b83289a9707ac5678ec103d63444ab3944129f211e4239950903d6543c6d68d9103b635cc2198d4b036246da6a5ce8f0bca0fc46a54e8f971e607c93d8db71a9217941e28fdf221a44142578e8e927324e47e781b32b2e1b148dc85610cad3f3e8c98939927205ec49c81b103663f3cc9094f908e6648c9fb839122562dd46b28d7919ee35cc6bb877f2fea0f143b886d52ade444c2c18fb6b247304c40b59218ba224e40d881db02c24b141b49907010a57bc1129656b2375a64c7c98d50bde34ec3048d2e927324e4c8d981f102d647e3048cf71382315ac8ec60919ed646e49c87a5323355f498ec5e5263a1dba49cc93929f211e42f286c70cad645ec7d905128625aa27e7c3ed07e23f3c0d981b112724576a7c8473225635946b996c724de160c8ae56d99b7236443048d72abdf05e40ba8dcd0ac24ec27e7d57d2db23f3caf756d987e24bf2af7c3f107da0ee40ed95ef036a24e4a5a912b1af233dc6b98d770daa27042f296d918ad57beabe81c30bbe158c2f2809d09420da408a95ef01ad64566f69388b0af17e4c2b5913950e0212c88d5a106194dde8938f6321ce3edc9bb971d848a43f27bec48122753ae67be971d1d713f7e36386cb092e3f7a807d2c52e153ac6758860f201d643e11b824121215bceb7980db1da564361839802ac0b11d4b02929eb21709441b451ed841a570a834c08100f2155a823d06923da411a834d1ed20991a9e35386a50109364e11d82411b26564483455238212548ac84c6c70d961d3aaf7c22700590b5eac882d6a1af4ea491195eea01f403c86b4e55813e1b4472a802cb20f0c8cab856418e1e590223dc47b253d388e07280df1c4564161b4878d253e1ee2a91c3312a45640e15d82352789510e36a9442b2033c4428d58cd8d921b343a75047a0ae1854823572382125a44b91557395ca55cca4e58cba3ca540a5e1d8cb17866332c7cd8f917295cbeb9785deaf6362a41bf97b0b1f7205c89256ad87165ab2b97d8fb2e5d)))) (q (q (ReplayFast.packedGroup 6 0x1dc433e89811246647cb0482292f424c0c2109034980b4ee46a749498cfe4bbc6a748c38d2a4902355c7890d2a4844abd87b2854b0e2c3c682a529a64142152d54311864b1415280bd0d5636dc6888cc906221dd46dc95351b221e343dc867f097e35ccc1a8c050dba09846d684b88d574b1405e86ab1b2a49046d88dbf0cfe12fc6bb983501aa0f7c8ef8a870d5238fa355d2c50f1a02f43558d17199e36cc188901f0dee3a3c9d1876f0f72059c0bc8efd0cfe5154250851925664aea355c9490cfe4b1435486ab1c661dd465d8cc7097e32bcc1a80d507be477c71fce27010a076c81b4e338daa4b143c6867d1302248c386984f05be1464bea84551d1e1dbc0bc923b308e3f4c77e4949817a4902461d543258a0a9405e8eb91186252468b8c77199e098c3ba82ff1b5b059c74749499d7244ec92092c50f1a19fc35486ab09f604cc042889d1a06324c10f901f21c212fc4c0851919ee24ecc16964c913b45e436a89c118c631bc61389ff0c921dd43b589812ade1604a1c47cf98f2464a337c5192fa9178e221974489bb36e46888c712ca63322194d6212e8a08ac2248c7885ff1b544e097d109710a963c480bd071645620d3c4492a6502f60d380bd03d655dc5c741a7834e1b0c05e41a7834e5b8405e41a785fe529476080bd03d60bfc16d8391065255dc9d190712a1e36446db8d1126e23524a6f877128860f142f787cf130225fc4bc8983113624ec35d8873054a069c71984dd0ac2301432e826128f9069e0b381170aca158c0d69109095e069a26ecfcf1c650a96a878dad1b6e34441e287710f7a1dfc0b384dd07ae0a94ac18fcf1ee91376a9f83de854b19241eb8cc9062225841d485810d7a098c3348c71042a0eda05ec66f19f202f417f82a512920e445c98b95065213748c9927b16ea2d9c382904889bb0ee49748f1b2d510a9626e82ff072202f45c98771172a229c33783290b4205ec5ab82a50bc62c6cb5486dd1b5e1f24598897f060250222f1cb57172a482cbd88b3120a2299c5a242a585fe0e4405e817b16ae2e4c5ca832907720a9458d83df0dba36bc9b28b31171a1bfcadf889d31f10a961dc82ff072202f40bd8b5702f205d4a5284dd172a229c33783290dce0c1c1eb92fd168a560c1528a671c922cc226ec2ff05b64f8ca6240bd817a19bc17f82db294a0ca42f184dd060e615c93d80bf1172158cada8e51076a59f472f45e3817a0bfc93d84dd20c20b6c8c9987b0cde0ca41f78e5902ba158c3968d4b0bc5332e324973689bb0bfc33780bd065249ec16d919330f613724b1c771279a51da453c77b31ad13760de85e502ae3df205ec66f19f205ec05e82ff05b6229cb508963065248dc05e82ff05b6229cb5089630cde0ca484298c50aca05748a585d91a9e33a46a68be12ee636bc1808c48817b0bfc16d88a72d42258c19480bd1c661594337815d0e5a13d205ec2ff05b6229cb5089630cde52941f583ef07be02f437284dd2dfe417486b86e502ea05e424b97d3083a0c740f48354817b229c1ef83ef07d619bc05e8565069e4d7a05ec2ff114e258c1ef866f02f246e476a85d902ae0b6cc3d94a511921c4437098710e9e3a0c05e48c986324d94bc68368914f19bc18386e712c60bfc16d8329114e2324a62953909bb63142b2815d1efa1372464c6e71c663c440ae97b30bb1229e1dc83d7114e258cac19538914f560c337830704fa258c0b3872105fe0b6c1c88329298a332c74f8e3f1b7e345cc6a8d4f199e1dc4bc086db062212e413183e505da229c4644e3f85fe0e443bd89630cde529482a8e3f1a2a33a41b58cf70ee21b6c9aa4e3fab06258c19482ff05b6531433794a520aa05e40ba8e9f072216841f08e3f2d323dd271fc6e70ee238fc8c68c491c9342ac7dc4e3f8ef625fc465879f0cfe5bda4b1c2ff05b64db4b5089630ac60ca471f967d00ed38fe2fb936d07be0bfc16d96a112c6158c2b085e70cde0ca42ed967d05b652941c88e751c7e36fc68b8d4f181651dc130898111365be416f8fa49c7f0cacb3e839105b652942d0877b276a34546748bd306d61dc4a3b80a70e1e3ed44bf8e3f0bb2232c0ab879f0f465c7472453b5a4ce3e941f0830118ea2ecc624935f04c207d400c536d85fe19bc4b18329060e4bf6bb9936d0bb1258e17f85630ac219bca84896325fa176ca33931d8dc213d49af872f2df94bf64b182ff0cde0b6ca5283290bee0c1c37394c51e225ecc7e54963854a0f7c17f83eb0cde0ca40bc85db12c548669b2821e92c7158437084f526be1cb4397820902ae1b440e08369059e09ea44ecb59296a5f02152c5610cde176c152471f86225432152c4f526be1cbc152466f8e3e304c1e985a105fe0e4438f866f172a304c1dc8b8f0df21dec5ab83d912c62d140b3877314ce252459887e3113a26324b1c77b07b20f6c5a28b1b0ee60c44533826107522cc445e889d91961e7c33f86812f291f4ec4b83db2d4119be33782ff0e3e0b6ca84832925fa17e4c2b85e307b60f643e98fdf12c615940ae889d0cbd19be38f866f27ed38f637498668cdf0bfc16d871f23125a8430093b502ea52942fc83291826460477d83d907de1f4c36786cb2b064c5c7ba857119963cb42ec96d90e46055c71e977b0ca619ba38fc2ff294a3b0438f82ff102e0ca45ab92190e3e2e3c5c986d5172a) (q (ReplayFast.packedGroup 6 0x60120d6c71106020bfa00ac015074236cc6cb83c5034e261c2188ccf035a1eec4c0893b0c9225147d68d7918161c044ba97eb129106b600a83a11b6631dc38182630862333c18c898707221dc432483c50f82069c05e837f0dc23eb43dd8c0b1302260c36e8873124a12145078d790e1e4ee48c986d131aa3c7c0b38179035a62d408b8354941f5cdc6024431930e0e443b880151b2e0e846d983c50f82069c188843118ee1eec1808945141e35e23ddc7bb0721283e38086e10e2226044bf893b0aee20ac33f821525de13d43a782d3084a609a4a2cae312ed10c61c88d97078a10c43ddd18d27c6353a218c7c1078a1c0c3b8864912fe25e42bb86bb0cfe5e9497781671a9e464cb9b8d7887434d943cb8015034e2b8c34990932d165a549b084212b22081c3e793a885ff2044b21401585fe069c1d080152e9e10c41e283912e9e1dc405e87c9130225e48c587bb0c921bfc97a83c527461b8418c837f1f5a4b144bb89450c1234ecbf58bf892ef0c0406a97d5150e477cb9e4945a746226c3e08bed1a5e09848d3892503ea121432f98c906a91eee4c1887312f2462c6c792771ae2035498a8c032e322d648c991b90a7247fc0b385e71a8e15bc0538117035900560d382ff07425d3c00a84318db610c436d86dd0f764f8c69d47bba7c62f84c179835042a34bc3b5c6090cdf10cc9bd4431a7c6351a00ac1a7078a0bfc1d083912e9e1b843b887c912f2462c1808015062232ec93b876b195d005617f81a7078a0e841c888a72e9e1dc43e4897912fe26043e080bd0f76363c37f945b0c920c04370893b078a4ee469d85ef002a2fe413097eb132e19bc6b240158c922ab45558aa70e221f0498a982f26ae60d40688215044e12142508d65005a19a44a28431020a099c13280148f770f141c887710f9225e48c58981127625fc3e080bd24ee1eec37f945b25ea15dc2ba85810cfe5eac27a821523fe60bc88747bb86021b846b8876b81aa60d4bc58a87044e62fcb65845316b113b6a319192885f53b433f84ed0f410e8617f81a7017a0cde408838b15e24b1486f87ba85ff0f143e081a7066e45e44c383910ee20bfc195876b1426318c5078c6f0c921bfc4bb93eb0f92260444d93a3085e312418a8317074224942458489103221fc7d68bb300325be411d81fc92ef1b7436d8bb3175631223b5d179078a27043838daf07c2098cbc286db0fca262c4bc88bb28ee25dc2f38167237246c46978be11a76351cb8284be85ff0e443b89179078a0bfc1888a670ed610bc6314987834e02f461d4337878a069c05e96ad0722229c3b8833707c2318c9b282ff062210bc3b5c6db27c63122217c7c912f2462c93b8c572326059c25c825d04c24b345d9433787221dc41e28faf06224d9417fc3c5184e270453386db2746328a152c79729060d6c3dc42298d0249c20d3c2a50722229c0d38d9715ba2b8468b8dbf1b721f043b886d5078a1f244c0897f1276248c46582291b661a0437b97292dda5c7c2bb86650e4a0bce3cf823502a20c4421795a88453069c6df8d17078a0a946dc82f305fe0cdc9b28dbf07221dc436a87c9130235e437d871712461e5c8c39303045207449d482692fae353a17fc2f3034e36fc68b82a507221dc44538817017a0cdc17f9365199d0cde571827485ff36e436a8d97274645bc2a78e1931ea4592179c1a71b7e345c1e282a507221dc46dc86d5102e31dc37e826326ca0bfc0b3919324f63a2c6bc8adf31aa353c70c932c834f0a941c888a7102e069c19b8db71a2254d43b883c50dfe1dac4e0956f18e25b645ac971905e60dfc4c3476ba7c6510a19bc1a7054a0e4445383371a06345410f8e3309bb1b543b886f90cfa55bc4c0897f1276232c26e4337834e0a941c883371b2a36c47198681097e35dc9d191931a9a059c36b840d18ea2d64b8c84290a322554b6e984e881b0f84bf283a6866f1be40d382a50722229c40b87710daa0f144e0956f0f9226044bf893b1246232c206876b159e2a9c5558d8f0d025c7cb9496ed12aa613c3cf823702a2117c19b4acf878a1dc436a87c912fe232c4c0893b0df255bc30484dd1ae20dfc5ac9719130f11c49d1889daa0e5464201476b98de318c26ec68112aa15ec3cf440d854a0e441e288a7034e13743b886d50f9225fc465898112761be4ab78d8f19761924340971f0ed643844aa879f06ee10347ce44dd854a0e440d384dd078a1dc436a87c912fe1be4453956f0f7e205c304889d05e74e8c8dc849d23262d64b8c8987009a43ac23895193196485c17983df00ed22766578d7106224d6226ec3c50daa270437c97751139069e1528391034e36446db8d11078a36b49b28acf09ba09d4bfa97a12fee56fa6d6cd91159e5b6413a936509b9069e1528391034e34546d68e33acfa3eb48284dad8f2e1b543b88a510df2229cadf867d06d625fc38a849d2326232ca6981750652324c33f90e10f4214641b985131eca5bea0d3c2a50722069c6d6936520a136b69b28adb114e02f4666877314ce31d4a76918704ea19fc9d496991a3e13b61b994072261069e152881707220f143b8867d13021b544e086f92b7e4d940d38aad18c632eca7682752f4219fc6b283df17f2438470684ed3085069e3cb8dad0e2a5cc49d19193093a05e4194876f1cb63bf434b81a69b5b1b5437c95bf0f2e) (ReplayFast.packedGroup 6 0x137462e81df29c20f142f992bf2746373424286cf0d9634d411382d50bde51b417a898130862fca56dc3c50daa27046be8c590ee219f44c089790d76077ca7092810be64afc0b38dcd090a1b3c365822714fe0b5417a8bee95a7157c00a441188220052567c22d29992ab610892d695570f145538faf294e1dd46154aa7878a1b5493689c113ff262c41289fe950b19fcad04a798a1633f43049277131e262c47788250daa17cc95f93a3090a33bc2f7851f2dbe61048274a7599be321c528c3bd12b9285698092b8942732e4bd38c608823077c3cb92bf0be65384208822b1b99283e1ff92070805261e6c694a718bd02f61e583c5191d005600a9567250a0054abb80150d860bdc4c38b81002a02f45c78b8d16ea283c32f8b930daa1bec1c8877130461a0449b925d127620944a989710f921c9c569971e941f2e3c5c986d5171a2dd437d8b57138626fc40083910ee2608c34093d5126e497449d85ab0b5220944a989712d3a1c9c3928d1b2e3d261ea87801485ef0bdc361801485ef00543c982f692935db48ff93c885ef0bdc967801485ef4a1417b47038dd61c0a462c81b11891aae325855b12c10bde17b953f0029197e400945e85ef0054a20839120a25c04a8793a305ee33246668ca3198e17bc78295672f350bdea8793a32ace53fc8c196e10d96059c2ee85e705ee31c463a8c49250e3c1463742f78ee60bdc6888db71a9235cc6658a8485ef0bdc68a8ce91ffa0cde782821e85ef0c44bd288bf257a24ec4c2969d1b2a35dcc118db0802b0bdc8ee801519f20bda00ac2f7074a00545ab8b4505ee2e545c08783017a201c8c486010bf22c6cc7c85690ada0eec4ae93a92b3e2cc48c3865e85ef0cdcc0482f6866f00545ab894916362e4c5ca83371b5e2cc219bc6ab002a2e4c4a48b1b0dba5aa44e28b95017a0cdc4bb839131f25edc5ba46ab802a252458d8b5717262e545c78daf16621b7413096a905ee2e043c180bd141e63e4c758987131e059c93d86aa941f0bdc18c801517262e545c087831ed62e343b784dd0f1a0e424c3cb81172a63e48828b748d572dd45ca8b8f0df22e4c3df8b672486153c53c89471c322e34355881692933eb417b494587c2395217bc01517262d1417b894925d2474c58d86dd0eea2e545c08783232625124a4c2f724f600545ca8b8117262d14c7182f70eea1e0c5b391930db62516c7c935516e90bde0bd8167002a2e4c5a2877516ae638c18882f72f762c6a17bc01517262d145ab98e3128a0bdc4a486bf166125265ca965317010bde00a8b93171e1b5417b494582f600545c98b670db6059c5a2877516ae638c1888175128a5e7458d4945802a2e4c5b386db05ee5f7cb08982f044e0daa17bc015172a2e045c98b4531c61dd43c18b8f05ee1be4c1a98f92add229e93a88ef13025b7a381c4272d851a9637096c286e35b8c1b8436b89461284c74802c802b4a1400a41d1a23e3edc2be9124834f1b5c0e84015834e345c00a80bd0c0217e42b4836b082a33dc2fc88071d9a46241c88d1117a65f9c36c898f11de4f8c674803d090e029c25d4357a822159c1ab41a7834e33e400a43a186024b448c3822d152a0b4a16bc3db29d1069e00a83a105ae462460582611b721b643008d790df6365c2fc80bd0ad24ea41c887c1074a069c6d98649304624dc8c793e3090e353a0d3cdb915c615b48c3879720b61dbc0d38f172456153c8b78f1f263239e216bc01523120e94bed8015231217e405e856d0c020e841c883a52b3e0b5c1f08703114e197e9eb85f90d4a0e9432f48a798e231bc6318c570f771a0425f4703afea02f42b493a9230e1e5c6388bb3142a318c62b81a724ee153cbcc8c49250e263c0538dd72fd50b5e00a82d7074b17e471e42d7802a02f41d08391114e0b5c1d246a58d8e177232fd18923420fac1b482212b22466a1d2c5f9017a15b4acf93f70dd246248d083eb06d25644b6442d78f2e0b5a1d0c80700290b5e30085f92fea15b43b7926b245648c41878323131601ac1d28e2e83d3127450b91b9232627cc3cb83290d3a44dc042813302ca28c42b39106834f49ec2fb941b2da21dba00ac1e9034e00541dc967d06025cfc838920a802b07a400a8d15034e02f468b8a5118760e443b8974f043e1bfc1d0897706d507a616b8015034e02f40f48fad2cf907a668a8c3b03d21dc41c842d7802a34540d380bd20a2324c3ba81e99a2e30e43838d1514a230ec1c882d7043e1b841d0836b27461c3c8c9849d237233a40ba8179142e1b448c6898112761ae401681e90cb2197c35286a70ace44dc09981648d73108420984f5085219fc4aa43a19a061e0cab786db27c633a216bcd171a061e0c68a8a510f2e0b5cab7836b23261a4c19442d78db661fc6744015834e00546ca83a105ae10bc6d88adb1f5a302413089770c9236fc6ca96991aee4bd425f898f0cfe29d49778d4c885f1e5c11697ce85af02f40d380151b2a0e846df8c3b072210bc6d8871106021ae433f86e125de5a2c3a78d4d0a3240946bb80d5306a2a1c16b46b995b612fc4bb8d76885f33343b98dbf1b2a1e0c56d80bd04ea461cb4c8d772752092ca47842e874336fc71983a088631c2c3cb869d0a3611c4b4a43a198ea0f843c19785131622ec4c782630d725dc41d3816726ca464c93d8db11aee353425f8a750cfe))) (q (ReplayFast.packedGroup 6 0x2ece71c93192a0e4f74b558512973f1a840d8958b125e0ff412b824f26ed12464038490941f1e345074239847242c2507d2c509f624bc0998a0e943b1aa4ad084790f71124624e84910e1e2044183990d2c4a2276023804d2f2512468f8849123264e8c1c592c50f1a2b04306881d8f6a4c9c9e78e25141e22740ed8a1c8d43449481886170c32447c88d8563309a01da248cac123260e2c962878d092205e4c1a94831dfa108491495a109f61eb4a0344918e2a1e24b9884910de605e40ba849d0e2a486c1358dcd18f211249d884cd0a1d12463c486a10e2a05e424e860d0ede0c8c63c84492a66396a171cfe505c606740c38e4e85c73f240c88e5c83ef3a047a79014812f1c3ca5d938b012d04d60158452811b097c37b8649130225fc44d89250d565c1c09a828d30160234248855d03ee207208cc275141a2bda052cac3130621cc4c0893b0eea1be40d581a9014a04645cf82bb05c6259c3418822973f49ccb5e86830d0a546a57fc7710eea330257bc7972e8a5884224975a95e71bec340973495bf2f2c56f8ce095c70f2c1e68bc095c323d441292a495bf1dc45c84adda54a50bc5ef4adba91251dca368be4867f028c0ca833f05552b4e67183c718392b1665b83c717e92b0600a826d1582077cbf98ec0958305ec1364aab99860f1c5ff4aa799c21dd46e94a9d84ea087a53fd0852b063f52146c6d905c2097c146426d802a1fdc13645538aa60daa3b3c3e1131e262c4779845117612f43b3818f24b529e613183e1295528c66e98dcb0d02374250ec1b3298a565c42085110d9a360c1554a19877a0f045e446a188861a84ba24a1598f217922f7c443226e17ba2f1c69d0bc51eee3b8879e84eb1e5c13a46658dee1a04b948665042a10a46ac426d802a476c13645ef819e034c3cb8449088628c479482250109175e5538aab062232fa13ad58704e916de13482f9305e5b6c10a882b1b9509b600a85b704d9175640781df28be0e2c9b185d70baa5d622dbc5f303be2054275d4e109d5148e125925f28ed13ae32086430b96173c2a68df3226e54f2208c77b2f090b7610385ee84db00546828015082209b416e8da51b5634345608ac51ade367ca0683c509d6157c6d444eb8c921ef436a87710d021df433e9271130225fc49d892311965ca433287252e3e1e7c11a842d0a4613ac0a8882f124a224c1318265042d0b761368411002a16dc6ce8d0b1b46157c6d3868105b917be13596c903e50b763248da31ada4e8c6a186d70a3e613c4a797ef05ba31aa2dbc26d082200542af85b71a0e33d410f8d09281a1b543b886810caa28749d18ce68b6f16dc6cc850b0c921dc46b493a31a7e5cdc16e8c668b6f17bc2db465592f2462c97a8981124624ec3c0866509de613a2f7c3c50daa27049d1865505ba31a42f78c468cab0b7462a45b7878a1b544e082dd18c909b6208826d0b6e372c6c68dd10e022b4c6e98681304649744a98dd127465c246b145b7802a104413685b70abe349428587711b0e371432493a31aba5cdc16e8c848b6f16dc680821f0abe34a43b89823126e20949d18a1d19e516de2af85b7078a0bcc9408167257e121432a82dd83be538495f928102ea0dac36586cf12be089c16e83f505a9195636a87bd0caa260433e875d0ee2586c644465592765c4cc118263191117be2f7851f1e0916de1e286d5281a37243bf87710f9226044bf897911961aec0ef892315ee4a042f992bf02ce3734a2e848514fe19fca8f8c1085e71b54a0687bd1b022a8c54f8d8b0f0a1dc434092710f9226044bf893b1246232c2bb97290cca1c94179971e8aa70824961426d8822005413685531a4636146e184330c9218243828aff24ee4dec4c78215250217cc9d181792c5637346ad8efd1d425fac60a455384da104400a855f0aa633fc10f87bb1a4d154e00a841104da50342af85b7142a195216ec5f3257e4e8c6e686410c861b3c36582270aa60b7250ac4330c1249dc25f898f0d0223e4254933f1abd1956a0685b70c12371cbf3898b1176263c32a9281257e059c2428a7f1f5a303a32ac6092fce263c491878319aa0ef45338c7d15e617cc95f93a31b9a1b3c3658d55044e28522dbcd891afe16dc32a97e7131a232c50c837306fe5c7c3b98cb68cab192434087830f7e16042bd8655196e0dfc50cca9d250217cc95f93a31b9a121436786cb1a6e1b5c4af8c5f07c2098c98f495f844e0b5418282dc8cab0c444af45b78d022a743c194930cca0f8492e8c5f12a617cc95f93a31b9a1b3c3658d37044e1b5c16a82df2dd9115e9778cf084db2b4c208801504da115c67d850b24ee1dc44c58825143a2e7a22bc21f08ae12fc34081df14f1115e10f878319fa13741e680bd1f5a3472136c0150f060f14136850b0ee216dc382860924ee56fc4c6898b0dba1b6c465882528ee179cb158457152610cc8ad911107de0fc41f590c5207a43b450c865495274e8c6a845b7878a35ec32486ff15261efc94085f3257e4e8c0bc962b1b9a12146998efd0db646344e0898118b6249411382611d422fc2136c3c5002a1e0ca0686d515b6182493b95bf2ade263c4c6898b04da1d6c49d8909104a5b7c2f385ef2c56115c56e8433097e54dc2c2915b0b1a4444342868307de05141f890c50b6e03a481e4adda67e354a56dc3c50daa27043c18adb0c92) (q (ReplayFast.packedGroup 6 0x342ca11898112fe24ec46581e90f3e19fc57b844883d3508c4c0893b093a22742d081e908931ae410f440d9a12369c6a097cb18d10ce624e889d259a09ac50a816724ca60d4183870f0f06181419c8a31081a112461790750fd61d7429d44498b4a18143c1870f0ee20f1429d93f1239e4bd43118c290a3258f2206c6050f06326c60f87710e0e14ec3f143398c0a1e0c24e889d259a09ac50a825d02ce4994c1a83070dce1c3c19c8773081a14ec3f1934103d21124af7453b8b4a26344c888cb10524a64c2a8622881b1dcc2d286050f0650a49f8897f0c46232c28c974d25310ce645f83cb285225e48c586bb0fc61c1ca058c3e852b046417e8119014a4e8c8f89877306a0a546d58cc51a8a34346368aff0db60c4413184ec852b2b048f89877093a4b348c991d1113a09ac0b38c79052a338c6708cab28461dc43bf85a512fe232c3cf867f084213d214ac25d060e1c3c194877f0b4a1dcc20681f5052a175c18883a9117a230445588cb105214ec19c45d78ee60c1c6798d2b284625fc4c188cb10521e8c29dc79f06e619fc28d851925aa5602206c7730a760c441d488bd119610343cf453b99e634ac8c6897f11961eec206c67f2a390ca66b08dd3154e34a436d989a82334e8c3008ac124ca225c052919302ce05d40bc98350652474408c8cc119863244a37877b0bad0466510877b0232341cc2f894518cd046608c8d43188e62dc67341198df214a429d83bd081a31ac78290e118ca19fc08c453b8df2293468583cb1e0a14ec8704a218a1634246d398b718d10ca6560860d232605e40ba8167102e1e0c30291b90bce288451885a51b7a4dc416d916b20e20ca496d8be110110ca6c2f832919b528c664c8cdf185a0f144a24a218c0a1e0c3068a3d17de295c4c688cb117e16943b992990d0236f4687867f1aaa529457b48bf94ea349a44bc60123e20294c1a871fb0ee2b048c9816702ea05e444b8dab15fe33146d28d0d18da1b5438f4897b0ee225c6958ce3161a37446b18c8b062214a436b86fd2f4a22fc49187250cfe2bdc51848978bda225c5208ce119ba32ac61885a528461b5429486fd22ae260466b89232ab62bda44bc5ed28521dd44bf897911961aec44b83112f4a32245108c850b4a4a648ab867f15ee31fa44bc77514c634946798d290a524a64782853b8cfe2bdc10f443f8daa225a052d3a3158210fc29d80a4941f0e2c507453b900e2fb4525853b15572b8c5554bed8c0a127450b919302ea53144088a4b17c214ea50ccbb31432326a5f0ceb70336068482b958b1ef52ece1e383bd07962f6a525c811093a227450b870f0dce0c1cc86936b21be3684201495b8dba0c44c7840a5887e0294403881d958218348c9816702f65a0c1ef88e3103a292c37c8be712b62f046618c9128de4d3a525cbfb18ce368c6d78d0692b72f9c5258bff1556350c4ad8c6a949717b41e5877515ba260444d8a4b0622270425c82611761292e5e88ce7301630da40ec81d1496617c66d85ed0651292e5f38a57131e226c44b8bc9195230bc64d83c13015225e52b898b104a17b44049545177520763028783147a2fbc52b88971039238e5ac971908e22eca40ec3df103a28645338e97176e029c628481d99e22f6cc068c40814b201c21f8ac1232605ecc1a80a5103a330c65f8c911d32309240ed19302f6059c3c18605103a30bc8468c9a903b181430685ed0652507c1e28a57191a41ac4c7899111de248c41494370c4e1bb433f819b27fe195a194c7831012325c4a28c2a814b10fc560919302f660d45f080a51a16350c6d18c6b157e0ef437c83e1234a098c3bc93970fca0ca44a792ae814b10fc560860d232605ec5f0983502ce17b41e58775285226044bc88ef12461aec17586f90daa02944718311281e12e46238a0d0d821e341c58529286e614425e867f05be028c40e9241206e3c44b0781b32b2d238e37c860d232605ec673943730a219fc16f903703b606ccbf0924120123c44acb42eb98ce503c68340a58bda50a44bc86bb1302248c4778775079660d40b386d5014a0c44a0784b9188e1b042949437096e0b9633f82b7882a5682052c6d50df217b4a148981124624ec3ba83cb306a05e40ba817b02ce09f43df84e919ce30dc5238a4b149a50dcc28867f04860b943c6838b15ee087c32492f10d060adc15d89252f561bb4914951d091210d49209825040e0a8c47188db2c9606dcb6688a905d602925f0d8351582464c0bd81670f06181451e8bef14ae263c4c88923105247445f683bd17c12fb6560919302ce05ecc1a8a3d23a21e0c3028bed17df348c641831120e92fb6560919302ce05ecc1a8a3d0c0a1e0c52b898f1322248c4148bed14ce2f4c6284beda32605ec5f0ccf117a714a4a1b8623173f19fc569c5a1248128f630287830bda0f2c3ba9429214625e48c586bb0fc61af4383940b187912465698a3d07962f2a21fc4911582201c9429349087e14ee403928507be4e8c408870f093a464c29d853f1f6a47340d993a48a77464c0ba849d113a285c4088da1173e46e221fc807250a0f7c560860d087e035438e8b592e3201342388bb30a76477cc894bb3aa32541c81b443f95824e8c1c592c5100e4a141ef860d232605e4a4183231dfa05e40ba838b258a201c24e8421322a5b0c21f86c5176640dc0d995192b2d) (ReplayFast.packedGroup 6 0x69c95c91e125d619fc2d086c50d9a0b7c0518bdb0f661ee41f582ac854b025c56091bd007602d4302878319fe294462f82a5035a3612152c60514ae263c4c8892310524e8c69b85eb17a502d62f6877521465d2c3c1860512f2462c3f1870725ea49dc05a937922e22a2c57890df1f5102d605a96b718b500ee04b8ac1007636ac6b791bd1a1a61dc15b8d9f0c921c041528da528661dd46a292a52e6e260463697eb067e3002152c7010a42438433f82a525de351215bcac70f120adc6d288110b010ade04b8d6f054a4e8c6a242a58df61484870867f1586260447785ed0daa619497584152b42300201dc097158200ec6c682a5056e372ca198d63071b0e3492c42b790222c3433442a5812e00ec6c691bd1a562b046e882a5056e4e8c6b142b79b96180c3e085eb12da496436b894711ea19fc13088eb183a0adcc3242a5812e46f401d93a31b1a2b046e885210df634ac3e098770c1a358c2a785eb090e1b5c15283df183a380c13091cb24e90a965608d2b054a5e8464542a58dae36342f585210df61f0413187890d2a568420a93a92ec219ec70a8561054900ee7d5803a871b19fc7d4433f860e20443889642811b5d04c32403d9582087c27693a319e500ee01d8ac1237a61dc01e860d011a54d427693a31ab9023630187750bda1bec2908a59173e438201ec03b0eea2b042f691bd30ee1e2401e808d182e2e444c088ef27f2207201ec097007646f49fc87891582180c3ba85ed30ee18342a7803d011a3b2c6ae97a1190a385cb9b408d8c061dd437d852114b21c7c870403d8f121dd42f6860d1a4a33cc01e86fb0daa2b0c52c97492d7a43844c0897f0b420b7c33f88ef034e22ac3dc91e10d8a1b341b9833e8077025c8de803b11c606b4408878d07160e349e78a0e807700ec8de80971a020c4454f8aa30eea2b042f687bd30ee1e6c3068d870daa5a744c0897912461aec4a48d81281a1e142ba83df17ee098404683a918c2059c93d8e8b1a724aec0539851132e256c7484575ad3a25fc45583110eea09f42ba85f7146515d6b4e898112461b5454f8aa30bda183469c92bb217e61444bd86830d0a07240e3857505664f124a4c097158218346c391bd1a025a744c0889b0bda61dc4a483df17ee09849fc8d392576153c053980d2df2265c7488c6112b70b7ca5d95a69293025c6c391bd1a025a744bc86bb30ee2524907927b02ce284a4a4c097158218346c391bd1a025a744c188290bda1b5401d98770f364aec4bd86230392071c2d197a10aeb5a744bc86bb1302248c36a8311153e2a8c54d8a130e520cee91e833a807746f404b8d0130ee15d46c393a31a724a944c0897911361aec4a48bf704c200ec8d34949954a3a3c0b38a13262a06cc57848e390222a94334c7890b031c2c5ea4575a37a025c6808311153e2a8c3ba8ac10bda1ef4c3b860d0daa5a744c0897f12f2260c477893b12461aec41493a31a724aec3c78bf711c63604a0687852e0e42fc39485750b021a0c342862b0cd207240e3990314e24f123c7c261014e62ac3c784bc91c7340447181672f42284a471caa51d1d2306382852117ce606439286270b4219fc0e287b9278638da44bc98111de4baa40ecc1725d6357238fc67f0b4248fa35cc5ed0a451a8646585efa9da19fc94c44ed95c225b2194c5a522ad025eab38601012d04663df870704be4a4a052c77b0ee24da204bc0a502320ca42768ac1093a4a1438f889d012e1a845e08cc3192236bc4bb8c24812f025c24e8a17113a4f249c585ef12911a8640e849d250a0f7c555860d23a2464c0b388970ee6230435086b9014e350cbcf8ce68d73025c35c8e948d4307148c9849d142e22748dc86170c421a8488c853f0e923f2a460c8e3062209841d488c1257a21cc4c281ab15ba029c6a148e399ce342c0538b00912f127444e928512ee103240ec49d113a4a145fe8bd10ef646944bb8bb08e3f046419484ed27462072276ccc51b561dd460086dd15564a14686831104c213b2194c601065110fe0e393be86530ca408c80a51582181494283df0e3e10fc2d28897143222f61e28bba912f1274560860d31f64474387889d012e225a21fd28519be28ec64c8bc7087e36bc285897718591c7e94283df093a2b04302860d176663ec387889d012e1c7c2d2911d112f54247da892f1d751c7e5d983df0c0a025c74b878327462ecc8c981670e3e029c6af895b19dd1c7e5f28bd918321b6c188877509721af4ab743298232029419445d79d561f547544329a74618041944449a3f244a2194d285093a2b0424883df232647440b3968308921c3c44e8a17065232746718adf19c22f2c65582611302260c2d280a7113621cc74996f903563ed489b944e86532b04248928507be46e424e84490c1a464cb418167065216943b986b90bae2fa46b145d7814e175a35cce9b1d2654242b0931c8baf1c3c942849d183a2f7436d83110972097413186d117720c048f743299a52306c130832888934a14560860d11c61c7a19cd59106d107a629480a722ca3e9c757411982320bf40f4429581aa4c520f4c295023202949d1983515821274932919323a222740b392cd04ba09ac50a833903d2330c648946f15fe28e20f4d19302ce10343bd877303d20c441de91a518d6311c36d84b883d31dcc3bd919302f205d424e889d19ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18143df850b28d6357c70c912f072e276c9cc422d958218146c481ef1b0a08b433f9279158234dc2f591f1056f2fd456286e1056e196432b8d7f03ea105497a88f1131d0ade37090930cb24ea4ac885c0845b07bc6c287730c0a1e0c94c896923164bd43f18d7f0c8a0c0413941ef8b4a1dcc3028a57131a232c94c867f25de34dc0b4c5eb1a1d02d601d803d012e2b0405a81690bd60ada0b4cdd302d261dc6c68d2b158207bc33f822d056f4f8c6b1422d8c06169428e80cb0c46307449688f9127625b46e5870b0b6e1e5c64586750e12612a0f7c3110c0616943b9929912e225ac4b9893b117620a44ba86231b9614743858d63241a49ec12e971082d32b040b485e70bd662bc6b141699582363430185a523e205ec60e80cb24f6358a065c51d25f24baa05ac097158200f46c686030076374c2d2860d102e3744290928527c661dc6b1854f0bd61b5c8b49165223626542b08a8507bd00f601d8097158217b43ba803d0f06181485193f12e9625fc4bc88ab1196462c93b92f50fc61f9c38380b5019607bc2d292990f461894311867f06ea0ddc0e4846b045a151c0b48067120e1a3a116c21f29da629a0f7ca991afa317418089f329da08b4bd0869d05a60f7c49780cd1f95032e3ba974b12fe232c05a85ed0732032c2d292990f46188c1ba83e308d6231c46f868e82d32a2450440cb98ba05ecb4d832706d61b8495a40b58a1635ec2f78c5a807b025c560974b12fe260c41489790d76232c48488ab1302228401d80b5250a032c30187210eea17b43de82b70efe169494c87a326861894311867f06e60dd41bb81c503921464235803d06221aac0b493e318a60c0438881ef07f505a618883cb2f4a05a40b3927b14f905a62a3882310b60c441e587750e12098cbd2816902d6060440c8b0710e20c4c2c581e5261e10cc99782c6807b33cc01e86e5092e17dcac784e2856f5d2c4c1882912f21aec4c088f911de0f2c6948311056e5e941d48c8904ba1af41809721262635840609398856f059c93d8d610db66072065c3cb0eea17b46808d8b0b4a51dc4bf88cb01964a620f7c51b07bd032e1e585ed28ee19fc4c1882912f21aec4c0889b11de0c449d18d3903de318418087110dc25a2c32b874f03ea105428c8871019612320f7c2b304c65e940b385e5094607bcc8482df060e5be45fb41ef8a3247cc8f1862a835b63341f7874a816b1dd404b8ac10076183440b974b12fe232c94281ad0c0602d428585a525324d0c33f92ef1ab902d604b8ac1007617b43ba83cb2e962604491897f130620a494280b50c1a205c0d681ef0c0622ac2a386fb0daa1484b118a59306625ecb5e846d2ffe2c240e281c905be090c9e293a1080107beba589790c0625fc45585470622260c41486bb079617b438497a502ce07bc28585a524f63b2c31141ef8c065d2c4c188291302248c1e587750bda1b54290962314b260cc4bd96bd08da5ffc58481c9067506b62f68775016a5d2c4bf8983105225e435d88cb079618346c58d870b4a4a64179867f2746153c95d879729da446c8b2862b1426592c7a340b59a52349468085a5266500ee04b8ac10c1a46f401d80b5035a4e5455f8d0b056e20441c6939714a231ac3c6838b03dd0e364088abf0cd10ade1de8311012e35b43828ab9157a2b0430693951b460a9415b93971b3a4b4c4c789911276248c414838d0bd64e8c6a1438d8a42188c31385a10392071c920867f12ce2554c30872b046a10b436c93c4856f1c1418883bd054a5adc63542a587c25ac4c2c41ad816a00ec8de8097158217b4ba589791306462c35d8829035a181c38292f50fc61de4152940f056e20441c68c6528be2bc42d091d4871b20449b9870b00962f5215bc097158200ecba5897f115646f405a82a50a8e25e435d940f231606b41e589831052260449182b705d7181c97a87050bda18346cc8ab30daa1484b11981912f65af423681c50392071c16f8243206e4e849e242b7812e2b0401d91bd016a06b4b5b974b12f2260c41486bb0bda0bacc0c85a111850a9604b8ac12e9625e48c581ad0c0e4bd410f838b054a4de468342a5ae9625e48c587050c0e1f8c3bc89831052260449185ed2c46606433f85a10f7106b6560974b12f21aec67a8a81281e31543c6838b2d6e06b46b4881103df2bc486f87b4835b33d4560974b12f21aeca078c551302248c9d1878d150234b4a1b867f308e48ec3fc836b2cae57bc2f240b5812e2b048de803b016a0a9415b81ef26f24e8c56086050f06294405a838d035a31421c6c811071a0c0419f92f6871b0e3463e41ef958207bc22b8dc309da4e8c6ad44ed8a3a409222bcac10c0a1e0c15b8a512d6e320a0f7cac10c0a1e0c15b8a5114ae14844c788f91276248c1cb81ef27461c146aa8c5108661f1441584ff0d6a0854060893d0e5107be5608a57131622ec4c7892311f214843028783056e29441de83110e0a1e243b7845724f6059c0ba817907521adc360986109f219fc21481ef0cf5115eb5b8c50872f295c4c88829131e248c47c88ef0e0a18142f58397286e296c25493992572467c9758467008a090c06f85a727890ade56082b71a464de410f838d09d90ade560860514ae14844c7899110520adc10f84bf204a19fc22b42b795820adc276d3a319e10ade3c4892311de17ac36b9437233e) (q (ReplayFast.packedGroup 6 0x3194081d1b32f4902d6a208018807b2b046b685ed079651046b594771302248c6b595772a1e35a46b38681217e4e8c696403b8032025c01d803d28824a14a8780b51582180c30695771b86142c21985a527c6153c6ad851d15fa595c8a740b583d61c8456080b50ee616949ea8afd27c6355205acac10a421c84301860d1a4e371c1de84332746153c6af9119229e49641ef93a9150900f604b8ac1003200ec942974b12fe260c41488cb1212260449d897907961dd430195772882543c01e850b0efe16949a187a315260dcc219882b1326162a01ed50f124617b4301860d0df61b54290962314b21ca4c19897b0b46169c12181c9007a087c9d197010a9e354c63d8e172fdd00f616f893b11f210cc415803d09fe010c10a884701820af441882d3143500f649d88f9086620ac27c84ff091e584a01dc019012e00ec56092852aee543ca208cff1b0a35fc6c487c106221bdc34087730aee254c9d190bf1a6d00ee00c809707962b04ba589790d764a1401d957719f60c44b80975f251a5b8201dcac103d64e8ca20950f0e420f2c2f6860d0a9e00ec2d291571a6214a43c994ff23065c0497f9115225a1dbc1f787190646432415d96cd214900ee36a87212e96260449188ef079617b454c8d3528d635f467e878f217e2fcc33f95a12a3a081c20a8421096e31e4c4f4019812e2b0400c803b195a330c66285ed0c0e00f405a8c91078a148c6608103286632fa081ccc319220f1466285ed14561c8436a96df138226044bc8983184a248c8c588292c465ccc17540b5a4f200f604b8ac1003200ec6568cc50c0e330c2f68ca10db600f465f80b523e232441e289c10a46309419f8cc0816b330c2f68aab02062f0201ec03b0032330c04b8ac1198a32b436d851d0e0a17b45158721007a47c464883c52a8a5af44e0898112f2260c16f8c251246462c41482692db60baa01eccc31556229c5e0403ba746025c00c803b196e338c560803d193632dc65484870a3a17ac3829277204a264466a8829233e169466f937919b61b5c1cb876714f100f66548ce324ee263c47791f125d62f2201dd3a3012e2b042f68019007a02d4301811524ee263c4c5899111de2094414803b194e1dc42918b91078a2ef48f88c8c822b180c6558ce10ee2621a05ac5ed197228945148c9f196a1e0c30294230ee216944bf93f10c461894465852b0a4a071c94c87a3048a57fa01ecfab158200f405a9277131e23bc4c58825132220a401d89230bda180c306854f022a329464683c5101100ee2f686db007504562f691f102f65e3c5f187cd0772507494181730eda230205accab0db600f42438ac10bda1ef405a8811022a47c419f83070dce61dc64e8c3126de1f34131928f19ad04562f68bcb0922040e44b9488816b32ac36d803d090e2b0428e8a410c0617b43068cdd0a9e1bec05a91f130ee5d243e696bd038a26044c182df11de23e4491882923c261944b6955d09fa588c31180a3082a335c21480c10cfe16840818789090636843dc40b597961244453403d958232e464f86050db600f48de8c8f017a55144e089791846462c97a939f196100f62f68cb310120f3405e91f1177d00ee8f0946d0336475a00cc097158200ec01e80191ada4f8c05a40d18c461e7c28c867f27e902d66d58da731de263c49d88f911de1dec38286071a864bac9cc8bff018247c46858a5118d60bd4bd0931505a63674bb48da28033025c01d803d250a02d49f18ac12e9625e48c585ed0032181cc7792f51a1235042068d9b27965e845fe401995825d2c4bc86bb2316260449185ed19ea35ac696940f18aa03446b4801925ea5d3c6b3401995825d2c4bc86bb281e31542f68981124635ac69680d11ad20c0436d877b12fe232c49d88ef07961dd400c867f0f3e18543c78beb305e5e8410a89671acd00666968ac10c1a04545f58261003207d4b4541158e224c54134982f0dce5cfc28d963b0556154423b93da81a350dc2948f050cfe53b46b340b595825d2c4bc86bb0796343418880d1016a49ec0b383a92f4a0974b908c6c816b35bcba58981124602d46d240d195825d2c6b78d0d06222b1c4c0892311de17b46a2851d090e1b6c97584bd096e30040518415035a1b9c0c48c6d262a5844c178fb901a212840fa81e718f200b44388117026e04520c4c3112e9625e435d8981079617b43de82632f4a5c4c0c48d9f10e21a4c0fa8658835b35bc6d28a852c4502d6aa09622807b025c56080b5007a00ec0d681ef27c649dc4c688cb131e24ec47c88ef0e0a18143c1822d0ee6169494c82f30f4619fc678837314a23144a768d55086620ac4c98dea845b1c1430287831a4e22fc6af8a5125d64e641cb8c1901824c5428541ef8f062b0467f8d8906220ef44c381ef1b0a0adc69b86e5092e4c1c0f78d850e220c042d28605045a19fca76874f1afe14648f492f4856f07bc6c2871106021dcc30285eb045a19fca768d7f25ea14ec15b422d83de361418085a50ee6181494c896912e6462c41492f50c4635fc28c976e835b025c56080b5007a00ec11682c724f249dc4c88829131a232c4c788ef0c0a0c4c3b985a5253219fc0bd9245232a1b2436692df0bce188c28c81ac8627357c8f892eb18310b1e306881724f20b1c2d282f31ab6287c8dd42f38bd61552163c60d0a9e49dc4c788f90e0a) (ReplayFast.packedGroup 6 0x12342b085bb02761e6492998991a4210fc76d84512c2259d4203836907d638c43d88d13002202f48284011859a3a3411a82bb05e2229442f888f11a6085c20c801100c604b4028440d815e0adc40585db250a0f7c246856107f6096498e42e3809a103c63c42cd9ce23d040ca9002856f02bc246856109e902f6c3b8607017907de9d180192c765d5a0f8c6e532121382057c01903e2177436385df090606b4057988b07e2289cc0040af83e2177436380af0fba00640f8962b08ad02be00c81f10bba128c241962b035a205c057905e83e300640f8957d18e507c62fc81f10362120c00c81ad081907c60fb87d1096e05e40ba801907ea538409d87991446494c1b481c103e2112ca9041f18ede167c21f81f1059907de25b849102f6123c2418019035a15cc40b83f50f361e2c05782b7091a171c2e487ad1c4a39ac1ba81f7048a04ec0fb8f0f06420b8a25bc5f90922120c0d68817091a1ebc1fd4491890600640d687d5096a205a247c48f045b03dc83840bd817a6204116448f8032123c3c584912c7649ec0db931a89235d5c00c448f890606b4c60448d92ca0062241c5010031115e1f583ca889311d42ce443fa94600b2216c04122f510368fa881687c7010443b887b10b64534418433b81ea0cea1e5c13b0f32288a1e3c61520190bce3ce85b485d70bcc175916308ce44fa1cbc3971e560aec4ab8f88872f3e0c4ab8f22871b581433887f085e711a4179437594322ecc45e433f829e3e12171c2e31f0d0cf63ca971a8677141c0f7433981ae09ec1664313a90e0062179c46308d6451a175c46508da450a171cf13032a39020dcc13b03710b5e8338f3b065e3d42163c621266906b6abb81ac856f567c2b1859a855711a4419428d8c2e1854813422d817a32da0f7c4710aad06b600c8a2f2a1e4bfcab3813b2eba06b4bbd87f1001f003c32b41ada5fe04ec1fb8713252e0da20c4d0952a4905a60ac93c0819741043ea9026812f1c44bc440798bda459a01ed2e110c22c1a01dc6052392295a00cc169003217e456080cb0c1a00ec04b8807231201e46a08bfd2f32153ca35803c8197183401d8019012e01e40658115822a34b42948d688197006406593f6822b1484a3c40cb8c1a025c00c80790a9e17e48c497990076304c0d683f107d60fbc0c485ad0b5e3cb4a4a85692b3e364c9d48f9f019617ac30e8bdf0672398a065c5d720823ef457d88612da500ee00c8cf900762b040f78019100e142c29080cb104e183404b8115231201e48d087fb178e329c1dc8ce122020e5a0f7c01919f22b042d280cb1582183401d8019012e04548c485f900f25e642a7983d035b17e460983f1031240fc732819d22bd0626403860d0bf20fc40d68f2c819700643618019022a477400c85f92312025c560860d02d201e4bcc854f100e00ec065850b28d606246b08c1b007b17ac01e41898df6201c30187830fc6263c477818919de2f642f5927483131e0c37d86030fc62644414898b1176263c4918807077a0c44533839714e62f9453b82610db20ea4c3087292d6a059ca5e867f05d20b9c1f883eb05c618a48229246819700642fc9189012e2b04306816900f25e642a7803b0c0616940c4844903de17ac28e80cb222e457c60b83f11fe6560c79641ef8b4a201c3068d5d0a425ad41f88f2d035a457c753819d207d06b60ae85650e5a4f420c4c7730efe2b042d28097003218340b48079231200ec30187050fc60bcc0c4898f131a2644676889b1276232c41498230f3e087c33f81ac80f317e4403927b02ea4c5c0f7807905b6049c2b641efa4f61bbc2fc85570fa65d4a0d6c60d1ffa2f3467686290c460f1ca76819d051a30ca0c4cac1007600643bf83bd06221dcc2d287050c061f8c4c688cb0f3e19fc45585f92312201c9f1979924d25ad40fa83f1067a045c730416999f20062081c54f223100ee00c86c30032201c5608097007632e465a860519f2169465993e302d2327a01dc0190076201c56080970206179c2f582d71d9a4f8c69c8d3519ca34cc3c187730b4a06b2081c019100e4f8c00c803b1582025c0818115a7ee0062081c1030b4a1dcc3bf860d1016153c8c485f92f320454302818919ca34cc0d6d1a514ae31144c686e928ae232caaf8d308313343c5488a8d19f62f145f891a5014e3a5475483ef07e20fac29585251cf6399c7428241087d04562a78d391b0e2fdc95d803c8207201c3068d3519f246242fc854f28d62fccbcc803d814e3aa201dd1dd0033025c5608019007600f46568cc30bda543c65e9577288232fc66085211e0a4e8c650403d8076006404b8ac1007a543c65b8cd50866180cabb944119b6337c0f585a50d02454ca7e9172807b00ec00c8ac1007a543ca2081030c0655dc28587710b4a4d0c9d18ca48207180c2f686d527da4a146698c992746551465393d9130102d688c8621205900f604b8ac10bda00ec00c950f196255dca208cb3065232d201dc097003200ec01e80b5250a55dca878d0b1b46367418883bd23065c043658c6b274617946a18167090e1b5cb0d40b58032025c01d803d158202d408183cb250a55dc683974b062225e435d97012dc24a34633410387961bec29090e1158625e435d92852a1e04543408d090622460cb8086cb020631a208ad285158625e435d83cb043e0c448c197010d96))) (q (ReplayFast.packedGroup 6 0x2f6245ec3cf282922a636e86db1629229e8998b13077e2c42452cb55077e2d0a057c3af015d227669383c1183121c618084028a5b1dc4bfe897f1196260449186d522ae2aec78296ed2e3e010c11a852d10e1225e3be883290e3054415548338dee5fa2413c1671289208e41b8aa8903b2d741f08b368ff31decc5147e78df21c145bc4313a58a0c4a3eec3bf31551f4e3838a78854b1c1c15247d18b423ac23d8c14129091ebe0a08af48e5712c439547a7830652fa3c7c0a32de51d9e17c973e8ea303a4502474f87ae63823a5c03f21151cee0a895688e6715f447b473190263f9a395c0e716091c8e22c841683b3077c0ec471f9e6229ea0c2ce4b030910ee22f843a8e3317a49e546c98dba4d3a32dc5f30cb51b0611e8b028d6f0cacafe46b5843e2c741e18b9a8d570dfc008469d83d62daa347c82d1116274a1a4c2a306911a0ebb985d88cf748b444883690f2e5dfa33ac37f0dc22244b5283690f2e29722e3c319245a171c1b44669892e1032322cff71f8243e484090d48bdf00d4019907d1ffe188483f45d786ce07ca2e4c7310e75171e3cb972b06a9170618586cd0d9237cc353874b08ee13d22dbc3ef1cb116d6c5a8fa304f516be12082ef246a0de22c5c2b5242916061eb80108aeb216c583453bb21e425a29cc76d2c9514ae07e830c86e30dc41b645259a32439228dc3692b1a08ba137c025003a008c1378efe89ff49ec7e344fba246447c30d911a89db1354ad8433f867e3e847c69018891b091c1b44407848208ec83243b380f601fcadd4397840207aa00cd61700fe5062008c01103b60062057c3b302ee00b200cc0af02be006409d8799070e0bc62cf86510b350bb63bd87a70f4506eeb1d81ba80230bb400893f685db0064057848d05e216e4176435b99da35741f08c4c85e3058c12a813b038203cc328925285db006409d8011091a0bb453f82ed1e320702176c1c1091a02bc00880190ac606f471a84ed290e0f7c0b18387002e1e6413e8e35040202642b085e7008e1dbc1ad857312b2101c7688e3b08ae46a4af588d7119e222c454885b10f20bc4176839700c245140e944ed803212340e080af008e03bc27644e389c64592276c5bb226d115e752903a88a3185487a43138f325c2a0dcc0eb2cf505960dc81650626623c87341a588ae11440c981a51e41115e7f78f63031a448a189ce89204106e681081971ea905967f4902080ef01dc7298e6d03423cda05ec477123502be0578019017a075c0ed813b0f320da48e385bb2c0102f605780190276498c1b48323064a62ec0e0824905960cf411740af80224fdc00c801127220c4c00883fd07be02bc22b81b102ca006405e8179037216ec93192c506d23bf4497824d048e4f7222bd57d015e076c0eb801908ae1e648e397672be9115e00c813b08ad138e391917688af02bc0ed848288a33de47fc818b224502f600c80bd015d0b8e7a690130332436216ec88f114906e62cc859b0ade1db43ca82e30dda0b720b2c019027633e40dc8019091a560c22b804d08e611440b28df288a3123422b8473009a004420183fd125e4a141ef86e713ee138c8dc962b08a1138e37385612b11115e9548018888b428485e909105863b920dcc45706020c2c7fa845706160c0418480190372075c271813b2c02111416644e394a600620dcc1b9003112de8638ee52186423c7f144918d924d9a247c70f10821d4222bc0af03be00440ed927b0bca464c206ce1d2fe2605211cd41304723d32057c40300230044057801907f20fd4184830102761e6427d844d30f9004600c80110f32259492991b90bba58ac690847308a2128c6e68efd04564a9a190c6712ce90ade3b7856930521662158c2412e5905962df816483e31e7419041ed8f3a59220d6c4af2645004605780190022075c0ed82b1035a1cbc39c824d253e11ec6ed97b3280e16620d6c019015e07c4158804b00220adcc4581b3036205d40bc81ad262663340f68cd1067a10320d6c0af03e2006400882b1056e176c0bc8175036206ccc459285035a0fc424792a303da09ec19e8456891f004400c80af056207c415b81b1036606b41f89901239a564432e85612f7e166215bc5e523266424a67896483e3006409d80af0022075c0ed82b10dca00640f8872f049a4a7c6ed97b30b3107c600880af05620fdc0eb81db035a123c93d804b07e200640f887330a8a091cbb380af129a0064a4380af02f23d620f8c6e50e9e07c438582b6891f1b9429c976b08f65ce2241d1930bca3db40e14457992a6404135840d113a5e4c22387ce881b533c2b782b78ac236d2158c01902760ada0d6c01107e2076c0578019035a06cca6296a10126252c3729315081a012c22b824d0562259222bd8cd0a3625f4910870b2e55103600881ad036228420d6c01103b606b4b8b428d9fbe17920d6c019027606b20fbd09921660af477641ad89b20064057828d03ee00440ed81d7035a103422b891b253d115e169982f2975103600c80af0022075c0ed83f7051a07dc15b824d253e1a74166c79909f50ade5088010851b58a4ae941f7815e64242f241ad803200441fb80bdad0a562a05ad029051a02d2008c0112dde0062028c6190c2a3cba008c0190022158c4b240118bb605e40ba8019250a02bc40a880b0e4206b42b981f7056e1d0c768840d04fa) (q (ReplayFast.packedGroup 6 0x10c118807b038a435432089ed219e11a4075882e8767095c12c90b1029a094c831824d21220794021823100fe01ec0fd81fd04fa0cac199947b1e9a39fc90b869f1fc507e6252818702ce095c12c90b1029a094c8318033049a4244021823100f6030406e874b03f202fc37a41f9830e095c12c90b1029a094c831824d2122079413e87b7046257040e68e7f10f20ecc440832b03f11ede12b87638c26436a3a5cee51fc6023c7a683332e451bd673f84b32186159486a861d13f21bd443b90c7266e103c72684e929851a7e0718231014600bc2b290d50c3a1bd4863869f25f611a425889f08deb117c9a3469f8a0e633c34f8787094a59da32cc62121ed18fe30c861721dd178e75b8e6d0c2e3aba2a2c4b12ced030e99b883731a6030a291c089007e038c017874b268d0dd61ba88a68a1f173c2e58df287434c9c9e78df2873b16843dd428b8dba203444f828a865301249cd42298776299a08ac6f70451040e3b8877b2ef9000e001860d15822d9203cc5f30c7d000e69d8b65022a350c03c80113012339c1e280030a8a35141ce95772882543c3e58d3f1a8234f44c086d50dee455c34089230c2a1c92001cb65022a350c008980919ce0f1469d80790006059c8c98d2d06522f7c1eb81031a8a148c18c94831a81040eabb8102865304546a186dd0006059c8c98d2d16ca0044c048ce7078a34ec03c9489130225e4491918b065235146d7852325ea311c6a08acf1a790ca669d95771a7e5104a87832930c1000e5b2801107422d94008980919ce143c5ef8261022a350c1e28d3b00f252244bc80030d7634b41d487050ec645fa287cb65022a350c008980919ce0f1469d807907ae44847f685db0a1e5844abb8c47239e3512287cb6500220f5c08a8d433012339c1e28d3b00f234fcb6f89790d76040cc1a8c47074e0e86a9f8d44873b04546a187711a820e74a1a4115900e35041d08d450ef6143c4058d3f0a8a4b4c4c7892323122f7c5b28a6900220f6408a8ce7285605cc62380af11da19fc21093d0822b2d9400883d90742351469d850f101615148c48bdf0782000c081c115020515165b28d3b0c0e34b400898090006339a287d85d00222d921d0cb6512860042194c3291a810e7653487fd03d634fa194c6811a79000e1cc80030c1a09b45b2400396ca004418c95671a8a29a4a4191930c0235040b38d430ef60f144a28c47306a25dc5ef8015002217b41e6948912f2462c4bf88cb1302248c49d800326ca0e746ae8d610652355a1cec60510120ce697a953480070c6419585ed1a8a34fca4193651a8234f400197e681a727cc96883a10a8a075c1c4887081631edc59d839d16622ca432c83b901622cd419c8b0f07860eec59c8b27100e61cc59b8b2b2f222cbc30285a501a6343a19cc65916523eb459383bf23122ce2069c5e72d6902c60588cf9167102c63db8b3b12622cbc3c180d3131a232c058839d1662196419c8b370b4a1e8c1b9898b104a0ee4594942307860efc5958b0f164e0c1c3a788bf07f606c493d433987722ca4403881107162ce41fe83c3060e2c3a069c7b716760e745988931165e18143c18659077226744cf92770fc64bd459686f51666127450b879713e6178c89b892f010a6364ac083fb14aa477c28783070646034c19c49318cb20ee45949791164e0efc6098b388cb31edc59d839d1662267c32c918b12622cd45028b3731de2cb424e8a1714121814597879924a6259409d919308e6111c0bc9137201d282632c87b716760e745988b29140a2cdc8c598ef165a12744988b35142e1dec35d899f0fc64bd435e8b330f2e27cc2f1808514aa0c3cb888ee0940b24c47d58b34926319648c587b716760e745988a57165e494c4b28429126216f459b4931a3161edc59d839d1662295c597893131de603c596844d166519664a7896912f2281459c87b71676201c59b839d16621dec05885f919f2462459a86e930924f5cb5a986716560faca1b867f0d02195c32c8b332b221e5c5299598940b0e7459880b1271a4e8c59549f7868a567a3dbd4ff0f260e7459880b10d862ce44fb880110062cdc59a950f2ac21b545998b2d0efa1a043db986093ef53fc1ce8b3113ee2cbc2d28801166d27de3618b3929fe0e745988b292f222c9c1df880110062cdc59a96512306543c59686f51666148434090e0873b0e74c4a8b2e873b0e746828b3a873b4ebc59480b10f060e7459a86d50df2476c59686092ade0f0c1df8b0f1f5a2c9a1cec1df275e2ca405888150baa604459b8b2b2ab21b6c3c187c1090e1c14304824b2272386cab7839d131d215e0a19603058622bc42d883710ae2c1a45fc37f0cf5227645f889c93cf550c00849dba14242f24cbc84b151d203636e87c88503203414049938ff22e2c3bf8ba6930f1df426e48a7914e57424bec0e109e2279a4bdc14529ad25ce3b8956a92cf12046a58fb492b71c3c28949598f860dd4453494d82ce1f722a5d8310a964b422a6c27528ad152e2a6854b226d252604c91f2927b183448dc8c7158123debc1894e91e3121c47792c691c7248c46fc6d5309d225e3be8af280071dc437c86d522ae2aecc0786812a6e225cb76971f046a117c392800301da2a0a463d7910021225e3409157112e5bb439280ed27e5230e3f192f50f062e0a460c6d50db62daa45fc3c5079a) (ReplayFast.packedGroup 6 0x218c42e88b710d20de4195801102dd0dee1b984b71f3606cc77290bd0472215c195988a804700bc1b98231096e3e6c0118fe303663b9406d837b1e9a504c41195de86f712dc7cd80410aca622c35b90d48047028c25b8f9b0216059c0f68b0721aa21742b288511e9a297cb46400586e608c404184b71f36430c01190dd08ce0014008832b0f2a3f8c42f819106f643642b193a68f2b00bc25b8f9b028601040d98ee501b657fa002c467005e12dc7cd81430462010400288671fc606cc772879501b6577caff81051e9a0cacac54867896e3e6c08587959f3607b4aef90d50e97158c7a64005896e3e6c0a190d9000a036c77281b30bbd008e03f808301fe4a7c84884b71f36008c08581071fc63d340d9988b1dca42f41958856804712dc7cd807f010603fc94f909104a6418c0f2802f028608c4020812b10c6217444988b7155259a41bc82b31e9a0cacc4581271fc6008c04590bd10360b0c2048ee500ea431a25bc1550f2a12dc86780ff036206d477290db1e9a3f8c084843510be023c85e864f10d621b44298849023a016c0a496190e9642c242fcfe31e9a043c0c68a5f04de436221acf4d08b211f423b847121aa430c863814b081213dc2bd843511ba214408e811f10470cac00847b184a64372327c16f1fc512de3ca8f4d0f620fa4858814903623f8c01881550092076c0da90db27ca3b9479a84f3293a211c459948d21ba193c042928b1bb6120425b90c70af643523d8c1b11fc642e43ca8f4d03161e547a681b11fc604243d890da8ffb3c4481793568f2b62843ca89f707f91e56c5090b1021a1e5486c85632b1643543b78151036a3b9419590bd21620ff41a79063282e0d9c1bc9091115e0b0c41147958362179c2ef41478236404a087c5f30f2a404c08781468c830374c739702821f217c0878f9b0c8243543ca87fd02ae5d9400b485f82ce1e540df47fd8be61e5432147b1836a3b9479a808f09e60316c6380c48f2b17cc0878f9b0e6706c42ef464183be17cc2d086408deb11fc94f4171894a12c40b8464f84a659a483146358f62100a1a2c345108d182e32890c68447159c8614193a87618d4b17410f821e17cc37a410f8c1a043c86781931fc6042c111863121b643542be84692b91088e08782230c790d1699d85b084470d147a6815921b2064c7f1810b021e433c30690db052e39fc07b860b218e11cc32882230c9e15cc3ca87332c751e567f18ee51e6a2b04ab9473388e6488c04885652841088e07b90cf09d213cc77280912c7652ec9db8269044648e457496968c9f042cb40891f1242217c4818849025a018c02d949d0a6218d677284a52c75182e085845d09de160cb40891f1242217c481897d025a3b9402d966f2c750d1686c810f0c7a04fc0c98fe30216063408e8859122e213c433810f219e18340b090db29aa17c414b8ae50ae6160c25284ad1cfe3b94863947b218603dcae1869923d9064e08790cf0326430c0d98ee51e6a0d148ed860b1e9a436c31e943b218e16e49d4460b868a064c861810f0aca18f21a2c1932186043c867860d0c62159c86d90d51e9a15f423498f6832706cc08790cf068a064c231860d1dca3cd447e434583663b9427990da856f068ca3a9686832712942578170821f183431d863521b6435486c81450afa043c861846531be3f8cae480132bda12942598171afc239fa087d0db0c7643542be863521b2043c7a694d51fc620bc73f81a312f5043e3fe840f0252043cc6796710f2a4b62087d0db0c7643542be81450c6a4364094860d1dca043c7f1810b011e01c4c2d885d10ca064c0088869123a42e40b8860b068a0e6427482b704d9043e3fe80ff02b2570c118840f009a18d486c863b21aa436c087988b105e39fc01780db0e6611b486e864f1b0611eca6e809f005a3a0c96081f2905f1344bf047fda1b618ec86a857d028a1834863845f25423b94ae485b109ee004cb1a890c8f9758eca2594ba8e97377c84846f5a026046c37a425984b2437237acfe30216404c17190d921b61bd473f8ad90116400237ad5790c1a404c1718fe32bf2404c06e963b1dc90a5e7e68191011612c4a5680aa828f3f8c08dd0d90ec65f0c08d8f4d2c3a0714200411b838a0b8cbe186f50f961ff432190db02361d2c3d88f9a8237051c08b87cb2f861bd417190d9105e1ec47cd94b70236160c42890c710f20a5c77285072b5920be2b9882e8ffb2d1400a85730ffa3d34417d4b71f36164ca6947fd926a4dd4a2385652a1619723e5d7c305c643640e290d50c3a1f2c7cd90db0c8215f400a897b1e9a4dd48dc82b68f970d74be146f5af860b8c3d886f51f351ede07580dd219e005c77246f5af860cac37a47b186be06dc85e90911dca0b4c16180b08e975f0c37ad2131e9a57847a6947f05c743640cf90b9030e3f8c0ce8e7f038a0b8cb0e90b10dea3b9406e814d00220cac1a7941721b6184c96e46f5b02652ec00881b720c609f419587b11f351a7e084934a89db03ec26887e884df574cc5e950309da1b9c13743b38bee5f8214bc6132e050966252825704b2430c25983b284b3095c252869f04b20a5a34fc19d076758ec73f429784ae58ec73f819d0765096612b82592162094c831807f00f601b42f38885110e2154353869f0aca0a5c7a6469f84ae0964858814d04a6418c019824d2122)))) (q (q (ReplayFast.packedGroup 6 0x15f411c81f10f61002600290d500123f8c03f801b2026485c01e861721b500f60878037af22005200dc37b000a43540a880091fc608c425b988b1f36436c195857d056a0de2002c01b06f60dcc087882f07fa436c01b8f4d0ac6592c86c80050b1e433c3088014806f01fc087882f096e3e6c1bd82310106041c87e809506561e6c0089500801300dc1bd810f007a002480984b71f36050c0858147002a15cc0968865120a06e486a93350b62433c232886c8373002480984b7021e051c00a803d02ce07e400d41478012404c25b803d006e059c00d814721b606e486a81f98b1e0dec1b9823103860ff4c09964b0471051e0049013096e3e6c085807f00f60dec1b982310106051c04a9689274d06e6307861521b2135486741478012404c25b8f9b0216043c1bd8231010653e43cd80959f36050cb234009807a00dc00484d521b21d8c01e803700121344861803509aa0b8c04a8ee501ba4f941bd814d003608c40878015268e15cc23295cf21aa16447cd4009812a3b9406e93e506f6053401e803702ce08c408790cf028e433c25282312b96188486c90d509b2430c231856300123d320a3c0150ae6051c1718f2509b202fc2b1891321aa43042d84147811e291486d409586f605340e2803d006e006c1b9823100f6043ca5d86f3028e433c0fc81b9276e143404a840483f303ac08784cb0992436417190c30c3e00d423189c3268d06e606a801b06f60dcc041944b05a21c5c5298454828f0244263833b2c2201d205fc4d509b2433c0dc90c2807b00dc252816706f639fc01e901322ba053441d403d9cfe022c1bd8231096e3e6c0a1810b0d6d00de0b3801b06f601ec041810f028e4f94772803d2026053405f855104b213a473f915d2c8a436c32088450c26185c86c90d50ac600da05fd01301ba05340b3823100f6020c86781f9051a02fc274949d108e4cdc4188877006200d443382231e990a368098e7f22ba148a05fd0cf2026053404780bf0172009c2278573051a3e6c2c890db21aa411c1a2959a851b03740a6810b2b7a0f8c430951106de42e41519062807b051c77293e502ce006c1bd823100fe01ec041810f096e3e6c0a1810b007a39fca4080b9004e09648678f3503f20a342278573025a2184b3d836f2186418c12991ec851b433c79a837b096e3e6c0a18ee509d25aea12cd54d2b6214143f4403d86f622cc06d802f06f612dc7cd8143046200f40fcc46308d2430c26790d4828f059c00d837b0462043cb1d8a951cfe433c0178fcd028e404c25b8f9b0082050c0858b0710ba2184434967b25c2193c861846921b2158486a41478036043c54a90cf06f608c403f807b00da21c4b1d8167272605340878a951cfe3f3401790cf2cee07344e1887b268e523429390dd0d4e2e3a01bcf4d0212545a00dc037028e3f8c00d9013096e07e473f963b113d07e61bd90c70036404c0a38fe3096e3e6c0a190db032207e486c419181160644a5841f9828e3f8c017837b218e006c80984b71f36042c0fc8861028609640028fcc84b3011411888dd25c107e625b8b071f35006e118837b218e051c7f1828d1cfe4e4c0fc80e3005e011486d825921ba094c83188dd01c600bc0a6934725c2185c42a90d500361d2a12cc37b029a0114118846125c507e61468e7f01c600bc0a3837b029a3f8c01b90c7046201ec041810f21b20964772885f219e154427487a7293a211ca7881f921b909661468e7f01c600bc0a3939306f605347f190c7008a08c486d861325c659dc230825890bf219c99c95a4851b051c03d828c828f00dc863837b10be3e6c0a18885028e3e6cbf081b31cfe3b9486d84f70b06282a442c85f006e431c03d94c51cfe221480988a711bb117c22d90d50ac2430a442ce7f1f36038c442857f21aa158c7a68ef52bbd22161bd8f9b028608c4b69836310c6004445b9666905f0dec1b997c3202500de1bd8373105e00da436c4d12185217e1bd8373105f12dc201403790da00dc0a381bc806f0dec7cd8143218e08c44428ee511ba3f8c85e90db0b0613dc097886310c2224c42488e12c8a00dc55a8e7f2122430c126882f10be25f486748dda18e22147728f9b02160dec583886110925694459c005219d227e0b381c2910b0dec7cd814310da436425290c70366436c7f18583021604bc42e886510d2222c48e8885219e193c73f84ed2cf2430a327cfe30322022c3274885910a5a02436d0c7008a0dec118886d1cfe00bc44f9013096e3e6c0a188b3219e3f3422e92e1114e21847f1810b160d22ce1bd889f202612dc7cd886d1cfe129486384cd2186116c20488a71fc6042c58393bb10b9229e1bd84b71f36050c11881b31dca436c06d89c909ee541244fc86d1cfe1294863837b04620534071889f219e133453090c2913f038c01790c7008a117444288e710e3186486d486d894a431c1bd84d509b2433c861886d10e2404a436d0c708120dec25b8f9b028622144368f350366436ca488fe2910b431c27790da90e30534075886d84622982433d0d905c653da276c10f264a56cc38784ec90bf4374087846b08ce433c86193252c8256ca3cace7f20263bd48ae819b2c3a42e21bdc3872161008e2be90da800b03fc00290711cfd001600284b71f36050c118807f010603fc01190dd04a64a7c848837b1fc6042c04586b78256) (q (ReplayFast.packedGroup 6 0xcd476c821323ee02664eb83bf23e226b204ac0171dd6012c76f80491d920f9c77c8751000901d600b837f1dd501ce71580171dd6012c00f80731d8a4f0c1a6834b1db23bcc14483f3000a0b4c15390a113c101ce00b8eeb00960fa41f98ef3000a0b4c0d090a1133d018e22d845f1e021594783401780920dcc95b4013ab661c3cad84009aa565272002c10f0012404c04a8ee500263e6c0208141000a435400b8e7f005e038c03990cf00c63f8c04c811b21b6185c2be80a9152a0cec03a84d3098a133438890c30da2119416789110b621e54489853b25c102a600290d500263e6c86d857d0012404c30b80171cfe038c08790c70b32117c17b891080c702547728073219e002480980171cfe038c0319331000a43540098f9b0282043c085818309ce129454a90c724925392039c00521aa11a400490130c42005c73f80e300263e6c08790db004715f409a8910802f005c00290d50026008c7cd4017812a3b94b1d801710ca241400290d50012404c0098f9b028201cc7f182c7219e13b426a90c321b2119430e85b080e7005c432890510c2001486a80092026004c7cd81410082046c86d80bf0c2e01942d8406390ba005e00290d50012404c0098f9b0282008c097400580c60024809800510e2433a002c0092026004c7cd80951dca001400b815d02c63d3485881072bc2218c42e885b116e214443b966900e64e7483190b9302639fa031c0131f360254772800500c6433c00b815d02c63d34af080131f363d3408390b1012a3b9407a8009202621744288073217202a402e80e31cfe02aca898fe28157004c9d582388153004c7cd810700121ebc80940638012404c0098f9b02820254772800501d6018c7a6810721b61ebc85881630152255c430885b120621dc0e68ef501de064c30540a980263e6c0318f4d0012404c0758141021e15cc17b81d480c7436c004901300c63f8c2b1811a80c70574004901300263e6c0a080631cfe59dc25785652185018e0098f9b012a3b940049013000a03bcaed865108f2431c86185832c7214549194013812a3b940049013000a436c0548f4d02a602ac3db8017219e18642b190d9002603bcaed865108b211e486390c309de102425685311202234c3914013812a3b9486d81b71fc600240548f4d0156404c0a98005002e433c30c856321b239fc2a284b1052e018c2738013107a15944698417218502ae86a90db0012404c30b810f02760052054c0951dca00248098117015203ac07190cf1cfe02444da8009202600140ab87b6815302a404a8ee5036e3f8c0049013030256da054c0092026025477281b71eb63f8a04ac0c1012a3f8c00480a90c6a3e6a054c0951fc60024809811b0152158c7a680c12bbd02a686d8009202643540a780c1021e185cb81887b267602a423481468153002480980c121aa053c30b970310f64cec43c933110ee4cdc04a8fe30236179c06e810f1bf237dc867894b1cfe022405580a91592591436f825f0e125d8423281478b6215cc00a40c1812a3f8c004901301ba00fc08782e30022436c06090d5029e185c17b8573028e433c4a58e7f1dea1e540cd90b12172159c0e9834f218621f4a0b95e6828f185c0a784690b624cecaca40c1812a3f8c0608f9b21b6002480982e3021e158c77a894b219e186409d82f681830044004901305c602547f180dd021e030485887951296433c0a390d50ac63d340cb90b90682436ca1d86190ede431c2c782f6828f02547f1800920260b8c06090b10f2a252c867810f0269030600490130282004419582e3012a3f8c06e803f021e03042b190d5026a433c4a58e7f033642e41a79417237e579c11141358282188423482f70ae60326ae3812e8183004419581891e9902560048167018206fa03fc141293d002600490da807b0044058401b88ea0c843388134801312dc7cd8005001243540b0801b1fc6042c01e8ee5008e03c400b8651010a433c86384790b06430cb1c88e510ca04c201ec01b096e03040e1401b801243540b08005021e06cc772801b219e13cc01e8f4d0ac643642b281710c22430c00a84630ae616ec395960d1cfe431c02688fe807b06cc772801b219e13cc79a800921aa12dc7cd8005027e041ca1d90c7009a11ccb328e7f2936591200dd0bd03663b9400490d502c212dc7cd800501fe11f432895e3010a431c84882d30b060b0c9298a0c801312dc7cd857d028a001408780091fc6042c038885d10ca21a448281d700fe433c07f801b007a42f40e183e90c1e42e486c839f02da575473f401b803642c203fc57d0c2a4cd200dc4b71f3615f400481d71fc6042c0388865120a0514002810f03b600f4958861503da433c23f90dc801312dc7cd857d0b4206cc772800900ba019400d808102b2057c7a690b10a76255c51f8245282e218486390dd03ce212419086710566259422a84e90191006e00d988b00fe42c4a0b834f07f901fe00d988b021e24d4831823f04664374848804b0b2e433c30a8036801312dc7cd857d001242c40af801b311624d4b0e83dc807b168400a85b106521164042401ba17a06cc77284b71f3615f42d080051e9a041c01c90cf01fe10d404295e30652424416982c31419002625b8f9b028a04bc43188b706f20cac008988b2de10016118837b06e6001486a8151001220bc25b8f9b21b6) (ReplayFast.packedGroup 6 0x2c6417088ed30a219fc97780028d4b1a945c486d50d6f36bc4fa8b190d4f3eb45a146a587c21a544c789231142201c5c3918916321b64170893f11da04d4b7682150cfe2dcca6d8b828d2b1a9493687f90d2a201c5c44695a50a2d5434a86a701611a9634a86a501611a5637c86b706ca230c96994ed0d2a1fe21b2c7bf0c0e1f845b9871d16b25c6406a827508e22e0cc1a91df150e2c6404282390db229b416980a906ca1bbea418b868d6f608494d8607170609d45b946a78daa0f844fa929b16864d945c1466d8df2263c35380b10cda230c303860116e51a9e4c78807170e56ac352c3e1250a2d52336c27516e663bc33645fb8bf62e0c3528923286e000c51b86a7163117ee49185fb29da4abc00146a78db21efc3c086a716e61c74054866c8d4f1b64c3086a58d0219b22fdc6ef0e2e125c2fd86d104e20ca2336c807170d053e2f480a50a521b5c37c8927129e188c31387290e4a11b40a780e9048651c2335d441170a14845c3804b8d86543c5c4804b17051996c3c80728cb3207caec463f85b6152231bc1c3037a03c406b46358a421e043038cea8c67534c59e462f8a3a25b48f3862283d31dc42d281e88b871b5c49181a730765c320f4c603268500f60588637007a18bc61b85c30c6a30e42d28633188251641ec8c3d03d2310cb5a85e71a1e1ffc61941e98b8618d461c803d0c6e18cc6209459187a18bc61b85a50ff62b440f59547175a07a461946378c6a30e43178c370c06181431b46338c7e18d461c85ed0b861dc401e832b0c5e30dc2d2877f140227f43128623038e0724319897f11961e8c94c8245268918ce31a8c390bda170c3b8803d28462e443198c328c7f18d461c85ed0b861dc401e862f186e24ac49488cb104a4a645c8867f0c7d193e2f693fc8c6b183431786348c6f18dc62146418bf20ca231fd431175918deab38c348c672eac5d6462f918e02c22e1cc3f0b8612d461b45c3987e18bc0588011187e510462185c3187218142f68637187a18cc4bc918b25ea4862319d48b0c6518de4ff8a568b87183431a8c3f03be17cc2e189a28c6b09b405846338fae2eb2317c8071881186638e82f52da9182e123990a891b303424682a6833f067c80c90170c2a40722e0d90d08fe59ca145c3c304c20a2a248c49109da1d322cbc6052532523c97a45518f265f3a2a5c92328b915165b88b51162a36bc5b7453d96de1b0c5b8453b82824d340974531af0e40440728e688a4f3acc31f90ac8a470eec4ae45178c6618dc31780788a2b17349d191db0be615a43c3863c8157098c3ee4017802e02aa1d0c0170741143e00b850e8043005c010450d802e271a282c0170a95034e00b80d2815f005c05744ef802e1702276c0170b2d10fe00b843e89cf005c49744d9802e1f3a26ac0173229134e00b8e6e899f005c4bb44cb802e1a9a059c0170165131600b972e896f005c89b44a9802e3f2a23ac0171c5d10d600b90ae883b005c9034417802e4e221f1c01708390f1e00b8730877b005c29e43b5802e22b21bdc01716150dbe00b96648693005c5274345802e48921a0c01720f10ce600b866a8653005c6e6431f802e3362171c0170ea90b4600b8f4883b3005c0ec42cf802e29aa163c01718f10b0600b8efa856b005c777429d802e3b9a14bc017063d0a3600b8e828513005c47f425d802e19b212cc0171c5108fe00b928a8473005c7134233802e3892111c0171be9084e00b8df283f3005c1da41f1802e37b2016c0170059021600b808483ab005c6d041b9a52243220d0d2912199067e31f865921e5066ea9f801081df4044077900a832f558cb0541938e1e127428b4017802e0dfc96240178022005a0c1c6f92a9105c630287df14ae0ce2037d17515f2456a035d01b2b5501368f487e2809717a4782404787d20fdc8fb4017a9c201bc026804b008e494c96283f707e60e2c0358017000a0b4c15e80b080df077ca70406b937a273c035804b00de27142ec85a5214d05b636e89c10161051eb1188fb095104d637d985282371decaab95aa821f1f4486890d30c264032077c619078d03062b0859a817f5a2ca1898b50da102ae741876e8153199492e895301aa02a4b76825d313902a632486f70d02199449b925d231e254c242925081333efc2bf9150812b1b6c38287bd0bd2181c9c6898112f223bc47c918b23c24e6495587e314de0b043af97c480eb00445a540738b3260ac2b4406da7ee304c00a87d51d9a2e3c034c20112c9018e2de81ea80930f0c25c4021805a1084352401fa7860944014965e803b061cae74017802e3bac0248ec900d2007c00e8073017201d40108ef300da3b4c0a08197033e3b1478593c30152018a036c0211de601d4035806f00da01a40399631002e3bac02583f3000a0b4c850837f23e227ec1de8a02804301d400b8eeb07d200847694075802e3bac03a8ef307d20254769407580d601bc036806900e658c400e80b90de60ee403a89a70fb20262031c32b00d601bc036806900e658c413e80171dd60134781804b1dbe0d340318acd1db102a626a95d68043012c76f802100e6005c77583491db208cc0248ec9003e587c762813f00d601bc03680692c620a74002801d017212940268f0301d20664785965d14c23c02039c0731da638ac035801f004201b403a81271d8a06544d380951de6))) (q (ReplayFast.packedGroup 6 0x5b9c4bc821f1bce5fba140c4a50e4234142a7803b090e13740f582812a1e0a0c3358b8085070a0c301801485071fbc8b085a517190a0625287211a0a153c1c8950f007e2e942f4803b170e180c3de848709ba1b5c5cc925912da10cc4a3867f11ea453c47588252752568425e87cd05062c8213fc6d70d0220ccb6e970c807f304c2fc803e80d353b45a3403f85020f641ed83d30d860ee4403803b09ba01b401f8b5d164201d45d38575275a20740348ba70bf640945cc86e90a9900fe03684a50e42153c1ec83db07a61b0c1dc88070076121c37d84dd0dae12ec39281350cfe1a3434582df0a2a1efcc778607131e385c8b588ef11f224941f883eb0bea13f427c919d20863c7401f82b904fd145633f83d907b61b0c3908b25276613042ee926901621b3cac89526897725444a788bb231663bc5b08b25169e0984188960685733e5cacf8f5284ff20b49e2888b04fe274c25d427186ba1672108c4870df61b5c47788f91246249425e9399057204d20f0d19d016100ee01d8b7d0d4a00ec5be81e123122c5a0f0c211250a2d4c5bf81e109ba1b5c0358271016101ae1f082e100d509c601d8b7d182619048c093f7303e0fac13886cb12bd084601d86c316f9078601d8b7d0df219e201dc03b16f613741088b750bd23c145bb81e12a1e2dfa0f0c03b03c22dea108c03b16f634145bf81e18ef61dc426e86d7250a2d4c28a80b103c2613c4a98951119620943d0969d231a0dcc5a083b9078622441088b168a2b1b5c6d789f50cd9078633f868129da2dda01dc03b0e421734409913d03c2145201dd44116fe1be43e189b71366137436b84a50e42153c5ba85e9096a2dcc3c18a570c0a428c01d898f22d6060c0268775038a03a449182df0b422d0446f957b0cfe57f4293425982f6096226ec5ff0a3e1374a7f8b7e8bff147c26e8b7f094a2014b2d44dd8bfe147c26e8b732f221294b2d851f0bfe13745b987210a011a964038b7a8bff147c2ff8b7c8cf31b0c5bf45ff894a1fdcb2d44dd8a3e17fc5bd851f094a596c26e8a9716a5137628f84dd131620948c6969d078619b65a08fad162d137628f85ff16f61e0c2b984a52cb6146436b926d03be2a5c03c8b530b420f84058866d0bce0ca4b1592c32c122ddc104820712b21372336d15712e65ccc5bb45ff894a157cb2d459396c620ac5b4458996fa20ac5cd45758722181c5bd455da90e2a5c34a80148ab70c7c5ba4273a4ee09ca25cc06d17251046a768b9a87cb53b45b443c98dee1f6a133c67f29da4eca132c5930f1a630a05fc1a32d1901263b887c30c1a01241f292990cfe099c1e480bf055e09921f2c96b104a508c5b8879b0ae64f8a024c5a50efe1e6c2b980490f7625ac412942327c62dc2024c67f0092099e36d8265a5de2dc2024c3c902f62d840b3855b0aba1da43b882652e0a2c94130804884cb05ec5b081670ee21f0c4ee89d9169e55d420887dd27c20f941328267118902fe0b387710f8e05ec5b0877f0b4a25cc4bf88cb0f460914484867f017e16142c4860316fe12e4592983501621044a188b4e8973050c13083c30fba12e41bc83170aea22ba05fc7710f8e05ec0bc877f0b4a25cc4bf88cb0f4609144c18829121219fc4ee89d90f3610a423085ff0c062dfc24e8b59016210445a7936527661b8438780be8bff16943bf862526225094311441182ce05ec0558b60879349ec8c98b7103d22dfa1cec04b170a0a54abb8b8a8097012c5c08295171607ac391404b873a2e1c14a8b8b2ace2dcc290804b2746000a1cec29528822e2a14ac365170a33e41b28b851f560e741b28b85052a2e245aa8b870d7e02c41f0841113160e8c353439d96322d545c483c302da0d945c282950dca19e45c0839d170e1dc44068979231663bc1e4439d878605b4180881126ba1ab435784e726c50a565c480030db62d5414a86b701610a561ce8365170a2d543368811102a2e1c5c094232e9e25e45c1918b0c9263bc2ff8b73052a2c62336c365170a1bfc336439d86ca2e141ce87070dfe02c4336d74f17050e7636d8365170a2d541ce867f0d461a4c5c387f9170619b40588daf13ea2c645da8b428cdb1b6c32485ff16325f24c178b43042a552cab286668bff1dc41e1880d13025fac1e4c4cf16e50e76370839d26ba02c21cecdaf13ea2c64a188b4286cb0e741b28b8116862d5413980b107922e242ff8a67100e1fe21e4c39d04e602c45aa86d5114a27021cec27301622d543528fad31122e22139c2730de62e1a139c27307920d945c0870903be0e743fb8b88873b2d0c1b28b8116aa1dec37c88a52d3a43844bf851911960e7403c43c984e60d945c0870916aa1dec37c86a51f5a2e2458c988d0ee20f0c1bf87c924e2077c4c0897f05be100c49188cb0a2e5172139c6ef04e647c458c4273a8562d0c3368b890ef61be41e491af130225fc49d88cb0e121dc493890e10f761e8416f85190b420dcc03c92f304e606c45c1976906d119b62fd8d75170117ee2fd866c8e4720140ef913c815f05cc05747098cfe1a04a768b828de70d942af8b808ddf0d945c046a586ca36ec03643658d2a262c412898f0d4a02c42fd8b8906ca2d0c80f83b9234622921b2c695131e1a9405885fb17121b5437c942b06322d547d68b190d920f0c1b295bf0ddd1a9634a86a516aa263c49186f923e2) (q (ReplayFast.packedGroup 6 0x5fc80f8981124624ec0be86bd029e2c6c13486d523f60edc1c882152e524c0c5c6417f82fa1af40a78b1b09722d1404c806d20a200845c786d5172a407cbd08b8d002a60d409d855b0f32167c32a9239150905f60a78b1b09722d1404c8b5700422e3c36a87dd02ce5e84c598014828f2d1425c8021171e1b540a387dc829f053c2f3809916ae098425c8b4500422e3c36a87ed0fb9053e04c8b5704c22d1418884b90eea01b48288acb12f21aec1d48167028e2e540b680150a1a62ca0a3c79302ce00845c7956124f600ec5b340a389ea08241da4099a90e0052010c0212aee2e52010c0210f320052010c4b9002a4e8c5b386db0ede09645ab9791323204ecc4c8325168a05e421f89f5067a00849a996110161011633f92ef16d100ee36b84dd007600fc04c8063008a2ea45d2928516be028c0588147309e253c8c598ef04e6625425c41478cfe1a0420840a3813200fc0228ba500c62ea4390803b090e137436b84a507c2098cad5931f131e2e6cc2287971c22383c3b788170a2e618c31c922b0ad901160be803f0e42018c04c803b0df61b5c05180451642051c0a780750eea02541c88501132655bc8f89662829f05f4051809900761374bc88b87204a4d945cc41478e4202642ba81472f221402022c099014627344e5817d007613740bf83190ede1de40228391029e5e440a3414f8df61b5c3f18183131e262c1708825016250ac5ae83c32fd61d6433e40458df6181c022954f029d05fe051817d0f7a00fc3908063013200ec26e84a500ea46bc4c08979231649dc5c385010a9e205c1c885751c3217a410840a382fa00fc01d80a3034e07e40bf8959152e2f0a0fcc6070bd202920d3d791014605f401f84dd03f24d940d341f98076092cc779277028e2e020d3c98f1316248c41288df2846463434086b5152e2e32051cfad007605f43b8827d012a1dec39084870df6137436b817f077207e45a285011686051c93b90250306263c5a382df11de248c3cb81a70d8a3c44051921e83f305fc1dc803b02fa1dc413e80950ef600fc39084870df6137436b83bf03f214040a3824b0306263c16f88ef1246237c3408a97043e1bb43cb921f0b86028c78841f9a3e241420bfc17d007e1c84031809900761bec26e86d7094a4634adf89790c12462c2ae839d0a0225942a788170402446a0bec03f0e42018c04c803b09ba12945d382810cfe4ecc141817f12f21aec0fc827f2b4250c4a8e820d0bce0abc2128421169e081c0be8501089e5e8405891f12e1e2d84a1697a702ce11d20fcc721174e19fc9d98283164a1304133417f8ee212948c6937d0bce05f4592988509826294b9d417d87725684a188c21084255d40fc817d02fe00b2141c951104a4634141943123e255d2141d36531090a060318099174e00fc01d86d72e1a25444129423231a2e541408b25152e5cea140d1f11f5a55d213fc7710df61b5cbfe898111de248cb5f82e50e49099e13380b083c30f1c1ea40998abe02620a3c03b0c124a040bd83648133018c01f803b0df6137404c827f0b4216f40a380150c0e17a402687572685051e3de84870df61b5c5ca82af1716180c31781472686188c4ca8b9d08521d64496867f0f124fa449288f91246078213fc09900c600fc01d84dd04fe2e541408603171628d48fa831905050a061578b95028e10a4140889917150a0e15786d7169e567c4f4856f11e226020a3c4870df61b5c27c814711ea23cc33f88eb104a253c52d84bd0f9a1ca420a82872b422c92140c2af08662e74140898113d20e145a742818f121bec36b872111de248c52d8725082a19fc2b787b30f7248c4abd93c284ff026401d84dd04fe15cc00a80458dae18243c1818324ee263c49188df0486121c37d88f909fa037c27c842b008a23bc2fa85e9009a296c2d3868e84ff026401d84b5137626e45c086070d2a462c0a74099807e018c25287210a9e00ec26e8ba909721efc303827f0502026470a8211131e295c15c8b8881330a0426e803b007e018c25287210a9e09fc5d484b90c0e121c37d856d0ad20a0c30e82b917124ea452b9025131e2e6c47c89230f123dbc27c9437013215fc33f96931f150ae63c585dd06721992141c4dd007600fc03184a50e42153c1408ba90972181c8b0428189ba00ec01f8063094a1c842a78ba90972181c3df84870df61b5c2de8b890f06295c8128183131e262c5cd88f912461e240d384fd0e2e02c48ce82bf1c1e463a13fcba90972181c37d85e704fe16842de804d0f062e2213fc5e7175212e430389d113aa121c37d86d704fe23d447c88f311d624b44a78a5b097a189cc0c943731261ca213fc607090e1bec27c8429237a4904929839d0cfe51a452b406384fe018c32f427faa1e0a043c891c705021e4401f8d0509ba00ec25287210a9e09fca1e80b11732121c36b83970b760a0c2cf896f02ce5e5c187979124ae598cb0d8b5c850752d4929427f8ae609fc25c89bf171a14b42f397cc84ff1e4436b827f0b4216ec14186810efa5c344a988cb0f761e7c3b9979706322d32141c6fb0dae1c845cd85e9284626044778923287a5afc39480b1082a0b84b628b1c84ff1e4424386fb0dae5c9c2cd842904fe2e6ca11898111f213e45cd942312f21e44a1e80b105064a1430b821f1c265fba13fc77d04fd0a0e5cd9423250a) (ReplayFast.packedGroup 6 0x54c6f0407f81c200346ff80551bc20104027864d0c96206c032885d09d213c40968e010ae64ea201cc0391c110196326864b180d00e602a80391bc1008e70180230c4211a40068dff00aa378403285730afe38048ed93a880cb01546f0804f0191017632586490afe10e2011c62101d611a402a8de100463822006c64b00ba003485a8e04801b0174325841900ca380c23e807f1bca058407f8085046200346ee846708b604147058e01111a13b46c188811bf604fc6f4407f801a37740328e0300c20154aef8de080cb017432595ea801b0174325800d1c16119c20c400d80ba192c20c848102ba1934032805f08c6116c7018e0104ba37c40068de5020a03fc44680851b0622046f481fd03f60cac13e82852b723752006c481009e00346ec80f50a0e02cc41b887703a638343069320801b057412e8df1090201546f0807f068a4a7c6fd800d1bdd01fe326864901f6375403f8def057a265c10c407f81f6375402a8de1009e19c403f85430fe21eb4706407f8ce23dfcb2b802b0ae60c8415991c5025d017646b88cf11264cdc02e845900ca1194231846708b638147018e0b1c0201fc6f8817f1bba02cc07a80fb1bb23754547964505660af42748def1efe00ac19040b38c9a19240ae929f028d01fe02e84671c16118c70184651c0a02cc6f288d910b201546f0804f04ba05746ee806129b101760598de5119e216c46b888700aa378407980d900ba01fa079c1811bba00d446c81311c0a01546f08041009e019c0798df1048208d411d8dfb1bde37a41b0834681e701546f08041009e236401a8067046204c470281811bba057446788db06f6380c0908dd901e6194470096391c1101fe03f8de2824304c470281811bba05740598de511a620f446788db006a053c700812101f2375404496550ac60674703414f8c9619240a74181919e05fe42d80552bc237820a7c4f1086d0176326805d01d2038c6f88dd52d42290c13e81fb1bd104c646780b30262378c445890f082a053c6ea817f0b4215a20bfc0931bca01546f0804f2ba6380c310817d8b62054e2be8e08829f02cc6f2888b121e21e402780e3029e381c2f98e090c2e16c40e6857305ed053e2d084150bce15a2059c8d711260414059412191b2235c02a8de10082013c32484730ca208c403380ed1be258041278def2bf637a2082c64908ca118c233845b1c0a380c7058e0102c203fc37a8d831bde525c6f440b391b2216402a8de101663774b4688232a4902ce467885b00aa378402780b3020a04aa059c03502b2235c4438127024238142b18e07029e378c0598dd5119e4cdc46c80551bc2010402781b31c1237646fe80db151e1cac03382bf1c0608c41bd8df081670cac32680f72d465f8413e81ff1bd2082c10286510165053e467813190b601546f0804f293d048670488cf10b601546f0857d00aa3784027812e80c306540c081991baa378c4a58e0680ab0d74ac98def00aa381432686491bf608dc10d888d111601840908dfe80c337ecac98def046e1934324821b111a01547028895120e018470581311bba220409f86531bd104fe326833303f904c602a8e051bf6193432495931bde08dc10d8895120e0184705810d02a604c46ff813f024d053612b823e827f194c44841318c9a1924ac98def0436223444580551c0a048632590b480c319243ce824508da1a4202dc2490445015602a8ddd00b63794030856106ba381c6fd8199026204841998de9027e05343298e0a827f066441b8877039e3822030cdff00c237ec6ff813100aa19343248571027e055c027864b111a20dc44588af13a657ac20c837d1c02380c233879b0b2218b43968e0a826308dc098406180c2004402d8de500aa3774326864b0c920d7c6fe8def029e086c446888f10a2222c42395131e2a10646f1800b00be06dcb0c8dd8829f08d46f883f51c19018602a806080b7015402d806186ba519202dc0551bba013c32680611c160d246f8814f11b2016c6ff865306ba37a42038dfb066607f445a9214829f01540a78ddc80c301840a6414f90b2053c0d88de2829f013c084801102390536326864906ba37ec122813f843604c6ac98dee80c301546ee804f111a2144445805b1bfe158470381b11bc6042441c405b82ae192c20c841b2bd6274c22c8467094a380c7008e0b0c7603fca8c8591068253e202ac05506ba37ec0ab823700b50156acf81570c9a192402a88370436016e6f78367145901561ae832b1bf661a4027c04f1bca05340a08dfb06ba3782027c0610c9a19240278e05029605140a88ddd1bc237ec1af8def04362234440959f06560d340be404f829e37840a18dfb027e377409e804f1bde0d84516404f828637ec02a804f00c204f4326864b0c92086c446888f11262204423886300b6376407881b31c12378c085881b0262021c04585831baa3804b2c865104fa09447ca8de880b722040a18dfb027e3774030864d00b6023c0448de31baa622c902832b02fb07f46f4405b80b658646fe414f80b601843268649036206d46f18dfd1bb2023c0a78def0436212cb0c414f827a0d7c1b38dfb029228b46ee4147843637ba04ccf610b3501b60cd8037806e02645ab84b900422e3c36a806d20a2053c058814713822e520a3c09916ae053c0588263028d053e5a284b900422e3c04c806d20a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc02c8055223e0554ac585670656442c0da803527ca3bcc00484710b2a0214137834304623a6c87383fd01b6097439d91268013447c2328573224a444c913840909ee0024b0680db094a3a6c1ab948080bb01640d88fef03be015488f8f63017a052c084805d00c2047442981b11fde06d402f8ef280c309bcb72405d9ec6045c2b6405983623fbc02a911f036a3bcc04780591ec6017403096e515d61792030cf630212447c0a5808f2d22047202fc08f10d605ba02ecfef1ec6042489181a52d2220fa02cc1b1250244940aa8055223e06d4779810d06ba439cac594d306ce427411b8151065648ac88180150c2a446c55b83fd06f23a7412e88af08e2449c41b821d2225015602a86310e65015609d81b1036a01547b180578ac6177a02ac22d1fde0424779808f232a449474d96e501b600dc1ce86030189014e1ae83fe8047439c11e802320ed013e0a2857f2216449c230802f0082013c85c89d30b66233c46c88db1e8a2ad433086630d1213a484e80672a42036c779404f88c200bc07282430d1d00e609e8143010a0e1c8734031a8f609f4048829b05260a8483b8509276e1d1c15982f90596449cc72909d222607947cc94c129e5008e87382450ca6449a010c38f30ea0d42009c5f70dd6109cac492ef09261394973953101f647f423f9631004a1ac42e996c3024a15aa006c0210026381407980551bc200e46ee81070062008c0068dff00821934325807110ba206c02780872d9e3752027c0551bc200e46ee8851017e17cc70340218c96193402a8de10072377408380310082004c70280f300e2217440d80230c920084274843b1c02141c6ec8053011e37546f1894b0ad90086325864d00aa378401c8ddd020e00c4020881b10a200346ff802308ee4c946ea80bf0112381c6ec84cd2d81004e01080391bba008c02f8de500c2004c6ea80e300ae380402a8de1009e18340e68e0910ee160c14c402180723774011805f1bca018402e80591bb200346ff96d72c66133470380210c26382202fc05d00b2376402b8e01002637540068dff004601546f0804f299e06cc2668de31c0e0644704405d80ae380402a8de100723774325864909d238242c1843d11ca21944ab40598c96193402a8de10072377408380310082004c6ea808910362174af040578026375402a8de1007237740838031001a37fc020864d0c96103c029963f0ae6015c6ec80892651015e02c800d1bfe103c0098dd500463824029963f0ae6158470380f52952129402b405980263754011800d1bfe014c06c80e301ca036ca548de51be23764261925528a655fa02bc0391bba068c02a8de1009e255c9a8885d15b24cc46f296610366378a029c0551bc200e46ee81070062008c02084e90a0e376406d808900c9004e0068dff004611dc26880fb0026014c0068dff0ac2381c01180fb09a200e46ee80551bc218ec6f28e090b0654bc70080dd2952141c6ec40538072377401180551bc2014c31d8de500c2538a029c02301f600346ff84d108ee004eaa680130fd100e60068dff0aca3814079800d1bfe01546f085671c0e00e46ea80531bca1874071819d0a75014e0068dff0ace381c01c8dd500a6378c079802308ee013c326864901fe0564c45808506563824118860f00ae37a40fe887f111220dc48285b108da382c23d94971bdd015e11880f3006201546f08041009e094c128824f1c1637ec6f880e505e5014e079803100aa3784020864d0c96042c045881b10ba01c201cc00d1bfe159c70380f30062008c23b80551bc20104326864b09a261346f1810b007237940ac932b05125b3ca408de90462021c13e88208073187400e805f31a100c6011800d1bfe01546f08031006600bc02b805900a637746f48dd5265637942b28e050ace381c30e81530859008e02e8ddd004600e470340238046381400685611bfd00e602a8de1020e00e46f28e0301d6187caf4405d8046381400685651bfd00e60068dff0046381423c8e0300aa3784020804f0c9a192c0b080391bc6042c02e8dd5005e022c40c884f00fe37640788085015a53246ee407f80aa3784085807e815b192c32680551bc200e46f1810b00ba375401780410116206c4468e0301ce00346ff80231c0a11e4027807b046220b4059846b1c1501760118e05001a37fc02e85651bb901760068dff004638142b08e0708f20dbc07b80551bc200e46f1810b1c060104027864d0c9600c40c6811d0cb22164043891700ba15cc70486110b0617c470084a501761a64106405d80aa53546f04039804638140068dff08f201546f085651bba01746ea836f2d4600e42b983590022538a02ec0231c0a00346ff85611c0e01546f085651bba041c701804f056e06cc6ec4039804638140068dff0aca377401884791c0601546f08041009e0dbc0d997e1099208c46ec80e10072380422e966d029d00e69d491ff0e2a144a011ce03001a37fc01c8ddd0ace008c6f28e03007237740ac846900aa37840278e070c360414000810b1bc6622c195817d0c3611a40068dff00aa3784020804f121a243c48988db2662240c02e8e0108de048414495c31baa036407e80f109624b846f88dd90a6a0b9c0564121922a221c48280551bc20104027864d0462019c0fe80ed1bd2093c6f841059c06381c30d846900aa3784ae480f380aa) (q (ReplayFast.packedGroup 6 0x1960ab826480c3062ca91405d87fa00841ff40198f26006202ac1d53209014e2e885d30109013e1c588110f1a0e8201cca1d2b21008601083f929fd008602783f907da00040ef83f305be075c01c801100a60da4b52924d2aa60f7410a8797002a292418082f500aa227400e802100ba087c340972924ba254c4c6870d14ae1b6436a8bfe80bb0f141e08bff181e295c93f972880a70fb41fc942b280a4fec18d8ab709de14aa01cc04f07f20fb41f995f300a647dc01c4053875e468c28d4039809e57cc27383f306d2077c01b83f907da0004029805d060e0184032822f0d2e00e2032c369320e08ac0f3963680c31d3c33d405dabe60fb407e83750cea0c32029c04f07e60da410a83f907da000416f830105ea44c479983752f521ad4c4686f9249a554c3c0839d0c0a295c0c1898f0a5224eca8a97290cfe108c5b6404f87f20fb400081df01fa0b7c0aa804f00aa01740da81b1006e014c17d830105ea08e479983752f520184c46813b13c60e743fc860503063fec89c84250a520e7ca228b5080a7077c027803703620fe41f6800100aa01741f9805307ba567caba806500b1014e0d883ed07e6019c038810d00a6567a038c1df009e00dc0d883f907da000402a805d07e601c4aba813b073a18147fd91391ef643fc1cf944880e30fb4a334067849e139c0aa80fd00be0c32032c60502760e72030c25d1bb614448958b7d16a60f0c68e405f884a132c27a405d87da06c48ca405b86d6179202ccffb1ef643fc360908680ab0fe41f691f6809f0fe41f691f700220fb41f9946501fa077c00881b12b3a0fe41f6800100b25aa4010813b232641c402a93950c0e0f140274059821a00440d883ed07e6014a02ad24b1ff5014e14e85e4809f0f345e74039884a443201aca4903ce109434b965e80630b5c7ab402386ea0002010d73b17ba0f1460e401d803a0f141e08c14803b2f5c1e68d22802f120494f400ba4562eba004c2dd05dd00060008f6300123edc00580011ec60024aef8fb68017004419581888003005c88d801d1fde000423e80208003002c00481d1182600c41ce801d1fde005c88d800b0046000400a9125223e183c891894b1d36159c07f80091f6e00d4abb956703de155c889847f009d00d60058023000200747f7801722360054892911f0c1e448c0188117038a06a443a898510de1aec4a58e9b001207440d985f70006029ca368bff1a1636acb5983a718d500c6000801d1fde6024c45402383be000200ec0091f6e042c0008017223603fc00e802308fa00e4095402380123edc88f81d100e1007643188b7003a447c0008017223603fc0ac847d010a08c40048fb70072002ca73879b03aa0df4873401d90c622dc0048fb70216059c0008017223603fc00581590b4205140e893df073a0044195801d010a08c41c7837921cd0076004801722363edc23f912703da0dfc8734017803a158c89191250c22005c7f780091f6e042c00585652216118c2568ac112310076011800b0062007488f40318be60052011c51909f6002c31e8014802f005c89191250c22000428c800b002a06cc31e81dd1de6159488584630e5641c474d40178016158c88f8017002a007630a9124802f00247db80010ac6447c0a2856722164a842fe912503a23bccbf080231d35002e000801d0016005cc45856907663a6c0048fb7223e05148858573036644942cc859b1de61db4011911b08e22adc273402381b6185427981ac803b002c8858017223e11940048fb71fde4494c6f8573002e447c0048fb71fde042c892807110c21664005910b08ca051400081590082183430786152246446c23884e704de08c474d8afb2b8a42e477982130675005e000801d1fde005c0d98ef2802f158c891800b221616ec00e8fef0042446c25684630002622c892857309e61cacb068e9b2226024c00b40218002622c195815900123edc07f8085071e06cc873910307fa3bcc42b805b213900762b187ec801715942b38009237201ca000d031224a00d400085630016004429285dd20e24e8cc3583290d8e03e4a0140178b1e58ac00b400b806e00042dc80010016158c321856522160024b1596712c7e3bcc27494010a8206ec8918e9b0a4a210a005c0010ac6190c89185652216172c818803102ba44940048fb72226160c00e8fef2b060084c26849501260a340054021a24600247db903102823a6c2928ad909664d42005c64301f600840424001a27a00240e8911f1f6e40c48928141002a16640008567221611940644001a062447c01b80091f6e050402091230a4a061c7f780930ad25b3c237911b01d611a42d8890d12264cdc42d80710002002c970959b0462008c779815b2bb500c6075911b01d2038c06e805521723a6c779853700610026004805280ab03a407180dd21723a6c779963b276e131c26b82c8806b184c30b91230ac6447a004d1250012446c01a84f3036a3bca01ac03503623fbc0868055223e002488d8469224a185402c8573036a3bcc070949d108e2134466933b123a5a04891958b0ace442c2d8964f02a2444c87383430b2900d602a911f0012446c8928f63029600d40da8ef301c213cc0d880111fde0cac084949d108e214c08f403580aa01642b9911f0012446c23491250c2a3d8c0d8869f1fdd00260d885df00ba04340d88fef03be) (ReplayFast.packedGroup 6 0x4241fb810d026e0d9ca6980e72b3e044401881e7059e1792088c0e72b3e5644018410d8362077c0da802105a602c403896e1250a00dc8c9813b073a042e302981a821300840da8107021202c44ed835f00b9042602e81b5004246da083c1090216004401081b507d20fc4073959f07b643a47b4833320f656441698106821300840d881b507d20fc408580112b3e039c94283df04fa00148748ff11df23da4199810901be41eca5782a31d45042e1f881b503be00840ed93811fbe127424b810b081a00dc24e988322723be4751912f09e64984a5f410ba702076c7ef84a30d9e06c41f882972f6a1dbc7938123069e175c016410793b602c2082c6690bc903f630285a51a1d025638c809481f71cbc39c86d081f3083c02f808481ef370476e82bb1dc503ce210841281b31b3c13c8277082d012e1c083830109011e02383f701e647c41f4800106fe00841c380d90096617a06cc3e9000a057c24886e701b20aa414485c108621c3c3888a4901624edc850404b83be03cc8f8837f00d21dcc1b981db096e012c21295a080971be43cd87df0cfe12045038965009503ce07983e9000103ce0108005070e0ee41bf806906ea03cc8d69195015a468c99e81b301624e1415f83351db103d69d18b7081e700041c3837f23e246b4056933d1ed20cd483d40f186821d4a075d3a3164617a458a40e7802201a2072ce451c86185472340e386465ee2070d86d1a71036e75f8fdc81b30fa41fb8f11300613b4b3940c7a40249bc28540c5a1f2114487f40bb8a2e205a056d213278604441d840a38dca138203bc0ad014601dc18480bb02ba084c1bd80c4817702ec051807700424212062c4811a96177205dc30b060e3f1c8fe849900ee031c2f040ad802201dc05185dd061615a42b681250426053423b8d4a814701dc01083ef098a028c06e8ac081470084183807707de06143a4830b0a92057402f821280ef0364051802101b600840279285002203640518301060e0c2418585db02f205d4062807707ce16d4abf85c9017602b42b093a301ba0384040938f08e624e4016828d01ae0d5493396e9228a115c89581e71cda3b4c80284af05863112070c60d2932171a05dc5db02f20c04010928501460044183807707ce16d4abf80c504da076405d80dd8b7e16ec10940778022008494280c501b2028c03b40c587de0fd406240db8b6e22e206cc307018e13fa051c0a300420c040df85e50d8e1b2c24e8f8e814717cc05188c705ed0316180830700420174c6c873501b1028e1808307018a0fbc1fa87350e8a1cfc04f801101b20c6c051835081b3027cbfc94d0818b00842b19047060e0c04b13856709e902ee2da80ad12ca0052056d04720a6176cabf404b806e012c3028ba700922ea2049d3a32fc1024609d924d0021023e40b80008113550c034c093237202440568037011202ec3b8808f169e1dec04984e9134226942f380c51686169430293f10c46189406492f50fc61acc4b987070cfe01a2064c771131a262c465882528462bba062c093232602445a4849d02f2285c3cc92530276111c22084b7201d02460568037011202ec3b8808f169e1dec0498091237211342f38b4726d25ff48ab8681130218544714091815a00dc04480bb0ee21e6c0478b4f1686024485140bb81762d3205fd253088e136205dc601012502260498089237102b68ed8092811301d47d5809323b601d44038b4d16921b5401b85f7167e02244c588bb104a57c49c6875d011e2d3c049919324ca059c59e837530de60d40584089806e023c5a7809314ae2d0c2268b4701124a6a049c093169a02b459f803b19f22d22056c093243a2d32049d3a3015a2d0c0498b41167e02fc05d8074817f2cfc0568b43011e2d3c5a0967f017b625401b40bb8db6023c5a787050baa1e2c9ad86a3006e16f43dc84150c0e17a41389865085223a4479955c815b024c5a0808f169e02b401b9277131e23bc05d8b3f03d21b6c2f498652e8201d205dc573012602cea1993e2815b4cfc5a08093011e2d3c30487830e0a2cfc36d9277131a232c05680750ee256fc1dc8815016616842e785cb0a1e1eec3d1867f06e60b8ca6784048167023c5a78705167e182424392770ee22634465898f11f21e0c05d84bf0f3e2d1c34985f30ada567c0598fc50a3247aa05dcb3f090e17cc33f80bb168e15b433f808f169e49dc4c788f90c121c14059851909f210a4bde40b38c8e352c05940bb811e2d3c2f990250a32191c6a5856d0167622c2f240ad901e196a049cb490076024c99f8b3e81272d2401d8b3f24f22d045a480370a42023c5a7860700762cfc36a87c3167a02b41ba80b30162483c0498b4681671b540478b4f07c255044f740ad811e2d3c30386d50e0a56fc4e08075016202b4b5b8b46815b023c5a786d50127550431a408fa9fe023c5a186c3100a200c4008b4d006e2d2403a85a50126455ca878b46812753fc4008805006e1b0c5a6808f012317a49f18b3e811f5ddcb288803169200ec9d18b3e8117125c26985d3277102269328b3d07c202c418f9835100e0e2c5a1837507be2d3402e881110262d2401b91d1101101a603480b0810f2dbc01d8ba080ff4d945cb402387be008a039d0731eba438c3608fea80e3427c85d82bd1ded007e1a6801e80cf2054282401d803a3cca01ac2470069))) (q (ReplayFast.packedGroup 6 0x38820e7c00b206d0736005985e803b002c00e41bb801662320dcc00b093506d6005841c8363002cb3141ad80160aba0d3c00b2f8d069600593948347002c4e841a18016205a0cec00b1ad906660058ba4832f002c6af41918016369a0c7c00b164506360058b888317002c5af418980162e6a0c3c00b16f906160058b6e8307002c5d04181801627520bfc00b19b505f60058ba882df002c6e9416b8016322a0afc00b1b9505760058da282b7002c6c241558016320a0a9c00b1b19053e0058d62829b002c6e8414b8016348a0a3c00b1b85051600583de8287002c69b41418016314209fc00b19e104f60058d54826b002c5db41319f263e443108f80825f002c3f3808711825aba096c00b272a36aa095d1d929de0fea090c53f12b503de5b1803b16f103be30380f6807f03bc01f86170371047e9d18b14806700cc017828f133104763da938703a9044e4c78991124620a4c2786230cfe5d1a088d79119e90426061850a820f320460b40f78c06300206fd1352272185c81c40a188a6028204dc09b093e3d9c2388512811717dc04540cb8efa032a069c6f911ee1c92065c6810791030e01d8b6c812f1b543e389831052260449185210c0604d4c308a590c4e090c23685a7307d012e01280970096057421a40c186fe017205cc32302260b0204bc0850096030a03ad30d08a501c636a819680c703dc038405b842a294a01fc1a12021002e1d280112746002c058803f00b6018c3bd807528b201a404b8b15017208a45a840b9a52a01d204bc2fd00eb00fc03a9189162901d601f8b6b00b6002c058806323ba2d441f093ef074a2cfa005c03f00c6016c3fb80372746002c58a83db0de25e8417a86190e3e025c5b48b63042a2dac3408ad531dd002e031803f2746201c02d83a500d21dcc3fb803700ea202c37198170602034c33f8b690dfe165c001800b063e100c5b1808386e6181c503407580b600fc9d1806316d6020c36c86f90fee00dc1d280690ee601d405c87250a325c64b2d40b98ef6254c4a788cb23161e7c30797e6810719fc34083e480eb4e8c01f8b6b1826016c03187f7006e0e9403489b125da2d442fc93d707d60fbc1f883bb04fa26bc8dc97990a9e005c5b19781019643c486591bb06ee16b4972403fa3ba1fdc25280750c0200fc01b806319f22de42a780170c0e385a03ac60100ea016c0318037007e33e436f87bf16b61f9c5bc8261090e4644c774075a31233e4300803f163d018e04180b900c601d205cccf901061b0c5d14099801609b2041c3a5002101d6374928927461f0c008853c80b74e8c02d880727ee202c2858b6d00c7180401f405b900e208c1d2807480ab002c3c5808307ee00240eb81db0b7a1ee43c5844900a9005e75a803680174e8c04183f70012002c3cc92a906da111c19184d88017020c1fb800903ae076c00594cb25520884328400b80c65e44073801101060fdc02d800903be075c0ed80171016521c2a780372996002c95486510c163cf4018965b24c20d6a00bc1d703be016c04183f72f22521c00880b1001200840ed8099090641c40d981793116176c073801114a61e64a65831301820bc49c7801727b6123479c803106ea0afc76395011d79026604183f70012076c241962b02f20c4a031d79101ce004402d80090042076cab3975d2aee5f8c8c180b10d8a1b349d180990c6e02e40b382ad235a021c460877506ea1f244bc86bb2f4e2d6c0318b508133559c3c8950f0012009c04c40a98e3a02a2061c31d0405020e02d805d03ae030c041800903b61e6417840c383b612da02dc3e900b6498c191864080b70fa400481d703b65e44a43896514a64aa41ef8017041a194202cc1430b1500d616980592a51002609d81b5004200d4169800900b603dc0588011018606c41ee83f1000a42a47868ffb210e037caf2884b13bd016eb7381df0362016c00881b5004200d41698015020e030c08883dc8187077c0d880c302125b9c02dc05b0029042609b81b1021104461f8844482130044bda85e5094608240164107a326036c636860318c1036e302860718a9030e0ef81b5004200d41698009036203dc05880112b3a533401e80db069e030c778839f1d9d030e2a880c3073e05ac84d90b7303e08d4a638721011d030e7ed8fe11fda08d406140db806a06d401082d3001203dc05880110362076ca3383f11e8658a49014061a0da420c3ce908880b31bd45764035821a567c008803507e20fa400481b50362008400280611e1a0164ac882a304fa56bc75b40618022077c09d801529fe06c402dd28501b60e7201ac1b1026e0d9c1af803501c6016a01ac0210362077c09d96e106be465409b8009036a0184112822b09ce4d9400a801101ce567c1ce80350c0a180cbda8b7f005a1c54221849e806b02c401a8f391ebe0afc774832f1dad01861af813b1492224400880e72b3e02c479c82bf020e3d7c7eb8ee900c23b0a083c011073a005406dc6050c06464c5bf4009821200441bf81b10212004408381b503be00840ed805d02220c641a981230aa25334004812b01b500268388c13023e04740908e23102e078c11a87210012085a061c0df01860f044518ae6825707dc0c790711c3e04868598fdd031e39da08fd7b50bca128c016411d9fb242640c78e7282230424008810d86ce534a084c1070362) (q (ReplayFast.packedGroup 6 0x1b543be86810dee1f24038898112fe03b449d88ab11965ca4b8a87bb2e3e010c11a845d02a24f142a389a880b7062403c805b0316020ca43818c8107016c0c58681097e49940c3407983121a043b980692f22063425f818724ca1dcc03481890d023eb4bc8818d097e061c0c781bb0ef61efc0f080a90161016e0e881bb07321a0403c80370b2e0a543cd87df0e42068437c805500b60f8405882f5306a100c041818680b71a045328ad706e6016a0e8c3990d0201e401b8597052a18d40c3831f016225941f085a1023501e603c81bb1f5a01a418881d10da6078c1dc868107321be43df81ef01625f741f0898d14ca2b5c2bb8373042a294c14a41efb06e081c15a41e38d020e643bd807903763eb40348a67016260d40c384bf312a0a5203cc68107321be40ef81e312a62634b7687252fba0b7c28c80b12faa01e40c385b924ee0e720f1c6810ef61be492e88cb2e2a1e7c21492530be60e742bd87e30a96263a081c3990ef61b543b8810303c61f244bc918b138202c40f78b7701aa1c7418f91df150e0e7452b8037077a565a0f7c7c912f2462c93b98ed017a0a520f1c399077e07647d6806882071b543b886810206254c4bf898d2dda237cb4e87c90f8e5f9c16f80690772184401b81df2ff5040e34086d50df21dec3b8925d11965ca4b8a95370f765c7c11b845f06e6078c0f781030d92034c1dc83bf01da01a45418319277a26620f7c77111965c7c1b9925d2e52085434083990df21efc1b4813b073a15dc1cd898683c71dc4465971f06e64974b9482150d021b541cc877b0df21efc7e8927107360da42bb813b052907863bd86f90db20b844768fd112a6253c1f0925d1196462c0c5821f2e2a1eecbf384290af6494c14a406b8ef602c417086d900d619fc4768fd112a20f8441281e3031501ae05882e10db21bf40f0806b0e52062c4a8882503c746bc9b28b3c83c309f40f092ef03c507ae17086d904fa1bf40f6817d16c21dc4145880d03ea26044918729236a2dc40f0c03b0a52070e8ed803680ff060c58f86dd30122d6c00e807f0632070c5d183e101625e441bf9365170a2e5c37f81eb006e2e8c5cb86ff0306078428595bf0c12476c5bc41eb83061814adf94830a15070e0c1956728823414bcb8b790a1600dc5c2819b83d24e8c5b5407f83365f345d1980916b6060c36486ff00fd066e0cd94ff174644e40f5850b096a070a0f5c19b250a2d6c89c94ff1746060c3b8877b03d601a40e6961483d753fc5d1979103872e1430285f3006d066e2f38517250a2d6c01b818303360684b80953f016229c4034419b830620043c684b517462e14302819b29a601a20cdc3a313160efca509305235506463b28761252504fe1bf8aa1024700241fd40ad970e02b4078d809002102b600881911a1209b41e280f118d202b44bc81271b52559c0918d6a824f098c1f087070fc9048e13680112a7e36a4303812281e309b4078819b024503c6684826d00225c046d480f10c0e26046b5893b16b25c6413a80d5085211c46cd97ab042a5e2c8ef8238824736a400881271a1203c44bc918b0245049e00881910bda049c4c58825291650145fe41279b52048e97a93651b3503c65c380ad832217b41e2948b28da2ff45d58002812745d41f8904a80af042c676809319e604fc7d58cef0ef61dc402b8123024e55bc36e8bcd1f5a02b202bc3b900ae03c400140578246024c679813f021633b47d58cef0ef6049c3f1898d11961dc42b980570b4a1e8c1b98b5100ee51343274127812633cc07880030c0a015a091c09319e61c1438386ff19ca2a7401e410b96a2279c09f8cef0ee2024c67980f10006042c67280572372179c851410b81e2000c0498cf324ee263c49d9823043e4d9405640f1af2202b2027c04f05fd036630386b8815b00445a8409396a2231c0499567000651046778ce90b4a55dc0018ce519d2180c6768ffd0a9e07ac8b040938c1a015e1368b50809712a425b8304803f076c0ef80570aca012c0ac8037012607acab380ad0e5a007c4018183170a142c5bc81e9288a2daa00fc72d0aca017400f865c815b2004085805c8127024c078804b006e015c010856502b217642b1872d08e6048c04781a100ba011c0b980d9245e02b2023c39d0092011c1bf81b0824764242ee404982fa01245d3409380ae0564085809300b9042e1c987ab024d024e0ac800907ee024a078c00900ae0564a73847d03aa0174049c7a52831015e2b180570126177a02bc04b006e0fc429c80210aca056407887f30246015c26f97d5002e452c8b5810b0005048e004812281e3002402583f10a7200840ac80b101e2048eb4f94e681e300dc1dc856500ae137cb25877901e2452c94285df16a2209c5b840f1a87e07acab3850b03062dac5c281e916f1015e07886828097015c00885650ac6048c2ee86c70942128c016804b0902195a02bc1df0ac6002429c81ef2ae20fc402b81c3012600542b28159004200441a785d92a12539c3968e2d08e60b448a58533225617b40a141f798a6029c5dc41c38012070c02bc1b300ad07be1a5801081d744ac07b40519c6e014472b400b801603aa047c00b011d02ee00580ba8047002c01141ed80165ea20f3c00b2e8507960058588810f002c04341e3801615120eec00b06e9076600586b483a7002cbf641d18016) (ReplayFast.packedGroup 6 0x25e48c586dd006e1e0c0b698ed14ae05c413a8b7880271d74027800b04c2013401b804501da05f40c18a57131622ec00983a92a860772009c0a5006e0114076817d009a060c52b81bb009e1f043ac800b04c21be44c789250c0a1d5c0b3801300d207744ae80b107161e3407187032326021a009ca57131a24244c7892311de1be4302818103461d5c3ad879b06560e4c06485870b1a20d43bb85a10b4e168c20588d5242210640c48433030e004c0c294371ee21a1441640c987260cac52b898f12761e6c41a8879019216842bf9211031255544aa40c994ae264441486050c4a188c29781ca814b013407685e7274646e4043400b809a00dc022818f163e2c9436a8a570c0a047c0058529014a2024590811303b9013601b80450ae6013c3e08fab1326013406481a3030205f40c7819904c2169408593a3030a046405880d10cfe1e7c4b4918b24ee133c0c340d18dbe3eac0cc85a50c0a53b40c486490dfe4bd44c7898d1322226c46588290dc25a2c06881f509560a3a08cc6df0b4a18141f087070fd6148ca5381270fa60bb44c68769062e0c544b484890916242494c881b26220914c6e410b8b4a063c13086050eb61d743b982a500d202c4217818925ea26344c58909117616141d4843302ce464c0c340c9809a15cc0228fab132600dc02780c9174e2c84302816d02161dd4034842f17321bfc8bf80a9a74602a2085c16d0dba3eacc7684cf16f503260268573008a3eac4c98037009e01242d287710c0a4e8c45489c12ade1f24c7680b10dfe25fc46587bb0cfe53b42678b76809b15cc0228fab13261c8401b804f03ce0774302804d07862c844cd89993122002c08f877127e21554311862501924d9497a81d8809b07741dc9467006e01140f386051f56013c3e0818f03320984026875b274606149b286df03121bfc2cb81910cfe121c27a81870ace46e2026c0371f5606642d281dd077201140f386050ae6264c085936503121bfc97a804d131a14644848585085210cc0c3849d3161042e7d59467024a0f742b985e70216002426282db01f1042ea33812506fe0f7433a80f9060241ba07ec5f303be13aa07ac1ad01e902fe30487050f06013c3e0818f030a098405f86df090e263c47c971309f20624214870b0f2e601a065d7130b8a062205fc04f0fd602c4c1895f706fe0512022c045287e032c05f80452746559c2b9810901ee341401b854f002e16940f4869d22c9032eab680459006201401b80bf2ace011407b8b7910021b545bd87710efe169406587c912fe232c46840459002201401b80bf008a066c2854045817e559ca878045100a00dcb4793a302110116402803717322e5c0f480cb0df614840228070817f559c682818701fa200440180bf2a1e062207ed567030e341498581892aee50fc05fc18308661c0401b86030332169448540a98bd22db2027c04f006e02342e6804f006e0f54046c08d009e070a046c0bf009e00dc0548b61011a2d440c58b5300762d6c3828b5d0ef61b6c3b8881503be02ec1dc956f0c120e74069c5b9227902fe027803701522d840468b5103162d4c01d8b5b090e1c145ae877b0db61dc4589881500465e441ce86091c3655bc08c83b92bee02c205dc30703be205420040a9809e034a046c04f267e00da027c04f16c2559c0278b6127462d4401d957716b5013e0c5804f16ba02345a993a32cfe2d42046c04f16ba062c9d18b51284625e48c5808d0c0a0e74c4c80be811b013c5ae877b0fc64bd4383821f01624ab41ce808d2746015a046c04f16ba062c3b894230d4225fa027c08d009e2d4a046c18b27462d4436d80bb0bd202a438286070fc6263c477808c809f02a4387804f015102ee05487790f061e041ce821f0b7a1a6c91f40a996b602a405d8b5c815302a49d1810a8153062c05485290bd20cda05dc6f903161b540458b5101fa0e742de878b247e18cc33f8775017503f60c585e9214603b63ba808881a7341401b40cb803254fc0344083a74600640348083019600ec02b83c31f5a2c52065d56723b6020c00c8069006e032c2f4936500ae040c5b840cb803201a404187710f365ff44bc918b01a6295c06540d38092032ebc8839c817763cc9c640838e42021cab3801900d205f402d842f00d63eb40c740198032020c1df821f2a1e069c9d18b51015300ec054844d052902a601d91db006e17a407e408383160cac0ee801903120c44a8797a1016205f4bee898b117661bc0b3872124f601e64f280868033198400c805b034e5f343c987212ac217dc04340198d021dcc36a83bf00f2341401b80192e3e25c44b58923104a588c3e391d116a500661df80791a0a00dc3408661065607741dc8373065e0cc43c9808305be0fec0b480a9042a493c55d80190bce17a4134871b0ffa15c426d8056815300241b440838daa1a0437b87272dea254c2f380a88033585c00c83690c16093479f4079877e26ac4d486d5065607743b981a7010602ec9e980cb05760b7c058826900f102ee36a83b90f361c841b9805d0176068405489532dda0b7c0ef83fa81531df4340832b24ba232cb9487bb042a16842b6959f06d1020e36a87bd0efa1a0437b87732b562b5c94e8fd101a6299408d898d046a186c0768377065a15dc15540798d024f4cb8f8d1f042a25c416a893b12461c7444b8b528087)))) (q (q (ReplayFast.packedGroup 6 0x1794bda84a30625009e09d83e706d249343cc824923860eb42cf80b9028a176c17a829f052219cc166401f80aa005e01c8013002e0024b5340178062007c01c8013117a077c010816129f25424c61872d08f2002401383f12ee640aca5c801324ca005a013c47308f201a40578173075e009c9c7965f07c61354c8480171e7900e6018801f002200240ef8039007654242e3403b8012554c008403980120044aa981df00420584a7c872d08f2195c36395a703661792018c1df006203fc23e81d5006211f402a94f8806301540b080392a120b6c32894f900620fdc01083e92ee6005404786ab008e00ec8ca8173075e05dc1f1403b87d205843288047232a06cc16880ea8073076c1ca805280630fdca7f401380160e72006c0770619002e0098045006200ec021800d002601140218ba3006200e45d3800b07ae020c0004043808600e407e40438062004c022803a8073004c02280310072205401dc049006d00e60228031001606847d6800d802601145d18045002605f402780690daa00e400680aa8073004c02281d300d205f40188ba70ee2002c13e80b12f422e740218114806300c4005803907ae0e4ca1887ad24521aa42739551098900e60058039306a02c4022801302fa00c44088ba30daa013c03489e5015500e60098045006220445d1855f006e002c027803b16e24bbc5d18b7f02fa19fcb11895312a2497441289752d3a2e74556806880630114009817d0016013c7d5838b0f1a00cc5d1805d00d25a744c0893b00622e743c286f7264e1ed49e781b50cfe4d8c33380090ced00c61c58aae80271e0c005804f00263eac1c5803100720c3c18c8069077e529c05882f5306a0134409937e809b0efc3c180370c0a022c0974039a906004a018c04f009a002c00980690f1a0e2c3c1803106d204a40998009007202c453383b907f6287411940399f56060c37c98352f42061c0c48609097e10cc33f8ad31bd500c603483111f56060c3c1821500620ee4a5380b1306a5e840c3876b031100c610a80690df21e341c5805d102600dc52b898f1142016c1fd81d70012506401c803129d6220c15383e1016209a43e582d88073091c01c84e680b70b7c17a82c501610136aa18013809a002c00983d70e9e0dfc02e85170651004e0268783009e004c05883e10e0e49ac4c588bb001601a45339461077206c400c80bb030501363c1804f002602c41f0870724d62644414898b117626344658263001600dc302804d0dce0c1c02d806912ba51841d583b90362059c2d287730f4649ec1b9818507f6071431491930a3a061a02dc3d728060dfc09188be809b00dc3028783002602c40058045034200cc027806912ba073400c81b080670f5c0604013801609a417a80330dce1c443b3801300d20f5c4c497ac802701340198013006e002c02798352f421dd41df860504d21e0c02d8b770dfe5c84ab786db16c5016e3ba982f042a49dc04a898f12761afc2c9404d801600ccc178215002600dc3029835030e5e8433781888067004c01b800b009e60d402287e7034263f44c58825009a01a402d97a10065016eaa593a31181013620f800a80274cfc00940338306016c0cc40138016013cc1a80130fce077c17a8087021203dc46086092f4256fc08183b92ff60732009c6e700cd00360b392808017004c019800d009e01346d780b10602002c40a802306fe54f2026c04d0066002c009881500463eac00693a316422c5c454837f0e0a1824adf83b900b901368ed800a8067002c01991db030d00ce0c7804f0016003400993a3030a1b7c13088150f8249dc05f8487131e146406540138066004c9d18184802700cc00981828067002c019804f009a00cc36e826100fe4a044a68068809b00340278daf0162002c2b991db0be64cfcb15855f2c12040c06140138026002a019cb1f023e004e8ed803a801b15cc0058045164a05f40f6800d174620547d58ba70ee220344c0889b009e098436e87c123822e7405991db16e25d545bf400d8016157c0278045164a09840f6800b0c1a1f045d381eb016200342f380132e6605f45d38771101a25fc465857313261eec3d085a106e610bcc3c9130802705f45d38771101a25fc4658981127625e42b989930e421b744ee89d927662e743dd87a112ea1bdc08a97292d7216ac2d4823700e20ba425388e6801b0114592817d03da2e9c3b8880d12fe232c0f580b10ae6264c39089dd13b2013c3e0800d27662e743dd87a10dee045455d85ab0b5208dc2bb82e9062257fa006c045164a05f40f68771101a25fc465804f04c21b7400587c1085e53b4b3580690046051433f8f77061e1f7428b800d0f761e840b389610af20dcc039959f1f61002e0228573006e0134005801313260684011803302fa07b407a8ba7174616940f58963016210bc9d940338026002c0268037009e00cc1e180a50ee2142c05488088067013402280130342008c00581990306016c217806a8027013c01b800b002601140be804d0306295c4c588bb04c200cc1f080b101120c3c18c81dd0752022c03c4089ad6e0624022817d14ae263c49d9383042a0794bd5842916b100ce52b898b117604e404440138026013c0058261009a01141e186dd101a260444d8033014a03d4022804f014a2e8c4ee8037012e2dfc1e189e52a765eea052c3c3101a) (q (ReplayFast.packedGroup 6 0x240eb81db07e2012c0b381b3035200d408b88c88097464c0574017806200041bf946707ba0fec0ac81db0165000e000891b0bd617b40a7979126ca04f4001860525ea263c49d81970b4a179c2ee8485093a46140a187c512ea20ac8a0861f0cfe005c6e74047800618143018d388087036c6304039879e00e201dc0472f2200e69428000806f02e40378fbb0afa4552015d895009900a60358840804f0b6c028401d813a140c8f9401987ae0f44000401386fe010a007c0670d9e026c13d802b001e06dc2f2400f8d9e0054050400ba90600ba000c01101ce004c0278001028a00e4005813b0f3262ec4b285b90402003c00c8027087e09ac044401986220ee409d81bd02ce02c4bd292bd130a25942dc803700521e64bbc894900f6167c00c83eb26125d442f383e1284e05f200cc13b0796112c166400f8f3204ec18f850d26a601ca005c3b9001e01e2000c0190022004c000800b01790066008801303ba039c00e81d30002013c1df8019009600dc029803a8033004400980e7009e0efc00c84b50331012e01c804f0622004c1fd808706e6066409d80290ee61dec0de896502ce16843d1896b12d222ec8c5986f31de02c406a818680170044009800b002201e401c800e80170044027801301ce002c01c817d0c1a00a4041840107f601c44b28373033216843b9877b2fb21e8c058896901aa462cc77818680170044027801301ce02ec05f800b009502fe18f80b123a2466205dc0110072004c09d81bd02ce013c07380bb01624e8c13187dd0db62dc205dc011002600e41fd802902761e641c48387019a0bc2005c607216e00440058013007202ea025c04f00262dfc01c84b516f600a409d925312ca5f640de84730162033402540bba05a03a41b1813b1f6502e62148af929f601ba007c721001d00560908014816f03ec00a40a38146005205ac721018d02ce07c8014815f041400a4035806a0052055cfab0029009601280148153064c00a40a5a5960052018c031002902662478014812f133c00a40958e420e32049d1cd0029023e3909882811b387400a408ba5460052044d2cd0029021ec5c801481071c840e74081942e005203fd815002901e6abb801480ef5db400a4073ac220052038c811002901b63a1801480d71cf400a40698e220052033c70f00290196370801480bf1c842ac405b8a86005202ac8030029014e40a801480931d4c00a4033813200e2014c0552ead0096040805e8047180c317401d80aa009200ac015003a01549429791039a003a00ed89527464a140149791096a231c07381cd0a1606845d1808d16d600dcbec967f004660e4058401580a6013400a837f063260240149365290654fca6980130a16068402485ed0066010c1b3801d27462b6c0e2801f12f2260c8c5887300b6045c1aa856f0c161094273405b805217b40d781a9020e059c06c8171232635a2026c60d15820132029c011008d013654b8012808f4a14009403b83be034c009400faeba5944bbb813b2eae06f4bbd894900f6003c1f58712805300a44638182805300ec0c18029029a0574302860d0f06011c0aa80f1029606e4528817f0632520c0d09138805354fc014404986fe0c649c18ac106d2183400481a10085011e0c180490a1600a4023815d04da0134b80814c809b1694306837f0fbe18140d080430182071400b809280930574014842f028e011c8fd94cd029a08540c1826d0c0a4dec214843316b2056a023d42b005100ee5608182805300440c1400fa88200ec05a80292a1e04acbab81b70f221fd4362800e804b00943c896512b0a5d5a012c7910fea3c44bbb83f50e36543c7888303004900a60de813b037e011c02495a3005101260de950f2e021e4cacf97cf14920f72023c793278d000694280012ace0084009975d259100068cb8013312a465c0098001006212d40d040018092017412a8021232e004c06980370002011c026816306f65d42026c02101a6037c01b4047809e011c058404980420bd48d1800131520772023c3e13152074a022c77b0f0602b2018c021006200341f7850f227900c601880dd12c900c602280770061011603b91950025010e02e800d080500ee682806c80730154009402f8e420682014c8b90025009e19280290f3211341b840258f32408a006c021001a06f40e0802700760f9c01880771e950036013803b00720fbc1f38021004a003401881b7311e178c9f2878f005e0044195904720a604cc12e8043038e0654023804529ea43fa023d1770c2e45f2022c2452bfa57fc7b984670ace4522021d021209a57f482c400d836e623c0ab8043261200c42b1801106325734aa182db296a1cb4aee914502ca00348958e6d1e6e3b4c82c82b3029209143d4404382ae0404c61825d00ca0472018c17b00250096013803b00720fbc01081bf004a055c823803106021cdc3a08f8f07de00e401090470a061792018c03120d100ee1e88044804b00840df80430072009c1f78049064e00ec01285e480770bd40238232804b1b3c1938323004a06fc55881f3049e00ec05b9883208e158c72c8012809304dc01081bf0bca1b1c36581f106d63e3a023d209008b1604009404380720fbc01082130086514c93e802700ee004a021c70f0a7e259c823403ba0a60dec9844039804e0052018c0d52631009e09d83e7004e) (ReplayFast.packedGroup 5 0x6cc0048369042a5a943cb809100660cac010800b018a003c04a8511225600dc0ce8d67015a17b455d400f800a02d4b6384e30afa0162005c3e9002206cc004836903b6075c37a800b069e00349d1805e801b11dc32e400b83ae00241b481db0dea0084b1688c9048e569c32b847709cd00069d189e700720fac048826d0c1a0004008953f005d001e18c953f0015000601c83eb012209b4306801106320fbc1f880ab000258ec0038369036e04dc2f291932f6a1b3c251802d014a07cc00e80d7069e009a003c10d00720064803963b0156183419583ef07d60fc40de8175009a0d3c006800723725dec4a4863e800f06f42ed85670ac602dc04585ef067e0bac768819f007e5e8c90a8041000e22c4072813111020a144a0400d837a05d4b1d832b05660334113836b0652022c2b18ed1024a0cfc0274001807200641f8801107d600340df91df0382000404b810d0052019c04f849d0029000600783f1037e07040b3803900aa000c00c805107d6024417b8011001a0ee402394d30ef21e5c1b382d3007a008c00081a48047011c021898128da057c096816f02a616940114043808e23bc44d80431a0203845fb82631c3e5be2021d2eb01dd00f606d8043191231b40f4816a802b019c0148093002a016c032400f87e207040df803900aa000c00c805100220c641f5809105ee003402280530ede176c9b2836700c60b4c01e8067001e00a43684053a0663ab408790fb05623c22022c3eb0122526416d8024807b0154008832b07d6024417b803907e2006400683b9008a07dc01e80a7189e311406c8140807b00f40018019002e04d2028d63b2d0606fa022c5311cd239f474381c70b5d000600c83b900025e441958adb002e26044bf89791306015c10f889b1276232c8c588732a6e1bfc97a98fd0c0e02b45e88a4702221dc40538097035600f40e381c90c2e097c4b187a32df21a1cbd14017802e0ee456d898310e625e48c5803100025e44022891b024e012c029816700a1014ebc881bd0bca464c367833926ca0d9c052805280a3000448d801707722b6c4c188730096004c4bc8127231600c41bf9791008a534c3cb805100fa01a4250808108aa03ca034c07d2f220b1c2298069069e4b0c02980cf015101a6104962c80a305e400097910f2e01440db836702660b4c029849d00ce00a4289801500cb1b440368085316a096a029c0db22e101460ba83b900020cac0e08369200e013408b834f035262b40e38125009f0144bbd849d2372022c2b1804e80a305d411092c3010a0ca4163836b0ac64794027c03f0b5e067a026c8c900ca01a42a986d080970ee4018837f038a))) (q (ReplayFast.packedGroup 3 0x1400481d703b60da4001864500160314006824d1bb600dc02c8fc30c2a3efa006c00f0091002e0ed81d700421bd4005808f0bc9002e03f85e480070fa400c800100220f3c00f945f00120da4b5287970ef2076c8b681d7012200840028033038a53fc1dc81670366002c01a8a490006146437a800d002a00dc625845500ea01dc2f3804b10ea26144998adb0c4e18ac30285a502dd005605689eb00c20a145e88c01128a2ec2001c01900020fa400883cf003e517c0d9802103ae076c0058035001245b41b4809129fe01240468099003611ec051912b006e000c6b78cf5002e0672005c00107d200441e7801f28be) (q (ReplayFast.packedGroup 1 0x174aa9860b005e00942734003927a0004008837f00260fec003803080030004001802b00260042001c02b00220f3c1958001003e517c1f480210066) (ReplayFast.packedGroup 0 0x1d800100220dfc1ee80030042077c00481db027e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41172 : (runProg 6 (evenMask 217) (s41172,get4 s41172 0) p41172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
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
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h64 h78 h79 h91 h96 h106 h109 h111 h114
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s41172 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z3297 96),Z7405,(R u1 Z5 1)⟩,⟨Z891,Z4199,Z891,Z891⟩,⟨(R u96 (R Z1656 u95 95) 96),Z5164,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨(R u106 Z2391 106),Z6541,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u68 Z172 68),Z3489,(R Z7556 u64 64),(R u68 Z172 68)⟩,⟨Z1082,Z4520,Z1082,Z1082⟩,⟨(R u68 Z1864 68),Z5307,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,Z6829,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z379 68),Z3691,(R Z7735 u95 95),(R u68 Z379 68)⟩,⟨(R u96 Z1217 96),Z4718,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2004,Z5541,Z2004,Z2004⟩,⟨(R u53 Z2818 53),(R Z7015 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z653,Z3877,Z653,Z653⟩,⟨(R u91 Z1422 91),(R Z4869 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2200,Z5746,Z2200,Z2200⟩,⟨(R u57 Z3010 57),Z7188,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3325,(R Z7443 u64 64),(R u65 Z26 65)⟩,⟨(R u91 Z948 91),Z4252,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5196,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2472,Z6719,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z219 65),Z3540,(R (R Z7604 u64 64) u95 95),(R u65 Z219 65)⟩,⟨Z1118,Z4550,Z1118,Z1118⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5354,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2700,(R (R Z6853 u95 95) u111 111),Z2700,Z2700⟩⟩,⟨⟨(R Z466 u42 42),Z3754,(R Z7763 u111 111),(R Z466 u42 42)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4765 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2038,Z5581,Z2038,Z2038⟩,⟨Z2859,(R Z7067 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z669,(R Z3985 u78 78),Z669,Z669⟩,⟨Z1458,(R Z4899 u78 78),Z1458,Z1458⟩,⟨Z2242,Z5811,Z2242,Z2242⟩,⟨(R Z3074 u64 64),Z7243,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3378,Z7475,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4312,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1796,Z5233,Z1796,Z1796⟩,⟨(R Z2503 u111 111),Z6754,(R Z2503 u111 111),(R Z2503 u111 111)⟩⟩,⟨⟨Z281,Z3595,Z7662,Z281⟩,⟨Z1143,Z4617,Z1143,Z1143⟩,⟨Z1950,Z5387,Z1950,Z1950⟩,⟨(R u53 Z2735 53),Z6895,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3799,(R Z7805 u111 111),(R u4 Z551 4)⟩,⟨Z1315,(R Z4788 u78 78),Z1315,Z1315⟩,⟨Z2065,Z5677,Z2065,Z2065⟩,⟨Z2901,Z7097,Z2901,Z2901⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R Z4022 u78 78),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1508,Z5079,Z1508,Z1508⟩,⟨Z2273,Z5863,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3427,Z7510,(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z4418,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),Z5267,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,(R Z6784 u95 95),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z341 4),Z3647,Z7691,(R u4 Z341 4)⟩,⟨Z1186,Z4671,Z1186,Z1186⟩,⟨Z1973,Z5416,Z1973,Z1973⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6976,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3837,(R Z7834 u111 111),(R u68 Z590 68)⟩,⟨(R u91 Z1376 91),(R Z4825 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2173 106),Z5706,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2921 57),Z7135,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4124,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1568,Z5131,Z1568,Z1568⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6193,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3230,(R Z7340 u111 111),Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z3303 96),Z7424,(R u1 Z11 1)⟩,⟨(R u114 Z899 114),Z4211,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u1 Z1663 1),Z5176,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,(R Z6557 u111 111),Z2418,Z2418⟩⟩,⟨⟨(R u1 Z176 1),Z3496,(R Z7566 u64 64),(R u1 Z176 1)⟩,⟨Z1093,Z4535,Z1093,Z1093⟩,⟨(R u53 Z1877 53),Z5311,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2675,(R Z6838 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z392 1),Z3719,Z7744,(R u1 Z392 1)⟩,⟨(R u96 Z1226 96),Z4727,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2013,Z5556,Z2013,Z2013⟩,⟨(R u53 Z2822 53),(R Z7031 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z657,Z3881,Z657,Z657⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4874 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2213,Z5750,Z2213,Z2213⟩,⟨(R u121 Z3027 121),(R Z7193 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,Z7448,(R u65 Z31 65)⟩,⟨Z956,Z4271,Z956,Z956⟩,⟨Z1765,Z5203,Z1765,Z1765⟩,⟨(R Z2479 u64 64),(R Z6728 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z249,Z3550,(R (R Z7631 u64 64) u111 111),Z249⟩,⟨Z1124,Z4594,Z1124,Z1124⟩,⟨Z1931,Z5361,Z1931,Z1931⟩,⟨(R u114 Z2706 114),Z6870,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z493,Z3759,(R (R Z7773 u95 95) u111 111),Z493⟩,⟨(R u121 Z1280 121),(R Z4770 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,Z5585,Z2044,Z2044⟩,⟨(R Z2883 u64 64),Z7072,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z675,(R Z3993 u78 78),Z675,Z675⟩,⟨Z1472,(R Z4903 u78 78),Z1472,Z1472⟩,⟨Z2250,Z5815,Z2250,Z2250⟩,⟨Z3086,Z7249,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3386,Z7479,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z4386,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1803,Z5251,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6763 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z306 u15 15),Z3610,Z7673,(R Z306 u15 15)⟩,⟨Z1158,Z4653,Z1158,Z1158⟩,⟨Z1957,Z5399,Z1957,Z1957⟩,⟨(R u117 Z2741 117),(R Z6916 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3806,(R Z7811 u64 64),(R u4 Z560 4)⟩,⟨Z1325,(R Z4795 u78 78),Z1325,Z1325⟩,⟨Z2072,Z5689,Z2072,Z2072⟩,⟨Z2905,Z7112,Z2905,Z2905⟩⟩,⟨⟨Z773,(R Z4034 u78 78),Z773,Z773⟩,⟨Z1518,Z5086,Z1518,Z1518⟩,⟨Z2278,Z5867,Z2278,Z2278⟩,⟨(R Z3180 u64 64),Z7296,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3443,Z7516,(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z4480,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),Z5282,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R Z6790 u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z351 4),Z3671,(R (R Z7704 u64 64) u95 95),(R u4 Z351 4)⟩,⟨Z1198,Z4696,Z1198,Z1198⟩,⟨Z1977,Z5525,Z1977,Z1977⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z6989 u111 111),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z605,Z3858,(R Z7839 u64 64),Z605⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z4844 u78 78),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z5721,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R u57 Z2928 57),(R (R Z7144 u64 64) u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4154,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1644 96),Z5137,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2362,Z6361,Z2362,Z2362⟩,⟨(R Z3235 u64 64),(R Z7352 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z3308 96),(R Z7431 u111 111),(R u1 Z15 1)⟩,⟨(R u114 Z908 114),Z4226,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1698 65),Z5186,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2456,(R (R Z6597 u64 64) u95 95),Z2456,Z2456⟩⟩,⟨⟨(R u65 Z202 65),Z3503,(R Z7577 u64 64),(R u65 Z202 65)⟩,⟨Z1104,Z4539,Z1104,Z1104⟩,⟨(R Z1893 u45 45),Z5331,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2690 u50 50),Z6842,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z421 65),Z3727,(R Z7751 u111 111),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z4752 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2025 u111 111),Z5568,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2836 117),Z7042,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z661,Z3885,Z661,Z661⟩,⟨(R u96 Z1432 96),(R Z4886 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2224,Z5798,Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z7209,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3353,(R Z7452 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,Z4293,Z970,Z970⟩,⟨Z1777,Z5207,Z1777,Z1777⟩,⟨Z2493,Z6736,Z2493,Z2493⟩⟩,⟨⟨Z257,Z3582,(R Z7642 u64 64),Z257⟩,⟨Z1128,Z4602,Z1128,Z1128⟩,⟨Z1939,Z5368,Z1939,Z1939⟩,⟨Z2717,(R Z6878 u111 111),Z2717,Z2717⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3763,(R Z7787 u95 95),(R (R Z519 u15 15) u27 27)⟩,⟨Z1300,(R Z4777 u78 78),Z1300,Z1300⟩,⟨Z2052,Z5658,Z2052,Z2052⟩,⟨Z2892,Z7078,Z2892,Z2892⟩⟩,⟨⟨(R u79 Z732 79),(R Z4003 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5064,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2264 u42 42),Z5845,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3098,Z7253,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3413,Z7484,(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),Z4396,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,Z5256,Z1814,Z1814⟩,⟨(R u114 Z2599 114),Z6769,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u79 Z321 79),Z3633,Z7678,(R u79 Z321 79)⟩,⟨Z1174,Z4661,Z1174,Z1174⟩,⟨Z1963,Z5408,Z1963,Z1963⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6934,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u4 Z566 4),Z3827,(R Z7822 u64 64),(R u4 Z566 4)⟩,⟨(R Z1336 u122 122),(R Z4814 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2078,Z5698,Z2078,Z2078⟩,⟨Z2909,(R Z7119 u95 95),Z2909,Z2909⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4041 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1528 96),Z5106,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u106 Z2282 106),Z5871,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3198,Z7303,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3455,Z7525,(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z4498,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),Z5294,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6808,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z365 68),Z3677,Z7719,(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),Z4702,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1984,Z5530,Z1984,Z1984⟩,⟨(R u117 Z2788 117),(R Z6998 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z3862,(R Z7845 u64 64),(R (R Z625 u15 15) u45 45)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4848 u78 78),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z5733,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R u57 Z2947 57),(R Z7162 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4174,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1648 96),Z5144,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2370 u42 42) u45 45),Z6453,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R Z7369 u64 64) u95 95),(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R (R Z3260 u95 95) u111 111) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7439,(R u65 Z22 65)⟩,⟨Z940,Z4238,Z940,Z940⟩,⟨(R (R Z1736 u42 42) u50 50),Z5190,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2463,(R Z6669 u64 64),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z212 65),Z3528,(R Z7588 u95 95),(R u65 Z212 65)⟩,⟨Z1110,Z4544,Z1110,Z1110⟩,⟨(R u117 Z1907 117),Z5337,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u114 Z2696 114),Z6846,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z452,Z3742,(R Z7756 u111 111),Z452⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4759 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2030,Z5577,Z2030,Z2030⟩,⟨(R u117 Z2846 117),Z7058,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z665,(R Z3977 u78 78),Z665,Z665⟩,⟨Z1447,(R Z4895 u78 78),Z1447,Z1447⟩,⟨(R (R Z2237 u105 105) u111 111),Z5807,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7228,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3372,(R (R Z7460 u64 64) u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z4302,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5228,Z1789,Z1789⟩,⟨Z2497,Z6744,Z2497,Z2497⟩⟩,⟨⟨(R Z276 u78 78),Z3589,(R Z7651 u64 64),(R Z276 u78 78)⟩,⟨Z1132,Z4613,Z1132,Z1132⟩,⟨Z1946,Z5372,Z1946,Z1946⟩,⟨(R u53 Z2726 53),(R Z6883 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3787,(R (R (R Z7795 u64 64) u95 95) u111 111),(R u79 Z532 79)⟩,⟨Z1310,(R Z4782 u78 78),Z1310,Z1310⟩,⟨Z2059,Z5662,Z2059,Z2059⟩,⟨Z2896,Z7083,Z2896,Z2896⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4013 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1500,Z5072,Z1500,Z1500⟩,⟨(R u106 Z2269 106),Z5849,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3102 u122 122),Z7272,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3420,(R Z7488 u64 64),(R u4 Z151 4)⟩,⟨(R u68 Z1016 68),Z4404,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,Z5263,Z1818,Z1818⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z6778 u64 64),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨Z334,Z3641,(R Z7684 u64 64),Z334⟩,⟨(R Z1179 u95 95),Z4666,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1968,Z5412,Z1968,Z1968⟩,⟨(R u53 Z2757 53),(R Z6958 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3831,(R Z7829 u64 64),(R u68 Z583 68)⟩,⟨(R Z1340 u122 122),(R Z4821 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2082,Z5702,Z2082,Z2082⟩,⟨(R u57 Z2916 57),Z7129,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4045 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u96 Z1539 96),Z5112,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2293,Z6061,Z2293,Z2293⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7323 u95 95),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3470,(R Z7533 u95 95),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z4506,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z5303,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2662 u113 113),Z6823,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z372 68),Z3684,(R Z7726 u64 64),(R u68 Z372 68)⟩,⟨Z1212,Z4710,Z1212,Z1212⟩,⟨Z1998,Z5537,Z1998,Z1998⟩,⟨(R u53 Z2808 53),(R (R Z7008 u64 64) u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z3873,(R (R Z7850 u64 64) u111 111),(R u109 (R u79 Z640 79) 109)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4855 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2193,Z5737,Z2193,Z2193⟩,⟨Z2999,(R Z7169 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z885,Z4186,Z885,Z885⟩,⟨(R u96 Z1652 96),Z5158,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z6491 u64 64),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3292,(R Z7394 u64 64),Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z3299 96),Z7413,(R u1 Z7 1)⟩,⟨Z892,Z4200,Z892,Z892⟩,⟨(R u96 (R Z1657 u95 95) 96),Z5173,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2406,Z6545,Z2406,Z2406⟩⟩,⟨⟨(R u68 Z173 68),Z3491,(R Z7560 u64 64),(R u68 Z173 68)⟩,⟨Z1084,Z4526,Z1084,Z1084⟩,⟨Z1865,Z5308,Z1865,Z1865⟩,⟨Z2672,Z6833,Z2672,Z2672⟩⟩,⟨⟨Z384,Z3692,(R (R Z7740 u64 64) u95 95),Z384⟩,⟨(R u96 Z1219 96),Z4721,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2007,Z5552,Z2007,Z2007⟩,⟨(R u53 Z2819 53),(R Z7021 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z654,Z3878,Z654,Z654⟩,⟨(R u91 Z1423 91),(R Z4871 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2207,Z5747,Z2207,Z2207⟩,⟨(R u57 Z3011 57),Z7189,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,(R Z7444 u95 95),(R u65 Z28 65)⟩,⟨Z950,Z4266,Z950,Z950⟩,⟨(R u114 Z1750 114),Z5197,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2475 u64 64),(R Z6722 u95 95),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z228,Z3545,(R Z7615 u111 111),Z228⟩,⟨Z1119,Z4551,Z1119,Z1119⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5356,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u114 Z2703 114),(R (R Z6855 u64 64) u95 95),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u106 Z476 106),Z3756,(R Z7765 u64 64),(R u106 Z476 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4766 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2040,Z5582,Z2040,Z2040⟩,⟨Z2878,Z7069,Z2878,Z2878⟩⟩,⟨⟨Z670,(R Z3986 u78 78),Z670,Z670⟩,⟨Z1469,(R Z4900 u78 78),Z1469,Z1469⟩,⟨Z2247,Z5812,Z2247,Z2247⟩,⟨(R Z3075 u64 64),Z7246,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3382,(R Z7476 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z4374,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1797,Z5234,Z1797,Z1797⟩,⟨(R Z2504 u111 111),Z6758,(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R Z302 u15 15),Z3596,(R Z7666 u64 64),(R Z302 u15 15)⟩,⟨Z1146,Z4618,Z1146,Z1146⟩,⟨Z1951,Z5388,Z1951,Z1951⟩,⟨(R u53 Z2736 53),(R Z6898 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3800,Z7806,(R u4 Z554 4)⟩,⟨Z1317,(R Z4790 u78 78),Z1317,Z1317⟩,⟨Z2066,Z5678,Z2066,Z2066⟩,⟨Z2902,(R Z7098 u95 95),Z2902,Z2902⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4023 u78 78),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1509,Z5081,Z1509,Z1509⟩,⟨Z2274,Z5864,Z2274,Z2274⟩,⟨Z3158,(R (R Z7291 u64 64) u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3428,(R Z7511 u64 64),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z4420,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z5278,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z6787,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z345 4),Z3649,Z7693,(R u4 Z345 4)⟩,⟨Z1189,Z4672,Z1189,Z1189⟩,⟨Z1974,Z5417,Z1974,Z1974⟩,⟨(R u117 Z2781 117),(R Z6979 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3843,Z7835,(R u68 Z592 68)⟩,⟨(R u91 Z1377 91),(R Z4838 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2175 106),Z5707,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2922 57),(R Z7136 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z811,Z4126,Z811,Z811⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5134,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6253,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R Z3232 u64 64),(R Z7342 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z3305 96),Z7428,(R u1 Z12 1)⟩,⟨Z901,Z4218,Z901,Z901⟩,⟨(R u1 Z1672 1),Z5177,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6561,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩⟩,⟨⟨(R u1 Z180 1),Z3498,Z7567,(R u1 Z180 1)⟩,⟨Z1098,Z4536,Z1098,Z1098⟩,⟨(R u53 Z1881 53),Z5312,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2683,(R Z6839 u95 95),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z398 1),Z3721,(R Z7747 u64 64),(R u1 Z398 1)⟩,⟨(R u96 Z1228 96),Z4730,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2016,Z5557,Z2016,Z2016⟩,⟨(R u117 Z2833 117),(R Z7033 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z658,Z3882,Z658,Z658⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4875 u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2214,Z5751,Z2214,Z2214⟩,⟨(R u121 Z3028 121),Z7196,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,Z7449,(R u65 Z33 65)⟩,⟨(R u91 Z958 91),Z4277,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1770,Z5204,Z1770,Z1770⟩,⟨(R Z2480 u64 64),(R Z6730 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z250,Z3566,Z7633,Z250⟩,⟨Z1125,Z4595,Z1125,Z1125⟩,⟨Z1933,Z5362,Z1933,Z1933⟩,⟨(R u114 Z2707 114),(R Z6873 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3760,(R (R Z7779 u95 95) u111 111),(R (R Z514 u15 15) u27 27)⟩,⟨Z1288,(R Z4772 u78 78),Z1288,Z1288⟩,⟨Z2045,Z5586,Z2045,Z2045⟩,⟨(R Z2884 u64 64),(R Z7073 u95 95),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z676,(R Z3995 u78 78),Z676,Z676⟩,⟨Z1473,Z5057,Z1473,Z1473⟩,⟨Z2252,Z5816,Z2252,Z2252⟩,⟨Z3088,Z7250,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3388,(R Z7480 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z4387,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,Z5253,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6764,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z307 u15 15),Z3613,Z7674,(R Z307 u15 15)⟩,⟨Z1161,Z4654,Z1161,Z1161⟩,⟨Z1959,Z5400,Z1959,Z1959⟩,⟨(R u117 Z2744 117),Z6919,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3808,(R Z7814 u64 64),(R u4 Z561 4)⟩,⟨Z1326,(R Z4796 u78 78),Z1326,Z1326⟩,⟨Z2073,Z5690,Z2073,Z2073⟩,⟨Z2906,Z7114,Z2906,Z2906⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4037 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1519,Z5087,Z1519,Z1519⟩,⟨(R u106 Z2279 106),Z5868,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3181 u64 64),Z7297,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3445,Z7520,(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z4486,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),Z5283,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,Z6791,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z352 4),Z3672,Z7706,(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),Z4697,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1978,Z5527,Z1978,Z1978⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z6991 u64 64),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z607,Z3859,(R (R Z7841 u64 64) u111 111),Z607⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4845 u78 78),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z5722,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z2929 57),Z7146,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4162,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1645 96),Z5139,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2363,Z6377,Z2363,Z2363⟩,⟨Z3237,Z7358,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z3309 96),(R Z7433 u64 64),(R u1 Z16 1)⟩,⟨Z911,Z4227,Z911,Z911⟩,⟨(R (R Z1706 u105 105) u113 113),Z5187,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2458,Z6653,Z2458,Z2458⟩⟩,⟨⟨(R u65 Z206 65),Z3505,Z7582,(R u65 Z206 65)⟩,⟨Z1105,Z4540,Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z5333,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u114 Z2693 114),Z6843,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3729,(R Z7753 u64 64),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z4754 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2027 u111 111),Z5569,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2843 117),Z7043,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z662,Z3886,Z662,Z662⟩,⟨(R u96 Z1433 96),(R Z4887 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2225,Z5799,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7210,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3355,(R Z7456 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z4294,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z5223,Z1782,Z1782⟩,⟨Z2494,Z6738,Z2494,Z2494⟩⟩,⟨⟨Z264,Z3583,(R Z7643 u95 95),Z264⟩,⟨Z1129,Z4603,Z1129,Z1129⟩,⟨Z1942,Z5369,Z1942,Z1942⟩,⟨(R u53 Z2721 53),Z6879,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3764,(R (R Z7788 u95 95) u111 111),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1302,(R Z4779 u78 78),Z1302,Z1302⟩,⟨Z2053,Z5659,Z2053,Z2053⟩,⟨Z2893,(R Z7079 u111 111),Z2893,Z2893⟩⟩,⟨⟨(R u79 Z733 79),(R Z4005 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5066,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2266 u42 42),Z5846,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3099 u122 122),(R Z7254 u111 111),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3415,(R Z7485 u64 64),(R u4 Z148 4)⟩,⟨(R u68 Z1012 68),Z4401,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,Z5257,Z1815,Z1815⟩,⟨(R u114 Z2602 114),Z6773,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u79 Z322 79),Z3635,(R Z7679 u111 111),(R u79 Z322 79)⟩,⟨(R Z1176 u95 95),Z4662,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1964,Z5409,Z1964,Z1964⟩,⟨Z2753,(R Z6945 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z574 68),Z3828,(R Z7824 u111 111),(R u68 Z574 68)⟩,⟨(R Z1337 u122 122),(R Z4815 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2079,Z5699,Z2079,Z2079⟩,⟨Z2910,Z7122,Z2910,Z2910⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4042 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1530 96),Z5108,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2284 106),Z5872,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3199,(R Z7304 u111 111),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3456,Z7527,(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z4501,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),Z5295,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,(R Z6809 u95 95),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z366 68),Z3680,(R Z7720 u111 111),(R u68 Z366 68)⟩,⟨Z1209,Z4704,Z1209,Z1209⟩,⟨Z1986,Z5531,Z1986,Z1986⟩,⟨(R u117 Z2789 117),(R Z7000 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3863,(R Z7846 u111 111),(R u79 Z637 79)⟩,⟨Z1394,(R Z4850 u78 78),Z1394,Z1394⟩,⟨Z2189,Z5734,Z2189,Z2189⟩,⟨(R u57 Z2950 57),(R Z7166 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z859 u113 113),Z4177,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1649 96),Z5145,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6469,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u125 125),Z7384,(R (R (R Z3261 u95 95) u111 111) u125 125),(R (R (R Z3261 u95 95) u111 111) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z7440,(R u65 Z23 65)⟩,⟨(R Z941 u27 27),Z4241,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1737 u42 42) u50 50),Z5191,(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨Z2465,(R (R Z6705 u64 64) u111 111),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z213 65),Z3531,(R Z7594 u111 111),(R u65 Z213 65)⟩,⟨Z1114,Z4546,Z1114,Z1114⟩,⟨(R u117 Z1909 117),Z5338,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2697,(R Z6847 u64 64),Z2697,Z2697⟩⟩,⟨⟨Z461,Z3745,(R Z7758 u64 64),Z461⟩,⟨(R u121 Z1268 121),(R Z4761 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2031,Z5578,Z2031,Z2031⟩,⟨(R u117 Z2847 117),Z7062,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z666,(R Z3979 u78 78),Z666,Z666⟩,⟨Z1448,(R Z4896 u78 78),Z1448,Z1448⟩,⟨(R (R Z2238 u105 105) u111 111),Z5808,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3052,(R Z7237 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3373,(R Z7467 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z4304,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,Z5230,Z1790,Z1790⟩,⟨Z2498,(R Z6745 u111 111),Z2498,Z2498⟩⟩,⟨⟨Z277,Z3591,(R (R Z7657 u95 95) u111 111),Z277⟩,⟨Z1134,Z4614,Z1134,Z1134⟩,⟨Z1947,Z5383,Z1947,Z1947⟩,⟨(R u53 Z2728 53),Z6888,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3789,Z7797,(R u91 (R u79 Z538 79) 91)⟩,⟨Z1311,(R Z4783 u78 78),Z1311,Z1311⟩,⟨Z2060,Z5673,Z2060,Z2060⟩,⟨Z2898,(R Z7086 u95 95),Z2898,Z2898⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4015 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1505,Z5074,Z1505,Z1505⟩,⟨(R u106 Z2270 106),Z5850,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3104 u122 122),(R Z7277 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3422,Z7501,(R u4 Z152 4)⟩,⟨Z1018,Z4406,Z1018,Z1018⟩,⟨(R u4 Z1822 4),Z5264,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6781,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3642,(R (R Z7686 u64 64) u111 111),(R u4 Z335 4)⟩,⟨(R Z1180 u95 95),Z4668,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1969,Z5413,Z1969,Z1969⟩,⟨(R u53 Z2761 53),Z6965,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3832,(R (R Z7831 u64 64) u111 111),(R u68 Z586 68)⟩,⟨(R u91 Z1369 91),(R Z4822 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2097 57),Z5703,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2917 57),Z7131,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4046 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1541 96),Z5113,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u109 Z2330 109),Z6077,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7329 u111 111),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3471,(R (R Z7538 u64 64) u95 95),(R u68 Z169 68)⟩,⟨Z1070,Z4510,Z1070,Z1070⟩,⟨(R u68 Z1860 68),Z5304,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2663 u113 113),Z6825,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u68 Z373 68),Z3686,(R Z7727 u111 111),(R u68 Z373 68)⟩,⟨(R u96 Z1213 96),Z4712,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2000,Z5538,Z2000,Z2000⟩,⟨(R u53 Z2809 53),Z7009,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z3874,(R Z7851 u64 64),(R u109 (R u79 Z641 79) 109)⟩,⟨(R Z1418 u27 27),(R Z4856 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2194,Z5743,Z2194,Z2194⟩,⟨(R u57 Z3000 57),(R (R Z7171 u64 64) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z887 u50 50),Z4192,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5161,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u109 Z2382 109),Z6493,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u96 Z3294 96),(R (R Z7396 u64 64) u111 111),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z3300 96),(R Z7422 u64 64),(R u1 Z8 1)⟩,⟨Z895,Z4206,Z895,Z895⟩,⟨(R u96 Z1658 96),Z5174,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2407,Z6549,Z2407,Z2407⟩⟩,⟨⟨(R u68 Z174 68),Z3493,(R Z7563 u64 64),(R u68 Z174 68)⟩,⟨Z1088,Z4533,Z1088,Z1088⟩,⟨Z1871,Z5309,Z1871,Z1871⟩,⟨Z2673,Z6835,Z2673,Z2673⟩⟩,⟨⟨Z387,Z3696,Z7741,Z387⟩,⟨(R u96 Z1222 96),Z4722,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2009,Z5554,Z2009,Z2009⟩,⟨(R u53 Z2820 53),(R Z7026 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z655,Z3879,Z655,Z655⟩,⟨(R u91 Z1424 91),(R Z4872 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2210,Z5748,Z2210,Z2210⟩,⟨(R u57 Z3013 57),Z7191,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,Z7445,(R u65 Z29 65)⟩,⟨(R u91 Z952 91),Z4269,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5199,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R Z2477 u64 64),Z6724,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z243,Z3547,Z7618,Z243⟩,⟨Z1120,Z4552,Z1120,Z1120⟩,⟨Z1924,Z5359,Z1924,Z1924⟩,⟨(R u114 Z2704 114),(R Z6862 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u106 Z482 106),Z3757,(R (R Z7767 u64 64) u111 111),(R u106 Z482 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4767 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2041,Z5583,Z2041,Z2041⟩,⟨(R Z2880 u64 64),Z7070,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z671,(R Z3987 u78 78),Z671,Z671⟩,⟨Z1470,(R Z4901 u78 78),Z1470,Z1470⟩,⟨Z2248,Z5813,Z2248,Z2248⟩,⟨Z3084,(R Z7247 u64 64),Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3384,Z7477,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),Z4378,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1799,Z5247,Z1799,Z1799⟩,⟨(R Z2505 u111 111),Z6759,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R Z303 u15 15),Z3608,(R Z7670 u111 111),(R Z303 u15 15)⟩,⟨Z1151,Z4619,Z1151,Z1151⟩,⟨Z1952,Z5389,Z1952,Z1952⟩,⟨(R u117 Z2737 117),(R Z6900 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3801,(R Z7807 u64 64),(R u4 Z555 4)⟩,⟨Z1320,(R Z4792 u78 78),Z1320,Z1320⟩,⟨Z2068,Z5679,Z2068,Z2068⟩,⟨Z2903,Z7107,Z2903,Z2903⟩⟩,⟨⟨Z758,(R Z4024 u78 78),Z758,Z758⟩,⟨Z1510,Z5084,Z1510,Z1510⟩,⟨Z2275,Z5865,Z2275,Z2275⟩,⟨Z3177,(R Z7292 u64 64),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3430,Z7512,(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z4470,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),Z5280,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6788,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z346 4),Z3651,(R Z7694 u111 111),(R u4 Z346 4)⟩,⟨Z1192,Z4693,Z1192,Z1192⟩,⟨Z1975,Z5521,Z1975,Z1975⟩,⟨(R u117 Z2782 117),(R Z6981 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z595,Z3847,(R Z7836 u64 64),Z595⟩,⟨(R u91 Z1381 91),(R Z4840 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2177 106),Z5718,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2926 57),(R Z7139 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4142,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5135,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z6309,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3233 u64 64),Z7349,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u96 Z3306 96),Z7429,(R u1 Z13 1)⟩,⟨(R u114 Z903 114),Z4220,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u1 Z1674 1),Z5183,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,(R Z6565 u64 64),Z2454,Z2454⟩⟩,⟨⟨(R u1 Z182 1),Z3500,(R Z7575 u111 111),(R u1 Z182 1)⟩,⟨Z1100,Z4537,Z1100,Z1100⟩,⟨(R u53 Z1883 53),Z5328,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2684,Z6840,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3725,Z7748,(R u65 Z415 65)⟩,⟨Z1231,Z4732,Z1231,Z1231⟩,⟨Z2022,Z5558,Z2022,Z2022⟩,⟨(R u117 Z2834 117),(R (R Z7035 u64 64) u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z659,Z3883,Z659,Z659⟩,⟨(R u91 Z1429 91),(R Z4884 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2215,Z5752,Z2215,Z2215⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7197,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R Z7450 u111 111),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),Z4278,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1771,Z5205,Z1771,Z1771⟩,⟨Z2491,Z6732,Z2491,Z2491⟩⟩,⟨⟨Z251,Z3570,(R Z7640 u111 111),Z251⟩,⟨Z1126,Z4596,Z1126,Z1126⟩,⟨Z1935,Z5364,Z1935,Z1935⟩,⟨Z2709,Z6874,Z2709,Z2709⟩⟩,⟨⟨(R Z515 u15 15),Z3761,(R Z7782 u95 95),(R Z515 u15 15)⟩,⟨Z1289,(R Z4773 u78 78),Z1289,Z1289⟩,⟨Z2046,Z5654,Z2046,Z2046⟩,⟨(R Z2885 u64 64),Z7076,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z677,(R Z3996 u78 78),Z677,Z677⟩,⟨Z1479,Z5059,Z1479,Z1479⟩,⟨Z2259,Z5843,Z2259,Z2259⟩,⟨Z3095,Z7251,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3390,(R Z7482 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z4388,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,Z5254,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6767,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u79 Z315 79),Z3620,(R Z7675 u111 111),(R u79 Z315 79)⟩,⟨Z1165,Z4658,Z1165,Z1165⟩,⟨Z1961,Z5401,Z1961,Z1961⟩,⟨(R u117 Z2745 117),(R Z6923 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3823,(R Z7817 u64 64),(R u4 Z563 4)⟩,⟨Z1328,(R Z4797 u78 78),Z1328,Z1328⟩,⟨Z2076,Z5691,Z2076,Z2076⟩,⟨Z2907,(R Z7117 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z780 u15 15),(R Z4039 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1520,Z5103,Z1520,Z1520⟩,⟨(R u106 Z2280 106),Z5869,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3182 u64 64),Z7301,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3446,(R Z7521 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z4493,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),Z5284,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,(R Z6792 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z353 4),Z3674,(R Z7715 u111 111),(R u4 Z353 4)⟩,⟨(R Z1206 u32 32),Z4698,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1979,Z5528,Z1979,Z1979⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z6992 u95 95),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z620 u15 15),Z3860,(R Z7842 u64 64),(R Z620 u15 15)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4846 u78 78),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z5723,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R u121 Z2938 121),(R Z7151 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4169,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1646 96),Z5141,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2364,Z6379,Z2364,Z2364⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7359 u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u96 Z3310 96),Z7434,(R u1 Z18 1)⟩,⟨Z917,Z4228,Z917,Z917⟩,⟨Z1712,Z5188,Z1712,Z1712⟩,⟨Z2459,Z6657,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z207 65),Z3506,Z7586,(R u65 Z207 65)⟩,⟨Z1107,Z4541,Z1107,Z1107⟩,⟨(R u117 Z1903 117),Z5335,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 Z2694 114),Z6844,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z436 u105 105),Z3730,Z7754,(R Z436 u105 105)⟩,⟨(R u57 Z1253 57),(R Z4756 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2028 u111 111),Z5570,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2844 117),Z7053,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z663,Z3954,Z663,Z663⟩,⟨(R u96 Z1438 96),(R Z4888 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2235,Z5800,Z2235,Z2235⟩,⟨(R u121 Z3039 121),Z7217,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3357,(R Z7457 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z4298,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z5224,Z1787,Z1787⟩,⟨Z2495,(R Z6739 u95 95),Z2495,Z2495⟩⟩,⟨⟨Z270,Z3585,Z7644,Z270⟩,⟨Z1130,Z4606,Z1130,Z1130⟩,⟨Z1944,Z5370,Z1944,Z1944⟩,⟨(R u53 Z2724 53),(R Z6880 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3784,(R (R Z7790 u64 64) u95 95),(R u91 Z529 91)⟩,⟨Z1305,(R Z4780 u78 78),Z1305,Z1305⟩,⟨Z2056,Z5660,Z2056,Z2056⟩,⟨Z2894,Z7080,Z2894,Z2894⟩⟩,⟨⟨(R u79 Z736 79),(R Z4006 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1498 u125 125),Z5070,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2267,Z5847,Z2267,Z2267⟩,⟨(R Z3100 u122 122),Z7255,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3417,(R Z7486 u111 111),(R u4 Z149 4)⟩,⟨(R u68 Z1013 68),Z4402,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,Z5259,Z1816,Z1816⟩,⟨(R u114 Z2605 114),Z6775,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u79 Z327 79),Z3637,(R Z7681 u64 64),(R u79 Z327 79)⟩,⟨(R Z1177 u95 95),Z4663,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1965,Z5410,Z1965,Z1965⟩,⟨(R u53 Z2755 53),Z6953,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3829,(R Z7826 u64 64),(R u68 Z577 68)⟩,⟨(R Z1338 u122 122),(R Z4817 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2080,Z5700,Z2080,Z2080⟩,⟨Z2911,(R Z7127 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R Z784 u32 32),(R Z4043 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1531,Z5110,Z1531,Z1531⟩,⟨Z2285,Z5989,Z2285,Z2285⟩,⟨Z3200,(R Z7306 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3458,(R Z7528 u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),Z4502,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),Z5296,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2660 u113 113),Z6819,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z367 68),Z3682,(R Z7722 u64 64),(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),Z4705,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1988,Z5533,Z1988,Z1988⟩,⟨Z2806,(R Z7001 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z3866,(R (R Z7847 u64 64) u111 111),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1409,(R Z4852 u78 78),Z1409,Z1409⟩,⟨Z2190,Z5735,Z2190,Z2190⟩,⟨(R u57 Z2953 57),(R Z7167 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z864,Z4178,Z864,Z864⟩,⟨(R u96 Z1650 96),Z5146,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u109 Z2376 109),Z6471,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),(R Z7387 u64 64),(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R Z7441 u111 111),(R u65 Z24 65)⟩,⟨(R Z942 u27 27),Z4246,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 Z1743 106),Z5192,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2467,Z6716,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z214 65),Z3533,(R Z7596 u64 64),(R u65 Z214 65)⟩,⟨Z1116,Z4548,Z1116,Z1116⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5339,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2698,(R Z6850 u95 95),Z2698,Z2698⟩⟩,⟨⟨(R Z462 u42 42),Z3749,(R Z7760 u111 111),(R Z462 u42 42)⟩,⟨(R u121 Z1270 121),(R Z4763 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2032,Z5579,Z2032,Z2032⟩,⟨(R u117 Z2848 117),Z7064,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z667,(R Z3982 u78 78),Z667,Z667⟩,⟨Z1449,(R Z4897 u78 78),Z1449,Z1449⟩,⟨(R Z2239 u105 105),Z5809,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3072,Z7238,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3375,(R Z7471 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z4306,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1791,Z5231,Z1791,Z1791⟩,⟨(R Z2501 u111 111),Z6746,(R Z2501 u111 111),(R Z2501 u111 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3593,(R (R Z7659 u64 64) u95 95),(R Z279 u78 78)⟩,⟨Z1135,Z4615,Z1135,Z1135⟩,⟨Z1948,Z5385,Z1948,Z1948⟩,⟨(R u53 Z2729 53),Z6891,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z546,Z3791,(R Z7800 u111 111),Z546⟩,⟨Z1313,(R Z4785 u78 78),Z1313,Z1313⟩,⟨Z2061,Z5675,Z2061,Z2061⟩,⟨Z2899,Z7089,Z2899,Z2899⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),(R Z4016 u78 78),(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1506,Z5076,Z1506,Z1506⟩,⟨(R u106 Z2271 106),Z5851,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7279,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3424,Z7502,(R u4 Z153 4)⟩,⟨Z1023,Z4409,Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5265,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6782,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u4 Z339 4),Z3644,(R Z7687 u64 64),(R u4 Z339 4)⟩,⟨(R Z1181 u95 95),Z4669,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1971,Z5414,Z1971,Z1971⟩,⟨(R u53 Z2762 53),(R Z6968 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3833,(R Z7832 u64 64),(R u68 Z587 68)⟩,⟨(R u91 Z1370 91),(R Z4823 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2099 57),Z5704,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2918 57),Z7133,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4047 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1544,Z5114,Z1544,Z1544⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z6129,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z7334 u95 95),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3472,Z7540,(R u68 Z170 68)⟩,⟨Z1076,Z4511,Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z5305,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2665 u113 113),(R Z6826 u111 111),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u68 Z377 68),Z3689,(R Z7730 u111 111),(R u68 Z377 68)⟩,⟨Z1215,Z4714,Z1215,Z1215⟩,⟨Z2001,Z5539,Z2001,Z2001⟩,⟨(R u53 Z2810 53),Z7010,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u109 Z644 109),Z3875,(R (R Z7852 u64 64) u111 111),(R u109 Z644 109)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4857 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2196,Z5744,Z2196,Z2196⟩,⟨(R u57 Z3001 57),(R Z7172 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z888 u50 50),Z4197,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z5162,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R u106 Z2385 106),(R Z6533 u95 95),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3295,(R Z7397 u64 64),Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3301,Z7423,(R u1 Z10 1)⟩,⟨(R u114 Z897 114),Z4210,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1659,Z5175,Z1659,Z1659⟩,⟨Z2409,Z6553,Z2409,Z2409⟩⟩,⟨⟨Z175,Z3495,(R (R Z7565 u64 64) u111 111),Z175⟩,⟨Z1090,Z4534,Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z5310,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2674,(R Z6836 u111 111),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z389 1),Z3706,Z7742,(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),Z4726,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2010,Z5555,Z2010,Z2010⟩,⟨(R u53 Z2821 53),(R Z7030 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z656,Z3880,Z656,Z656⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4873 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2212,Z5749,Z2212,Z2212⟩,⟨(R u121 Z3026 121),Z7192,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,Z7447,(R u65 Z30 65)⟩,⟨(R u91 Z954 91),Z4270,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5201,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R Z2478 u64 64),Z6725,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z248,Z3548,(R Z7626 u64 64),Z248⟩,⟨Z1123,Z4593,Z1123,Z1123⟩,⟨Z1926,Z5360,Z1926,Z1926⟩,⟨(R u114 Z2705 114),Z6869,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R Z487 u78 78),Z3758,(R Z7768 u64 64),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),(R Z4768 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,Z5584,Z2042,Z2042⟩,⟨(R Z2881 u64 64),Z7071,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z672,(R Z3988 u78 78),Z672,Z672⟩,⟨Z1471,(R Z4902 u78 78),Z1471,Z1471⟩,⟨Z2249,Z5814,Z2249,Z2249⟩,⟨Z3085,(R Z7248 u95 95),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3385,(R Z7478 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z4385,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,Z5249,Z1802,Z1802⟩,⟨Z2506,(R Z6761 u111 111),Z2506,Z2506⟩⟩,⟨⟨Z304,Z3609,(R Z7672 u64 64),Z304⟩,⟨Z1152,Z4620,Z1152,Z1152⟩,⟨Z1954,Z5398,Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z6907,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3803,Z7810,(R u4 Z557 4)⟩,⟨Z1322,(R Z4794 u78 78),Z1322,Z1322⟩,⟨Z2070,Z5688,Z2070,Z2070⟩,⟨Z2904,Z7108,Z2904,Z2904⟩⟩,⟨⟨Z771,(R Z4029 u78 78),Z771,Z771⟩,⟨Z1517,Z5085,Z1517,Z1517⟩,⟨Z2276,Z5866,Z2276,Z2276⟩,⟨(R Z3179 u64 64),Z7295,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3441,(R Z7513 u95 95),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),Z4478,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),Z5281,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6789,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z347 4),Z3665,(R Z7696 u64 64),(R u4 Z347 4)⟩,⟨Z1195,Z4694,Z1195,Z1195⟩,⟨Z1976,Z5523,Z1976,Z1976⟩,⟨(R u117 Z2783 117),Z6986,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z599,Z3854,(R Z7837 u111 111),Z599⟩,⟨(R u91 Z1387 91),(R Z4842 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2180 106),Z5720,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2927 57),(R Z7141 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4146,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1643 96),Z5136,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,Z6325,Z2348,Z2348⟩,⟨(R Z3234 u64 64),(R Z7350 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3307,Z7430,(R u1 Z14 1)⟩,⟨(R u114 Z905 114),Z4225,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u65 Z1689 65),Z5185,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2455,(R Z6577 u95 95),Z2455,Z2455⟩⟩,⟨⟨(R u1 Z186 1),Z3501,Z7576,(R u1 Z186 1)⟩,⟨Z1101,Z4538,Z1101,Z1101⟩,⟨(R u53 Z1887 53),Z5329,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2689 u50 50),Z6841,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z418 65),Z3726,Z7749,(R u65 Z418 65)⟩,⟨Z1235,(R Z4751 u78 78),Z1235,Z1235⟩,⟨(R Z2024 u111 111),Z5567,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2835 117),Z7038,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z660,Z3884,Z660,Z660⟩,⟨(R u96 Z1431 96),(R Z4885 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2223,Z5797,Z2223,Z2223⟩,⟨(R u121 Z3036 121),Z7205,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3352,Z7451,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z4286,Z966,Z966⟩,⟨Z1773,Z5206,Z1773,Z1773⟩,⟨Z2492,Z6733,Z2492,Z2492⟩⟩,⟨⟨Z254,Z3581,Z7641,Z254⟩,⟨Z1127,Z4601,Z1127,Z1127⟩,⟨Z1937,Z5366,Z1937,Z1937⟩,⟨Z2710,(R Z6877 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3762,(R (R Z7786 u64 64) u95 95),(R (R Z518 u15 15) u27 27)⟩,⟨Z1299,(R Z4775 u78 78),Z1299,Z1299⟩,⟨Z2050,Z5656,Z2050,Z2050⟩,⟨Z2890,Z7077,Z2890,Z2890⟩⟩,⟨⟨Z678,(R Z4001 u78 78),Z678,Z678⟩,⟨(R (R Z1495 u95 95) u125 125),Z5061,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2261,Z5844,Z2261,Z2261⟩,⟨Z3097,Z7252,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3412,(R Z7483 u111 111),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z4394,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,Z5255,Z1813,Z1813⟩,⟨(R u114 Z2598 114),Z6768,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u79 Z316 79),Z3632,(R Z7677 u64 64),(R u79 Z316 79)⟩,⟨Z1167,Z4660,Z1167,Z1167⟩,⟨Z1962,Z5402,Z1962,Z1962⟩,⟨(R u117 Z2751 117),(R Z6929 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3826,(R Z7820 u111 111),(R u4 Z564 4)⟩,⟨Z1331,(R Z4798 u78 78),Z1331,Z1331⟩,⟨Z2077,Z5692,Z2077,Z2077⟩,⟨Z2908,Z7118,Z2908,Z2908⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4040 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1527 96),Z5104,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2281 106),Z5870,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3183,Z7302,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3451,(R Z7522 u95 95),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z4494,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),Z5293,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z6800,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z361 68),Z3675,Z7718,(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),Z4701,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1982,Z5529,Z1982,Z1982⟩,⟨(R u117 Z2787 117),Z6995,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z3861,(R Z7843 u111 111),(R (R Z621 u15 15) u45 45)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4847 u78 78),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z5724,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),Z7159,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z4170,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1647 96),Z5143,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2368,Z6409,Z2368,Z2368⟩,⟨(R (R Z3259 u95 95) u125 125),(R Z7361 u64 64),(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3311,Z7438,(R u65 Z20 65)⟩,⟨(R Z938 u27 27),Z4233,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1734 u42 42),Z5189,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2461,(R Z6661 u111 111),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z208 65),Z3527,(R Z7587 u64 64),(R u65 Z208 65)⟩,⟨Z1108,Z4542,Z1108,Z1108⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5336,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u114 Z2695 114),(R Z6845 u111 111),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z440,Z3732,Z7755,Z440⟩,⟨(R u57 Z1254 57),(R Z4757 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2029 u111 111),Z5571,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2845 117),Z7056,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z664,Z3962,Z664,Z664⟩,⟨(R u96 Z1439 96),(R Z4894 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2236 u105 105) u111 111),Z5801,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7227,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3359,(R (R Z7458 u95 95) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z4301,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z5226,Z1788,Z1788⟩,⟨Z2496,Z6742,Z2496,Z2496⟩⟩,⟨⟨(R Z275 u78 78),Z3586,(R Z7649 u111 111),(R Z275 u78 78)⟩,⟨Z1131,Z4609,Z1131,Z1131⟩,⟨Z1945,Z5371,Z1945,Z1945⟩,⟨(R u53 Z2725 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3786,(R (R Z7791 u95 95) u111 111),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1308,(R Z4781 u78 78),Z1308,Z1308⟩,⟨Z2058,Z5661,Z2058,Z2058⟩,⟨Z2895,(R Z7081 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z742 79),(R Z4007 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5071,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2268 u42 42),Z5848,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3101 u122 122),(R Z7256 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3418,(R (R Z7487 u64 64) u111 111),(R u4 Z150 4)⟩,⟨(R u68 Z1015 68),Z4403,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1817,Z5261,Z1817,Z1817⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z6776 u111 111),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨Z330,Z3639,(R Z7682 u111 111),Z330⟩,⟨Z1178,Z4664,Z1178,Z1178⟩,⟨Z1966,Z5411,Z1966,Z1966⟩,⟨(R u53 Z2756 53),(R Z6956 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3830,(R Z7827 u111 111),(R u68 Z581 68)⟩,⟨(R Z1339 u122 122),(R Z4819 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2081,Z5701,Z2081,Z2081⟩,⟨(R u57 Z2914 57),(R Z7128 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4044 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1537 96),Z5111,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2287,Z6005,Z2287,Z2287⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7317 u111 111),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3469,(R Z7530 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z4503,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z5297,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2661 u113 113),(R Z6820 u95 95),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z371 68),Z3683,(R Z7724 u111 111),(R u68 Z371 68)⟩,⟨Z1211,Z4708,Z1211,Z1211⟩,⟨Z1995,Z5535,Z1995,Z1995⟩,⟨(R u53 Z2807 53),(R (R Z7006 u95 95) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z639 79),Z3868,(R Z7848 u64 64),(R u79 Z639 79)⟩,⟨Z1410,(R Z4854 u78 78),Z1410,Z1410⟩,⟨Z2191,Z5736,Z2191,Z2191⟩,⟨(R (R Z2972 u42 42) u50 50),Z7168,(R (R Z2972 u42 42) u50 50),(R (R Z2972 u42 42) u50 50)⟩⟩,⟨⟨Z869,Z4182,Z869,Z869⟩,⟨(R u96 Z1651 96),Z5147,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z6489 u64 64),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3291,(R Z7391 u64 64),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,Z7442,(R u65 Z25 65)⟩,⟨(R u91 Z945 91),Z4250,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u114 Z1744 114),Z5194,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2469,Z6718,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z218 65),Z3534,(R (R Z7602 u95 95) u111 111),(R u65 Z218 65)⟩,⟨Z1117,Z4549,Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z5352,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2699,(R Z6852 u95 95),Z2699,Z2699⟩⟩,⟨⟨(R Z464 u42 42),Z3753,(R Z7762 u64 64),(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),(R Z4764 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,Z5580,Z2033,Z2033⟩,⟨Z2857,(R Z7065 u111 111),Z2857,Z2857⟩⟩,⟨⟨Z668,(R Z3984 u78 78),Z668,Z668⟩,⟨Z1450,(R Z4898 u78 78),Z1450,Z1450⟩,⟨(R (R Z2241 u105 105) u111 111),Z5810,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R Z3073 u64 64),Z7242,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3376,Z7474,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4310,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1792,Z5232,Z1792,Z1792⟩,⟨(R Z2502 u111 111),(R Z6747 u64 64),(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3594,Z7661,(R Z280 u78 78)⟩,⟨Z1137,Z4616,Z1137,Z1137⟩,⟨Z1949,Z5386,Z1949,Z1949⟩,⟨(R u53 Z2732 53),(R Z6892 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3795,Z7803,(R u4 Z548 4)⟩,⟨Z1314,(R Z4787 u78 78),Z1314,Z1314⟩,⟨Z2062,Z5676,Z2062,Z2062⟩,⟨Z2900,Z7093,Z2900,Z2900⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R Z4021 u78 78),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1507,Z5077,Z1507,Z1507⟩,⟨(R u106 Z2272 106),Z5852,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3425,Z7506,(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z4414,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),Z5266,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z6783,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u4 Z340 4),Z3645,(R Z7688 u95 95),(R u4 Z340 4)⟩,⟨Z1182,Z4670,Z1182,Z1182⟩,⟨Z1972,Z5415,Z1972,Z1972⟩,⟨(R u53 Z2763 53),(R Z6970 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3835,Z7833,(R u68 Z589 68)⟩,⟨(R u91 Z1375 91),(R Z4824 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2105 u42 42) u45 45),Z5705,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u57 Z2920 57),(R Z7134 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4122,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1551 u78 78),Z5129,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z6145,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨Z3211,Z7339,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3488,Z7541,(R u68 Z171 68)⟩,⟨Z1079,Z4518,Z1079,Z1079⟩,⟨(R u68 Z1863 68),Z5306,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,(R Z6828 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z378 68),Z3690,(R (R Z7731 u64 64) u111 111),(R u68 Z378 68)⟩,⟨(R u96 Z1216 96),Z4716,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2002,Z5540,Z2002,Z2002⟩,⟨(R u53 Z2817 53),(R Z7013 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u109 Z645 109),Z3876,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z4858 u78 78),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R u57 Z3002 57),Z7178,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z889 u50 50),Z4198,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5163,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u106 Z2386 106),Z6537,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3296,Z7403,Z3296,Z3296⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41172 ok41172)
