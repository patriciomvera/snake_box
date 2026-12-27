import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s24954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1116994972773449786) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232238784527) (lf 9372063008604333998182) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 1153022669206519822) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793767374980) (lf 117658348478550) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 8486340039101441851438) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775721031) (lf 846758100450377748) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 8560289131788860375062) (lf 8389599349) (lf 8389599349))) (node (node (lf 1204243) (lf 138546787041285) (lf 1204243) (lf 1204243)) (node (lf 136351858360472) (lf 963882476215304246) (lf 136351858360472) (lf 136351858360472)) (node (lf 140202699612367) (lf 140754333990944) (lf 140202699612367) (lf 140202699612367)) (node (lf 14093884496544902529118) (lf 1153022671488221232) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698373275) (lf 1144034160575987717) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 8486529196882861523002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 6644531288) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1144027565653999694) (lf 7046766629) (lf 7046766629)) (node (lf 8191291231262545068174) (lf 1022401787203895308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 140747018567694) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206973497100812292) (lf 95666571755566) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1450033) (lf 117653515976756) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 1022418280549646358) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 7674638256163890004000) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836929063844724740) (lf 1144016568860000314) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389107765) (lf 1135024762163740726) (lf 8389107765) (lf 8389107765)) (node (lf 843875) (lf 882796793074057254) (lf 843875) (lf 843875)) (node (lf 1157564759124410608) (lf 7674737348549831868472) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 87971266199692) (lf 1135033558995271782) (lf 87971266199692) (lf 87971266199692)) (node (lf 5436416069) (lf 9298185946023162839116) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063176) (lf 1153003977374351372) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424567))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 10994520702000933650442) (lf 1144039660281905252) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16174948559) (lf 124803965714444) (lf 16174948559) (lf 16174948559)) (node (lf 132506789224625) (lf 8191291198819703324692) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96217938927759) (lf 102263641554996) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959873587) (lf 1144026463994478644) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 792718203456716826) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 1153029267484344352) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 963857191810515078) (lf 1144026463994478597) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499761) (lf 1144040757645852726) (lf 499761) (lf 499761)) (node (lf 9003074085041039229124) (lf 1022420481854636088) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178765) (lf 1153035866433257532) (lf 3178765) (lf 3178765))) (node (node (lf 8191075032088930599054) (lf 1135002774213197870) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13758980291) (lf 9371981930616901648462) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 8191246158425383026700) (lf 2056429) (lf 2056429)) (lf 3457357))) (node (node (node (lf 335889) (lf 131950455947269) (lf 335889) (lf 335889)) (node (lf 11879620749) (lf 1144009971319865390) (lf 11879620749) (lf 11879620749)) (node (lf 14698602707) (lf 846754801915494414) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 8560117995003019984918) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 136348502523956) (lf 3288473613) (lf 3288473613)) (node (lf 3825655831) (lf 1144040757645852724) (lf 3825655831) (lf 3825655831)) (node (lf 69825364451407) (lf 1022413883174158368) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072827) (lf 1153018272770555942) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 1026938371845161046) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 9150512904345811009594) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 140754334220348) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293461) (lf 999907975236386886) (lf 3293461) (lf 3293461))) (node (node (lf 11476967587) (lf 113260301500470) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947084) (lf 9150666042126304673878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 5903651735997144842254) (lf 7584194637) (lf 7584194637)) (lf 3359067)))) (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 783718705347707014) (lf 981896879556739148) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644900102929465358) (lf 137998105337868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 891790797451083790) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812062219) (lf 131951999451141) (lf 1812062219) (lf 1812062219)) (node (lf 25841409253391) (lf 9371783754641110941742) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232641372183) (lf 999880487781253140) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 6789194537325686030362) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 918836587625283642) (lf 10134659219) (lf 10134659219)) (node (lf 4094124059) (lf 1144026463994478646) (lf 4094124059) (lf 4094124059)) (node (lf 140202699514015) (lf 846766896543399972) (lf 140202699514015) (lf 140202699514015)) (node (lf 1153061709118619870) (lf 1153030368069730352) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 8043618172539877081226) (lf 1080989262411497477) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 118211393167559) (lf 9371972912422530613306) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 17181728856) (lf 136905372803303) (lf 136905372803303)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 1080981568917209174) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 1022407284762116108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992464) (lf 5903633724897170210836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155211) (lf 927837185984806917) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795094032) (lf 139646432886836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882073) (lf 1022431474689376278) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798679) (lf 1153018272367902752) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253525) (lf 927853682484691020) (lf 1253525) (lf 1253525)) (node (lf 2072765) (lf 1080983764853276726) (lf 2072765) (lf 2072765)) (node (lf 1892579) (lf 140754334040102) (lf 1892579) (lf 1892579)) (node (lf 3260675) (lf 8191291218610912624696) (lf 3260675) (lf 3260675))) (node (node (lf 103364831641740) (lf 1144046255808168048) (lf 103364831641740) (lf 103364831641740)) (node (lf 7047159881) (lf 8412679181188222074958) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579047833768) (lf 7674566187574735667212) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 1400971) (lf 1144040759793533030) (lf 1400971) (lf 1400971)) (node (lf 16174948557) (lf 666610816820346894) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 6493974572352735019030) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 113811198828687) (lf 117653515960325) (lf 113811198828687) (lf 113811198828687)) (node (lf 102266595197074) (lf 1117010363385823284) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610245001371) (lf 882790196004290586) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303956185273) (lf 8560181050895361425440) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3825410071) (lf 1026933973798649934) (lf 3825410071) (lf 3825410071)) (node (lf 401441) (lf 1135043453861691446) (lf 401441) (lf 401441)) (node (lf 1892455) (lf 101161714253880) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 140750105575484) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 112160789856308) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 8412697199984778100822) (lf 14698537163) (lf 14698537163)) (node (lf 2056431) (lf 1044912086343942156) (lf 2056431) (lf 2056431)) (lf 3178833))) (node (node (node (lf 598057) (lf 95668115922990) (lf 598057) (lf 598057)) (node (lf 15906250893) (lf 981880382318624814) (lf 15906250893) (lf 15906250893)) (node (lf 14698569875) (lf 124804099932174) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 8191201127926667378710) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 102263641554998) (lf 5436219409) (lf 5436219409)) (node (lf 93696104703966975552176150) (lf 1144050653250650164) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967070927) (lf 1022420480244023328) (lf 14967070927) (lf 14967070927)) (node (lf 2072701) (lf 1153024869840420902) (lf 2072701) (lf 2072701))) (node (node (lf 1270046982567772170) (lf 1135024762902249558) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11953940561512800755716) (lf 8412679170193105797178) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454243941) (lf 1044942872669610052) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227927) (lf 1153049061244076102) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 126454441230390) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 9372062999808240975958) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 7305631307199385174030) (lf 16980517101) (lf 16980517101)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 1144026466142371916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609573945543) (lf 138001326563388) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114734831) (lf 1153030365788028942) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 138549069316101) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 9371909855430677545006) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631447) (lf 693636812631130134) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040053) (lf 891797394520850458) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 981886982408585274) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486450842) (lf 1080977167783411766) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17248805025) (lf 1022431475628900388) (lf 17248805025) (lf 17248805025)) (node (lf 17249067261) (lf 140749300269104) (lf 17249067261) (lf 17249067261))) (node (node (lf 10403094669) (lf 1117018060974129252) (lf 10403094669) (lf 10403094669)) (node (lf 8486430125394151096454) (lf 9371981919621785370682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 140753059471464) (lf 136904835915945) (lf 136904835915945)) (lf 3227943))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 1026940572411920474) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434513) (lf 1022413881831981068) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 1153018271562596372) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13758505101) (lf 1035923580867362862) (lf 13758505101) (lf 13758505101)) (node (lf 132503030849705) (lf 981886979388424244) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691900403601495359512) (lf 1044959918186889238) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130791) (lf 828750298272432160) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 1026932871938015237) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450607) (lf 1035953265466703926) (lf 450607) (lf 450607)) (node (lf 57731139018789) (lf 882802290632196144) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 999900278654992440) (lf 3547567) (lf 3547567))) (node (node (lf 88521357582479) (lf 1144050653854679160) (lf 88521357582479) (lf 88521357582479)) (node (lf 14027399365) (lf 9298122896727891165262) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 792710506137124876) (lf 893003) (lf 893003)) (lf 3260741))) (node (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1135043456143425656) (lf 12550758563) (lf 12550758563)) (node (lf 16174948497) (lf 720654012348891150) (lf 16174948497) (lf 16174948497)) (node (lf 974965) (lf 7305658333195195957270) (lf 974965) (lf 974965))) (node (node (lf 7600842271574581174406) (lf 125351036878853) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 31339638464533) (lf 1144034160575987764) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126020317460381850) (lf 84669039869978) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1121531563521933496) (lf 1044923081460219936) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5972893717) (lf 1080977169327194190) (lf 5972893717) (lf 5972893717)) (node (lf 3825606689) (lf 8412634134196832010298) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563297027211302) (lf 140752723574840) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 936857580050448454) (lf 3244303) (lf 3244303))) (node (node (lf 1319071) (lf 125354929586228) (lf 1319071) (lf 1319071)) (node (lf 8043708269824413548682) (lf 8486529212276024311894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859755) (lf 5903633721598635327502) (lf 1859755) (lf 1859755)) (lf 3342673))) (node (node (node (lf 1384583) (lf 10604306486) (lf 1384583) (lf 1384583)) (node (lf 15906349197) (lf 1116988373153005614) (lf 15906349197) (lf 15906349197)) (node (lf 14094467220) (lf 675621314609987604) (lf 14094467220) (lf 14094467220)) (node (lf 2056419) (lf 8191246163922941165590) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 113258757996598) (lf 14026940559) (lf 14026940559)) (node (lf 8120639543) (lf 963872580610506806) (lf 8120639543) (lf 8120639543)) (node (lf 17114587351) (lf 1022431475360464928) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347516) (lf 1153035864956862502) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671579283) (lf 1026940570734198874) (lf 10671579283) (lf 10671579283)) (node (lf 15369576645) (lf 9298122885732774887482) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755017) (lf 999907975571947590) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195163) (lf 140751447752784) (lf 3195163) (lf 3195163))) (node (node (lf 88255274414891845003001860) (lf 139648580960310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062963875027697860) (lf 9371981937213971415130) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676941) (lf 7674593210272011567118) (lf 15906676941) (lf 15906676941)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 1035941174596911182) (lf 3825541159) (lf 3825541159)) (node (lf 122609573945487) (lf 1022398488668962828) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911055) (lf 999877188910776334) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 139648581034110) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 9372026949020989390894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068439) (lf 747680008159674390) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 747685504979615776) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1080966174210916410) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 1026938369496236086) (lf 1548349) (lf 1548349)) (node (lf 17181687968) (lf 1044959919126413348) (lf 17181687968) (lf 17181687968)) (node (lf 141304224751857) (lf 846777890921480248) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12684894357) (lf 1080990361923141637) (lf 12684894357) (lf 12684894357)) (node (lf 4899528773) (lf 9298276008120105762874) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 1152999579327774732) (lf 136904835899593) (lf 136904835899593)) (lf 3211569))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 1135026963469008986) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226540187664) (lf 1022420478901846028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856689) (lf 1153029266679037972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961593089371192508422) (lf 1144009971790233646) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080961229026295952) (lf 1116994970222805044) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52233044189267) (lf 1022405086678351898) (lf 52233044189267) (lf 52233044189267)) (node (lf 16577781975) (lf 1153022670414479392) (lf 16577781975) (lf 16577781975))) (node (node (lf 711652314142883974) (lf 1080976069815566412) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523309111) (lf 1144039658134208566) (lf 8523309111) (lf 8523309111)) (node (lf 107598678076771388835266596) (lf 1044959919931719728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227913) (lf 891816086218522684) (lf 3227913) (lf 3227913))) (node (node (lf 122606218076311) (lf 95668115259438) (lf 122606218076311) (lf 122606218076311)) (node (lf 5302231115) (lf 9298140911126400680014) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 1153022669072302092) (lf 811083) (lf 811083)) (lf 3260743))) (node (node (node (lf 139269) (lf 9060122629) (lf 139269) (lf 139269)) (node (lf 11879669901) (lf 927837185984856110) (lf 11879669901) (lf 11879669901)) (node (lf 1761491) (lf 747675610113163278) (lf 1761491) (lf 1761491)) (node (lf 974899) (lf 7305739397988488773654) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 131948911951877) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 1135032458745249844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 191323345494092) (lf 1022407286104293408) (lf 191323345494092) (lf 191323345494092)) (node (lf 1024123) (lf 1153024869706203172) (lf 1024123) (lf 1024123))) (node (node (lf 10268893333) (lf 1144027563506122757) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 9371864826031473524794) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 103360737509436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178773) (lf 1153035867104346182) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 138549069316148) (lf 1335331) (lf 1335331)) (node (lf 51132727140365) (lf 8855473100950141190230) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 7674521152677973508110) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3227993))) (node (node (node (lf 1646737) (lf 112160790339660) (lf 1646737) (lf 1646737)) (node (lf 1062952877965000844) (lf 7600896323561772761134) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16376168596) (lf 738671709393289236) (lf 16376168596) (lf 16376168596)) (node (lf 1859763) (lf 1153035863883120662) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 126452897726518) (lf 11879587985) (lf 11879587985)) (node (lf 8120639529) (lf 1080966172666970166) (lf 8120639529) (lf 8120639529)) (node (lf 17114587295) (lf 124805307924512) (lf 17114587295) (lf 17114587295)) (node (lf 1153060609606975724) (lf 7674674293757002055728) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 1080983766396960858) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 8855419042361449857082) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738601) (lf 140754334302278) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211553) (lf 17180622936) (lf 3211553) (lf 3211553))) (node (node (lf 1026913085091496068) (lf 981886983952089146) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062963875027648652) (lf 9372026978707803340900) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941709) (lf 7305739393590442262542) (lf 1941709) (lf 1941709)) (lf 3424613))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1135009371282964538) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232104501263) (lf 9298276037806919712880) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210991) (lf 1153024868229808142) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 119857371734106) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 8855274920576303972398) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 882786897469407252) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131109) (lf 1153049058022850582) (lf 8121131109) (lf 8121131109))) (node (node (lf 1543675923) (lf 138547525812278) (lf 1543675923) (lf 1543675923)) (node (lf 136351858360472) (lf 1026932871938015286) (lf 136351858360472) (lf 136351858360472)) (node (lf 140202699579599) (lf 1022408385884373028) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358953183) (lf 1153024870511509552) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 102815008776339) (lf 1144034161180262490) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217821732469624815622) (lf 8855464078357723643962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 124809468690520) (lf 132506789404901) (lf 132506789404901)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 981902377114878038) (lf 3825606697) (lf 3825606697)) (node (lf 8781587041621250719886) (lf 720652912837263372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762097385646) (lf 8560289127390813863950) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9887797105876965343236) (lf 837765197262700590) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 119852807667764) (lf 7583703087) (lf 7583703087)) (node (lf 1108003719927611542) (lf 846759199962005526) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800679) (lf 792721501253402656) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243022086067363844) (lf 1144016568389681159) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1548475) (lf 1144031961552699446) (lf 1548475) (lf 1548475)) (node (lf 811075) (lf 124805710544934) (lf 811075) (lf 811075)) (node (lf 3162371) (lf 891813887195267128) (lf 3162371) (lf 3162371))) (node (node (lf 103364831690900) (lf 1144040758250029158) (lf 103364831690900) (lf 103364831690900)) (node (lf 5973286981) (lf 9371972922318135263308) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063144) (lf 6493974566855176880140) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359035))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 1433771) (lf 1080990365010231398) (lf 1433771) (lf 1433771)) (node (lf 14027448465) (lf 1044912086344032268) (lf 14027448465) (lf 14027448465)) (node (lf 141303419117745) (lf 1153035863748902932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 96217938911371) (lf 112155286732805) (lf 96217938911371) (lf 96217938911371)) (node (lf 92484965266054652776169490) (lf 1035941170838618164) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584816600607743361050) (lf 828747000475746330) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466033208) (lf 7674737335355692335136) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 1144026464598868044) (lf 1253401) (lf 1253401)) (node (lf 499745) (lf 1117024657037197366) (lf 499745) (lf 499745)) (node (lf 9003074085041039229092) (lf 882806688678707256) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 999902477678215228) (lf 3195149) (lf 3195149))) (node (node (lf 999887088878043286) (lf 1144009973467955246) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14698520779) (lf 9372026966613175435342) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 8560181039900245147660) (lf 1941707) (lf 1941707)) (lf 3490125))) (node (node (node (lf 598033) (lf 136348502523909) (lf 598033) (lf 598033)) (node (lf 15906250917) (lf 837765192095285294) (lf 15906250917) (lf 15906250917)) (node (lf 14430134467) (lf 882783598934523918) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1153022669743390742) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 138547525812276) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 1117024657037197364) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364418639) (lf 828750299010629664) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089211) (lf 6936804525309719674918) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 1035945571099918422) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 9298086856935755857978) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 891820485003231300) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326229) (lf 140750776664134) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 117658348077110) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939107644646129676) (lf 9298239994716249522262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501029) (lf 1153006176531857422) (lf 8389501029) (lf 8389501029)) (lf 3391835)))) (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1080976071359070284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644899552838074382) (lf 137998642208788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 891790797719519246) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 131951999639664) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 9371873826633658515502) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215151174) (lf 1044916484390543380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 1153018271965249562) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 927843786880041018) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 981897974504865846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9371950412022486253726) (lf 882795693562429476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1153061709118554334) (lf 1153035865627951152) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10805797013) (lf 1080989263955099748) (lf 10805797013) (lf 10805797013)) (node (lf 127008023060679) (lf 8855473085556978401338) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 17181925464) (lf 132506789404873) (lf 132506789404873)) (lf 3326245))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 1117010365936238678) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 747674510601535500) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 675621313871790100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758472331) (lf 927837189810274350) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 918836583665713204) (lf 11879702697) (lf 11879702697)) (node (lf 1549304248486510664) (lf 82470016581654) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 7986798647) (lf 6936804522011184791584) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 963882476215304197) (lf 1237015) (lf 1237015)) (node (lf 483383) (lf 1117012562409111606) (lf 483383) (lf 483383)) (node (lf 1859779) (lf 828759095103651888) (lf 1859779) (lf 1859779)) (node (lf 3293443) (lf 1153035866164822072) (lf 3293443) (lf 3293443))) (node (node (lf 88521357615255) (lf 1135043453861691397) (lf 88521357615255) (lf 88521357615255)) (node (lf 13490512069) (lf 8486466157483194499150) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052578913616040) (lf 720652912099065868) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 1117024659587399792) (lf 11745452195) (lf 11745452195)) (node (lf 14027432081) (lf 675618016075104270) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107209818288) (lf 6789122477532624715798) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6420178585566483398790) (lf 117656804573236) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579237) (lf 1144031961552699444) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331868874) (lf 1022431474957811738) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153058410315284712) (lf 1153030366995988512) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5972893719) (lf 1035941173053407310) (lf 5972893719) (lf 5972893719)) (node (lf 4094107697) (lf 1144050653250650166) (lf 4094107697) (lf 4094107697)) (node (lf 57731273252903) (lf 124806918504504) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 1153043563014766652) (lf 3326221) (lf 3326221))) (node (node (lf 158331889188880) (lf 113260301500468) (lf 158331889188880) (lf 158331889188880)) (node (lf 13893197963) (lf 8855419057754612645974) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 140746884317196) (lf 1958091) (lf 1958091)) (lf 3211601))) (node (node (node (lf 79791760605869320014184452) (lf 10603626501) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12684927117) (lf 1026916379263418414) (lf 12684927117) (lf 12684927117)) (node (lf 14161584277) (lf 1044959917650018318) (lf 14161584277) (lf 14161584277)) (node (lf 2023651) (lf 1153024868766679062) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 112155286749189) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 1144052852273938484) (lf 1515577) (lf 1515577)) (node (lf 17114587355) (lf 882793494539173920) (lf 17114587355) (lf 17114587355)) (node (lf 68727329235005) (lf 8191246172719034187814) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1270064574753816586) (lf 1144031961552699397) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13758931139) (lf 8486466146488078221370) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 140754334285892) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277079) (lf 999913472794493008) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 131951999451190) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 9372081014206750490710) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 7674566188674247294990) (lf 16175177933) (lf 16175177933)) (lf 3195229)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 963883580558852174) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 639588119544446988) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 936826793993306126) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 138549069406332) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221903) (lf 9371972905825460846638) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211661586583) (lf 720658410395402262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 8560181047596826542106) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486385306) (lf 1117005965339246646) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17248690337) (lf 90166597976100) (lf 17248690337) (lf 17248690337)) (node (lf 141304358969585) (lf 1153043562209460272) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 12684845205) (lf 1135032459483644004) (lf 12684845205) (lf 12684845205)) (node (lf 8486466154191170060422) (lf 9150666026733141884986) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 5903597691702104670220) (lf 136905372803301) (lf 136905372803301)) (lf 3309863))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 1035947771666677850) (lf 12416524453) (lf 12416524453)) (node (lf 62127843418129) (lf 828739303894351884) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 828743701202665492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1679501) (lf 1080959577141149742) (lf 1679501) (lf 1679501)) (node (lf 132503030849681) (lf 1026922976333217844) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691900403601495359512) (lf 140752723296278) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 828750298540867616) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044238889312262) (lf 1035940071326973957) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1040439) (lf 1080989262411497526) (lf 1040439) (lf 1040439)) (node (lf 107598678076773038304280644) (lf 96763667742768) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 140749837140024) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326807) (lf 1144052852273938437) (lf 122606352326807) (lf 122606352326807)) (node (lf 15638012101) (lf 8412697195586731589710) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1153018271025725452) (lf 909411) (lf 909411)) (lf 3342661))) (node (node (node (lf 204807) (lf 3441023) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 1144050655398183032) (lf 12550758539) (lf 12550758539)) (node (lf 8855378520966094717072) (lf 1022405085873045518) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958563) (lf 8191102048734865047574) (lf 958563) (lf 958563))) (node (node (lf 7600842271574514024582) (lf 125353386082356) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661720085) (lf 1035953265466703924) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 1044919782925426714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 140748226494496) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3825475609) (lf 1117005965339246597) (lf 3825475609) (lf 3825475609)) (node (lf 1441184869865881632) (lf 8486421110491804434490) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 131407277777095) (lf 882808887701962812) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260687) (lf 936857580318883910) (lf 3260687) (lf 3260687))) (node (node (lf 10805829785) (lf 126454441230388) (lf 10805829785) (lf 10805829785)) (node (lf 1679437) (lf 8855464093750886432854) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 6124994650483552600078) (lf 2056395) (lf 2056395)) (lf 3424599))) (node (node (node (lf 1646727) (lf 102265185058821) (lf 1646727) (lf 1646727)) (node (lf 846773498378748044) (lf 1135002771930923054) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 16376283284) (lf 693635713119502356) (lf 16376283284) (lf 16376283284)) (node (lf 2056403) (lf 8560181045397803286550) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 119852807667717) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136297) (lf 981886979388424246) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967038111) (lf 87967574720544) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050675216444) (lf 1044926379995103270) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10671579275) (lf 1026940570868416602) (lf 10671579275) (lf 10671579275)) (node (lf 15369609413) (lf 9371909862027747311674) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 1022439174492110918) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244315) (lf 8560289163674697580624) (lf 3244315) (lf 3244315))) (node (node (lf 11342749859) (lf 918836589168787514) (lf 11342749859) (lf 11342749859)) (node (lf 936861435992506508) (lf 9372026973210245202010) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941733) (lf 1153012773601722382) (lf 1941733) (lf 1941733)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 1080977170870698062) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 675616916563476492) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 1044913185855569934) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 95666571739182) (lf 13624369291) (lf 13624369291)) (node (lf 1071953480082866318) (lf 102258474139700) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 135804116066455) (lf 1022408384944848918) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 6789194540624220913696) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1116994970222804997) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 1035945568885194806) (lf 4094124085) (lf 4094124085)) (node (lf 140752388227232) (lf 828753597545512998) (lf 140752388227232) (lf 140752388227232)) (node (lf 17249050873) (lf 846777891189915704) (lf 17249050873) (lf 17249050873))) (node (node (lf 12684894349) (lf 1080990363466727526) (lf 12684894349) (lf 12684894349)) (node (lf 5436416071) (lf 9372062984415078187066) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899561) (lf 6051198665889813790732) (lf 136904835899561) (lf 136904835899561)) (lf 3277107))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 1144034162723766362) (lf 15637881001) (lf 15637881001)) (node (lf 12396716465226405969936) (lf 882782499422896140) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347153) (lf 8191246162823429537812) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 81605370723237347941498886) (lf 1144009971924451374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 1135009369000722484) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 738675007928172570) (lf 52233044189211) (lf 52233044189211)) (node (lf 2039929) (lf 7674692299359418548256) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 1117004865827602437) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523309103) (lf 1080990361923141686) (lf 8523309103) (lf 8523309103)) (node (lf 130307766132933) (lf 140752723509296) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260681) (lf 8191246184813662093372) (lf 3260681) (lf 3260681))) (node (node (lf 122606218076303) (lf 837765198806204462) (lf 122606218076303) (lf 122606218076303)) (node (lf 6107537483) (lf 9298185947122674466894) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 1153024868095590412) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342663))) (node (node (node (lf 335877) (lf 112159246352389) (lf 335877) (lf 335877)) (node (lf 12684976293) (lf 1035923578652360750) (lf 12684976293) (lf 12684976293)) (node (lf 1794259) (lf 792711606386950158) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 7674674279463350894614) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 131950455947316) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 1144039658134208564) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1826911) (lf 747685505717813280) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 1153029267752779812) (lf 1040507) (lf 1040507))) (node (node (lf 10805780631) (lf 1144027564110495822) (lf 10805780631) (lf 10805780631)) (node (lf 13624713411) (lf 8043708259921224646714) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 999902478013808700) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195157) (lf 999907975236354118) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 139648580960308) (lf 2617548835) (lf 2617548835)) (node (lf 51132458639373) (lf 9150621006130030886998) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 8191029986742780477454) (lf 1941613) (lf 1941613)) (lf 3277145))) (node (node (node (lf 1384601) (lf 113260301500421) (lf 1384601) (lf 1384601)) (node (lf 1062952877562298508) (lf 7896044228741662457902) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1761367) (lf 747678908648046612) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 1044917583902081046) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 131950455947318) (lf 14027071633) (lf 14027071633)) (node (lf 12416516248) (lf 1116994970222805046) (lf 12416516248) (lf 12416516248)) (node (lf 122610245099727) (lf 1044923081460310048) (lf 122610245099727) (lf 122610245099727)) (node (lf 1153060609606975676) (lf 828759094633889840) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111123) (lf 1117012562409111557) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990211) (lf 9150566947541339553850) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642281) (lf 124808529117264) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244321) (lf 140752387293276) (lf 3244321) (lf 3244321))) (node (node (lf 1368103) (lf 1026922980225876026) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9372063007504822370404) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7674674275065304383502) (lf 1957999) (lf 1957999)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 1144016570537721914) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929465414) (lf 9372063014101892137072) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 1153029266276384782) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 125354929872996) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 9150422825756193669166) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 891794096724164628) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 6789122479731647971354) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812111379) (lf 139646903238710) (lf 1812111379) (lf 1812111379)) (node (lf 136351858360472) (lf 1117004865827602486) (lf 136351858360472) (lf 136351858360472)) (node (lf 122609976598687) (lf 792723701014855716) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445881521099734106334) (lf 1153029268558086192) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102815008776331) (lf 1035953265466703877) (lf 102815008776331) (lf 102815008776331)) (node (lf 98531217821735768226848774) (lf 9150611983537613340730) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 127550328954968) (lf 136904835916005) (lf 136904835916005)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 1026938373388664918) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297806) (lf 1022405085738827788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 1153043559927758862) (lf 1974385) (lf 1974385))) (node (node (lf 1207006482449645572) (lf 918829986595848197) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7583703081) (lf 136347495350324) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553853078) (lf 882787996981035030) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523800663) (lf 792721501521838112) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876947) (lf 1144016568994218042) (lf 10268876947) (lf 10268876947)) (node (lf 16980091067) (lf 1026940568519524406) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 1044959919260631078) (lf 811043) (lf 811043)) (node (lf 3195139) (lf 8191246182614638837816) (lf 3195139) (lf 3195139))) (node (node (lf 103364831690892) (lf 1135039056553410672) (lf 103364831690892) (lf 103364831690892)) (node (lf 5973352521) (lf 9372026965513663807564) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 6789122472035066576908) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 1400995) (lf 1117019162029260902) (lf 1400995) (lf 1400995)) (node (lf 14027432137) (lf 1044959917515800588) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014928) (lf 140747421220884) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113810124955787) (lf 112159246352436) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550824099) (lf 1117005965339246644) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 1022418280818081818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775456441) (lf 891800693055733792) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910037) (lf 963883579015348302) (lf 1677910037) (lf 1677910037)) (node (lf 466993) (lf 1135039055815114806) (lf 466993) (lf 466993)) (node (lf 9003056068993060733092) (lf 891813887933464632) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 140750105542716) (lf 3244301) (lf 3244301))) (node (node (lf 999887088878043278) (lf 10603642932) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13758980235) (lf 9298276019115222040654) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 1153030365653811212) (lf 1941675) (lf 1941675)) (lf 3440975))) (node (node (node (lf 335897) (lf 138547525812229) (lf 335897) (lf 335897)) (node (lf 12685025421) (lf 918829986595913774) (lf 12685025421) (lf 12685025421)) (node (lf 14430134419) (lf 1022425976594284558) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7305757412386998288406) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 139646432870405) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 1144046255204073524) (lf 30239992635415) (lf 30239992635415)) (node (lf 1576329145188302934) (lf 1022418281220735008) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 2056411) (lf 828753597075750950) (lf 2056411) (lf 2056411))) (node (node (lf 828750302635278484) (lf 1080981567373705302) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11953832472922519257092) (lf 9371873833230728282170) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 107758784020548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162391) (lf 8560289158177139441734) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 119857371365430) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 9372026971011221946454) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 6493974567954688507918) (lf 8389501005) (lf 8389501005)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 1035920284480454790) (lf 1117004868378099788) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300615) (lf 137999715950628) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735087) (lf 8191246159524894654478) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 136350046027781) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510375) (lf 8486466139891008454702) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038389123694614) (lf 140747421278228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980582645) (lf 828747000005984282) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 963872580610506757) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 1026933971449659446) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248805073) (lf 891802892817186852) (lf 17248805073) (lf 17248805073)) (node (lf 1148555360443678942) (lf 1044931877553242160) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805797005) (lf 1117018059967332357) (lf 10805797005) (lf 10805797005)) (node (lf 127008023109831) (lf 9150620990736868098106) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 17181925468) (lf 132506789404841) (lf 132506789404841)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1135024764445753430) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 1022408384273760268) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 6789122476433113088020) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758472331) (lf 963865986829303854) (lf 13758472331) (lf 13758472331)) (node (lf 11879702673) (lf 927843783054671924) (lf 11879702673) (lf 11879702673)) (node (lf 1549287205854838808) (lf 124804636803094) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7986667575) (lf 7305739403486046912544) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632912558071889926) (lf 963882479503720524) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 483375) (lf 1135026961187029046) (lf 483375) (lf 483375)) (node (lf 1859747) (lf 1022418282294476848) (lf 1859747) (lf 1859747)) (node (lf 3416479) (lf 101161244491832) (lf 3416479) (lf 3416479))) (node (node (lf 88521357615247) (lf 1135043454599921784) (lf 88521357615247) (lf 88521357615247)) (node (lf 14027399367) (lf 8855401038958056620110) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 1153009474932572172) (lf 909421) (lf 909421)) (lf 3195205))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1135039058096914544) (lf 12550791339) (lf 12550791339)) (node (lf 132505178579089) (lf 1022399588314824718) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464106941382832) (lf 720658409657204758) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7600770206283894702214) (lf 119852807651333) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538930286629) (lf 1026940568519524404) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126021967331868826) (lf 84669039837210) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445854497302812360888) (lf 936836689329520672) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214797333) (lf 1080977167783411717) (lf 2214797333) (lf 2214797333)) (node (lf 4094107681) (lf 1144052852273938486) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798918) (lf 1044936275599843384) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 1153049060572987452) (lf 3162383) (lf 3162383))) (node (node (lf 10805829785) (lf 117658348077108) (lf 10805829785) (lf 10805829785)) (node (lf 14698504387) (lf 9298140915524447191126) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 8191020979543525720078) (lf 1958059) (lf 1958059)) (lf 3244369))) (node (node (node (lf 1187975) (lf 10604306484) (lf 1187975) (lf 1187975)) (node (lf 15906349221) (lf 1035923578652377134) (lf 15906349221) (lf 15906349221)) (node (lf 16443285653) (lf 140752723230734) (lf 16443285653) (lf 16443285653)) (node (lf 2023635) (lf 7674737329858134196246) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 112159246352438) (lf 10805715087) (lf 10805715087)) (node (lf 3825655861) (lf 918836583665713206) (lf 3825655861) (lf 3825655861)) (node (lf 14967070879) (lf 891800693793931296) (lf 14967070879) (lf 14967070879)) (node (lf 68726792364093) (lf 8560181054193896308774) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1270064576834265106) (lf 1144031962157006934) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15369543875) (lf 8855401027962940342330) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642343) (lf 1022431477910601798) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326231) (lf 1044949469739286608) (lf 3326231) (lf 3326231))) (node (node (lf 10773132748219717271556) (lf 136350046027830) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912724033677) (lf 8486529214475047567450) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974509) (lf 1153009475066789902) (lf 1974509) (lf 1974509)) (lf 3342685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 981897979068366926) (lf 2751782949) (lf 2751782949)) (node (lf 114912858267791) (lf 1022395190134030348) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 8560226076996030562318) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 139648580960261) (lf 11476787339) (lf 11476787339)) (node (lf 792729753094504590) (lf 9150666020136072118318) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 135804653068487) (lf 1022405086409916438) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072821) (lf 1153043560733065242) (lf 2072821) (lf 2072821))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 1135020364117164086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17181688016) (lf 124805576327204) (lf 17181688016) (lf 17181688016)) (node (lf 17249067257) (lf 1153049059767681072) (lf 17249067257) (lf 17249067257))) (node (node (lf 12684845197) (lf 1144039658134208517) (lf 12684845197) (lf 12684845197)) (node (lf 8486466157489772093574) (lf 9298239979323086733370) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789388489) (lf 6493893502061884063756) (lf 132506789388489) (lf 132506789388489)) (lf 3326247))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 1080983767940464730) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 1022418279878557708) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507192074417) (lf 828743701471100948) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1171471) (lf 1116988374160179246) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 1035930175722176564) (lf 16174686377) (lf 16174686377)) (node (lf 1549304248486395928) (lf 140754333909014) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114783975) (lf 8191183119025716002848) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171548823) (lf 1035940073541779532) (lf 118208171548823) (lf 118208171548823)) (node (lf 1040431) (lf 1117018059967332406) (lf 1040431) (lf 1040431)) (node (lf 107598678076773038304280612) (lf 96763667775536) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 1153043562746331192) (lf 3178761) (lf 3178761))) (node (node (lf 122606352326799) (lf 1144052852877934716) (lf 122606352326799) (lf 122606352326799)) (node (lf 15638077641) (lf 8486484171881704013902) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 6936804511016068513804) (lf 909387) (lf 909387)) (lf 3162439))) (node (node (node (lf 335879) (lf 3473791) (lf 335879) (lf 335879)) (node (lf 11879669925) (lf 1144052854421438588) (lf 11879669925) (lf 11879669925)) (node (lf 1728595) (lf 738668410858405902) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1153012774138593302) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 126450682724357) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 1080989262411497524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718605901) (lf 1044959918455324698) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058410180968632) (lf 140748226527264) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5972959257) (lf 1117005966346223694) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 8855355991966666555450) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 891816086956720188) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293455) (lf 8191291226307494019142) (lf 3293455) (lf 3293455))) (node (node (lf 1319065) (lf 131951999451188) (lf 1319065) (lf 1319065)) (node (lf 51132727140421) (lf 9150611998930776129622) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056363) (lf 6789077437138304417806) (lf 2056363) (lf 2056363)) (lf 3178841))) (node (node (node (lf 1253521) (lf 102265185689658) (lf 1253521) (lf 1253521)) (node (lf 1062952877965000868) (lf 1144009971319881774) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 134154513055892) (lf 720657310883774484) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056371) (lf 1153030366324899862) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 125351036895237) (lf 11879456909) (lf 11879456909)) (node (lf 8120639541) (lf 1026922976333217846) (lf 8120639541) (lf 8120639541)) (node (lf 17114587343) (lf 124805307891744) (lf 17114587343) (lf 17114587343)) (node (lf 14020088513050138345532) (lf 1153049059096592422) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550660251) (lf 1035947770123173978) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 8412697184591615311930) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1044959921408114758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277083) (lf 1153043564356943952) (lf 3277083) (lf 3277083))) (node (node (lf 15369281699) (lf 927843788423544890) (lf 15369281699) (lf 15369281699)) (node (lf 1062963875027697804) (lf 9298194966416557129828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484301) (lf 1153018271159943182) (lf 16980484301) (lf 16980484301)) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 1117005967889727566) (lf 3288670245) (lf 3288670245)) (node (lf 122609439695047) (lf 1022399588180606988) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 140747018534926) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 95661135872005) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071953480082833550) (lf 112155286749236) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108007568553951430) (lf 792716004433461270) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147495) (lf 6936768493214165762080) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1116994971229945914) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 1080981565829988406) (lf 8389107771) (lf 8389107771)) (node (lf 17181573280) (lf 1022418281623388198) (lf 17181573280) (lf 17181573280)) (node (lf 17249050865) (lf 8560136028093227171896) (lf 17249050865) (lf 17249050865))) (node (node (lf 12684796045) (lf 1117019160485757030) (lf 12684796045) (lf 12684796045)) (node (lf 5973286983) (lf 9372080998813587701818) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803273) (lf 8191020978444014092300) (lf 136905372803273) (lf 136905372803273)) (lf 3424565))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1117018062517633124) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 1022425976460066828) (lf 14027448525) (lf 14027448525)) (node (lf 141303419314385) (lf 8560181044298291658772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9961593105863934074886) (lf 9060139060) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3691421747) (lf 1144016568389681204) (lf 3691421747) (lf 3691421747)) (node (lf 51133398278171) (lf 1022407285701640218) (lf 51133398278171) (lf 51133398278171)) (node (lf 66527500640313) (lf 846764696781946912) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963853893275631750) (lf 1117004866834595916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523276335) (lf 1117019159478976566) (lf 8523276335) (lf 8523276335)) (node (lf 134705812644005) (lf 140754334122032) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 8560181066288524214332) (lf 3293449) (lf 3293449))) (node (node (lf 122606218043535) (lf 1080959578684653614) (lf 122606218043535) (lf 122606218043535)) (node (lf 6107553867) (lf 9371972923417646891086) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 1153029266142167052) (lf 1958125) (lf 1958125)) (lf 3375437))) (node (node (node (lf 598021) (lf 117656804573189) (lf 598021) (lf 598021)) (node (lf 12684976269) (lf 1116988373152989230) (lf 12684976269) (lf 12684976269)) (node (lf 1728707) (lf 828740403405979662) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 828744800714293270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957263) (lf 136347495333893) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796967) (lf 1080990361923141684) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232909938767) (lf 1022408385615937568) (lf 52232909938767) (lf 52232909938767)) (node (lf 1007707) (lf 6789194543922755797030) (lf 1007707) (lf 1007707))) (node (node (lf 12416393367) (lf 981902372551442437) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 8486430117691059191866) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 1044938474623098940) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227925) (lf 1044943972181147718) (lf 3227925) (lf 3227925))) (node (node (lf 3422871587) (lf 102265185058870) (lf 3422871587) (lf 3422871587)) (node (lf 100344827939109294114947140) (lf 9298194958719975735382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 8559964868217642598414) (lf 7584194661) (lf 7584194661)) (lf 3293529))) (node (node (node (lf 1646745) (lf 113260301967438) (lf 1646745) (lf 1646745)) (node (lf 1062952877964951692) (lf 8043618181331607306286) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 48934106587207) (lf 792714904921833492) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056518695862450) (lf 140747555405846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 136347495350279) (lf 14027202705) (lf 14027202705)) (node (lf 16644513960) (lf 1135009369000722486) (lf 16644513960) (lf 16644513960)) (node (lf 140202699612375) (lf 1044959918857977888) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054703804) (lf 8191183127821809025072) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550627467) (lf 1117012563415990362) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 9298140900131284402234) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 1044959922079203408) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277089)) (node (node (lf 56628540203047) (lf 1035930179480633402) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232238784583) (lf 9372026979807314968678) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211047) (lf 828740402936217614) (lf 7584211047) (lf 7584211047)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 963882481047224396) (lf 127005338427555) (lf 127005338427555)) (node (lf 100949364581849158054887438) (lf 9372081032898448162936) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927759) (lf 7674737325460087685134) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 126454441500774) (lf 1812045835) (lf 1812045835)) (node (lf 3288719375) (lf 9297996778346138517550) (lf 3288719375) (lf 3288719375)) (node (lf 47834326425623) (lf 81370504953876) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566565) (lf 8191075029336124031002) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127763) (lf 139647037456438) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1135019264605519926) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 828752498033885220) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153061709118619886) (lf 8560181059691454447664) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 120409073901723) (lf 1035953267681312868) (lf 120409073901723) (lf 120409073901723)) (node (lf 127007083520195) (lf 9298185936127558189114) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608659657) (lf 127558583386200) (lf 128108608659657) (lf 128108608659657)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 1035945572643422294) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125265038) (lf 738667311346778124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454063665) (lf 1153049057485979662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1207006482650996740) (lf 918829990555516974) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7583703057) (lf 138546787041332) (lf 7583703057) (lf 7583703057)) (node (lf 9076798001593970114710) (lf 1022425977131155478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 8191147090228696973344) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220755) (lf 927853678659469317) (lf 1220755) (lf 1220755)) (node (lf 16980091067) (lf 1035947767908483126) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 140752723427366) (lf 1876195) (lf 1876195)) (node (lf 3227907) (lf 1153030368606601272) (lf 3227907) (lf 3227907))) (node (node (lf 103364428988556) (lf 1144046255204073477) (lf 103364428988556) (lf 103364428988556)) (node (lf 7047094345) (lf 9372062994310682837068) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 7305631306099873546252) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 1532075) (lf 1135033560538775654) (lf 1532075) (lf 1532075)) (node (lf 132505178579145) (lf 140754333827084) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107210014896) (lf 6125039690877872898070) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 113811198697611) (lf 113258757996596) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824083) (lf 1144027563506122804) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 846761398985261082) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238713) (lf 8191246169420499304480) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214797335) (lf 981897977524863054) (lf 2214797335) (lf 2214797335)) (node (lf 466977) (lf 1144046255204073526) (lf 466977) (lf 466977)) (node (lf 9003074083391570215076) (lf 1022425979412856888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 999902477678247996) (lf 3260685) (lf 3260685))) (node (node (lf 999887088878010510) (lf 102265185058868) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13893198019) (lf 9372081009808703979598) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 1153035863212032012) (lf 1958115) (lf 1958115)) (lf 3457359))) (node (node (node (lf 598041) (lf 139647037456389) (lf 598041) (lf 598041)) (node (lf 15906349233) (lf 963865983540707374) (lf 15906349233) (lf 15906349233)) (node (lf 14698569923) (lf 1022431474152505358) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 846759199223808022) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 139647037456436) (lf 5436088337) (lf 5436088337)) (node (lf 3691307031) (lf 1135043453861691444) (lf 3691307031) (lf 3691307031)) (node (lf 14967070935) (lf 846764697520144416) (lf 14967070935) (lf 14967070935)) (node (lf 2056379) (lf 8560118003799113007142) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 1117010364392734806) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 8043744288718243676218) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 999906876060319812) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 1153043563685855302) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 125354929586230) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 9298276023513268551766) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 6789122473134578204686) (lf 16175177957) (lf 16175177957)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 1135019266887614540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 138001058127928) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 8560181040999756775438) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 136350046150776) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 9150548926545760272430) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609976631495) (lf 140754333892628) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 1153024869035114522) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 963872583899070522) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450858) (lf 1035941170838618166) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14966988961) (lf 1022425978070679588) (lf 14966988961) (lf 14966988961)) (node (lf 141304359002353) (lf 140749300236336) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12684894363) (lf 1117018059967332359) (lf 12684894363) (lf 12684894363)) (node (lf 7896134315035445444742) (lf 9298194943326812946490) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 140752387334238) (lf 136904835915977) (lf 136904835915977)) (lf 3211559))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 1144031963700510806) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 792710506875322380) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 720657310145576980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1187981) (lf 981880385338818606) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 963872580610506804) (lf 16174686383) (lf 16174686383)) (node (lf 1549304248486510616) (lf 1022439171270885398) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17114800375) (lf 7674674284960909033504) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777027746147745798) (lf 981896878013235276) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1040443) (lf 1144034160575987766) (lf 1040443) (lf 1040443)) (node (lf 1876069) (lf 846773493613166640) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 999900278654959672) (lf 3514795) (lf 3514795))) (node (node (lf 122606352326811) (lf 1144050653250650117) (lf 122606352326811) (lf 122606352326811)) (node (lf 15638012103) (lf 9150548944137946316878) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 6789194529629104635916) (lf 893027) (lf 893027)) (lf 3227973))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 1144046257351671920) (lf 11745452171) (lf 11745452171)) (node (lf 16174948553) (lf 693632414584619022) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 8560009908611962896406) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7600842263877932630150) (lf 119855827861556) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 1117012562409111604) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331803290) (lf 124804905238554) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153058410315284664) (lf 1153035864554209312) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410069) (lf 1080977169192976462) (lf 3825410069) (lf 3825410069)) (node (lf 4094042145) (lf 7896125300132025040954) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798886) (lf 1044959920468590648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 140750642413636) (lf 3211535) (lf 3211535))) (node (node (lf 10805829777) (lf 119857371365428) (lf 10805829777) (lf 10805829777)) (node (lf 14698504331) (lf 9371927891819419615318) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 1153002877996924942) (lf 1859787) (lf 1859787)) (lf 3260753))) (node (node (node (lf 1253511) (lf 10603642885) (lf 1253511) (lf 1253511)) (node (lf 15906152589) (lf 1080959575597170734) (lf 15906152589) (lf 15906152589)) (node (lf 16376283332) (lf 140754333843470) (lf 16376283332) (lf 16376283332)) (node (lf 2023603) (lf 891795195497594902) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 113254932594693) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136309) (lf 927843783054671926) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038159) (lf 1022425977802244128) (lf 14967038159) (lf 14967038159)) (node (lf 14020088513050675347548) (lf 1153030367398641702) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1270064576834265098) (lf 1026940568519524357) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13758963909) (lf 9150548933142830039098) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243913) (lf 124807858028614) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162395) (lf 999913472794525776) (lf 3162395) (lf 3162395))) (node (node (lf 10773348921001831055364) (lf 138549069316150) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306155323533) (lf 9371972930014716657754) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 1153011674090078222) (lf 16980484325) (lf 16980484325)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 1026933975342153806) (lf 3288670247) (lf 3288670247)) (node (lf 131406606508239) (lf 666609717308719116) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718439) (lf 1153035863346249742) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 139648581017726) (lf 13624270987) (lf 13624270987)) (node (lf 1071953480082866342) (lf 9298239972726016966702) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122609976533143) (lf 738672808904917014) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007269) (lf 7305658338692754096160) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 1080966172666970117) (lf 12013756563) (lf 12013756563)) (node (lf 1126002723126591642) (lf 1144027563506122806) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14899871904) (lf 90166598008868) (lf 14899871904) (lf 14899871904)) (node (lf 17249067249) (lf 7674692312553558081592) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805747853) (lf 1144039658738401380) (lf 10805747853) (lf 10805747853)) (node (lf 8486466157489704943750) (lf 9372026955618059157562) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 7674485122781442850828) (lf 132506789388457) (lf 132506789388457)) (lf 3260715))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 1117012564959494234) (lf 12416589993) (lf 12416589993)) (node (lf 101553901283135817486237712) (lf 846753702403866636) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363537) (lf 1153024868632461332) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9961448974183116652550) (lf 1135002772669693998) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 1080966172666970164) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 720660609418657818) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 8560118000500578123808) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 1080976068271767557) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959873583) (lf 1135032458745249846) (lf 3959873583) (lf 3959873583)) (node (lf 107598382910851810972958756) (lf 1044931877553332272) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211529) (lf 1153029269363392572) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 95668115243054) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663051) (lf 8855419053356566134862) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 828739303424589836) (lf 909355) (lf 909355)) (lf 3211591))) (node (node (node (lf 598023) (lf 10604306437) (lf 598023) (lf 598023)) (node (lf 12685025451) (lf 837765192095268910) (lf 12685025451) (lf 12685025451)) (node (lf 6107619411) (lf 1022407284896333838) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1153018271696814102) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 126452897726516) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 1117018059967332404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 191321265094732) (lf 738678306463055904) (lf 191321265094732) (lf 191321265094732)) (node (lf 2056315) (lf 1153018272636338212) (lf 2056315) (lf 2056315))) (node (node (lf 5973155865) (lf 1135020364855738446) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 9298077849736501100602) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 936852083230507068) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326223) (lf 8560226107782356140102) (lf 3326223) (lf 3326223))) (node (node (lf 1319057) (lf 136350046027828) (lf 1319057) (lf 1319057)) (node (lf 44535388872717) (lf 9371972927815693402198) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 7305586271203111387150) (lf 1663147) (lf 1663147)) (lf 3211609))) (node (node (node (lf 1384593) (lf 112160789856261) (lf 1384593) (lf 1384593)) (node (lf 1062946280492531852) (lf 7527109347266800336942) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 134154513055892) (lf 1022405086275698708) (lf 134154513055892) (lf 134154513055892)) (node (lf 1859795) (lf 8191291199919214952470) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 126450682740741) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119913) (lf 1035930175722176566) (lf 66524279119913) (lf 66524279119913)) (node (lf 14966972575) (lf 87967574753312) (lf 14966972575) (lf 14966972575)) (node (lf 114852565098911132447113276) (lf 6936804530807277813808) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698143899) (lf 1080983764853276677) (lf 14698143899) (lf 14698143899)) (node (lf 1630279) (lf 8486484160886587736122) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 140752723689542) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178785) (lf 1153049061915164752) (lf 3178785) (lf 3178785))) (node (node (lf 15369314469) (lf 963872585442574394) (lf 15369314469) (lf 15369314469)) (node (lf 1062962225558880396) (lf 9371981942711529554020) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2072813) (lf 6936804512115580141582) (lf 2072813) (lf 2072813)) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 1135020366399242318) (lf 3825541157) (lf 3825541157)) (node (lf 122609439662223) (lf 693631315072991244) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718383) (lf 999877188910809102) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 95661135872007) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 113254932594740) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 999917328870719638) (lf 828744801452490774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 7305703374689027883040) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243006692703223812) (lf 1135009369739460666) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 68723570860085) (lf 1117010363385823286) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 846767996055027750) (lf 827491) (lf 827491)) (node (lf 17249018097) (lf 1153024871048380472) (lf 17249018097) (lf 17249018097))) (node (node (lf 846764701211852940) (lf 1135033558256893957) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 7047028807) (lf 8486529206778466173004) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 5903633720499123699724) (lf 136905372803241) (lf 136905372803241)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 1135032461027147876) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595533) (lf 76972458442764) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419314353) (lf 1153030366190682132) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9961593105863866925062) (lf 102258474123269) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3959857203) (lf 1117004865827602484) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 747682207182929946) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466164312) (lf 1153024869437767712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963857191877664902) (lf 1135019265344110668) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499769) (lf 1135033558256894006) (lf 499769) (lf 499769)) (node (lf 128108474179749) (lf 846777891659677752) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 1153030368875036732) (lf 3326217) (lf 3326217))) (node (node (lf 720663361889681550) (lf 1116988375703683118) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13893214411) (lf 9298194954321929224270) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 891789697939456012) (lf 1941731) (lf 1941731)) (lf 3440973))) (node (node (node (lf 204817) (lf 119855827861509) (lf 204817) (lf 204817)) (node (lf 12685025445) (lf 1135002771930906670) (lf 12685025445) (lf 12685025445)) (node (lf 1728659) (lf 1022418280012775438) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 8191183113528157863958) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 136347495333895) (lf 2214731789) (lf 2214731789)) (node (lf 3825655847) (lf 1117019159478976564) (lf 3825655847) (lf 3825655847)) (node (lf 69825364451415) (lf 792721501991600160) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007675) (lf 8560081975002093977638) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 981902375571374166) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 8855364999165921312826) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 140750105632828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277077) (lf 140750776631366) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 112160789856310) (lf 11208532131) (lf 11208532131)) (node (lf 100344827885064449117683724) (lf 9371981935014948159574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389533805) (lf 1153003977508569102) (lf 8389533805) (lf 8389533805)) (lf 3342681))) (node (node (node (lf 1646761) (lf 117658348077061) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 8412553062806469427246) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 828743701940862996) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 140747555438614) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 136348502523958) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16644513944) (lf 1144016568389681206) (lf 16644513944) (lf 16644513944)) (node (lf 122610245099679) (lf 140752723378208) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 8560118009296671146032) (lf 2089087) (lf 2089087))) (node (node (lf 14698111115) (lf 1135026961925505114) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 9371927876426256826426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 140754334384208) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293473)) (node (node (lf 88858040197222780681601030) (lf 1080966175754420282) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523106831) (lf 9298276032309361573990) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 8191183109130111352846) (lf 8523751535) (lf 8523751535)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p24954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7455946718ce219a433086ce92e325cc4b88080988f137c2708ba896a31e0c39b4671a01e167411d867116a2311a81cc6730cc211ca39dc73b023e205c3af5035873a3f6625a8fcd80d63f343ed4c478b92192c33985d50cc211bc2398161007a067413b81f9005600741ba844d01012d4633986611fb219c480786411afe174c62383f516a12e8e5d18738a04b0e940aa84b5087640563ec8ba3905e1f325a8cb5107b236325a8c6e30dce2d441978ba2a01f19a433086ca8f0b20bc3c246718ce2172433085930c8e097c2a1500789c22ec27c1c2af0c2a0a6a23cc6e11f0511c6238866508f1176e37284cf099a172c2ed4ff386c20d642374ff182ea40927f5c2c7058a0f027edc6e30c3e1c1a743c6e30d6a185c38346fb8dc23f6a0c3c1870df60c8c55c41878df62ae47f58ae9030e17142e085bd206a1c1a3e9c8370fa52afe22d84ca8df71bec1978ae909f2275a37dc6fb1fe1200e41088028df7061c2e085bd0e15061e0c38ff08bb719b43864187830e2ae4252c32b1549061e37d84a515ce2b3c0c384d50bf22afa0c3c5c30df62b9c36c84a5159e061c74385db0b7a401c56283bd09e22b2422b8ff31faa12fa803c4f51d0d1bee7f58ae90e221bea2a8c5210aa13f9635186050e013f8607780cc9f03173c33b84d0894b3f842524f7f86fa15327bec5690c550c4e37383129d2b1b9c7c04d8f846e0c1221fc43f08451dbe1d980808e5b0f0c7be44bd8dce12f418a8f7f058a0b1c807469590761dba2d1cfcd00d512f637385d704a2094c2d144a5a072173480a84bd094a2ba225ec187207217ec8038f93159e061c7438f7b202a3a5425e8d8f2072173434a8ae70dba1b9c428872d104e0c8c7a583150dd60aec7f2865ca0733fc474386e70e1540de2f58644a06b19bc18748158bfe1c0234ac3270d2916ee40a85baa067184438246959d0e1a52818c615052d40be35b87049f271b9c0c084cf099a175c33d83169d0f3a1c56781811d0e3e4c56748418e5a2102816c42d0c593e4e3738f92a05717b422483f49fef1b741dd85e51fed1cce399883f0de140a612685d89d0f3a1c0b390278dce4096123832306253a1e1918e86a0470324212502186e60fc2798c6e90e413a1e7438f311fe13d1e22485169e6307240c387170e2240745739021048e3cc426a8abf01663f8c13c82310572112c28b4f319e8e0d3417e8f30a043061c3888ae705fa17e455f84d51e8e0d34798501f8cce19ec239501d8dce093430f830f0cde1c3280dc5f920353a1e0c389d702ea0744743501b816609e23f0c84f0fc11bee19386958dce1a5437d50198c221c2a80bc45909413fb60888140894b1b9c18b866f09493f5e22e845f00593e6e373870c830f091c0c38feb15d2136c37389d70e1a19bc7eb41879fda2b247f58ae909b61b9c2e5861d158a137456789d7030e3e6c18b4ff38dde1a1c7f98ad69fdb3fac57486b709b612963738fed0e19127e252866d093d0f1e1e583c7005940560ba89d6a02710f428b50118a5214b410548118e6620442dd47e98b7620fc42788108e5f1cbc3f4484d8bca1b6e26a84e10db63e74377883f0e661f8442687a69f3b13841de860b0db6194432a87011f3a12fa3f1c8430fc5403e1e783cd00591bf62f986e7064a1a4c37e43c1878a0f04016500d8e023e767ce87e2a0173fa442950098a5614b401650079fca1c02802c6a509c61c02801c8470f8320843e05001830606140164fff9082210c40d4ffd88b2128a7fdc5f91f793fe627484249fef214439687e3109a1ccc41f84d50dde195425f4ff58dce3f5a7f9c5270be63ef27f8cfeb15d13fbe05982769fa73f4c4264fed8c3e29741988aa49fd70ccc5524fe9906e200217fc2ff0b7515461be85509fcf09ec07a82b89fcb1a9c5524fe3816609ea7f0c4ed13ad3f7e230849c8e031b6c3804fdd885618a27edc6950df13f660ce84729faf05d418b4fd58fc23f4e427883e9fa3034c068802100ea04ea7e7c2090c3608327e6c8170e753f2e1ac8390845300ec11481df03f13f263ad816f907a1de20b6c4610999043e0b7800f02d90436087810d0cf93f1e1d6841308a53b36288850f0c953b0e7618ec507363b32761c39d074a3b0a7e2c03902c202027e1c557075e3eda2acc5290ab217627e0c04f06be0efc1c74fbf845608a413a441d883a0d7c1c74fbd8dce091c2ec4fb384863eca7dbc04d1f6d3eee026822d0101132626485d89f730f0c2ec4fb7841a00ac1c94fb5892a123c33e4fb38c360a627d8c04f075e02027d7c5290dc61ad433e4fad876a1b2431e85a88f0720f43c14017809a005a7d5c229009a077c1064017841a005c040420f809a08ac10747b590761ed27d4c44501013e9e0e88fa589f214627d1c3b501013e3e22d86e509d23e3a7d0c62108513e7e42787a29f3b1cb44284f9b8cf6134a7ccc6e10df93e5e37083290df93e5629385409f27116c2664f918dca0f0c26847a78db6182c1de87010cae12fa398c7310f4d13ee372846109f63e3e1e484ca9f1b149c1b985469f170ecc2d448138db61f843f187330e5a20fc42886ef0b5a1c0217fc84310250bf617f807b05f93e2634085e50de13e1e34282f50d853e16427884c9f071a5437e4f8183023dfe268867b06293df622d84d08b4713442338469005916862d0807f0b45) (q (ReplayFast.packedGroup 6 0x3f8a299c51f0a651536290854c83df00cc0f741f1806607c20f6c03303d90d9601a836486cf00d41b340a5805e0292050c02f0141028e01780a2814f00bc0534131808604c2097c043025d04ce0218132825b010c09641218062048205bc041016d02ee02080ba8173010405c40bf808202fa05ec0410179080602282008407011410141ff808a07fa091c03102450da601a8368823f00c408f4381808e0e021c1c04707050dfe023837e870b011c1c2454f8a42153a3fbc8430fed1cf6427873c8ffb213c3fe4241902e090200ac81700291ec640b87b08f0f205c3c34747902e1d1a3f9c81710151d4e40b87528f9f205c3e747b9902e1ee2393c82f0e4d1ebe41788088f5320bc3d74791905e1e423b4c82f0ed11d76417875c8f3f1ea43cf47c38fe61f0a2ddc8210b751fe6410881e8fe320dc41a479d906e1e723f6c8370ff11e963d287ec8f671e943d947ef8f4a203a3efc7a50fbd1f463d287d08f771e943dd47eb8fe220323c9c7f10f251e263f887888e4b20f439247ad907a1faa3cdc83d0f591dc641e87708e4720ec391479790761fba3c6c83b0f191976416865c8e7f20ac32e473d904a1972161c79b058509063cb824080d71cfc03547378e7a01aa39ac73700d51ca639a806a802b1ca400a472b8e560052393c72700291c96392801486171b7c18546ef8db21bba37bc6d90ded1bd636c86f49f131b647c444c18dba1302262c6dd098912fe36e84be89871b7426145358a3e14d229bc51f0a6d14e628f8538a067013c83e4fe18dc64182400c6e310011b860248fe089671b842594ff18dce3fc27c1c2431f0540663719018a05f1b8c81950058dc640ba7e7c04d1f9d3f2e0278fca9fdb012c7f64fc38c1640120b6c6e502d91076027841c9f5b08bc7e14abf84763eb2104c04d0411082e026820a841b01341064211809a08421c9c04f07250e5e02783968723013c1c8438f809e0e3a1cac04f07291c2637187088e0f1b8c383470b8dc61c2a382c6e30e091c36371870c899f1b9426744cd8dca133218bc6e7062d134e37284d289971b9426544d18dca13422b2c6e5157d07a629681e8819f012406740d38092034a2b1c5290ac904ee025813a827b012c09e41418096050209fc04b027d034602480d08197012406540cd8092033209cc04b0271150e29385428a8b149c2a245618a52158a2afc5290ac11576294855e83f314a42ae403b807607e21bac03d06e90c3e373830e86231b9c18843158dce0c522a3c5270a8d1be637086f8a0f3012483c50778db241da396c6e50e5941b601d906c8a83179c2a04f818dca3e02808c04d20211c8e3918014a10f032c04a9085812e17621b0c3930a560d8433e446388c6119401650838ba2173c04e9008a1033afc78f83511e0541fe302854ea0f303c42079078a0fb10341af8390a0f7198c33586caa0f3025c06650778dba1b7c5be50758d1e164c3655073809e127a838c6b30dab1a4436746d38da6197c36a506f8d22116c33e506d80e200740fc506b8d221b2a399c6d90e6541a67c287f4a0cf148430486ab03fa153a832c6870bc61bc636c86f0a0c31abc400505d8c26110421350578d2a05a2379c6d90de5414e12b85d8a07b184c220864a8f8f20843e347a389be1c02399c7330f45403e2eb83f69b170afc16a4d7f807200f42384d25842a34926bcd05700d5323e0359057014d200630887068f8b184c22086448a83149c2a04661900220dc3e245418d1e164c2a044b3896619cc3308c8e8ff720843fd4c8f807200f423a474d808220ec3a680b8974718142a64739905e1ce40354671974601aa259c4b3207a403c2cf85c90ce2192c8298625191d2d460358b5103d935ae3fc8837108934063a6883b196b1ddc0e54c8f9afe198433490631a02039c35d8d8b074a055421c87cd0fb320bc3ec84b489671984334903d201e167c2e486710c96414c83185890c4a1aec1fd8d7f1a02039c3678d8b074a0554259839520ba35e4077804701023f140ae8c8f20c232d2259cd7f1b160e941fd86730cd211ec25987d9105e1f3421d8d6b20ba128c0778d8d82ba02026b5cfcb1ad60f546c65063a07e1b3a830c103090a12cc097905f8faa1d9641d8764a0b7200c3f3503f82c640fa829c5c90ba60124027842320a6417482d48279086209c32e505d9afe35e41ff8c6ea0b719cc025804f0cd2128c4a28d8b090a35e2829c04b196934a61ff8485128919c6807859f207a19043388d290cd2198436786731f8a11ca39dc73b00d52f360e58bcd0ed134a66c58d3d0ce619a42ea85c900960124026804f196a31bc69482991af2128c142848511591d6e3eb86d7907a1d6a338c671201e414c320856701f61b5a82cc3a309691b5e69e86d71a01415e82087368daf1a1c2f1851f0dae19cc330846f06c614cc3fc8837108a0d3c3784743820604ba0b7c16f0e8541562288080a0a71b8c373904520a32e741958b4ca09f247c19c89028f4320dc3d0504d8d1620a641b88290cb9412e41787d8a093010404481cb016e1ddc823c83b0e99401e3ec8bcd905e1dea5dccbb9200e2f325dcc4df09c62ee2822c32f06662bf2821c7cb208320f43a1503f81f20202460c31d118140f633486610b3a1b2a81dc0fb010125ce05782788ce319c4373900f1ac2164c4b98b8706362b624b9c5930642) (ReplayFast.packedGroup 6 0x11c70884930ab63edc8c185571c4e08a46f78e1d11fa1af446f82d1059a373c701846b064619f40f3c1e705913ede0238e11008a37cc24985571c4e1a4434b8301045238046f791c71c39263e2f98f9491fb389c7028def0a8a263a249c0451be6011c7088c6f18da23f4106802703ce47242498fb7027947260238e11008a37cc47e8e1d1f5637bc3488697060238048e38e27075e169a8e3c6970d22263c35e8e0511be11b41688dce91fb38740228df3045a38041178e270d7a1b4c46f82ed11f9014e0298057096a38724c7c6bd0a62263a24dc7b10fb5124e249849b0cf947166fa83511c013ede03e807b1f6d09461628251061d470e2a382351f2947062fc827aa31b1a0c8c651bf81da42da8dec3c3099d462e22b84c4a197462c41850a1a0c21354850464fa1961c02326c64f0b7a19328ddc5eb08921912412c521104946e60ad813aa36f3f5426151b58dde42cc35f473d857a1ab439e4ea19d420d1475751b382ba04fa8d8c5210ada1b0485c8824a35f1ff441f51ad908e1fe431447a38d4a1e8a8d5c8410de146a616685349f1b1a5c7c6508d89ce05b23ccc4e721190aa611280e101420aa48208798a34f1b048d2c7f11039362e17a8d8aa3470bd415f882710661b0232ed127057a19728d0c4eb0e09467e15e873ca33b19b422e86cb23370ecc1ba51998b0a1b428cbc37d1f86138c42a87c7080946561b98540a327159c5d1519184760c0a129c67b2302094c18a47f78fee206a8c7d12310a546362ba8532a3173e1438051898d120c7c37851878b3e44566bf80809f830e4c1c78fc12229461609e9183822a044c33e47bb8026003c1ff80b906fe1eec3ab5175a2ea1ca21fcc5a521da16aa1f9c3f90b860fca8c0c2c504a20c528bfc39906ae047c8b08364a2fb152c100517b83ea45e62f98542a2ef1dec0e5430182ba08b418043858a9608041c287958f761e528bac765025945ce29d83eb06e9109e2e285d707e910862108426a2e3185c386516f866a0cb41988afea2a345443c0516d86ca1ecc3a5510d80f644328b5d161023d45a615c823704721b4a8b3c3af0729459632f866d08e5458e2de85cb07e945863d98762a2bf05448a1515d8ad22f6a3a6c0890e99456e1cf8738a2b301fc15c51578bbe1a2419086f0a2ab170c2eb8274a2a71054067473f90061cfa8a8c78d0401045e08b867ca29f040c08f513d820644f28a6c1e3007514f629e803aa29714fc2d5514983de1d263c48748a28f1d140505145a21e047a8a1c105023d45060318069050a021410080a320821e3a89fc411092e0e3a89bc2d1226d44f63a1913b8ece1b5c08f5139801e028a89bc06700d207c48998122a26b1e343c051338f121d82898c2e303b6080a896c085225944be820874ea25b02e4896874e8ee7041c0b5812f0ed21dca896d041014544ae04580eb019944a6118803aa24f0af417682d48edf00f43b75125877e204a891c7f10d8116d626f85b4a2431a8434f8b20a23f35ac299511d811202e26bec3a51af910de10a8436a237057418151198cde19ec250411b823600b241bc3ab106d07b60ed81eca22f056c09f51158c321762889c79d05ad1aae15e86aaa2231a04379510f8e8e1d7a886c0750571442e3ed84b0a213038c21d90430145441e2f286f4a20b044409d5103848e0c8c18751018b9a0c5a87fc6190d720e340fc50fd8d3a20a287dc24304f143e6121829aa1ef1abc36550f58c3e1c32879c23105711b0e17886c2a1e30f1c2ec50ef8d5e1c22876c6b10ac543ae16090eaa143179485046ab8a421aac41450eb857a2ada3cfc5d704f119763cf865ca1d311cc23890e78d2e0dd2872c45908e5438e1b5846e86230c8c188426d84da1762870c15b0271437e2f98546897b060425e50dd8786204a86dc5f71f2d19c6123830e886f19c421b45b58d361a042da50b5825242d286cc09501a5094e1298fd6a1af1ae41c68459093943561e18564909f16144274fd38d6a185c38248138bf202cc1fa45b5902612fc2d885b50dde3f4c38050d3831611ca868cf85097e16d438050cf8ace0ddc0fc4e639e4e121473150cd88b611ba865cfd30de143261ac838ea18f075c28e4ecf88b211ba765cecf1d960ffc6f650c582c20bea861c37508dd43063d48368a17f1f8c25f50bd86ca1ecc03550bb8d0614ca85cc7fd106142de04980caa16b042409c50b3908220ca858c111215f057409c50ad84761692855c6830ad61b02854c23705f5429e126830e8983428426050a58126034a427c5f1109d3a6674c854b1da1428e2e584caa1433f5437b509f88b642761b9846ea1371c943a750998d2e3e5284bc37308b21a5c2375095887a0efc810c5f12041424e04980cca123187c3578704a11f08bc14b508d8786132a845c61f2009422630f870aa10f17943774ba38be22e8a83fc68120fb179426a90611faa1bba837c0f101a1418622b903f89aa40961dd84be9fc7187427a87049fa308e42d24f7f877a12fa647c3bb09812e8e34b884f86e63e52421c2390b5120f630e870489171f4c245483b81de0342210c5cb084120de1ac8392906b1c8c394482f805e323a416c049210d20ae0739024904b1aa47bf47a789c21e9a410c52120fd207e372906e8e87010c3a148178a422e8a407c237207d20360ae82fa9017012c7e848098bf2))) (q (ReplayFast.packedGroup 6 0x1a846c54fa988963ea27fcc6131ff14a961238274a5471c543578706a543185412182af0bda0a5c1148274a53f090c2f685d8a3830ebc1c74f7d85463df2892c43d22491e662308798a25317e48e0912904f113061dd84d50981469e8d3862aa0ab113c82a529d85de1a8436051878b3a461a936c3a324d9401e0aa90069f6b0eac7da4fc9829a3f221b0c04f06c1497e2ef925e979b041c5e64f5b8d363d6a90dc0df24354a6e0a381ca8f7703743dd51978c16465a947c39d251d1ea61d487a8a4f3053c93c503b809640ea090c14f0241490606e9240a417037490551ff829647fa94cc14723b13ede2f68fb6a50f053408f512d81ae44b28bec21b22f942ae34e90aaa1ef1c5487b527f875e4a1a91ac23524fd45ce1da91728aa70ebc2a9453d846a14f28a5c2352295483e1d9920ea31b08bc91a41ed842a07b22f7c5dd231914be2f7852e97c316fc5f051f1837647c2412c607104944fe1d6913e909f1a3c427509f8d2e427a410c6a310411d0e0a28742902f1a8c40b52978e3a0a72029c04100a5478607591e0a2e31ad48b850c987564322819c3ad206512ce2e084b29f970eac7e552958c42032414f4feb87823fac0bc83149b170bc436041cf8d0a362a0e6c1cf039a020254bcb45172a0cdc54b52938c36157a257c3b50c8208e42d544ab8956019c2575291874a03a439445458d2e1512236c7f30fb50e561d68411072911ae235846d0cf942de0db90930c4242da849c1b72125015602a84aca51f12041fe837ea51b010c0a58738a517086c29881db03dd4a263478542a50f155c1c8528581e21064941c1bb21254a063108422a4ff14fc01d523f8bda19223d4c157247d003601a87a90e7200341b2527d81de42da93dc5cd0bae10a293cc2d1024549de8209244a4eb0a148f452738b7a173413a4fa381e2033a04dc2391f45026604d80990bb1154e2a98413072149c61fd911ca4df17941dd84d507b940ee0ad903aa4db126c1b2526b8d6e2002934c32105ea419485990aaa4cf05f40bc9008a4cb0a3c077882ca4c70ee41ee52619ffe18b292fc2a30c554976332866d0d9d496e29585290cee19ac24e9259875a0e4292bca2f1442137451d429d8bd21bea14ac29d0b9a0a5292ac5210bfa2042249c5ef0925494e344864ea4a3402434883590cfa0b14016524f81da424a926c46109fa132a7b5c5df23113d6e340864e9c3338647b583ff1eb5492e30781f895ab040c56a514f828a453a7dacfb52191492624b813a870b179c2a14119819a032c1fd827f0709045e08c8116a48f0f64922c08524893e362f88f8ca48b035c051524382de028a920c089241547260de91c8a47f1af425a523d875a10541c7523b883e06d489552398b461df40e5441ba25641e420d516d87ae45b4918427d8d760bf2139c2730b8a09f291bc7790395126e24d84ac8f6f0e0c3db83669f9f08347e781f8a46b155c1065233931e00ea918c0e307ae028a917c1b3027d48b60d58138a457038c1ec80a2a453021c0515223829a488a281c6b70a06480a5e6c147179a04ba913c23b010144ee22d84d095ab051489d8ad4a44b08b417d5105835644127f0c08501ae02e2389c7131fc1488e0818fc8a43741043cd921aa443116c26648999132225c040521f8c3a1c2a90ec48923dd486e1ed83650022028a8adc04722b548661ed80a2a42f0d6c1ba52158d661ac41c9521384864432908c14d2285023e04780910bb1483e29f8374a41b0a2c05b520b87fe02e239dc0310e7548260188151074a1cea903c03701e60202902c40f0837106c2ec47b78f361eda901c61d0e191f1634086f08527179c3e2428f851e0a4c2ec517f820a45fa900c1b9220947fe242812e824304141688120a3fb01ec03e85570b51452e1d9914aa00f072c80384aca3f7051c0838bcd025947e6082875b82a2047c3ad84ac8923124408a813aa3ef009406751f5883e0e3a8f9c23b0466150a8f8c41f212547be0a2913c9f93072c7e4811ea3db0eac20f90c89f4703f47d151eb806a0e8c2d151e9811202da6dac347068636d28f3c48519613e5e049900897c317445f04d258096044480481730271319e06c8c6697c309ec5f082789a33189c6784ad78bee198c7cb4ad5820604b2569c5270a522b4c56b856d15a9340e6818d251a3147963af811ea3c7037c8aec08701412f86293852d22512f56293852917c245745ea51dda3ba2b7a681c2210436340a8f0c08b019d477e03b807506092f6603e807f06092f46293852917a22f6c2ba8bd8a0bf04bc82f84aca3bb15a457151db81ae168a8ecc0df23af021c8eac0a102df05bc0e551d38a4e14b465751d1828e04ba8e7c0470086329a8e6c66b0cee14a429584a3094210441c84d519b22362435e8d50a397149c29682350075472620c912aa38f1fac39b4fcd87620dd27dbc2b50476191a349c0390d25360e11482969ae716743224caf846600ea637cd731b06121465748fd855e191a46fc23b05f51a4e085808d2011156e03e807b0b4914be19484938d263e620bfc17f02f600b2029c04300a6377a164cfcd0959015e2de85c5053501563dc87da80a7011c0228e111be6124c2ab855b1f6e1b2c70e82c90a5e01146f983011c02011c70884930aae389c2a4805700aa1af42bf87f30fb6014a164c0451be60c047008c6d18de) (q (ReplayFast.packedGroup 6 0x19b49ce8b7715ee2a044898b910e2a2e34340939716d6115c1dd84d5122a421c5ae883f25661f8497e4b7792263e945c8491589ba41f2489c91516a6244c8de8b769227244c9d18b5c92274e5c5b586a508ae244c5c0868709be24545a985e30c160ef47e1864f10a20c643f184c502ce4ab29d1c915224a2d4a48ac91512262e04343939716d63dee26f907c92274e5c5b586a512262d7427b8f8f16ee137c84a8b531fee135440a8f7b17161c7c83f8b8c9227244c5a9884d122b05dc5bb49138d2e0dcc2f891c308e2244c48a81291f524e8605983f2a73f1c7c83a539b8d361c022a1c6970a854e5e9cd9396a73b4bb45bb539ba6362a0457bc33115ed4d7e9af909d17014e6635b9016956b455c55a539797220ccc57b53958d5e1c329c9c085016d4e4634686f8a57b0c8c12644798d0a1e743f89127257a4a72192c32508f14e3e2f584490c910c4e1b983f2849b09341894feb8bf2091c191880901660dcc0fa8feb07ed40a639790289eff115c26e8f7ea71b047423b538ba0be000c164538989ba42829bcc5eb26f14e1e081873aa70b0ca45754fb7856a3eda8a8c21522a14cbe293932ea00b1b9c8024fb98dca3ee27fcc4411ff11eee1cd87baa1af13bc86b4ba18bbe2e8287bc69121ed13f638884fc995f078c6575175808a45d2928c04f24a1046610d8118a70707442798518a70301dc2d54329865211e29bfc56b17f113f6275937f0df213f432f85cb23414dfe27585bd0b864df68d0866d09954dee27c9088977b2ef426e8bd68bef17dc37d531f8d6a4c7a9bcc4490c954dde0e884f9268d3e860648fa0a6eb17f4314537381121dca9b8c71724d540b62f0902c88f317dc23c536f87520b229b6c2af247d4dae1ac8374931f1a5c4c749d98636276247ec5ed0c2a23f29b4c61308454d9e2ff8628a13b1a5c84e500fa01e406a878c61321e1417e0a5905ea61718a498583dea6cb1a5c239536383be48d29b0c5cb07ed4a76342929ca6bf17bc9aec36308dd4d6e22084f70a354d2e0b381c082ef05dc9a5535989de14529abc3a90e714d561218615055e0a5a9a9c4a10d723f2a9a8c5d705314d3e2b68824a2a3076c8a881f0a69b11649a2534b89da48829a4c11d08e54bbe22084e925de063c28d426384860a6212ac25504c617621c5c60f0abd07e62c586b90c1e0e2c0fc53478892146a1e2d30d0c5102ae05583c507e94d1635c84a0a68715b440b527382b204f227ed2730df1134e28083c909a613f29a0c24524694cfe2ef86eea67b08dc7e2533b809601240df52738cca132a7dbc23324e63eda867c3b90c52433c2025339a306050299bc15d02794cd62b6854ca6671a6c40a53318bfe1e8a997c5290b423642165c53505961b02996c5d70535122e2458852a657173413c53298bce3e52993c5ed04ed49d607680cca49b036c93a44ff82ee13fa760c34f1d8111a692685cb08d11c3e7a28f4d0d7a3c7a2f4c5e90e1e1be227fc4ff02d94abe0ac92aea53f0c5c8acc66f0e1940a6424908684973e0412584d0a00b18548144f9b8c2a4a7a41ec6e30c3e40a2283c07922b113f6280883c88d313f4802430d861a1762233c6b70a0e3e6a125c46708d2092c2ec53258486406a901c50924054c8e96b83f6a643090c404519f8d42467a98fc61703f14b0e15192c2a6371adc30f931aa63b14248b8531985464c62361c7f10d854c6e283870ca633180c31650f98d6e1272361c6a10d851b8612190f90dc244ac0ef8276a62f17ac98ac3c307e943f629090fca6271d743e65311844a48e2962c4f725894c3e0aa91d8a61b10ac28b4efb9d4a3bea821d04301454c2e2b383631f294b1621e92c4a6131ac40fc53078cce19bc368530585da0b5a981c04d009e158a974c5d704ed4a460ee92e925213e2e2fe8f8aa6033fc44f552ff87760f8297ec1670985410e8218434a5f70c8c25e454f8bfa15b434e854ea5f342cc8ab52f783024232921c08701be490a97ac56d0d3a1b0287fca7914f643fc54052f38c0218aa96fc52125bd4bc63c9872aa5df0f2427484ce8497093c125802ca4c710b49314ea5868e3a92976c17709da13327efc4e71fbd4bae30092e2839f0c6c0e752e98f1a07fa973c0e723f54b962ee85750c514b8e2168628a5c31fdc31451bd89da05dc8de52df8d5220a22edc1770bb54b7630b86b50ab94b6e05481a4a5b313d490152d78b86175c13d45db89d6176a96ac24b040e07a25d0c5e10bba2e82969c43d25a30efc1fa52cf80520622966c11703113ee62f58fb8a597064413d52c986b60f42963c0b3035140b6300902c9f1715b43154ae79f162b9c1768b489f170bc47c544d38cda134a962c3bf20454b0e301862aa583161495fc6b10ab94af62b381eb0a853cbe95e8ae905da2d2a791cf2f1cba12247914bf78ada2fda95ec2f505e22aa295dc04b0092071a5f8c4dd17c92f065f88bdf09ba2f02370c2970dc20a7a95cc02501994ade8e185a91f290c4e0ba8312a56b0fcc1fa803d07813e2e17a8aa68a8f150c7c58546a56713dc06481c4a047188481150bf8f46115c26f90bf10a14ac62f6864a8277057409d52af821204ea845c4f121154ab605981d103494aae2f186870a694aa62ba8d8aa4bf180c92f43cf879a05fc26684cf08d20f3c01643cd88ce0f3426552a7878602cc2fc83f69b17) (ReplayFast.packedGroup 6 0x2827cbc3ff2259353e2428bcc9a8319ac33b804b009e128a69cc1092011023602493f0806f14b42958037011934b611582912021349e04380e10141347636b914e97ef040499b4ad7810a0282490c3d9014d24161998a6e917311ec09f48978316042402590828e330ccc53146478ba216fc9f4403980724f7a299c03917f5060e2b58569064902a656b80a91a4e4fdc9f9938f0e3e4f62054c5c70ba2191c05489c3053e14cc0c18fef0cf2084444b89db062e0bb47cb86cd99420b9c68e45338b8e174414b40a98c8e171c2e888b901520a5e024804d053d02a60c186cd1242191c45c8ad71fde171c2e8852906562af45ce832105da35042998297053634b47d58349015206c467246cd8ba219e47fa46478662060a299c52717122b5c5ce86870bc614a448982a1055e2e5c2b485fd050718ac7ff93c084230cac502418385062b5c108818314ea14cc15793d88a67149c59c8ad7169a178c10882a10a522d042b382830c7e2d1c2fe8532850708440c18bf714e908462948b410a4e2ce47f782110506191c2b4856b168e1b345a5871916991b361418fef0c8e1ba49fa46479a9e0d1469c42838b8e17446938297030629d2108c5290a5a191c108828314e9191e7f7866b0b8e17442df8663052e349c3668647265d060e48289070ba219e48b78317030627c2997c5291682149c59c932f16952fde1578fef0a4e14a49fc85a117ed4fe633586630d9d4fde294852d045608329ecc7211fde4f629facfef0ace4f642b3938fa7e6171c2df87210c92113c9c753f39fde19ac2e385bf0cc61b343238bf6a7e300e4296852b0126042c0164d278a5214b4117820c9937326c658854b194d0a0e1418d2697ef2fdc6c84fef8cee198c7f78472a6ff13cc85a4fefa00214ac0b082fb046e149c0c2837523a617442df8feea00301f403f82fa97fb40046774bf797ee149c294832526fe2ff26becd7d07520e9c6bd4d7d9afa361a9f7c39f073a361a800ccdd0a9633f269dcd911a4e152c6bb41858cee198c237418383060614804492186562482299c5330c550a0e1418d3a9173174433c852d0a5622e453a88bb06562a248008316a7db0c6c5ce53eb86420c7455e53af988a32c494c8cd4a4d34ebc360420b8d3a49a208dc22f041502a633b85d10cf216fc296852b04ee0674054819502354fa6054827aa7cf08ac80853e5833211ca9f1cd1d0a96351a9f0c3ed06e94e3e2e386770a4e14ac331938f2185363e33b86631b1e058423953df832e062c841535d883e3f2a7c0c52d0a563e02299c81d0fda19dc331868726ba14ca9eec2bf063e0b529edc07900ee16925fbc52917ed3e060bf8f8097f7064c093819d21052fde5fb85750ad230025fbc5270a522fdc5fd4d1999fa346467053d98cd6198c36853d78cee198c23953d5801e4a1a997c56b265d3e5e0888f96a7a715ac6c84ae195d22b6c2b58ae0a7a317142e68646a79f13c43845123a24621129e6c31d0de93dbe3578715234116d622b85b49ec31794340856d235a421a70fcf6f1c3e0ffc7b04f599c2e100c7ac51af8d0246ba9e5cf751ece0ffc712443f8c26013c02483bf087d4f261dc9196a737182c9cd53ad8c2e1ad498151a78d02177c2ff869b275a0cfc1a091a6a75b177c34093ad0f894ef62c49308929f25444a7802ca13710f41f9505ba13602e27e3c5cb0ac930160a5877298070eb47e38453081a17625c9c2e304052d0e82d84c695c705749004a95857a115c96f455186c604742384325864a2e4c1958b42864b154454a8325180515463828550952b2d0c37f86e90e420c8c57182fd06424ef2525c4d5210d1c1633791028aa330142a88a9506622d0a2a8d3b11495131e3548550885319b4263870487970f2c0628428a78f03bc15c47e98a3e178c3f490648e671ccc18553c58a721fb44229064a78714a429385a6a5ff179426a92fea783177c37846078ac615741af91c08aa3181c2a853bf8d4a193a9dec2ed1e3d0236046802ca77707ac08e82d8a59b158c966855ca05f1c5c81753b98d3a1a8459f53b78e2e200281bc611206d4ed62b58824a64717e499153b38bf23fba9d8c4f921e94b8e30092e287e30f0c1f8524f835a493a9d7d0b30f893f767ee9022a75b17fc34d8847108a1fe43f8862b068a1b02971c57525c54eae18e8b5aa1a31f848684ff987923fe28aad1550bf20fc29d4c2a1053546d638b91b4a74f112428e53a58e2e13e481753a389ee10829cec56910494e5e0b384c4a6eb141c9afc0fd08a54bf62b49374a59b0ebc11a85aa8c7318e42ec470d8b9a1c3282bd0570eb146d630891a0a147199432f84eb214646828d7c69d0bbe15b48da46ef8bbe153c8d786ee8e03182c2708700a54f13e4384518f8d36463c9994a8b8c02180c54552278c4a1c828dec8470ff2497a265c6650cbe13ac26585cb0e193e96151902c9cf30f2428084ca97230dac95349738bda25ca5c7c09925992e36887914e971704440498188970304a42384b7787fe39e25b5c51d07da11c25aec69706e60fcc8e18fa896a71124189c0b306252bde22483f293fb0ed4913491393fa0ca44894ab585ea1a143604a818d4a2052489cb8f03a2244c5c884f916ee1c5c38a8b8b171a2bdc540861f0e1a197c3368b5d16a62ad442387fb26bd2d764898b9109f22bdc540861f0e1a)))) (q (q (ReplayFast.packedGroup 6 0x17442948317024a145c0528b1b15422c7c17a93e2814b02a456980c70186029438b850a814b02945ea8bd105de4f8a569c32b14f502a613f85070e2e0cf40544abf80920614093889700fa1dcc55f81bd21692afe3358677093a04f244bc03d0cee149c2df852b0cc60dd423980ab024e40223b9c049007a19ac33b85270b7e14a429586631f960eac41b841f06ea128423980ab1a7100de01b93d70332065c5f046938116024c0d344b1999e335435e8cc4824b361c66a8039196102962948ad30962060c2ba8adc8073041c82f4037830a00e401b8c5327ae149c29580a507660dd4024803d0b9e16fc2968cf50d2633c41fa83a501d6022c01681010212049464a876f2396052c109823b045e08e466c8ce519ba338401982e301d245d2349c52b0a4e029467a83b306ea0f4c2948ff50c7a02fc55f8bb3184a16946778ce519c2084c023839d02ae1a4a052c0490ee60ec4078889727ae4cf40528cfc912f3fd444b477399fa1dcc66c82210066012401e85d10b7e33c41d393d719ea2eac6708d1901d22efc9468c95021240240458276977f03a4024803d0f9a33e4093843b20120f640458c2497574f5c67a8cf119fa012401e866b0a5214b429586631a5a33745d580e3184a022c0168109192a2efc67286d10d7a0b8c59e851726ba2ff25dfd3d7009214ac296803d19e22eac0718c25011600b40848c9519ea1dcc66c8d2d19ba076c077808d19fa0e9c2e886790a5208dc7e283ab19de2ff424281190a2e13e4054831717770cbc4894bab8ee633646968cdd01de4f5c67a808d19fa33c41d382210066012401e852d0a562eac612808b005a04040848c95029645d41718baf19c92eae66e804519ea33f467883a719b208840198bab0b461f6c5d787a919c92ebe11b90c4975733740ed8cf519fa055c67282371f8a0eac6778cb9010e33e41ec80a31b1e1c543a280a90f220cd48be48978ee617442df82768ee74f5c8e98ce519fa1dcc3358663011a33d436886bd112e098412f81a4912f171c2df8d190c920c923b9d1d3014b0294672469381c220ba052c5270a560ec41ba83d31fea309433b866319ea11cc0468cb9010e02943a2904b0f5100e601b803919fd05c611d8fc4817f10547e54039830a31dc0c281710a2a31b40da907b007202fc277841f17b241ec2df85c70c8a35446bb8d891b222f542429117196512c629491dd15a502fe2e786770a4e16fc2958663017d05c683d818502e219dc29385bf0a5214ac33183b11fea0dd423992d30a1e3f2c92d8c6d096231bc5d48bab27a62eba258c1b1255d05c61fd8038817f0dd4239819707e900e663681d122564f5c0cc8be0806f061401b80bf030a02d40b886770cc611cc0c28ff5016a00f444b81850a520fec7e586770cd6128c293852b07620dd405a850f18de144c6748039009a34ec4b140bf8a520fec7e58cef07fe33c4293852b07620dd41e98ff5184a49143a286770cc611cc8258ff5184a035c01783b1007a149c2968cf5073a02fc64a8485251a052c10984b100761aec66c93c3044233f205fc127025202d40258d25210500de0c285270a5214ac01b80bf19de3f2c1d58375087a149c29583ab06ea0f4c02786770cc633c467a83a50ee611cc3498fff19711dce2e785bf07e902fe0c285270a5602fc1d88ff506ea0f4c3b9912d18791dce293852b07620dd4294843d1f9502fe0c280b502e102ee3a380a0806f02d40c28037177e31dc0b880bb0a4e14ac1d88bbb06e902ee7fa8c45017e30c405d8773031630623b9c6770cc64d223aac145270d02ee06d83b11fea00f461080bb183a44743a887691a5102ee6108089044a036c1cf80fb008202d4025903b02b6420c080810918321cec0a78c351f7608cc6168c29050a076c05d917d0f261d5205fcff5076202d401e8d411842022405f805f01721d443b48d29183a012c841880f021230d40a78c18817f3fd405f827f27ce0a2c616475d897612243b940bf9fea02d401e8c21011202fc3a8875d0ed234a460e804b21060404084811f1831350633b866321a534a608391ff188131de293852b07660dd463b8ce98cd6149c29486630a2611242d090ad0d9d31de293852b07660dd42e788129767149c2948bb2977f149c2958cf107623fd41ba8c2517770f4c8964bb38c823f4201bcbb3006e33e25d9c185016a10ac0b844d1841a340a01bc377016a10ac1cd818509a200dc0b8c171032e4f5a0b8c5cf0a4e16fc29583f506ea01cc9eb8039824e00e201bccb9006e05c20bfc6250b4905c606e8c25010a0f6482140378b9e171c05a842b084600f42df8663032a3e640bf8957006e05c450f417f9a8232540c88c770b9e171c05a842b08460374296852b1a5205fc5d984d5229e4c4c21a4bb3832a33a44a392672755134633b85cf02ce134404483770b8e02d421584230736037401e85270a56198c88283d306ea01cc1d9847324161d5c3e884391766135429385bf0a52198c5fd81271f3200e45dd932f177d2ece2938529142a2ecc5da81d1265f15a467e51058736037421a87c9208e49027ffc0dd0a523f2c1fd874d886a1d343e44ff58a4e14ac1d893e098df31bc653cff50902120c6534ff59ade12246564fef82b644126a0c04b022200da694ccf119ea02d42e385cf0096013c6a08c95084634a46774faba25e) (q (ReplayFast.packedGroup 6 0x32e60a5848507fe00f2092c0470249029606f80a49967037c94d47e98db21fa2658c5dd25c5329e2ee8ca6826f141409b4c31885a30c2381c68927b9030e38180c284230ccc10846078b96181a377c6810ddd1986078866097571abc5d54cad8d6e4f3a545c5ff151532a606b9392835b06b48df46e180461b8208cc39f0231329e2fe8f7c99431a148cf4c9b868a3a9264ac683255131de38f86d298df19948ce4bd58bc2498a008c71726ed00361eb800d0e8a028c004801117a90496073812498db3afc1a38f1e85b317cc34b83731f1a07ac0fa82d9271a02b66bf837308be3f5c1e080ad07ed31ae99990690bdd31a622c8c3c98cf013c02586b31ff931962de85c30845317e32f86650945315e19a886898a739c41ff8e7696d7112438b861126f240dc11c8b6b13fb0fcc4fe851c96d70ecc1b985a693fb065c23840819afe02c4040817103aa2daa24cc155039504e60ae8139027e12648c147b99afe27f23a9c0d902dd02e63a987b9017200441bf4737805e038c39b4c4d805e035c3944661882a0332253c4590d661272231c07900ee16a21e5c69f0c020df42b6854d0cc210121c6c45b21a6488209bcd7f0c421ae41c685631f420f2c10383c708c604dc2534c45884e458c1f982770a7e48fa620c4e3144530f634884729873037c9144c358c021fe43e3842d219d30c61dc8601080930b6359906a98530d241a28eb8984b03c48a94c218bf209240568276983b056c088922c9833052c0974c1584e609e40f0803a97fb3abc6f383ff1d592fee2f3859325112f866bf804b1b192f5601a83d7074242f25e8c5bd0b9a09ea5dfc4f5071d2ece42386f497571c549534b3da37a455a56fc3ff1ed12b76713828b1de92b4e35787151fc52afe22b84c28df31c1c2de86f8954b055c16448978c1e4ef241bc2bd0c8d20ae21593668ee717fc31545898d621624345475580861d52366c32120c91a2e348871f0d9519ae2ff85df0c9d198e1dd84d5217d0b4e34082d305a249a2323c51f209917462ef86f48983179426045cf8d1e437a2e3c5f904ed16fe0a98e328b4b032493d92948a67021406b8fab272514b602680490bae172c14f44b181e212c2295c22f075e155c2d2452987564daa268c29104564f1a258c3ad082a114a21bc0f1075a10548fb839085c300bc02091da841b15d42ff85e30d36205442a8f5b231e1fec8d441bd890600e20c2c483025d029682086d70149060e887922882df04147e441258736168a062c39f0b4502a60779282814b4f54051408d84761dba01ec3a5086a40542564037806e061401e86770a4e14a42958663011a0ecc1ba847302520f4c8e580a51fea06440588183112e4f0c2d28fb10096012401f804d0d76189417080a9018a35ec68a8d6f18d2348c1cd803307fe10da062c82b199635b46a78ca8814b02340c283b30b7e149c29583750b9e0fd433b866308e6049c094803d018a061404683b30a4e14ac1ba85bf0b9e0fd405280371766191c1e982e102de029a052c037011a06141d985bf0a4e14ac1ba85cf07ea2ecc3238677239604943318473025214a46208c311852055410e80a5239a307441b8043187a0e7406340a5830a0ecc5d98c31006e012c0528533069e30e2052c037030a0ecc5d98c3101e21dbc11d8351186902360c2803d0cee198c0528ff508e604a4093808d018b14ac296804b005a349409c813d210603140de925a811b061405283b10cee198c23985270a560dd47fa803d0ba214b404680b5041a41b45fd9128841b00dc06c8529030a0ec48e6883709620b848e78ff5024a08346228c41183a30f4614848504420b22106c1851fea049401b80d90a4e14ac1d8837507a614a429692450e8a1ce410984d0811b061405286770cc611cc09381291fea02340c98be0811b00dc0c28ff5076219dc33184730a52473441b84b1011a00f429385c7041a41b484145c7806e037c0178529030a0ec48e68837239e00f402480f10102084c2e3408d982a310460e8c3d011a121401c8c208c8f039406f8c308b8f0b8491c44b1a7de35bc1d48d7485c305540a38cac841b04948e78c6b18d2315c60a8c4d18ca0ea40aa822101be031e24282c8814b06140c180c7014a00f42e785270a56204c1ba93d700e6049c5fd8647201102960c28049112e400405240c389f24b6489540a5830a060c06380370392030c052851c830701fc0388896818f149c296803a818700dc05480c71afa06140618c6b18be315c11380332472011c01f8c650756225a061c0370186031e0aa81531a95030e9eb8037015235f42e885bf018e030c0c992ca824b00cc0178c28818f010401b81850a5241240e5827f0eee1df4823911d07f63f2c06385a3006634449208d0e818f084c8088d028187010466a8cc5197a089c01992388153039c63340a5a7ae02340c28049112e01fc3b9803d1f0200dc294852d0a560dbc093802d157e083404580a5275e171c2df86490cd619dc25186630da2149c06180a917aa2f442b58b18814b072405280c7018602a2063cd8723ce35d2061c66b0cc61b4436682f10a52030c1768ade81870b8464d40a9994e19ac33186d10a4e14a40548b05167a2a9459a8b2b27c61a2c0c1907d0e3a2b9a054c4b101521af46a38485194102a66bd92e71959029633586790cee128c33186d11afa) (ReplayFast.packedGroup 6 0x3846c948f3820604c2477c2870a65031e02180c691d705440a28e4c91cb051c0aa8e2a818b011c06248dd8206120c3ad48d9811205aa46acb0b06722d6a468cb7f06562cba466c3d522fd0d5e1d0835722d904260849272827b04240ac847b0279232614285329187230c4648225042e3b9a464c8c31dba086c77f48c38432089c1118ede917f08ac10446b98d72128a0e9c5210ada074a454c087010a3782452cb8d014122560a7873a912337d41ff8f08911b4f2c20083fd1c2122266cc83ff1b8921fe1ec8f968f2b08fc3ca487b86d600b243bc4f5243d0e261c48ffa90e7146428a886f82c603ec3dc45278486149c2f985d88fd30ef430087e890c3175c2e684eb26f92176333867b08dd216e0a8815502ae38b242cc0ed036a47d420f92b890af03f432083b508a504ee088813a88eb0e3c864845d08e9208615f82c11551205e54e82c1155503be077911488470efc30c84228ffb01341179114852f1acc80b420f8b8a16f414b41e9841e07a23facab1057a2bca3dfcaff057a2af23dec69b156901d603a82fa8d7f1a7c7f487f121fa153423e86be8f2b180c40846cf87460d9a2ccc583265105a604381688b2708dc11982728a8300bc07085a28a73038c9144315862a460433c82c71989130e2f9928887c706cc9574185820e061205ec40101790e3606b8d0119510dfe1dd8a4b09aa46da149c0b325ae204a040c5930c89000644883e300020e32002c6b3273d000e26a9106800323540018005000200cc0408567052616742cf84c30d4614e4380885506fe1fec95589308a731c7c000837f10b6249c22088bf0a3a075488a44c380020dfc4a086af274a21da1bfc71f117e4e9c0ea81d110ae4452149c8d5000600144c488f706422362040c003010243dc4d3832f06664c0448b408191aa000c002871f010211248dd80b18b96204a040c0011262178c29c87f51f0a43dc6168941125618143d140058002001449b885b0e3e15045fd859320ea22fc369837122ca08cc7e240058d1e0dcc5d185f1232a470c238859910c204a488a80b116b9000e46a80010bbe1a4400187f5107e14e48ab88d110b2230c1b985f11f1a07d4056846e800723543128035005e00c400280030e2a43dc0ff90ad076638e46de89ab033a3c140cb8ec11e6d000e001899511ee0c8447240038666000c2b488f4800b000400290f71746250419988ea800b1ff400085670b36166400180050e2a07fc149906706fe0204495908b11490dfe0ff8ad3104a249c1b990c508e10a4e0ff8ad30e2a16642cd856705262094477429391d60206017803506e6425c6de885d0101000e2fe8333000507fe3488715000f1abc36740059282425c84a896b104a2562001c7fd1f0a001c002805d00b61a8c38087a3066a208440b837f0f2a07fa000c6d90bca0eec49987bd052617f492a85e512661ef426a87c1108e4f3499f83bb0fc2195426184bf0002136c8ab87c310461efc4724001800a000c000833502d209043ba47bf8e2a2b4c87b90910ace4b0c314842d11510a4e2f289330f7e1fb429c87bd0fc213545d9832111b21c7c4378f7f20c2136c26f829290df1c7c4688593185a2322149c86f12b2265414989a690df2b4c357902f1299218e07b845290bf36846e584851b8919761d88452871b0f8c348889111aa19747c7845b219a3f2c976885f10ae0e34275845b187a26149768f8f112a0cbc431486b84660bea1c6c6910719218e017887310fe21ec25e837d033a371242fc45b25da1c7c444885f06320c74190886290bf116c976886b00661a2443791568cbb197461e812910be1c54446898090bf233419086890066217c4bb9157108a1e7489388f290bf2334190885f117e461c36982fb046623dc5fd896e917f1144863465d8db22354290803308aa11644ae86a9119a1a24190865d11e50e361c6851890df21143ce912710dd223619988f290c7216425e88be8def400c37b43e387c625ec0bb888c87c7224448d89af07c624ec2fc80b310c622445b588dd131a254c47b48dd8d2e0dcc5ae807d256d0f8e01780350bca13541dd83e30f82211c46e868906421bda48dc9b312f6246c4a9c32111b9246e48d8953224a24ec5d9c5e509aa2ecc499491b91ee2634431884d1276332c48d49b390c632f448dc32f123522461948890935700bc01980351db609846de4891912226aa480c3b90bc210b41ef4891912224024cfc82520163f0a448c89106662eac4d94999a6a24a02149c593052526163598fde926700bc01a83bb09aa0f8a46ac8d50652267a47bc5e320ca35ac29c48d591aa00cc3448321126621143ce912711ed24ce19086890de241949e085e5130a26645a989328ceb35cc11c867497671f045d94539806600d43438538999f038410b8d791a4d07366bf81cc96bb35fc5ae4ccb9afe3faa662cd7f21e1092e6bf824a997b35fc97d4ca19afe3ea21e7cd7f079d12f66bf84bc906335fc82a480f9afe40ea33bcd7f24a1026e6bf809a84a735fc12946759afe418a1e3cd7f101d0f066bf83c6871335fc1e042b39afe3f5a158cd7f1f750a6e6bf8fb0805b35fc01640c78296031a0e9d29d194220c209bcd7f0cea0b1c162824721e1005e309844109e604dc81180c90bae0a6c14f905d05620acc1c4801703a604d40e346738cee19b433986652671))) (q (q (ReplayFast.packedGroup 6 0x3a0e95f8cd58b1e3352728c32f1ca139a61d282c89ccf116c2394ac99e8612147344aa195420bc45644ac58f4e2b1203ac07700e930560ad9184979717e460a4bbd85da0bd458f4a9596f62a5457d40818bce02022c8c5910da1122624084891ccd2ede2ee8bbc975b2edc27084df17592ede5db84e3179518c63188e84920b0cd44824e5d80560e4a567ce5d15460bc456745a58d4a1692600c6a90d3e300241bc6ad106d3a0634886d09cef3fcc1cb4e5d85ea3972738c61b2611169635385a49ccb1a045748689180d397656782ed1655395685c92f49ca7443404d4205840a164495f4e51866a1c622d2c69b163d15362fe856d0a9e15340fd83770b4907d6215926e815b3e3484e81f50159393619c8aa6968707f45a14e47907e3e147f288470ff2200c351854d07fa4d9a71ccf3b1e72120c73246478c36081c2b140ad8bf202b2165c7f10d0a17742ba82cb0c8d38ce27192529c571a148d14c35986a1f9a16ed2f505ba1afa709c37d186136062418d808e9b03743a64df79e8a39ac2418f4a986b178461a4deb885a4f226f2c56d0505378634493be8d1f1ac4347919890931ab416088288e5f185415792b08ba31cbc42485d09ba7170c2e586448a7b166c4758e2e83c3078429e48958446036c44a4d39875e47f43fe45d38ba634e26a3c2f505da27b269cc9bb065626e256acad5229e0cc469c875893b314a40fb89168b2f276418e8321138d0cfe6a38ebd067e3ac22c9c593060916562cb85952229374604380891b3118c61a486309b9711c41d890e89b7b0ecc3fe4dad8cc2009491e43458d8e1b1433e434186820d147554da986920d0c7814d4786860d1c78c47f59a8e1fd26d1c5e30d0e4f12399c689057e1cca6cdc14b02ae392a6cbc153028e39726cacf791cfe12147b14d939d323b126c8c66d08dd21ee2fc879f20360fdc124824510f5149e31085269b1f116c61e4d8d80f24e026c4c9eb1b0f0ce44ff4d7f873e3d426bec1491c9935ee3418d769af31a146bbc69b21961b024ecc9d9140535d62f1864e9ae71a448664d6f8cca19b43654d6da30e1b2a6b5c24500590d061a0833f1d35354634890e29a9f44348544d4b86662bca4d5c6371355192e2e185cb0c95326e501833913dd2fee64d8bfb1d6526ae31d85d8934f39d4741854b1ca926164d389ab022226123d3c2f105ea2a7a212c049009e10821e0c3c108490ad615a82b722291bce7ce86f3107e1f847c287a69a8f0b0415f8aa2995349148978ca89a831dac8e84d3b9ba20a147234d39a08e32a2696c7b5070534a63bb87790eca410489c812e99fb041c8e84679a08248c209bc679026d24860718920989b13e467e45bf829a16fa181c0710605029e07080a69267178c49947bf90421efa05ec0dd017906160aa8184988301046264b8b89c2310210ac215226123ce0db8b8a91cb0514479459b829a2392261c59b098534962f0930a9a4703640e54d1982964e2a622c5f318890836342820c985317f47b046778dce19da2e9c331065a27722e0c5c10ba60fda2c2cc290b09345628284209a2317e45ae83f6988f39c4740854b1ca52fbe6f6912d1b59060e071818284974cb41254bbda5c214d223bc04f005a0acc1ac847696ff2dfc77e83491d692dd65de8c4716ea0ce45924bbd977a2fba0fbc1f716d5343e15682ab2229340e1a383431bed130e0fb84c28ebb021c3ae4cf599ea3d4a446c88d1eb24f2a680c0dd01d237d267fc0e101c63c2a14cc243053133e667c870899fb4a9c67cc70b0cde440249dc5df24c24f0247ac8f5127533d62018e1299e30c8c0d44cef81b2037c6cc4adf95be3dda674c3bf250123d607288f499cb17e413c4ce18166068266ec5f9048a09da66cc5bd26c125761a68f32869f0d3c4ae4cd58b224452052c0a5246d0d161a28e9c96371a7c350869d163523de02188f6998b0f344d54bfb86923bea597c26720a503be11c80ee93672cbc4d94bb384b209a42ec479f8b861e7a5c6c5bd265509b612d826c8ab30bb4589435f8dc64b7498f835f0ab12dfe1a283471d4d084610889dd065e27c25b5c69722f10a6630f829896bb170c9744b2f868e0d0c78b49539d420d244a94281850214ca50cc5df235a285e34493c0934f008c4d348f7808e23da4d9ceaf067e3aea4d7c031006600bc6cd49ab804a4b3a0f3d2dd03ce3eba4d3c027031125de021897692f7010c4bd499588063c824c6ca1f143228744e5820b142d262607380d91bf5261604c802c86bf0d7c1c749818a520d647e0497b808e01147284977808a01046e9422b809a08ac88a4577a4023a2a006c3d7246200343a28577218125be07180d71c2d16fe42d85be92d70e848b640ef809203ba4aecea91e060d34780493b9276379406b8da292b325644ae80e301ba364a4aecda901ae37aa4acc0df01ce03646cb4953868e3be226bc4bb09ad25360a3838c9283012407591149277037c06c8d94926f07540eb91148c630d1c744462f8c6216b431742838bbe1a0414145859e020d1c754439187660d64294858507210c0e037830287eb17042e983f492674194343911e869f0a841a749318c364c0a1a7d081069e0d2c75c48eb829a23aa127c24f210a0a62495c5a9275a4452493c3ed241d0a9682082a50e69246e1cd8f5c922f013c1d5911491ef01046eb48f581b6) (ReplayFast.packedGroup 6 0x1de43bd8485042637ec8258f091b66416402783ad01ee06447e28e8b1e020bcc8fd448f8a323c3c7548d3d250a10647458e3d007236cc23d848523c23c241ca83ad0c36107424786650345123e0ce8da882670d6491e410b8976021c602409989e613bc273847b1a7a143c75481551bf2018c1d4839d0af2072c78a8f091cae1ddc1ac8495091e3b945e6876524fe154c8b98e311d1604cc770809902160b8c0c48f010cee166a6fcc50f1d52390c6d9912b1bf237d2721c50f1d8a3aa271fce3f1b6606447458dff1e120e74720c485007138fe0aa80df1c7a072c7458777250a411c6fa8fe107f64324784839d090a401a71ecf1102aa037c0e587791bf63c1436b87770eca457c7188b9b1cae041c5e691ff08f63c246ffc411219137ee1d1921a9bf303648034ddb805648d23d8c0e701be03647858db3239237d22bcc3a3073a3c147848359227d01ee037807b00fa24da1b4c14502061d5408f82130ebe1d8c14d89170f621f7c78a8f0506d215e482c487f9c86373c722887f1c7d26564ca8dff1e520ffc7924995932a37e41fe8dfa932b10044ca4ccb9dbe3c8a629cc531bb520266658247064620240f191029c770dbc1f94dd3858e05e41884ccb848e0c8c0598ccb225137360c7901c9b3b1c447d344b38d5e4e92251c44126b1001600286450e3e12cc34884591b3a14a425184a69b3b1a4476744a389e6128a5dfc8ab116e22ec457884d114d1916059871f08924e9c815864b0c8a07fc0b190a88c8b1c7c2248515262e17ac96893a70c8a319c0e8850a8c8b1c7c2248515262e458c2f592d1274e1a445df859d0b3e073432286b30a152efe5df871f0892374c815868b032e45925dfc71f274d1dd671d8d9d1c823e5c6e6430987b2490a0b4c777095a018c0e540bb817639cc0d98e3c81772efc6e183431d9206bc0da8e931c1e0c24083808701ae05a405d87749cf31de46914bbf977e38f61a18ec8977f06bc0da8e931c1e02245df8f5c85cf041c173812c977f066c0cb8f3d1c7a0c248af810520ad134e6f982e31bbd10a630e84d3085239e233ac4f1177d1916766850f0cea1912790c04b20e5121e857930688fb121c23e8e7c88ff3d7c23f8e749c5f38bc0a04f198d0e4f0278bc5e125d53bfe06c80e708113bf608481a0969f1ad49d84b018c3e3dba503ca0716023fc45a74b0186562c02564d0d91592034a77dc6b30d22116433e4ef98ada286275ed16f1d79122e35287a309be115c24548118c0220425c8c32112651cb6396817b172235aa75ece511d7935ae1248d6a9deb11346c64ee787d60f942ec40b981ba0ffc05c4ee5829644f276fc48509063c92750d2571d42495c5c584df142530b62f68c2c9db70c8454e4ec581be401a760c17525653af653a832b1511352e1978d4a9d771cbc73490791f053ae619989e4826f04dc8814eb5950e0cc457e4eab829a48e271cc31d06422ada564c0970bb1024e0498fa2891338e42448ac89d4f277448982dd14013a965c4832b16713a865c58a14943f0e7480344c989c2287a01bc037099118d601b8634811f00dc047430d806e0c32332c0370cc9305601b8c14868b00dc1a24bb3806e2eca4d5c0371355261601b8984965f00dc5974981806e2602136c03704d90e2601b8388849f00dc1274139806e04e212ac03704a93a7601b9264980700dc6014b8f806e2e3a74cc0372009026601b8098907b00dc41e4e89806e3ee2734c0371f3511ae01b846a9cab00dc902428f806e0a3a08bc037022d394e01b8fb4883700dc20d4e2f806e460a714c0371f8120b601b882c903f00dc40f410d806e0432616c0371f79176601b85d88cfb00dc33e4bff8bbe4d9a1e0c61d07812f9e5ff837d17cd30a630a936c95432a8452746c18fe6442a2b9c15d0561128e01b84ef0d6641c461681390722128a17cc69d05f215cc36043158bda091c18a46ef95f20cc454144338d024cfc42287f1108e1fe42ef91af0dde30a47c592f5008a085c2198e2e8d7f395471444a98d024cfc42287f1108e1fe42ef86d90bfa15b48d786ef18523e2c97a86bf0952086494842dd8d024cfc42287f10db217f42b682dd0ddd38a634e8e289c5f055c7344e298bfa4cd26a8ca2b1f8628725dec69b0d4a28aa562c69b0d812a86508842d1441205634d91228d8f00dc36381388e672ef455044bf863e1cca22ec6411ca50fa622e8d50826f17b409b43a18d362b12048c09107d1081630d8204849713547fb88150ca20eec32b9029097d015e02b824a801b0e840064ccf805e333a18ac6e7062932e606e8cb8818f0e740634d2d9a5a1ca2705c3d5087537f624b813e97374dfc08449998c42266231ccb4b06562e6a31ac6350c71366e159847289931b942644d979a8e271417889d6811f199404783e892370e9c1d2891a9afb366c6cb8d7d1d6109e6139934104f1361e4f58d87149d2b163508ac49b6f37f47728db7010a48326d7c4a30a5211ba08dc55702350fa61f492c89a7312848724d19869236ba67ac0310e712b1634e8b408b3705848c8430d8dce0c3229ec59b0a79199612e82710bb1128632f8665094123ae0218d188f4f23ac67a4559958a1e9c2ac48eb87fa1004705453d91d614f40a58e2890b734e42ab84628b7f16fc42d8e2e9b3705546cd4e2f9c5e3ac20f4c1e904ed38be0a781531c5d)) (q (ReplayFast.packedGroup 6 0x1ac4498470b809e01247ab84031c291a860278f55009238340a5819b03321dd46e08103017d04f6312806d00e209fc151813c868b0d148c84683a16a19de8b290e508e2127434b85288af3145428c818b013115de38b902f0a32062c8b2454d8f4e387a298ca35146e15d4518450386620cac54244a985e20bb416742cd859a367406443dd87524c42166c71703a24d6a064c0c9059a3fc454b85db1fe20b342548af90a122de48928b550bca13541dd8ad303a20c943409087108e21143e0879d0fe2362c2b3851708560f741b1898f170614c471c9127156d12a619682cd065629ba166cad301920b342a6832d1f1e4494195931d0a0629c4536889d113e299c5348a6509aa12a2064c50301911536281854d059a03241958a728193074428492030192071c08491648a9b0cb416643bf877e204c77384ce89a71a143418ad8899f02cc84d42cd9fe2142430e84d303ce2b4c0e8907717320b345ab85e1263a244c75a931b2242133a269cff10a12134c29cd1711225134e7f885030bfa2b4c28484d315f62a6c19081d10ada4c3450c44d395a614242a6856d0a72134c33690f50662295a2a6c5410cda0cc487a8a848a831b645b782cf25da455c3448a95108914e62b684d3155e4bb40e882dd15620b3426a8aaa89a74be494e44cf8a9a3fa440e80c9099e3e2c11e93a8899f14842fe856d0a9a1ffc7f482ff103a0edc7ee44cd89d6133c26685cb0cda46820f3c4eb1f8e13ac385871503ce2e641aac32b1691079e27590d524423e3c22d87170dca0d5455d8b9516c62d5c57e86a109a6159c2ba856d170e244c34b86b5022e079a1aac4eb21aa3e3c38b917106aa4ee41958b15160e2d1459f856d09a7178455a91a525d512963088e88894318041dc842d081112560bb8596891f4fac9f643d5a7d62baa1ccc8c111c50da655d835586562a9a1a6c17518990bde1e48ff90c263a7481e42cf93ae12947f88ab8859b13d4809418791c2202455c8187065e2ba20c3c8e110122ae40c386e3065a297430f82430bb2275c0e893b109f204c41f28516849f127c250845926a63b3a0f6d0b521c90336564824f019906f619589fe835711646d741698d2211cc2388d6f011a4972098c65f1b2103160628e0100de01c417d40c5818a013402584d3117903160d58def018a09ac1308e030696002a062c01d035637bc0b4804d0096134c6f982191bbe05240278e1100a6366401781311b9e2394167876b1c06097c00580e10a8203141cc8e27246a3812098cd9902d2013402584d31bbe05240278e111c4206f46f6818b1bc61d740838e2502621d9c82089210a1e385a0dec1bd069a380a0dec1ab1bde0bac12f91c4835705a40258ddf05a20b346e78e03033206740c98ded19de2f346f141698096377c0278e11090a387209ec2b9001504ee3b687650fbe05a2091c13d200d046e08192868223058443540d7875e046c2ab8e5c80f7011c01a8399247100f60aa83a9247100360aa93568017002c78781551d5207440058f0f02a20034718400b9e1e002c718803d03a2003600690b51cad00f60068e570a32002c5cd8e3080270ed43fe400b801a395c005815d007a3aa428c851d0f6215e47e49007020a004a01ec00b001a395c025803d1e2621cc78a83a900f611ec8fc8e8b022206ac857407b9e22003472b8fef1d16457c08284bb0eb21a548d981b101ad00f60068e570016057428781b31e160e9401e8e8b117247e201ec50f1e16003472b81b3001604ec01e84ef0379002e780807b22be3a2c091800a837b493c680412382460b3c0c78f02813311646e5403d801a395c7f7847b0356056c0888f110a1e49242778f0b249e224401e83d90929002e03d8f010062003472b8ea90a32147494387b10af2048c00581cb24721dec17b87d880f7003472b86d70ef201ec75485190f62072a03dcf0100f636cc3b187df0f523c543af8787001a395c0ad80f3037a0ed404c41bd801a395c0ad87630fbe3c2c28a83a5036622e425640d791b237d203dc7630fbe1ea436b87790ebe1e1c0068e5700f606f403180df01ae12b47548df508f6143c0d88dad1e26120478441bd9e2a003472b81cb1d520ed40ad80fb0133203c3fe82351dc23b5c16881ec80f71d8c3ef875f0e8e3c440068e571e16147428a83a507b2056c2568539002711ec2bb400d8132004c0de8f111e1e145403d8e31001a3c2c1d2848e801b3c2c1d2814b1d1611ec2428f09032e36cc67f808707b2028c3a0874b208e1f4433b843508763c141fd896b001a0d548e08f1480f706f47458f11028a041c0098f0b023e1d643af90470e8e3c3c28a83a50eb611ec2428f090cee3c141ea85391b6603cc91d8d0100f60da233bd1ed219237d46809270837b062c7188103028a004c0c68db31e163c4408f875f0e8e248205fd145248d004e2878f131e1e3c440a58483017e3c141d181bd1d16417c009926d07b612560c68db2817f143c7898f0f090602fc7728e30817f12541ac850f025619dc05f934d247919de2878f131e1e120c0a58f111bea062c74584bb26e512562878f131e1e3c241ce88dd1c62062c2878f131e1e3c241ce8483091f00e474540999d52146428e848f1e1e3c1404c8dff1c7e3c2471884851dc9123e01a8ea9028e010c7888f0f0746123c6fa80d92446072c80392391c62) (ReplayFast.packedGroup 6 0x159c26d8fe510a2210442a880300de01b40388073276a0bfc4b88ba3125e3e2419088ce85ff13b44428ba310f221b41908f8884c7136c7f288510a92006c00c801d003e1aec38d871f0002098c4d282ff129e0e2c4bc84ed11150e2e35d8fe510a61f4c42a88030f8e1814351803f077a319c4b2899f08ae0df4263919709161234205821b074e052c06e8fd885ff1f8c26d84e909de25e44b2906105cb449449c426389b63f9442a880304c60b941c582ff12ad0e2e4128c6712d10b96172893f18ce25a417f8deb12ad0bfe27b889285cb15a48c9899284c7177c26d8fe510a2210442a87f90c0a0b94315838b25d60a848ab804d00920bfc46280b104c50e2e1509157009e013402488c713320bfa172c4db1fca2144420915705ca100c27488cf0496449446242e589b63f94428884105ca319c1c54403a2ae231a1c5d15711950b962b485671fca2144420915710aa1f1c1be8c3111a62e8c46240bb8482077426d80bb05ca1c5438d89a9136a319c2ef896d11ce455c34488470f8e200c3fc8403132e0e2c2b38ba3128641f44c184e91c26256a1c5d157108e1fe440185df0bfa013c0268049167a20941c544038bfa013c0268049194e4e742b4838b9176256c31582a113310b960ee82e507160ca44da438b8e2213e444942e58482077405d851105ca13d427c84f1111e01c42a480730b52222c340804f0ada220443e837d0d7e0d1c76442e58dd209040ee8721017701bc036807100e61c7438b871f136a26c4172831312da02ec193c4ed11310c4e037806d00e201cc27988988177260c4ad89b10d0211ec48a850b12860c4c1be89b10a92013c03880730b4e265c9da856b0bc61ffc05d88410f890b9626d84e909de10fc4c1840312d909060ee84db04820c9c38e87170e3e0e2c4ad89b1136a13a421f82e50511100e83f894287171c7c38e804f009a100c1c5860f0b06158c32f866d08460ccc4784423803e01cc21f90c28807252c4ce89a109d213bc21f868112ea258c7bd8934864f09040ee83270e2a0fe4201894b09ee221a201c04f009a1d1c35885630c320cd445543f9809e01344ad89a30c3243b2193c24103ba136c027804d009201c40398327275a100c4ad89b109d213bc2118619130625b44a1855f07f241fc48389b50dfa0cac492440383ba013c026840308f225544d686190a96157a23cc01b0032007400f8479129e13dc44544798d36136c027804d00924ccc42987f10912108c4ab85f5118e2ad42b385750ac22524478865f09260c6423c448989b64ccc42a87f90912255c49485e10a9a15d429789488a9b0134024877325860a847d988aa8913136c027804d00e201cc30c855f07f2159c99988530fe214bc210c903253a238a201d3ad1e610c9e26d894b1336267427a89a30d364ccc42987f1064e3cc44d043278a9a100a120c1dd064e090426d89a30c1610844ce871b0e3e26844cd85df11ae0c84344864f0d4e23e2210c9a3084212242a689a111ae136c9cd885110820c848328f89130e2e8c49a454d8e3a266c2ba852f130d122626d939b10a61fc434d84028843136c9cd88530fe21a6c2b38403956a235a193c1dd09b6013c02693ad08061084193856709121c7430785830ac616ac2a6899702620d8c5c888e68a9b1a04305854d1aed16ae4da89031326182c1788d7a8913100c19393ad00e201cc24487208a9b0bd417888bc864f4eb4027804d252615842af838b0cbe16f43908f99064e3af22a5c07100e6122629785aa88434eb44d8833311fd100e9d6804f009a1c6c38f87470d62158c2b085cd0b96159c20189b5135222ec59e88e688070fec19a832f1146204c1918e95177d0ff6199890285ff497c8ab889a85cb250c83f8982858701bc0278049009601c417a83051cb639641ff8dd48513013c02589a312da116435c4241a75a13e444341dd80de013c024804b00e210840ee93ad0e2a0904144899d1e421dd44b1830511ae25d417a84dd1996397a144c049009e10840ee824100de01b4038871700e61c5449582890eb6145c0e8888b0ada223a144c06f00da01c40ee871700e61c544958049009e108412082890586100c200870b05ca013c2418f50858701bc036807103ba1c5c039871512560124027842104820a2416183fd05fe120c70442ff8092013c21081dd048201bc03680710e2e01cc38a892b05860ff470782e59e4225942b689668587013c02680490e1637c42a58e068513013c02680490096311c144840307fa3762144c04f0092012c73684011bad0906037806d00e21c5c039871512564eb4027804b129625444aa856d1e422514463830505ea332c73041dd83ba3c8428b81d11101077619487a70f621d741de86dd009e0134024804b09ba115c629854d09aa22443058fc30d4a21443f1918b020e145c70c84851c1a35c477586a10112122437586ed063a0c8441382ff05ca077416182890481224628b87fd80de01b403880730fb3074444c47b18eba26d427083bd0092012c79089691f86115c42888930fc607449a584c48f4f1dd44c188830092012c0e881c102ea0cbc488477588b6488486a801f00e6145c0c590e88ed717fc00e93310cc621444948841118e3dac50b890b063202cc12383f306e644a23aec049009e108428b81d110f91d6e02780491eca388c1ff8f728e8f))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec0408241003a0f4c09e8049018a17dc89280b312ae32a414e40b98bee26d200ec0bb010204b4120813d00920314027801d017222ec67493a112b60c0c0598243053a0dcc4b78085114a2534894887f03323b2a05cc0bb0102090486e83d3027a0124062804f009632a415d91250166251c43e8dc71b8a36843b581d1073602e43dd8d4117dd0aee059829d809e01244448dc684c713a4212424183ba222a107c04f009214b4940412d81760204107812d066223ea096c20f025a4eb40388073048216a419893ad009a012447f829d11f1090635787071fe218749d6888710fa21c40fe82c2841f04b40c3834d10d1061e296820f107904b69d6804f009201c4039812d030e1ba412086bb0b52098c45988b10ada03147b48f7707fe21a406488aa84c701c49d6807304821aec2d4804904c60b24062828b0585098e1968918848304b41208869175622d2120c32d123a43bc27c8874830f04b40c382e504c609044ab82bb11250b960c3812d275a006c00c801d003e01c403986bb0b520b94164894f084a142444542c9a75a0b242b6894b0576221a172c04f009222ac45b8c650df50b26026804915b90aee2848424853b15b456e4187825a061c131c8a3027a24620c3c12d030e090419688b684830904357868d0df1090619688b4830f04b412093ad04c601c403986bb0b52061a131c3291341090619688b2830f013c024856d15be0312096c6e30a5a083c30f82430bb1020605d804f00920904131829d07a602049358713203204b40c3852d26d223c4195890a830f136c15d85010a12061c44042bb91e222ac19b890a825b1c14400408180de01b4027804900e201cc15d93690a5a02047f88c5711310206024804f05764da429683c9025a020449288a30c1a21d468a8663121d0206024804f0576109426d806f00da01c4039832f010222644d88d1520fe25b215dc95b066a22ac296820f05910a76120829d0576256c49485eb066a22ac29682c99d320cbc48542bb809e012421f9369128614b419a88a6853b02ec80c829d087e142443c429d8176090417c887c81030124027895b26d214b445d83c9130610fc4a185e50bae0edc21284db0c261b6444b808107f20b944cb86090d0e319c4b686a92142115c83083190fce1f942dd8829047e0aec187892484c7090405d829d0092013c4ab93690a5a22dc198890284830bfc05d82630a5a083c74c82410e260b249c8904e848302ec17f824084c702ec02480c505860a2c17f8263116d0c0e02480c5009e012c18142ff81760bfa181cb771ce90bfe1618049018a0a2c17f872f10d10bfe0278049111a13e4024804f111a0744276933b02ea0bfc4888925109a4e9c48442ff865e0cac48342f989f2074428d42e58a3e14844c3424184c6090216dc9a1116e07f448142c981760a744da42c380920314027804d1dde0ffc778426381760a72120c9ad04c6013c02482410189098e178890284830c0c79583ff1e4d07760e8851c830f223c43c907f110504b64c18911067622ba05dc1dd048202ec131812d030e0b0c192871d13590b0e096818703ba090405d84db1fca214c3f882c309ee0b2444942c3830e04b40ee82410176098c26d8fe510a61fc442a87c70c0a1a8c288806f009e00fc0248071059221944ab88e30d0a0c1417c82f5156a0b0c7c38bfd0ae2052c449923909da3bfc1de897e85931c7446d82f5215614bc4c54187825a077412080bb04c6136c7f288530fe2215440186a3030e0b6c2b682e50592267c55a88c68593013c0258ab50592232a172c56d1fca214c3f8842085b725544d682db0a5e264216dc04f00964e744b382c998be436a0c3c24103ba02ec13184f7111e077427784f709d20fec03882410a9202ec13180730c4a16a409684db1fca21543fc88030c0a4d0c2a7856d030e3e2c31785b10bc2177416489690a5e2582164c39b0592037421a87cb0f5a136485f8882830f013c0268049054226640c382c9050a0ca445b42c98092012c6ee84851c35061e15188ac825b077412080bb04c61ba437f922703ba090405d84db1fca04b40c382c9128a13cc43e42c989b613a4277896512be10fc7fb892c830f04b40ee82410176098c26d8fe510a2210430281870cc60b2427484f711050b264aa8f890642231a0c3c12d03ba061c27490dd1251061e0968187076e0b2440989288593013c024936905c9061e23d81dd01761bfc0c3850b111610fc43c4187825a077412080bb09b63f9442887e30a22013c02493a3128e462c0b3933a825b09040ee84db01763f9442887e310a61f4c42a87c70c0a1a8c17f884d077a061c4cf845706fa465c8c5848d0916102c1d381070296037421d87cd0f921da4823812d067a47a20c3c0bb03ba090417f884d09b63f94428826310820b244b3893d212e061c36689908593077412080bb05fe0ef442681dd048202ec26d8fe510aa1fec1c581dd048202ec131806f00e20c1434081dd048202ec13184db1fca214c3f8879d10aa1f1c30286a30a22013c01f804905f20c8417a8ab505863e1c5fe857102963bfc164875500660b6a1c5c04f0096232c4628c5f1d9e0dcc1b188d30ad6178c85d42ff84c6136c7f2885110820bfc1c5840309ce43744968f890642232a201c95f09e6220a1c5c97d09ce259a17fc2ff12fa13b444742ff933e) (q (ReplayFast.packedGroup 6 0x30dc85a81b118c242a44778d2e86f3021c1b2c197186d0d3e044834b8316331a193c691027241c218ad0c908e10c3e273908d079a15e216ec321156a42cc7c442cb855e090c99342c7891e0f52141c6dd077a20420f3c5750505005600a91e4837f38bc85a916482d3117c163867c828305a438887150281067e2398c6f08e105a60b486af1fb505a6194816921164dec4fb41698282067c1e981bf26f604fc0f3868102d2135483f8a4b1cfe277442284830d8505a60b4937b13f1079e9bd8a0082830f4c0df819f02d21c5c18981412762032433686b512260b2c0f385410649079e0f384d5122a2d7c16e8aee85970b2c5b7414187a606fc4fb81690e2e0c4c0a089f90d6a0c3a189c6890d020b3a0a0c9f925b20502187c4d51d4e27fa165cb67121a2db426a843283cf2de41818b5a828324544fa413fa55e050409f867308e611c4014807d21cd067e1e9819f037f4c6c22c86b709e21a0c80b419f97322dc40cf8b63037e2e5438b937b140506fe0b48b7d09ba0eec21683cb12261ad49d88a02833f0b34501416982d213f40f341699602176c50089c709d648840b489dc822f045c0cf8a7b0d3e295c3428719151206fc53e86dd08ae0c3c54183130e222a1c8ab8847108a26ec3fd87f10596032455a8a7f14f2159c48a8ba314ed0c4e38c8a891f4e26ea187c1bf14fa1c64544811714ae0bd435d8717252e2a1c4dd801105fa29dc182c4d51e6506fe08b8719151213f4543849509d6295c0cf8a7b0d3e3e3c910856521aa29e42e185d714ee3e2442287f1156a159c2bb8a83060615d44898a7f06be1a5c1b88f94833f067c08b8305150606fc8d3856d0aea29fc23d856721fe1ba435d86ff0e42425c53b884d14fa139c91084ff198a15e20dfc3051506045c3408a8908b206fc27890f906ee1afc29c4305a6e23af20dfc11705e2298a0cfc329150d045e5428ebd21ee07fc38a81bf09f226ea086c10d022e067a181c5df0d024d3c1be87ff1fd21afc420881d27820d2c7c542ff89b60c647ad42f9874a0ea47ab42ef8b9a1714078882c85cb133485185190316399a11fc23f097d05a615e82ef0dd21a140c085971f1221143ce82d7023a132c7334007800e05a2056c00701590b6e003880885b3001c39642c9800e35aa09bc007026d0b0e00383148577001c1e042b5800e21ba159c0071b350a9e0038e82853b001c66a4299800e1172144c0070b29098e003933c84a7001c6b6424b800e21ea120c0071309083e00382b483fb001c6874057800e015a0eec0072569073600389368383001c1c441bf800e21ca046c0070119005e0038016830f001c16c4171800e1ee209ec00702e104b60039186818b001c0e640bb800e32f205cc0071941026e00383ce8103001c25e4073800e20c2038c007240d01be003809a80db001c129404f800e1dba026c007078d012e00382b28093001c7e2402d800e00b201fc0072229007e8d687c4803b051c0aa8e7c8033177497e4007800e0064024804b204e21d40e881be803711f423f4007865e001a00cc007003205d4199832f11d100661998870800f0074037806d00e201cc00380190a1a144c95d889880330064003801d0092012c2868513038e013a00cc187000e0074024804b0a1a144c0e38871066221a2003c03f0032001c0c385f7275a01c403782fb00da0ae4026801b003e266c47d88db11660c8417681fd06463b8a00fc07100de0bec09e8323113622841908080803701344d2890311c60bb445b82db05463b72003c5f7000e240c48f8337116e4dec44940078032001c47d8919066e22cc9bd888a800f006400d801d085601c403782fb0092012c062813d000e13e40e8937b038214cc44d88a1032a0bb46dc4007827a01c403782fb000e007c450832b1145007e02680490531001e18c93ad0542099c12f8887275a01c42fe8de5127619fc34380070a8e264200dc0190bee01bc03882fb003e224c00c807100de0bec00f85f7003601c403782fb10e20206026804b1cd63ba41718f1e803f01b403881d126f60ae41a7401b86420e6200ccfa7010200640c0804e80330204308801d0892110400d8019003e0f4461681888103184400e84490882006400f804f099a0f44616404f90e20cac43a403f807e0074037806d009e0124025807100e6031405c87fd01023de473e8f5f1da6051c06c81cb11321de427b84ed09e641043cd895b130625b426a837906f6250c922836510be0fb47a740818ffa146201fc01d00de01b40388073007e11244a187d9017201bc036807100e61464189896d010213544c18177113100fe05c801d085626a4473868910ce013c026803f009604f41909157117621143f880bb0d761d1c4d185fd1276286415382250ace15bc7ec814b134d02ee473806f009e012c03889b1060a0bd473192f505110206027804b1b29007605d8081025a007414e824100de01b4038807303ba250c107898309aa3dc4216895b084a13dc44c420f80de01b4027804900e201cc131895b064e22320eec01d03ba0ccc47641dd81760204096801d0496083c05d8081025a090414e82bb0bbe077444186db10f90aee0bb887d02ee17fc2ef804f0092223426d84e710da22041908de08497090414e86e9027a229c1258bbf02ee21a2125c42504c6136c12588ae853b02e42fb83fc803b) (ReplayFast.packedGroup 6 0x16c02c80211946010c2928523020e021c3928767183100e602d8021194606446638039032e339a02dc47b00b500e65e68063007101561ce80550119016e05e80831aa600840908ca280b302f40418d530042328c02d805d00b23564475847b0243120c2428d5b1bfe355205ec0bd1ab104661d291f8817b02f46738d57024232040108ca30232041c1a541199aae02f46738121190204946308119030a062c1bc8cc68233008465184830232356a0c2c0211946010c292852318321d9c0ef8724824b355c05e8ce702423204092818503bf00bc1b2418581ba020c6a980211946010c1bd85250a461c940c2876707f60ffc0978d5508f64322092c121069e3202090c0831aa6008465180430062040c0908d5b024a11ec24281191aaa318486480dd07f606140428089186e063466341858a4a148c82d41258042328c1d287430eda1f7c1fe41218042328c08183a50906417a05ecd5701ce02f464080212446328a08cc0831aa60084651847b090a47b46aa40bd9aae072428b80e7074a020c6a980211946401c23d84851aaa47b48648c6107f602f48238777093102f688e8fe1017a331a046c5230a4212141c140839ab2147c29186cf01060e8c6ac40839ab2023467387b30ec6008465180830236320205ec191186d020e01a87ab0f6602346738083198e0234673879b0ef200846518191196630da041c7650042328c021837b0a4a148c67e8107030a11ec24287231ab635540418089010e318461b841f01d6033c1738d1f05223eb46978d5d01ca0894035408d8f661d8c0108ca3011a453c640408d8f5600d40108ca3008614942918197031630dc6638061810e041c391402186f6148c28f80211aa60184640810908f635641d1849b06cd01860308c1d198e04140108d5306f635648b5839880c301840468cc7036e31840108d531ab20e8c673837b07121e6c73c408d8042354c6ac83a319ce0234640838922c24842046c0211aa635641d185230a42147c084847b011a1edc6aa408d8212339c04680e501ce34bc6ab83ad07f10236084847b0042354c6ac83a3079d01866738d59216a32040108d5306f60e8c1c4879b0f661f5c3b184ad242211ec7f68cc68043023485a80211aae018469785210a3e04640ad911721c2044c05e87f30f0e04846ae8225074e189c2be4121804e320460881df1a7e088c0f892351a1102f6046811921c2044c013911702b602f466390b5190230443af81251aba077c69f9235024234220efc465068904963ed808d0232445c23d80211aae0dec1d384ad1ab102f604690b5190200c40308d2f0042355c074837b183a42c47f68ce71a7e356423d8223074a0ff43ee87db0f121fac09285a303e20e2c6aa80451a12357468f81df231902360308d2f017a307404640bd80c234bc05e8d5b0366023205eccc70042355c6ac83a500c234bc074837b182207946aa83ab06b204640d88c61050e100405e874d0ea21d5c1e9904b0fa214a421c86970c4e12b46ae847b0726155460a41e58042355c6ac83a506f6148c947848100a900860108d588267148c290839d1a5904666738061069234ba052c3590aa645cc8c6855703ca40cc2ec402180c234bc010808d8692339a010c3b100c234bc1bd85250a46056c4078c1d01f6084c66380a5222e438485a847b004204046408031026634fc04682b11aba347c1d480450232318406d808910690466292866102323552099cc810042148428f81331aba08d40098d091a3e0b448a8827f050a032c63041339902331c1c588070dae457a052cc1d198e084c0ad80611a5e149429081b118c2036c14391e90ea21e443d782011a3e08b46de8d3f07163572030c5250a420f1c1d880fd078234fc0308ce702b6203c037822b0426357468f8d59071620143c682df040501866ac83c700c20424640837b02660f4c1f68c3701be0292099c3c7078234fc030810919020f4468480fd1abe190c32e83fb08061fac1c58d5d04aa452c35d813288070424640837b0efe1d84691915f18c2331c0db8fec87a3087c0f8913324f1095664082551a7d04ce1bd85230a4212d43ea904b0f6a1dec1c08d231aaa04cc6304061878e0f0469f80611ab10f0611b83c080c30f1c1d883f908f601841fe83a907a235721fec37b09590f4664083c704ab3044292851f073a355412a91371a1109561ac8553241e0f9412a4061878e0ec41fc8c8108f630443ee87d50f121fac3da838b1aba01bc320806100d20e740f88d551a120d642a9920f24263b9a030cc8103920f1c291852107a20e0c03080df1aaa07c461b8359124e34221fcc47b01fa0dec0ac826300de34fc6ae8d590d7a0ea4360838a87ab0e2c23687a887a335641e7d00719cd0f1e1e78ce7078e0d1c69f43cf9ab203e40ad83c71a7e355c1bd85250a420e941e7822b007e347c1098239046201146ae8d09071600cc40287ef0fd601ac3c6873701ba080461b8c6104fe022c0d880ca879f0e940ad85230a420ecc1d58d5d1aaa0e2c40287b507064a3c23d922f1ab50f260828014878f057485443c1876203f45f041f18a4a147c16881f0873708e402743998a46147c367438b8a42147c35e8227075215fa1c4c5230a3e0d9a1bdc37b19ce05546ac437b86f634fc0ab8d5886f70dec64081511ab10dee0a1837b1946052c6ac437b832e))) (q (ReplayFast.packedGroup 6 0xe2c40287ef0f6a01ac1c1808d01be11ec2408ca519d60f8c6b340398072320a02ec043090a04ca01ccc17005e0ec401c837300ba32146438099014e019463e804d078231d429e8c71017a037c0218dff08f631a49b784af1915019604c901f190e0dac0178c0b01c2023c64484111bfe44fc729847b18e2010c0a5806526de322a032c3d31816154c0328ee6811f029c04c84db017a10f41e983b1219231a41808c7b021e3124078808f17c1043e1e985250a420a1410092770f1d029e04c8c8706d60f941e98c0b18fe029c63e83d51916154c773843d21924394032c1e100c902f669c843d2191029e63f8c0b014e0f5464540a78aa62cba04cc36b014e322c11282210131029e1f28c0b0aa63b9c053825718f9029e605821d04da31e2047c23300cb019463c405d80720dcc1f283eb182e00bc023805d18ea037c05e808f18fe054c0538c8b073e089c03587ef0716321a053c37307d60f9405e808f18fe054c06f8047005e321c1ce80a706a23f6463e86bb095d023e3da80df07a60ec40478c8b021e11346c686c91919043e11d8be118e2321c1ce808c817b0f4c3bb8741187249146398c49250a03c486a8cb318e242dc18688f2811f0e7c02383b10f6a1e3405e8c7d044a1494290806518f2023c11480f118f6312406dc285040102f61e08c87011a31c2047c233007e050c41740658a4a147c032405d80720ec460b85250a42147c07d805d18fe013415a816318fa322c01f82b1044a0e7c1198c7b18f207bc3c0878b0f1a1fbc10082a30af9017602383e507d6148c290805d1916321c1ce8157014e023c3da83830902143c64440a78446087c04ccc7d04be31e2047c02f181631043948c4901c231f4147829880cb07bc3c28745014d01761ea8c868073305c1d8805d18fa00e49af8643191900e660b805d18fa019463a80df07f603f4605844104be321c63c815503961ddc04787b518fe00e411b8c85057214a42068526811f087c292851f0ef21e0c0f7405d805e0ec460580e1011e322c05e80db00ba321404c8413081a09b202ec225008e0e7c087845307f601743da8729191a050c289803f046616fa087c39f008e148428f86250afa1fbc3f9806b0fb6050c039823318fe1ea464340db811e322c11280e1005e03c42218c49010a026464280db228d02661ac80992191036e07d8c7522b6055464340bd9916089407085250a3e31e40f787850e8a036c07880bc81b7149428f8c7903de1e143a2878b0fde1e043da8c8b0a42036c642839f00ba15f41fd86250cb9036e2948697070a12c405ecad71891023e0328c751816149428f808f18f208740f7878306a21de463f8c8d04761b2488d8cb318e1023e1d8853f011e17b412d92170c661762047d20f22960d7461e40658a26323201cc5230a420e741c0400f8042003c01c8271033a302c0478c4904ba09941358c7d00ca321a047c0f707da0974045841b1caa033c32e81770c2a023a032c0db0082149428f8c79043a07bc63c803307da03dc3c1806506b232140cd839d18ea055439a40658f021ed43c18c790066459480f8c0b0762148c2908fcd01321a5c2a18065190a0e741c0873507f6050c144865c80cb0d842c18c0280730674641401586a2350a007c021007211ec00781250a4a147c132826b1a62342c10e83d103de350c3c3875f229e047c5fb8ca4801f008401c847b00ca0fb41d8811d2072003c045825d04e2106c72a88631f4605dc0488e68801f054407b81950762149428f826504d6066c09083d1002a003c08f875f0f0e07bc10e8cc10112316a00ac0a500621494291810f002a040408181050179043e01885250a4602941e48cc2817b4cdc64840a5808a010c0208c4b18ba15cc62c4065804209ac132819b032a344c05e87870ebe33cc9088ccc8073008401c80a500ca049401885250a46066c67581951992041490887590eca1a543cb8cfd194a043c6b391c918c601040a6410f8976043c19784e4829b022400a4125829a066c6754121997631543a98cd680cb03dc1f6819504ca09ac0cd806502423332032c5250a46148428f814300ca019c0a6814f19ae338c0f781710f0227643da838319d90486082811f0ebe1e1c68980bd8a4a147c0f7821d1a6500e60108039014b149428f81950336334467b92110ebe1e1c132826b1a6a345c02dc21d03dd00e6010819b004200e46758195199204148fc80631f9100e61f683b10042047481c803900b6136c0528863082e1992052c02107da065489d903922ca148428f92970cca18cc308860f0d16029404c836d173e2fd426a8bec814b16cc2d7852117be2f747ad8bda80b700841f68195023a00e489d90390a32020c02d84410c6e18ec047405b87da0ec402d88628107116433b405b8a42016c30e86190c422f7c19a8a8c80b71994010403987da0ec404f842b004216cc2dc85af0ca6170c1ad921721d20264194826b08b6281c2a1809107be159c22087c10f86211c41186f10c522f8a010c021194600e464081031ab2016c60c87670042328c01c8d1d190101762918521073e0e0201cc0391ab1016607e82628073016c05e80831aa60084651837b1822148401c8c3700b2339c06f8055200e072c6aa83a90eee1dec69483591aba02943c6904b07a6483c68f84ab1a12085435d859b1a7d016601c8c370696) (q (ReplayFast.packedGroup 6 0x39aa019c3b10cba23f4734853f242d00860758d6104c209641348ed91caa478442b827f055e0a447a6865d09623ba479b8f3f03b64a2c89a917c802b3c7c10c82271dd24d8c7a64013808e014c8f68f3e801f0e741d18f3f06b23cda006c18322850026007802100720024006801500260564037803311be34aa019c013006630cc047815900aa3174078804f046a341c022809880ab03842928521010a02843a287850f220154683936300ce346a02ac5250a3e016a019c15911bd004e1da85250a46147c02e8043006601540098193027a0ad465b80f11846021c030810718a200bc39387810ea2493466d936300b6335a009c0550a4a148428f8c3319c603ec0af8013009e346c10982351a0e07bc3c0878d00c20804661827f050a06b462e405580aa34ac671815f00dd01560b082b500de337a019c05d076a00cc02a8c2f00b230ca02ac3b500aa01d409e405581be051c1da8d2b0c8235240908c5d021e351424280548067149428f80e500ca00cc10e806b008a07bc3c28745011a02660c98cc2811b0ed40c9813d01e20232035c043076a14942918c330326058409e8c1f01e2041c60980890e4a1d3c9269225185501961da8065181230cc613813d0a7e48d40f1802b08d6466c3628ef480cb064c1da8065198632ec035813d0a7e48d43c780f100564104627919b07a64912035c3b50a4a14846618cbb027a4d8c0788cbf189e019e10b80da80cb01843a091e280bb0ed464f8c1b0326058409e82b5192201bc0788c93193a312c0228c9726c6232464c40458a4a147c10e914923c50056006801500ba01140cc8c92808b056403780450332337a022c1590a4a147c111806b033205c40338157008a01940f787491a4d01161da85250a4208d429f923526c600fc0158cdb01e2466c0228ccf18a20f4c8a040658332335a02ec05d183605640378351185d01760a9805d00ca05640378351032647646604065993208640a785250a3e019412f81ef192d019629285210f021e34100827f053101769b1805d00ca4d8c64b805d0a4a147c0f787850e8a478c0c98c9080cb037c292851f02b236f40788065032607bc3c2874523c6023656b8c4e80cb0564037936300c9017610f805d192e05640374015802a0032032c3511a09017610f82231a0900561a3801500ba066466d936319ae087c9b18cd70a4a147c0f7878100c2019a02ec015076a30ac1178347184603ec0af803e802b005405180650f260d4402e80678326066465b405d805e010c2928523010e041c3954015802a0b8c617806700ba00bc1da80fb007e08d4682818b024a3302033c15f00bb337c06f91fb0326330200ac0650f1e1e0c10c85250a3e01bc0af801504be07bc689401580ca1e3c3c182190292190407e85250a3e099c12b825f03de309c66b8c0d005e037c02e8d0d06b2300c2a98ee6801b149428f8c3b005e00346a180151a6201bc0ac815f194a33ac06f80671a420864032878f0f06097c0f78d0a80cf01bc0ac8ca51aca050c3208d4304be342c10f805d1ac614ac2e7885a80cb08640334015802a0192033c5250a422e4a00ac015001b0ed40c9813d0476332406a800d101a3292006c0610e824572004c021001e00e405380091a6235940068065833233aa006cd690752089461d85210a3e05540328d4303260584664800d0afe1aec8ef8bd9056234840228cce80cb05541d48c3b01c200bc175838b011a019405e88070082358c8208c6301e2105484991e319910026010800f014e00e40048c2f00ce026461980a383320d446114099985e0664621822518460554072827d03bd019e0078c3e8013008400780a7007205340c280091a92064c0cc8cf31b0a34cc66682250a42147c8ec806705fa1aec2bf800da3c641044034009833200240c9800d1a6e33ec66980e102aa475a006c3a9001a337c06f8122801b0ea4290851f044a042423d827d0afe11b42554009876206640ac8d2b1a9a338c1d482250132002401f80f118ba0b843be81328013338c070822501320ea401783b10a42147c03b819b0afa189409987790ef64104006915b001202946a280a307a612c20efc3a90a42147c2bf819b8f5e45da0c2c1850332064c0ef819b19264c3c648419b81c200bc021814b033632dc1ee8cd28337052c02180e1005e1494291808700c2041c3bb87250932066c67d41df99be330464e80df093201843bb419b8752089439a4185833234cc6558cf301c2051c0c98ccd00c232d20a6c021001e029c0a68038829f0d4464e414d829a053c0b8c19919e5053e0c98199196e33ec66f838b01c2201c820915c829b0d440e482eb1a6634dc35e82270299049604380450a4a148c2908215020e4bc2053c039175e029c0928c3307aa30fa092c199024a097c0c9814f029a1af46718cc3013247620a7c2270442341a0a6c3a90a42147c2bf87af0ef60f54099cce301be1262092c19919e602640c991d91999048606f808503961ddc3bc904720823f8405183fb07a64d7a087cc0f06b2105491e84b108f60fac1f28bcd051e024c66140bd9a86329402183a90119029e5d78c431a9a06640534061808600bc292852300c1029e6c28cfb02ae064c8ec8cd28133054c0aa8d48811f0664671408d844e471c1c5406b8332308a032c39f008e148c2908c3b1a863594017822702ae) (ReplayFast.packedGroup 6 0x434441f86f50b5a16c485f406184724e9c0e680b307662bda02fc5632382157202ecd3b1c91016e36f884880b31b7c3ca40578dca0bda003c079000d01560958cca80a702cc125401380fe004a028c1d11d81011e1ce82f8808b175417740438dce05a201cc24503d100d636f8e2a8067182c72340298dca015a010c3ab13010056502831f14a9004e34b837124661512007c4f1273100360068e6b002638dc0a281031e8a00540108ebf001e37dc09d91d08043005406a8f45001a39ac0108df7090a3cfc0198e0323e248ec0144033801a00846fb8065002900a600981a6802b0054010c00d1cd6004c8f78e36802b3d140068e6b002638dc0818145008611ec6fb84851e7e047c3af8015241247ac0198f40802b003473580131c6e040c0a2811f0ec61f7c3af87cf1e8a121479f8df708f6358403484b50d76005475f80211e3e1c3c1118219075e3c0c774841d01ae216c1468634804301a4109816300423d34112857b1e0603e448b850f1e6e3d047058f488043058c0068e6b002638dc0818145056a0ebc7a0885900e2380c6dd80bf1e9100560068e6b0026488c71b4013802600d40068e6b020e00e400a80291e6d00560108f41002a00347358f45183247fc6fb8dff1e7d00a600981971b76021c7a48039001a39ac08380211e8201143a08695005101161ed80211e820054009800d1cd64864922805f1c0604bc7a28df723fe06d46d68f3e80731d9c3b8800d1cd6041c0108f410026065c6dd80871e9200a60b584bb0a1e3d2a010c01500723a3c01080d5002603e400580ed1c0603cc6dd802f1e8a0e9401483fb00f20ffc79f838f005601dc02291e9249a09fc1048ee8808b004c01080f31b76005401c8e8f01aa03e400580ed1c0600bc7a283a500520fec1ff8f3f21923cdc6e886790e9d00a60068e6b020e44743a88769251a47fc11282171e7e3d347d68ee880433d141d2800d1cd6052c01c8e8f0026057c0218f49004236ec01783d901c648a43a2874b20961ce43e88213087600fc25684b5090a15ec79f83af1e9900560098015001a00a47a58f4508f6004c735818b1d1e042c7a44029801a39ac7a2814b08f6004c0108dbb0a1e3d041d284ad0fae410401480348073062c009403583163a3a014c0870a1e3d049158f488043065c009400f81ce03647a08e030832003a009c519004236ec7a48ebf0026003473581471e8a147401492851d1e2f34921847b090a0f6c79f80339bfe3cda014c00d1cd63afc0a38e03010a4752010c51d1d7e004c0068e6b00522f3401040298a323d1407b800d1cd611ec2428f3f1bfe0eb479b80350746008475f8013001a39ac0a38043093248e48fd877b0426412c02484b505e63c7a010c1911d1d004e0738f4101ca037c06c800f1e0636ec701843d0041003e6b080e501be03647818dbb1c0600cc8f083e707de0a3a006c00f001a1462007c00f183a3a3a007c00d001e3d247a58f45002638dc0e890b4802b065c6dd4013823a457c3b180830f4a0052007cf45001a3d2c7f78e8f001e46e49578029022a38dc0098f4922be1d8c3d28dcb002b0f4c26b4013801a1452007cfef1d1e00347a581b11c06042471b81051e8a0544044811f0eb21a540b584bb1e910036022800d001e36ec0718060801f0034009800f1e7d004e022815b036648ec9248e030052037401c400f801e3cdc02280551e3e016c0cb8e8f1c6e3d147a48157119a0182007c0450366015478f805b001a065c7478e37020a3d140078f0322be1d8c3ef815b0a1e3d0406e87a91c063d341d980ee801f38dc0288063112a03a47018f410d26106493a400d9e8a01140068dbb032e016c7478e37020a015478f8157001e3cfc023839d0e76088c10f8f0304c23b62007c05b1d1e041402280f300aa3c7c0ab815b2476003c029873b0426089c14d8f4c801b015478f8f4502ae016c747804502b606cc02c8f3f092e003c92483e30052040471b913f1e8200341eb8f370026005439d405980aa3c7c7a28157073a00bc02380590b461d7c02d8e8f008a06cc8a18e37255e11ec02e405980b63a3c04380551e3e01140ad8223044e00547818f4d00b201bc7a0405d9e8a0e74023802f154a3c7a02ac04502b606cc6b0805d00aa3ba202ec1390cce197c248822d215e37f41a280271f9d015602a8e0300b63a3c0448045036601940298d610272199c0ad84910516017405b8751216a0d147a28e371e9a05441d48cf480cb0374030c50f1e81017602281b31ac2056c10d8f4d0d8e464202dcc1d0089015602281b300aa445a02cc3571e6d015602281b31ac2056c277912b064e164a022c05502123afc02a80451c6e31b4571816f1d1d005678f821f002a3b6202acebf008a11ec7a28497143e3cfa022c0e701be03647a08dbb2392380a007c3a5001e00e689f8f408067022c07580330196033c61284191e7e3d2c01c8197036238dc90e8e6a807303ac0458033019e106428c4033806617b42588f3f007210647a58519032e063471b8e8f1e8a0e7424091f8807317b42588f3f0042002c1378ed9043a03ac895865d008a3cda019c2430042002c0758d6104ea106c72a80331e6e00e47a688fd044a12c479f80459e8a074475f80e502aa01ea01cc02100160ed411a80c512823afc0a180e506a2072c78f877902c2057436b8e370236)))) (q (q (ReplayFast.packedGroup 6 0x197c8b28e7702120152004c31d0bbe1f14423883f0ff24c64047801f0b6e17f4004408f8bbe0c743e288450f3a211c3e085670aea00445b58ba3131e07ac1b181cf24de2a72022c0c906562c2c5518b2d0c020c6c77c8044811b010438b87110e2a0d5404680c909f2177c18e81d10bb60c4c28b82fd278210ac195884716262cac3fc8601065a18b453882a126362dfc26e8b1e811b1c540208079865627b2004c0c909f201e487a807b026245945878363023a0a0c0e880090a2d01e68b88a6c808b2c9c35a832d276229a2020c01d0e2e1c4438a8041008a0c945ca85db16f21a0457c82f11c722adc8758079108a1e7416b811d22ca4ec437740798d0241945258b83015a2d52022c0c909f2011457e8afb15de074434086010a2e2a6c21583211276007c151856d022e2d3c4894045808a01e498d8331022d01e617e807b03a20bc427c8913066215b408b861f21ea090c05391651d6e0d0c78e81090326070a022cb990db2176c18982cf0a06455c03d931b108a244c54a8b6e8083007438a8a01003a277400e871713fe007438880410d021a1455d4041803a01044f983310282045a020c01d0e22280c2cb89c727820af4422879d0fe2061c64a89fa807b05cc96d400f83da003a017c1a3034206740468470803f177c00f40258c06180452c401d9fe21c546cb8025003a144401790e1222e307408986b70e1a0c5a017c01d0e2a0bf401285110a26409c0178dcd035900be0c5917102f2063c12882bb005e127c02a8995142500be7e58470804b074400ec08f005e409c0128717032600f400e80a105b618749ba8516804b023c051902702ea00f40bc817d005e45c4012808f0e2e1c4438a85071086440c19192c70cce19bc16281a904c245e496c898d26ea11dc4ca403d816e00be8138025005e09fc27884f50a1a023c0208eb31bce3abc75883a500f24804725803d008a38b201ec191007a369203cc08f09e213e47f6812902c9010627884f9011e010403c8fed02c901e60948041805e09fc2788025011e48046be80410322064c6da838d1a0501060178323203e429a017c4f10a1a00940478717204e010403c92011afa02440178507014502464c48077012206440c981cb04a226cc6da87770ef208248239041124236da048c09101ea33c2048c0ff032a0282017d201007e084c017901f220500be6be89890322064c12889b3067e02846da88bf074a00bc4bb923880f3443405080790326059203cc4f109f23fb2020c4f9204e13c47f6808f204e1c5c012850d1bce3abc02081911c5a3ac41d284f109ea392c022c10320be121418a8eac80833ac475984f909e236941ec8045255e35f4725804119723a6c75685070cea0d6442e9102808b3acc6d283d91d6216fc716804115aa3a6c725910d2401009604780a5008a143427c84f509e2030c40590a501a6034441d8d7d004a01e48fa895317f618c40488098808b029405e80bf0a2e0114837861d253d02fe05e80a50e2e1c4406481c323c23bf405280bd22e21adc23385cd062e19ec28b8437093902f604780a502ea49f405140a5814a02de80e90f5016e409a02ac0551e46397c2408e58816f064c8b240a7814e210c84785a8814f0ed428b40a5811e409c27a80a901470c8c050c34106860d2477b40999d0a392c7568ec31c823ac2048c3091a31023e38a82fc810f42d4043408d81221992043c083027d02161d88b6b242d01fe358856080fb189428340178b1e01f403c861b1ce20a9c1c38207005900460428b3300fe023c0438b39011a2c944f380111632021459984f303a2005c586884d0131023e53580871672279c7f8833b15e9021e4f38087002302145999297166e279c00884f9167213dc586860b09da2c943318b0305b60cbc57a4011811a2c944f380851666023c59c84b3059a4e940088b35161a197c58184dd20fe17a459b408f810a2ccc03f84df13ce07440428b33011e2cd483f80999e8e2c0a047c71f0a3102360bb89e681171c5c044c4eb05c902164f3808516722eac1948b35010a2ce41668b0d166e01ec5988303010f2c6498d8a6b1fe20cb457a408593ce0cbc57a8335257a29aa03fd297166d01ee27c917080e3204c0598b5c80830e94042802f01ba010492282a5221101ae2708d7680d30bf4799406789ce093c85a808280cb376c907405d89523b6c573401da2b219c2003c71f003a001c28e401d803a019c38f8451089e19041318d6f1879001e033801d046e1c7c0268163218a001a01ec3d91951007600e806500ce00740b1871f0d1619348b2807303323eda00ec0670d76162400086910e3e1914002851d0a3211442278441072a01a40cf8161027a012412982b127a204c41ba8025206204244bd82130c4a033c7db819d032623d400e803d00e201747838e0f1ce6370c0358eec80e337247868e1b1cf63bcc035c285129901760aa9034807b3b4476480c71c9d007647a801d007a01746cf80c71b55017647a803d00d622a402e406b9c92031c751405d91ea0e7c15480a100ba1d1406387af1b26160201ecda71d3e37a474b88a9050a0aa200ec97b003a00f46df8e6f25323a4200ec39f003a48e2034c6910bce41d48f9804922c9019e38f86d50da645942cf8067025201ca033c71f0da6167428e81cd0b3e31da032c59d0b3e0732031c6a508ae) (q (ReplayFast.packedGroup 6 0x53e7e1885110823e4c8ab814d939221344e741398256040c7e1885510a22104271850b027210b49e4915713a602ec09fc7f91e2e159c3e38c3106ee177c312810b0f8a3e9402a8e71136d04e68ab89c88257040c5178a07109a288c19780bb13ed047e19789f68207006c510833313c101763828fe2805b040c19082db00ba047c01684d5027100b602e814f06420b3c016811f020616d409f82fd1ba60c6418882c300f63ccc095873303a243842779118827f0c8402e810302ea0542016c05d02060b6c190802d02730ccc54e402d8642047c02e8103063221340168a9e802717cc6e98012805b213419e8a59049a272a009d09903ee004c1b681cd005a05f496d411f80ba04e419083331545017608182db048e053c09c83210632017409e814d00f605541678ac1023e3cbc17e8aa9149621143f88d8b0ace055c0b3831100da19bc42e813f0a52492c57041578ace047c16d8ac1149620fc3f084d507763a341bf8abf191e05d422a8acb09b604fc043934515c10536081805d05b604e409e814f06422b0479782fd0609017608182db029e04e41908705001600247f8902f26e2136c17e89cf00ba0534799405d829e0c84167805d20fe1cca0aac2b712e5053e081814f000e002a0a7c14f0642276c190814f02a1054e0f6829682a30ccc4e2414f9fe2040a0a6c4d5139104e60818319010104ae4ae8ed48207040c00d93ea82070c741908333153503ce27b8516819b091c2f984c31fce4a92062c0cd17d203145b78339163d033600480c516de033426d9089151e0cdc58f40cd945613e417e87331e69031600d8be9018a0cd454740c5a57a28aa02ac0550649006e062800926f61b8c75d8009018a3f6c382937b003e002465680c51fb6197c844814d1d0e39dc9bd86e3037e1c1427581030d32187c951805501e6006c06689f901d628cc50a89e50d0214849a782c10e7d03ce4f1832b13ed0336062800926f63f6c7438705019a244c19589e8819b00240628fdb211205349bd84570c3e4a8c02a870509d6040c06689e103a6272a066c0c50c3e4a8c004937b00aa15b47ed9089195a4594336865f08de05347438e7709b61b8c1de837d01e63da40af84630b4204e46de839b0a760332079c00900aa147421583ca818b00247d380c5276e1c142e940cf946a135450540c580123e9c00585d2808b01145c6408980120222023c91b019e011c7b6400b81e61c140048fe3069a0314065800b146a28a450d89d506421a249c482db1415002e004834d0e0a002c30b8fd309b6032c0798fe3018a0b6c191800d064227344e489cb139e30d4830400b819603cc38280091fb63f8c1a6814f06460b6c0068321136e0a8c00593750a3a075c8b4805516361a044e689d31b2e04ac4e5414f80120d34521870500123f8c1a68a1b018a28d40658a2909ba3f6c4de80f305b6282c8308b4313d503ce004834d0e0a3f6c079833101e10536004887682971a243438ab282930eec26a85d1157d051e576814706662d620a3c14113e505160e88518828300247d3413f931e07dc9b28371025200fa09ec8d11fe228ea09dc2bd260904e61cd8dbd052904ce34884f31d9e129c48b84c30a5104be30087fb0ff214d431492f303d610ac1508070825718048d8408d8652023202ec32900b9049619484d282470ca4163412186520da208fc3291cc9046e1948be6822b0ca4828411386523932087c3291935042e1948596820f0ca45d0410586522b9a081c32920ed0406194904481ff0ca45dc407b865201ea07dc32914bd03de1948a2c81eb0ca45d840f386522702078c32913dd03be1948bc481db0ca455d40eb865228e2074c3291699039e1948a4681cb0ca460340e386522932070c32917d5037e1948b9c81bb0ca45a240db86522f1a06cc3291729035e1948aa681a70ca450740d1865228fa00ac329002a276a067c3a7075235fa065c6b700124f3a064c8610949031e4f184e309be27947c789e0818b00240c084cc818706ec14f40bf8652295205ec32f13e502de2548010814f08c48a640a58c3a0efa051cd4b11a100be81c802e8143281419589f081330d8c21585ef0fee18ba048c6570fc21312047c2f51af1023651c84c914a901ee004872080ab0154529833313d9015602a80798652294202ac07b09e213d450e8a2b00aa28dc1898915141a0b6c03c8a0080f7023428c808d0652294403d8cf914020c74006819922ca1c2203dc18f001a0c841674055811a13ac7e98a45099a11a421483cd02f628ac50e83970a320df47af8f672372120c73a40458c3e43cc5e840418d2e00b4025836d08dd007600e804509ce1e6428984fb079a010427f8086808b139c022851709ce30740b6401d808a139c00e816c808b13ec273824e8083139c2309345093e496428b401d983a1462007c5a10d6a4b32004c7150e221c5c00e80410012003c00fc1bd13d5003e27c80c903a2176c1958b111652003c58e84dd065a01ec5378b3b21ea0df432f8e771d8e0d1c17e8f24801f4c6c1968a6e80131c54388871700820234004801f138a0c6c34282f5057e27bc2ef87c5108e21143fd879d0e060b5c0f5811d08e20d8c2f780110d2e45e4007856705a61a7c4f1401f86560102004c4f903a2176c28b842b008a0cac17e80c909f20024573832d14e64c6c87a807b1642) (ReplayFast.packedGroup 6 0x162c00140eb8e3e000a073c63f0005039631e800281c718dc00140dd8c26000a06cc5ed0005034e312862281a30adc00140cf855e000a064c643000502fe2248002817b110400140b188a2000a052c447000502863248002813705046cb408d8d22054a045c02d02090226016893a810b0f9404240778d020492031c6e3014901760168f1880b71a94600401f805a1f12001c05d00c6007c001805b16220144482405d80c601745a340638666017400f800300b62f0c02883311531000e02e8003172e0ccc57c400380c601dc03d8c69023a0cbc02e808b168e02c40018ae510420bb44228689222501de0319383003d018e045801f00ba074402d808900ee2e5c5af8b6d09ee137c016851700c610f426a814680ef017403b832b168d01de00f81d100ee13dc28b843d011a0ccc58e408d811600b404484df00c6135405a407780ba016c1978bc280bb050400fc05b020601dc02e801e80ef0284527405b811212dc02d808d149e01dc16d8d88811b016c005801e80b7023405e84f92706022c04d802d1fe2016c5cb409b9fe2026a05ec145011b02347f8808d0012022425b82db00ed0236044808b011a1384305884d017a2d5401680ad15f22e0c0a586a71ae902f6197808c81370224045884d0c1613841de80bd10a2210404d40bd8c1602243d1832f16d9026e05a80ad011602f404d8bd2817b022404587a310a21f8c8c58167255a0c64832832f170502d619781468163022c18f8ae4811b00245cb808b00f600b400188450f3a016c6348b47023a2b94344813a80b7000c41f87e1108a0fec04484b701162f94046845720c202c428f868700b5000e044808b20ca000c058cba5015a2fe202dc05b168d02260588089016a0cac5bc40b5811202c4199800b17e5022605d81770112361a058cb2902ee27aa050c33313d502365d68bf11785022e06e808b1fe2038a045c32b01b1021e9c2811301d90176004805c81030cac5a540798c72039401682fd1e5e0b6c05d8323174e04f4033c4d51e3501560048080806700cc0048054806700cc0818f8f0116017402aceb9147500ce033805500ae00cc03c8087011727e419589e4810f015c01680818646003203cc5e5010e182c03c8f9305fe020203cc60b0bca01e408f40878176022c050407989c601e2033c4a302064dc402a83d300ce28ec3058057010e020c28c8199005a0032043c05500ae179401984db00f300b47ad4057803602fc19980f080ab00cc02a80d301d617ac22483c30f324c54372805701ee040c03c909f01a101e600d80bf1f86215440193b501ce183c5d9937880ab015450493a7089227f403c91bb26f208e41d981cc80f31124058405580aa01e42f580c908920f0c98a83f106c600b40068265089219342b389332042290203cc055142246d438289df0656051a02ac055005a003419180bc80ab11242f580b3262900ce03c8a3700aa28342f580c908920f0c3cc805714a600cc6a88851108241948108a3c80ab28dc0458033001a294c03c85e50dca4bbc081805514020cec75d89be80ab182c03c92f7059e03145de8e32806700b403c4029819600cc33f86910d2e015403d830f00ee00a4083802d0de2211c41f87f91f0a021c5088cb11481021e02a869b234e1c04298403381960074019807781c600b405a403387f6439408e801d019600a4019802d029a1a248ab88450f3a04ec75c884d13bd00ce0658aa100662842014c3fb01a6023403b842d005101de04381030196034c046842d00ed02d60718a35019e1bcc527408789de021c14b407780ee040c2778297016a145c0958f74816b10f4043407788b230f405a83fb02161a44767810f1f96125c22c8c3d02c21a4435982fb00ee08dc1168233054e16f42e691f3276606aa087c459187a1acc5cd8ffc82171acc34886d10ace3b3c1b183fb003a042c0f68ffd05b60e42085c6010216043c50c893313b6053484b89d0821f043c05f412b98d2144405ad0b5052d00ce019868913b500ce767801d06c628ec9379003149500a631280550c0202fc9cd88550ff200a4069909725ca0342014c62500aa02fc9cd88550ff21f1c3e08601077212848168cb101a21a5c15185330be6349200ac1030c02189400a8029006604ac09c8a8110aa21443fc8841027e01540aa8157041a02d20abc5df1eb60c643fc87fb13a215d463592ab17fe1dcc1b181eb08560a848aa41558bbe1a5c84f8ba30be20dcc8e1850b0ace161c0e683c4827f213c016915720ca274209cc5df139a04e435389e282731a24016864e8257136c86a8b8a806700a400a85df020604ac51380ad144a15a4019809a825700a400a81031f8621543fc812b17460dcc2b38bff08564e82095c02902063f0c4288841002a026c05ac5df13a2462416d89fa813700b4832402981420b6c00ac1030c0218940958139154228444ed8689122a28ec05d8015005228641b18567027d00a608189db0d12245451d83b90bbe1804502801523120afc423883f0f821f1c3fc8f9f120218b4150802909b648842b2809b02ce170c2e5823f0dc2270a014c2a10812101405a828106fa0c2c524828702ce270c30d8028829f177c37b8bd4827f263c52085751ae6015209cc12b020604e47e1885110822154271814f02aa272421693c9027e274a0aac14f1f862144420810b142d))) (q (q (ReplayFast.packedGroup 6 0x2c18c800f0bba003405680b30bf200dc12182050c3609dc01d914d03d608a40158023004e191c2ae80170ace00e41b18da30a6e1fb440e80430dc60fd4415938480873bec71440398166133c2e08efb00bd00de014800100160c64006800f0d2202b405985f9006e08a412d8039099e0fdc7678606807307ac34883631b4603ec01c80430ace4afc03f85c91df60082021c5dd0a6e1fdc9614039a29a32bc2c840378d22006605980188053003434880b30052006668885c719ba30841b58019059100a605980ad0052003487b82db001a002c00080b3015a00a40f58319001e1a44368811108e20d8c6d18086805308d40aa81530052013c1da83f2800300dc150800d0d621acc336800b0d221aec05680b30bf244948b280011cee0fa409893e50252049c0c9810906de0b2413b822910d625ec6be80290da6230c01c81f3008500e605983d3007e02e406a8047105e3f641a48daa806f0034336800b0d224f94006800b0d621abc3378669016617e4892916507d204c4094812706de0b2401b85c703fa034c01c8ee703b900de8b2812702620dbc3598109032604a434886b1224a39dc35d80ad016617e4114825f10d625ec6be8037046a07cc369804383ba1434021403780020f4c01f817f017203544618047105e3f646d8400b85b60034348800b008a00dc8b2813102520dbc0fe8ebc806f00343488045015a02cc01b85c917a233648b18231014e0dbc07e846b007e07540d440378bf2012422d8f9121aa0b6401b4049801a0b6c005804915620cbc568404985b60034007800b224a021c3438049157a2ab41de84e1005a0174001866b107e4ab432b87e1272d01260078687224a0b6c006800b0d22011415080ad065e048c5638601065a1fa40448a61000608f4215932103a24ab411480c30a2d01160598ce500a609141248019824e0aca005c691015a02cc3578019001609cc5e582330da1006600c83e90d5e1b8c16d8691016617e407c80450092069c7338b8f035e4e52024c0b301f21b8c05685f90252049c164827b0462029c01f846b088a0fca00cc3e90d5e1b8c16d8691015a02cc2fc81a5021a014c164827b2252029c011881f02820622007c0ad05b6003a006c0ad05b60034007cab3065e006c56d400d815a0b3c03b82db0aea177400c8049001e07ac29a87ed103a015403d800d1ca2048a02ac2db016617e487d807b054200343b98122803317741678575015a01dc059831900aa42ec29a836303d60fcc688842b054218bc40e881b0fe2210400c4055863217742ba87ed0ff6211441c80198de2362c06b400f8bba0b3c2ba80ad00ee02cc2fc804903d608a429a87ed103a003c215881307e64b443cf810f05424b747c592f31585003e16785750bba07ac29a87ed103a08a45db80190c5e17ec30182a1001e4c9496e8a5a809315d4059827326460a4c15080988087070c0014029846a05fa00ac4f30a2d002e2fc80b304f2403a001c003013a015c016800b00aa276a005c00b0006027405d8057002a053409b8102802b0b6c04e4003813a015c0168055000600546a3801505fa027402b802d01760c8c16d813d00ce2842001c01505fa351c04e8057001600b405d832305b6000c78d84d50666277a00ac0070017015c01686d9013a002c01489db0d12455c422883f0f3a1e843f089f10662449c09d82bd05da270c0f5811d018231a46c78c3d145e005409e84550d5a188441b86ab0e7a29045248f8d258228440fd84d520c236041744029866600a40608057005a2714344866b09b60234063402981821a44024809d0dce015c2ef802d0ca21a6435286a70d464f0402188470ff24b0c4f18efb058a26e44f4861b21ae070401481028093030402b802d0ace0414199833502a21a2433586990d4a1a8c4f184590d221b444dc89e900ea400423982050091041604e80c10ace136c0b9810502a105ce37386b31df60a5c3488043090d041602b9157107e3e14199810513c64cc44f2410589b63e4c04e40c180ae00b403d800d0646027205bc69100f5027600d821081170d6490a8e80809702dc045803305d6041402582ed06562af2025c7bf005a1a4436e8aff15522c8c8ab868908ae211c42287fb25be2d0419686b10d1e29d436880110ace163c49992ab06c607ac5c0846f10ba4b54121829d03fa012c06080af02e62d7404e4105816e0ccc197802d15e22a6c35284df0d1219aa05bc08b02ee028a04dc32f15e5022e01982eb03fd00ce04d8d971e5e04141898177159e022c0198f7b109a1ccc2ac850503a24e0c28b807b0179022e7978177159e041418981790e66022c2d284df0cd605bc05b85e30c9e182c892855882f307449c184f300f605c605f8516806712a454e82f51609002e312800a8053189401440038066000a0b7cb53000501163128044819b1894066416d9852000a0b5c62509a1003e312800e800f001c001406180c2000a0b4c2cb000500160028002826f04dc00141638c4a353a0b0d24b0005057e144800282b7192c00141599356000a0abc20f0005055631293da82a718942ad414b8b32000a0a2cc45000504fe0fc8002825b04b4001413991fa000a095d3a7000504969aa8002823f4d1c001407380e6000a089d2a10005043e312914a82173e0c00141078b06000a03dc62500f503de2c6800281e3) (ReplayFast.packedGroup 6 0x11ec02b802300ba01440248037007607540eb812d2322005c79a916700b20bd47b38061023603ba030c6890bca41f4016806300da193a02ec03b03a2147403e805710ae074401d802105fa1612012c001017e1474012851480af000405f803b102601840ad403b807600040758567006e008c00a868900ae1a947bd800900fd015e0008015006e03ac2b380650d3e0b7201dc2db002a015c000803b01ce03942b380b307e605141b1893300b9015e0008081000605dc00a80e701ca03ac23d807d0ace02cc80d83f3028a0c641b189330066004402b807906722e12040c00101ca175c4094043828a010a03fc32f05ba2dea03ec003000202f40e880f280f71a7416e4029816600a40ab40798d022b146bb88330b5a46aa034c03300d10056004801480ef018c9cd88d480eb1a74026406f8d0220547c4406d8c1618145da4039801200e2033c16f006d00960e880488037210400085e5000e009200cc01b0031019600d807880c7006c09e405f8036028a02ec01b1d49016e00d83a080b3006c02d405780362dd202ac01b1d79014e00d87be80a3006c750404f80362aa2026c01b17bd012e00d8aca8093006c285404780362f3a022c01b1579010e00d8b888083006c5eb403f95de4e6c57d403da20e3f54812403180021a5c083814b21920582014c0a51c75008600380018002000a009c2431b064eca000c013065e000400983070071004e01092bd002600fa010c0010282040406f401981fe036c07084dd027900560808038802705040008331066a03a2000cff102823af40108037005a004c9e088470bbe00a441f8f8500020ccc0568011025e159c0bb81411fe200547e1860107f6186c01883bd0e020cbc270869915e200f40e8801909e615740b3816b038900c6000833302ee3fc404d402182ee00a40008ff10666213404d4015977600b49e0883f1f0a3f9427080a2800300b400993c110961cc4422879d108e1fe401486010282177c0008041011240b4315842f086200dc16d80ad00420054008856916810056016814100264f04422879d10961cc401486010bbe211c3fc862b011210bc218902d006e0b6c05985f90856109c01083f322c60fd405685670029008609d82ed224e0cac01883530442248c755401595fe00440e881e7010200540109308808305dc0a0813d0082135401b80ad05b60a8c1508001005200b400983fb03a200640218243276607ac000802d00264f04422879d02821efc02582d480870ef49e0883f0fc221143ce811715222a4c15f84dd23161fa40b3823d19c24eec9d9404185460a84014801302ee050409e802d278220fc3f083fb1efe010c01b82db009200660e884f308b205e428b8041049e1a441f484450896496409a846f00320a74435808a808705dc0a0813d005200b400993c1107e1f847bf83bd108e1fe43e387c10c02177c216814f1e2e0f841b185670a66263c204840706ee136c01680132782211c3fc80291e2e159c1fd814102ee01045488bd7257a32c42b48b73010239c45e04041a706129c03d40018052004c0bb8141027a00b4000803709aa24540a78acb06c64e0c05b8ece802700a40098141005a1a2433f80470bbe135442686f5108e20fc3e087e117aa3dfc1b18ecf1595004e34486870cfe05040bb813d06262b341978ab102ea0c8c16d92bd019a4604009806d00ca11ba014c177028200a409e804106662c2a020c177028200a409e80411fe23942020c05102ee050405140298082010c02292c5009a13dc014404d805a0504962803709ee0744026814902ce070c084802d0292059c2ef84d50dea211c3e081a1013e4c3497f404d80a20126591832b16e50116021814100824af45b2832b162d010e02185ff0082011496284f7006e198c199832f00522bc2022c32f0089011e0008036808b0ccc5774043a57a01067f88e510082050401f832b14e90106728832d0546180c0e8814116ca13dc55e85170d1210ac044403f9fe2045a01ec03d0caa194480684c4807b4f043358091107d00a60e893830106145c03d8129005100be0ce802e8077006c09140398036045201bc0370012051a01bc01b006e0cac5844037801202d2015c69703a2068c01e81a50252049c057815f22f60102014c4430265009e2798002804b0c4c378402382ee000a007c65b0fea0dfc007401781ee03c401f400f828e0afc40b400b80163e8c04a8158801b0744001400b812e103c7d140099fe2000a000c0b3001a000400b800906c60fcc5c0844500550026004800b06320b6c00780230ace24cc0434023801a005c01282ab0016097c00086910bf21b4436580230a2602e42868b81025205740429039051e071c0014023802e00240058001001a009415582ad0d224494368825f06320b6c00780b30bf20fcc055836f218a07f40268be118d20acc4d781a108ea050c28b81d9008e02a44ac88f70046021a012c0250012005c150800b06320b6c00780b30bf2159c14c8813076e4b445458026804b003400b80010d22058c36840098016005c12b82a106320b6c00785f900c6002403e80cb004a1774014862b1036210483280ed065a03ea015c3f308e203f403782631d0100a62b3856906be244c1968a5a804f177428f89330c5603b407d80591031008e6d1893304422d42004c00100123f6a00bc0290002)) (q (ReplayFast.packedGroup 5 0x1401b8021059e0a8400a802d1f12212c3988003039200cc1a94003800a001c006832f0666000c7f88a9a801b136c0108313004e0014011806320fa012a005c1d500420bf40048b8102520d8c0b28023000a002c010903902420c4c01682cf00660bf402f800f006e3e24006884709b61f040fa8516801f000406c80b319c205c4286916303720902006cf89108e1f0483f84d5098249bc79681191c69002e00280010042048401682cf0a3201a428e812b09b602f401b8023003613544288076800f000428b80c90a310016000800700120004005800502da0152005c00100160bf4006800f01b206440ca80bd0006005c04981b7024a090c7df8012802f0004004810b00a9004e0b28072801f000c00a802d0002008c00a86890016059c05f8175001e00dc2f280330de221143ce82d503d605a402a400b801a000c0008013004602fc01b80bd0066071428c80150d121794005801706321bc4422883f0f3a3e1400c81a1023a0b5c15e82bf0fea014c57784e1007d006600080130046146405e81c5002e038c0174017800206948f0802b0225002e00080bd0dce4af4005401380021434002813900120152002c001002e001400980650002004c00b801d000a01f400a800900060cbc5b08b7b109a05e401b4013802a000417a8567005a0064197806f006e02fc19a8009102602cc08b85cb019e051400940198002005c00c84db003e016c09f80f7039a14640728516803f000400c84db002e0074031802d0ace0b7455a8037106602fc420801f2222419400480b30b5e12e428a803501ce010a00cc001002e00740318567003200dc00281790005006601684d505ba195c01e40178046000401d807d0ace005c01c801901ea182c0478024802f000401d8567005a005c0588031018a01040838047106621047c480d1015e051401b40478f7a01d455a40418076005c01880c505ea00b4344807d0ace011c37888450f3a1fc43de8ab500821964499855105ad011e2d685e300822ea40358bc8806300040eb80b101d6147200bc0010076005c012c0070189005e03e802500a2074426d803b008e00c400b404780020bd401685670f7a01bc1978833006e210405f811f20ca039c16d80b3028a2da2018c02d0076159c018804112660d8c5c040318002159c083804d0d3a0b740334025800200b401d807d0ace009407580c505ea01e400b8129170245941b18933008205bc018803700f6013200bc00102be005c020820b0099009603e8025000200b4344803b0ace00dc2f286f1108a20fc3f887e1000e031416e87bd0cae40fc023403b80fa11ec01d802300ba012428c800100fa) (ReplayFast.packedGroup 2 0xa800500420004004800a800300240008005005a000c0038037017e05bc059807107e607ac1b18da315660ce400840078046017c0028001059e00b406c8003000e037405e80a10066159c0374007800a21345568339153d000e003800280170114195804e800f000400580288007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24954 : (runProg 6 (evenMask 217) (s24954,get4 s24954 0) p24954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h78 h86 h90 h91 h96 h106 h108 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z4976 u15 15),Z940,Z940⟩,⟨Z1986,Z5867,Z1986,Z1986⟩,⟨(R u53 Z2809 53),(R Z6991 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4088 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1132,Z5230,Z1132,Z1132⟩,⟨Z2194,Z6129,Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z7290,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4361 u91 91),Z387,Z387⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5445 u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2441,(R Z6348 u64 64),Z2441,Z2441⟩,⟨(R Z3232 u64 64),(R Z7642 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4645,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1788,Z5572,Z1788,Z1788⟩,⟨Z2691,(R (R Z6673 u108 108) u110 110),Z2691,Z2691⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z5011 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2025,Z5966,Z2025,Z2025⟩,⟨(R u117 Z2848 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4196 u91 91),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1182,(R (R Z5318 u90 90) u91 91),Z1182,Z1182⟩,⟨(R Z2238 u108 108),Z6190,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3003 57),Z7428,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4418,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1513 32),(R Z5479 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6417,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3312 u96 96),Z7712,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4704,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1831 4),Z5696,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2713,(R Z6763 u64 64),Z2713,Z2713⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1044 u22 22),(R Z5046 u15 15),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u112 Z2064 112),(R Z6010 u108 108),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2904,Z7160,Z2904,Z2904⟩⟩,⟨⟨Z315,(R Z4260 u90 90),Z315,Z315⟩,⟨(R u57 Z1248 57),(R Z5362 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,Z6245,Z2319,Z2319⟩,⟨(R Z3074 u64 64),(R Z7467 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4509,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u31 Z1608 31) 32),(R Z5502 u91 91),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2607,Z6494,Z2607,Z2607⟩,⟨Z3372,(R Z7758 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z753,(R Z4935 u15 15),Z753,Z753⟩,⟨(R u117 Z1903 117),Z5746,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6866,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3958,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1114 86),(R Z5207 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2121 121),Z6061,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),Z7246,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4304 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u31 Z1347 31),(R Z5411 u90 90),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2415,Z6302,Z2415,Z2415⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7577 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4600,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1700 65),Z5539,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R Z6568 u64 64),Z2662,Z2662⟩,⟨Z3418,(R Z7827 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4955 u15 15) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1948,Z5811,Z1948,Z1948⟩,⟨(R u53 Z2756 53),Z6917,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u91 91),(R Z4994 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2001,Z5874,Z2001,Z2001⟩,⟨(R u53 Z2819 53),(R Z7017 u108 108),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4105 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1141,Z5234,Z1141,Z1141⟩,⟨Z2207,Z6157,Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z7332,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4376,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u31 Z1450 31),(R Z5453 u91 91),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2447,Z6361,Z2447,Z2447⟩,⟨(R Z3260 u95 95),(R Z7672 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z651,Z4677,Z651,Z651⟩,⟨Z1796,Z5576,Z1796,Z1796⟩,⟨Z2697,(R (R Z6686 u64 64) u108 108),Z2697,Z2697⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z5025 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2029,Z5974,Z2029,Z2029⟩,⟨(R Z2880 u64 64),Z7038,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4209,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R Z1205 u22 22),(R (R Z5326 u90 90) u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2252,Z6210,Z2252,Z2252⟩,⟨(R u57 Z3013 57),(R Z7433 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4472,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5484 u91 91),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6448 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3323,Z7720,Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4720,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u4 Z1838 4),Z5719,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2717,Z6787,Z2717,Z2717⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5050 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u112 Z2070 112),Z6029,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2908,Z7190,Z2908,Z2908⟩⟩,⟨⟨Z327,(R Z4277 u90 90),Z327,Z327⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5387 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2336,Z6261,Z2336,Z2336⟩,⟨Z3096,Z7472,Z3096,Z3096⟩⟩,⟨⟨(R u4 Z554 4),Z4532,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z5506 u91 91),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2613,(R Z6513 u108 108),Z2613,Z2613⟩,⟨Z3378,(R (R Z7765 u64 64) u110 110),Z3378,Z3378⟩⟩,⟨⟨Z758,(R (R Z4940 u15 15) u90 90),Z758,Z758⟩,⟨(R u117 Z1911 117),Z5790,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2743 117),(R Z6876 u108 108),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4056 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1118 86),(R Z5214 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2128 121),(R Z6082 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),Z7254,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4316 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1365,(R Z5416 u90 90),Z1365,Z1365⟩,⟨(R u112 Z2429 112),Z6310,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3158,(R Z7596 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4616,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1738 u42 42),Z5553,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2667,Z6621,Z2667,Z2667⟩,⟨Z3425,(R Z7832 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z859,(R (R Z4961 u15 15) u91 91),Z859,Z859⟩,⟨Z1957,Z5815,Z1957,Z1957⟩,⟨(R u117 Z2781 117),Z6939,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z5001 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2008,Z5914,Z2008,Z2008⟩,⟨(R u117 Z2834 117),(R Z7021 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4113 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,Z5284,Z1161,Z1161⟩,⟨Z2228,Z6169,Z2228,Z2228⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7378 u108 108),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4392,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1496 u95 95),(R Z5460 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u112 Z2490 112),Z6378,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u112 Z3293 112),(R (R Z7684 u64 64) u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u78 Z683 78),Z4684,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1814,Z5580,Z1814,Z1814⟩,⟨Z2701,(R Z6710 u64 64),Z2701,Z2701⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5030 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2040,Z5982,Z2040,Z2040⟩,⟨(R Z2885 u64 64),(R Z7117 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4236,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1215,(R Z5332 u90 90),Z1215,Z1215⟩,⟨(R Z2266 u42 42),Z6226,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3027 121),(R Z7439 u108 108),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z517,Z4489,Z517,Z517⟩,⟨(R u32 (R u31 Z1558 31) 32),(R Z5494 u91 91),(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨Z2576,Z6461,Z2576,Z2576⟩,⟨Z3339,(R Z7727 u110 110),Z3339,Z3339⟩⟩,⟨⟨Z736,Z4728,Z736,Z736⟩,⟨(R u68 Z1857 68),Z5723,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),(R Z6824 u108 108),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3882,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z5054 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 Z2076 112),Z6041,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2914 57),Z7220,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z332,(R Z4289 u90 90),Z332,Z332⟩,⟨Z1302,(R Z5396 u90 90),Z1302,Z1302⟩,⟨(R Z2346 u110 110),(R Z6277 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3102 u108 108),(R Z7481 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u4 Z561 4),Z4540,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1623 32),Z5526,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2639,(R Z6530 u64 64),Z2639,Z2639⟩,⟨Z3385,(R Z7818 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R (R Z4946 u15 15) u90 90),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1919,Z5802,Z1919,Z1919⟩,⟨(R u117 Z2748 117),Z6902,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4064 u15 15) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1122 86),(R Z5219 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6101,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u121 Z2939 121),Z7275,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4328 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1401 32),(R Z5422 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2433 112),Z6326,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R Z3180 u64 64),(R Z7622 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4626,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u106 Z1752 106),Z5557,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2674,Z6641,Z2674,Z2674⟩,⟨Z3443,(R (R Z7839 u64 64) u110 110),Z3443,Z3443⟩⟩,⟨⟨Z888,(R (R Z4965 u15 15) u91 91),Z888,Z888⟩,⟨(R Z1971 u110 110),Z5831,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2785 117),Z6965,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z5007 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2012,Z5958,Z2012,Z2012⟩,⟨(R u117 Z2844 117),(R Z7028 u108 108),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4120 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,Z5309,Z1178,Z1178⟩,⟨Z2234,Z6181,Z2234,Z2234⟩,⟨Z2999,(R Z7418 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),Z4408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R Z5475 u91 91),Z1500,Z1500⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),Z6394,(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,⟨Z3301,(R Z7692 u108 108),Z3301,Z3301⟩⟩,⟨⟨(R u78 Z690 78),Z4693,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1822 4),Z5584,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,(R Z6730 u64 64),Z2706,Z2706⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5034 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2055 u48 48),Z5990,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2898,(R Z7151 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z303 u15 15),Z4250,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1233 u96 96),(R Z5337 u90 90),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2296,Z6234,Z2296,Z2296⟩,⟨(R u121 Z3039 121),(R Z7443 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4500,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u31 Z1566 31),(R Z5498 u91 91),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2585,Z6486,Z2585,Z2585⟩,⟨Z3353,(R Z7749 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z744,(R (R Z4922 u15 15) u91 91),Z744,Z744⟩,⟨(R u53 Z1874 53),Z5730,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),(R Z6838 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3910 u90 90),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u86 Z1105 86),(R Z5197 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6049,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2922 57),Z7241,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4297 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R Z5406 u90 90),Z1313,Z1313⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6294,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4549,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1689 65),Z5531,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6549 u108 108),Z2658,Z2658⟩,⟨Z3412,(R Z7822 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z811,(R (R Z4950 u15 15) u90 90),Z811,Z811⟩,⟨Z1939,Z5807,Z1939,Z1939⟩,⟨(R u117 Z2752 117),Z6911,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4076 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1126 86),Z5224,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6113,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u121 Z2943 121),(R Z7282 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4352 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1412 32),(R Z5427 u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2437 112),(R Z6334 u110 110),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R Z3205 u110 110),Z7637,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z631 78),Z4636,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1770,Z5562,Z1770,Z1770⟩,⟨Z2681,(R Z6652 u64 64),Z2681,Z2681⟩,⟨Z3470,(R (R (R Z7845 u64 64) u108 108) u110 110),Z3470,Z3470⟩⟩,⟨⟨(R Z914 u90 90),(R Z4971 u15 15),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1976 u110 110),Z5859,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6985,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z4977 u15 15),Z941,Z941⟩,⟨Z1995,Z5869,Z1995,Z1995⟩,⟨(R u53 Z2810 53),(R Z7000 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z175,(R Z4092 u15 15),Z175,Z175⟩,⟨(R u31 Z1134 31),Z5231,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2196,Z6137,Z2196,Z2196⟩,⟨(R u57 Z2948 57),(R Z7292 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4364 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5448 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2444,Z6350,Z2444,Z2444⟩,⟨Z3243,(R Z7651 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z637,Z4648,Z637,Z637⟩,⟨Z1789,Z5573,Z1789,Z1789⟩,⟨Z2693,(R Z6678 u108 108),Z2693,Z2693⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z5021 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2026,Z5969,Z2026,Z2026⟩,⟨Z2857,Z7034,Z2857,Z2857⟩⟩,⟨⟨(R Z250 u14 14),Z4200,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1191 32),(R (R Z5319 u90 90) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2239 u108 108),Z6193,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3010 57),(R Z7429 u108 108),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4419,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5480 u91 91),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6430 u108 108),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3317,(R Z7713 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4708,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u4 Z1833 4),Z5697,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2714,Z6781,Z2714,Z2714⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5047 u15 15),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u112 Z2065 112),Z6021,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2905,(R Z7162 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z321,(R Z4265 u90 90),Z321,Z321⟩,⟨Z1256,(R Z5368 u90 90),Z1256,Z1256⟩,⟨Z2320,Z6249,Z2320,Z2320⟩,⟨(R Z3075 u64 64),Z7468,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z546,Z4512,Z546,Z546⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z5503 u91 91),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨Z2608,Z6501,Z2608,Z2608⟩,⟨Z3373,(R Z7760 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z754 u95 95),(R Z4936 u15 15),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u117 Z1905 117),Z5749,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6867,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3962,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1115 86),(R Z5208 u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2123 121),Z6069,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R Z7247 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4308 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R Z5412 u90 90),Z1349,Z1349⟩,⟨Z2418,Z6305,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7578,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4604,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨Z2663,Z6601,Z2663,Z2663⟩,⟨Z3420,(R (R Z7829 u64 64) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4957 u15 15) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1949,Z5812,Z1949,Z1949⟩,⟨(R u53 Z2758 53),(R Z6931 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R Z4998 u15 15),Z966,Z966⟩,⟨Z2003,Z5882,Z2003,Z2003⟩,⟨(R u53 Z2820 53),(R Z7018 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4108 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u31 Z1146 31),Z5267,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2210,Z6161,Z2210,Z2210⟩,⟨(R u57 Z2955 57),(R Z7342 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4380,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,(R Z5456 u91 91),Z1472,Z1472⟩,⟨Z2453,Z6369,Z2453,Z2453⟩,⟨(R Z3261 u95 95),(R Z7677 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u78 Z679 78),Z4680,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1799,Z5577,Z1799,Z1799⟩,⟨Z2698,(R (R Z6688 u64 64) u108 108),Z2698,Z2698⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z5026 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z5977,Z2030,Z2030⟩,⟨(R Z2881 u64 64),(R Z7048 u108 108),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4212,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u86 Z1209 86),(R Z5328 u90 90),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6213 u108 108),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z3014 57),Z7434,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z493,Z4477,Z493,Z493⟩,⟨(R u32 (R u31 Z1554 31) 32),(R Z5485 u91 91),(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6449,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3325,(R Z7722 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z732,Z4721,Z732,Z732⟩,⟨(R u68 Z1848 68),Z5720,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2718,(R Z6788 u108 108),Z2718,Z2718⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5051 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u112 Z2071 112),Z6033,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2909,Z7191,Z2909,Z2909⟩⟩,⟨⟨Z328,(R Z4280 u90 90),Z328,Z328⟩,⟨Z1290,(R Z5389 u90 90),Z1290,Z1290⟩,⟨(R Z2342 u110 110),Z6270,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3099 u108 108),(R Z7473 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u4 Z555 4),Z4536,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1617 32),(R Z5507 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2623,(R Z6514 u108 108),Z2623,Z2623⟩,⟨Z3380,(R Z7767 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4941 u15 15) u90 90),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u117 Z1913 117),Z5792,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R (R Z6877 u64 64) u108 108),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4057 u15 15) u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1119 86),(R Z5216 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u106 Z2171 106),Z6094,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2936 121),(R Z7256 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4321 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,(R Z5417 u90 90),Z1394,Z1394⟩,⟨(R u112 Z2430 112),Z6317,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3177,Z7615,Z3177,Z3177⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4617,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u106 Z1743 106),Z5554,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2668,(R Z6628 u64 64),Z2668,Z2668⟩,⟨Z3427,(R Z7834 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z864,(R (R Z4962 u15 15) u91 91),Z864,Z864⟩,⟨Z1962,Z5816,Z1962,Z1962⟩,⟨(R u117 Z2782 117),Z6940,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,(R Z5003 u15 15),Z970,Z970⟩,⟨Z2009,Z5953,Z2009,Z2009⟩,⟨(R u117 Z2835 117),(R Z7023 u110 110),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4116 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1165,Z5302,Z1165,Z1165⟩,⟨Z2230,Z6173,Z2230,Z2230⟩,⟨(R u121 Z2977 121),Z7381,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1497 u95 95),(R Z5461 u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u112 Z2500 112),(R Z6381 u108 108),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3295,(R Z7686 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u78 Z684 78),Z4688,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1815,Z5581,Z1815,Z1815⟩,⟨Z2703,Z6716,Z2703,Z2703⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5031 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2046,Z5985,Z2046,Z2046⟩,⟨Z2891,(R Z7123 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4240,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1218,(R Z5334 u90 90),Z1218,Z1218⟩,⟨(R Z2267 u48 48),(R Z6230 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3028 121),(R Z7440 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4493,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 (R u31 Z1560 31) 32),(R Z5495 u91 91),(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨Z2581,(R Z6473 u108 108),Z2581,Z2581⟩,⟨Z3341,(R (R Z7729 u64 64) u110 110),Z3341,Z3341⟩⟩,⟨⟨Z738,Z4729,Z738,Z738⟩,⟨(R u68 Z1860 68),Z5726,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z6828 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3883,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z5055 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2079,Z6042,Z2079,Z2079⟩,⟨(R u57 Z2916 57),Z7224,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z333,(R Z4292 u90 90),Z333,Z333⟩,⟨Z1305,(R Z5403 u90 90),Z1305,Z1305⟩,⟨Z2347,Z6285,Z2347,Z2347⟩,⟨(R Z3103 u108 108),(R (R Z7482 u64 64) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u4 Z563 4),Z4541,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5527,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2645,Z6537,Z2645,Z2645⟩,⟨Z3386,(R Z7819 u110 110),Z3386,Z3386⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4947 u15 15) u90 90),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1924,Z5803,Z1924,Z1924⟩,⟨(R u117 Z2749 117),Z6904,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4065 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1123 86),(R Z5220 u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6105,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u121 Z2940 121),Z7276,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4337 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1403,(R Z5423 u91 91),Z1403,Z1403⟩,⟨(R u112 Z2434 112),(R Z6329 u108 108),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R Z3181 u64 64),(R Z7625 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),Z4628,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u106 Z1755 106),Z5558,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,Z6642,Z2675,Z2675⟩,⟨Z3445,Z7840,Z3445,Z3445⟩⟩,⟨⟨(R u86 Z891 86),(R Z4967 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1972 u110 110),Z5834,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6970 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z5008 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2013,Z5961,Z2013,Z2013⟩,⟨(R u117 Z2845 117),(R Z7029 u108 108),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4192 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1179 u95 95),(R (R Z5313 u90 90) u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z7423,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z436,Z4409,Z436,Z436⟩,⟨(R u32 Z1501 32),(R Z5476 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6405,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨(R u112 Z3302 112),(R Z7693 u110 110),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u78 Z692 78),Z4696,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1825 4),Z5585,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2707,Z6734,Z2707,Z2707⟩,Z3559⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5035 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2056 u48 48),Z5997,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2899,Z7155,Z2899,Z2899⟩⟩,⟨⟨Z304,Z4252,Z304,Z304⟩,⟨Z1235,(R Z5338 u90 90),Z1235,Z1235⟩,⟨Z2299,Z6237,Z2299,Z2299⟩,⟨Z3052,Z7447,Z3052,Z3052⟩⟩,⟨⟨Z541,Z4501,Z541,Z541⟩,⟨(R u31 Z1568 31),(R Z5499 u91 91),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2598,(R Z6490 u64 64),Z2598,Z2598⟩,⟨Z3355,Z7751,Z3355,Z3355⟩⟩,⟨⟨Z746,(R Z4923 u15 15),Z746,Z746⟩,⟨(R u53 Z1879 53),Z5741,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),(R Z6847 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3926,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u86 Z1107 86),(R Z5203 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6053,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2928 57),Z7242,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4300 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1314,(R Z5407 u90 90),Z1314,Z1314⟩,⟨Z2401,Z6297,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7545 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4552,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1692 65),Z5534,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6557,Z2659,Z2659⟩,⟨Z3413,(R Z7824 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4951 u15 15) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1942,Z5808,Z1942,Z1942⟩,⟨Z2753,Z6914,Z2753,Z2753⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4077 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1127 86),Z5226,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2189,Z6117,Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R Z7285 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4356 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z5428 u91 91),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2438,Z6341,Z2438,Z2438⟩,⟨(R Z3207 u110 110),(R Z7639 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z632 78),Z4637,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1776,Z5563,Z1776,Z1776⟩,⟨Z2684,(R Z6654 u108 108),Z2684,Z2684⟩,⟨Z3471,(R (R Z7850 u64 64) u110 110),Z3471,Z3471⟩⟩,⟨⟨Z917,(R Z4973 u15 15),Z917,Z917⟩,⟨Z1977,Z5861,Z1977,Z1977⟩,⟨Z2806,Z6986,Z2806,Z2806⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,(R Z4978 u15 15),Z950,Z950⟩,⟨Z1998,Z5870,Z1998,Z1998⟩,⟨(R u53 Z2817 53),(R Z7015 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4100 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,Z5232,Z1135,Z1135⟩,⟨Z2198,Z6141,Z2198,Z2198⟩,⟨(R u57 Z2950 57),Z7296,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4366 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5451 u91 91),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2445,Z6353,Z2445,Z2445⟩,⟨Z3258,(R Z7666 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z639,Z4673,Z639,Z639⟩,⟨Z1790,Z5574,Z1790,Z1790⟩,⟨Z2694,(R Z6681 u108 108),Z2694,Z2694⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z5023 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2027,Z5970,Z2027,Z2027⟩,⟨Z2859,(R Z7035 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4205,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),(R (R Z5324 u90 90) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2240 u108 108),Z6201,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3011 57),(R Z7430 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4420,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u86 Z1535 86),(R Z5482 u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6442,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3319,Z7715,Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4716,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u4 Z1836 4),Z5704,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z6782,Z2715,Z2715⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5048 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u112 Z2067 112),Z6022,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2906,(R (R Z7169 u64 64) u110 110),Z2906,Z2906⟩⟩,⟨⟨Z322,(R Z4268 u90 90),Z322,Z322⟩,⟨(R u121 Z1279 121),(R Z5370 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,Z6250,Z2321,Z2321⟩,⟨Z3087,(R Z7469 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z548 4),Z4520,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z5504 u91 91),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2610,Z6505,Z2610,Z2610⟩,⟨Z3375,(R (R Z7762 u64 64) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z755 u95 95),(R (R (R Z4937 u15 15) u90 90) u91 91),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u117 Z1907 117),Z5750,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R Z6868 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3966,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1116 86),(R Z5210 u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z7250,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4309 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1355,(R Z5414 u90 90),Z1355,Z1355⟩,⟨(R (R Z2424 u15 15) u48 48),Z6306,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7584 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z595 u108 108),Z4608,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1734 u42 42),Z5541,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,(R Z6609 u108 108),Z2665,Z2665⟩,⟨Z3422,Z7830,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4958 u15 15) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z5813,Z1951,Z1951⟩,⟨(R u53 Z2761 53),Z6934,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R Z4999 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2004,Z5898,Z2004,Z2004⟩,⟨(R u53 Z2821 53),Z7019,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4109 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1156,Z5280,Z1156,Z1156⟩,⟨Z2215,(R Z6165 u64 64),Z2215,Z2215⟩,⟨(R u121 Z2973 121),(R Z7349 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4385,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1481,(R Z5458 u91 91),Z1481,Z1481⟩,⟨(R u112 Z2488 112),Z6373,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3263 u95 95),(R Z7680 u108 108),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 Z680 78),Z4681,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1808,Z5578,Z1808,Z1808⟩,⟨Z2699,(R (R Z6700 u64 64) u110 110),Z2699,Z2699⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z5027 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,Z5978,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z7071,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u86 Z264 86),Z4220,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1211 86),(R Z5329 u90 90),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6214 u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3015 57),Z7437,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4480,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z5486 u91 91),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6450,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3331,(R (R Z7723 u108 108) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z733,Z4724,Z733,Z733⟩,⟨(R u68 Z1851 68),Z5721,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R Z6792 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5052 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2072,Z6034,Z2072,Z2072⟩,⟨Z2910,(R Z7197 u108 108),Z2910,Z2910⟩⟩,⟨⟨Z329,(R Z4281 u90 90),Z329,Z329⟩,⟨Z1299,(R Z5391 u90 90),Z1299,Z1299⟩,⟨(R Z2344 u110 110),(R Z6273 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3100,(R Z7474 u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z557 4),Z4537,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1618 32),(R Z5508 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2634,Z6525,Z2634,Z2634⟩,⟨Z3382,(R Z7768 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4943 u15 15) u90 90),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u117 Z1914 117),Z5794,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6898,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4060 u15 15) u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),(R Z5217 u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u106 Z2182 106),(R Z6098 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2937 121),Z7272,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4324 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1395 32),(R Z5419 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2431 112),Z6321,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3178,Z7616,Z3178,Z3178⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4620,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u106 Z1746 106),Z5555,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2671,Z6630,Z2671,Z2671⟩,⟨Z3430,(R Z7835 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4963 u15 15) u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1963,Z5823,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6945 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z5004 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2010,Z5954,Z2010,Z2010⟩,⟨(R u117 Z2836 117),Z7025,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4117 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1176 u95 95),Z5307,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2232,Z6174,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7396 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4404,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,(R Z5462 u91 91),Z1498,Z1498⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),(R Z6382 u108 108),(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,⟨(R u112 Z3296 112),(R Z7687 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u78 Z686 78),Z4689,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1816,Z5582,Z1816,Z1816⟩,⟨Z2704,Z6719,Z2704,Z2704⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5032 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u48 48),Z5986,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2892,(R Z7124 u110 110),Z2892,Z2892⟩⟩,⟨⟨Z281,Z4244,Z281,Z281⟩,⟨(R u86 Z1221 86),(R Z5335 u90 90),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6232 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3036 121),Z7441,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z526,Z4496,Z526,Z526⟩,⟨(R u32 (R u31 Z1562 31) 32),(R Z5496 u91 91),(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨Z2582,(R Z6477 u110 110),Z2582,Z2582⟩,⟨Z3351,(R Z7731 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z740,Z4732,Z740,Z740⟩,⟨(R u68 Z1863 68),Z5727,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z6829,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3884,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1103 86),(R Z5056 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2083,Z6045,Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R Z7226 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4293 u90 90),Z334,Z334⟩,⟨Z1310,(R Z5404 u90 90),Z1310,Z1310⟩,⟨Z2356,Z6286,Z2356,Z2356⟩,⟨(R Z3104 u108 108),(R (R Z7485 u64 64) u110 110),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u4 Z564 4),Z4544,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,Z5528,Z1659,Z1659⟩,⟨Z2647,Z6541,Z2647,Z2647⟩,⟨Z3388,Z7820,Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z4948 u15 15) u90 90),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1935,Z5804,Z1935,Z1935⟩,⟨(R u117 Z2750 117),Z6906,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4068 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1124 86),(R Z5221 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6109,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u121 Z2941 121),(R Z7277 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4345 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1407 32),(R Z5425 u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2435 112),(R Z6330 u108 108),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R Z3182 u64 64),(R Z7632 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4632,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1761,Z5560,Z1761,Z1761⟩,⟨Z2677,Z6646,Z2677,Z2677⟩,⟨Z3446,(R Z7841 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u86 Z897 86),(R Z4968 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1974 u110 110),Z5855,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2787 117),(R Z6981 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z5009 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2014,Z5962,Z2014,Z2014⟩,⟨(R u117 Z2846 117),(R (R Z7030 u64 64) u108 108),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R Z4193 u91 91),Z225,Z225⟩,⟨(R Z1180 u95 95),(R (R Z5315 u90 90) u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2236 u108 108),Z6185,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3001 57),Z7424,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,Z4412,Z440,Z440⟩,⟨(R u32 Z1504 32),(R Z5477 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z6406,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨(R u112 Z3304 112),Z7695,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u78 Z695 78),Z4700,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1827 4),Z5586,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2709,Z6745,Z2709,Z2709⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5044 u15 15),Z1023,Z1023⟩,⟨(R u112 Z2058 112),Z6002,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2902,Z7156,Z2902,Z2902⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4256 u90 90) u91 91),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1239 57),(R Z5339 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2302,Z6238,Z2302,Z2302⟩,⟨Z3072,(R Z7448 u108 108),Z3072,Z3072⟩⟩,⟨⟨(R Z543 u91 91),Z4504,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u31 Z1571 31),(R Z5500 u91 91),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2601,(R Z6492 u64 64),Z2601,Z2601⟩,⟨Z3357,Z7752,Z3357,Z3357⟩⟩,⟨⟨Z749,(R Z4933 u15 15),Z749,Z749⟩,⟨(R u53 Z1885 53),Z5742,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),(R Z6862 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3938,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u86 Z1110 86),(R Z5205 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6057,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2929 57),(R Z7243 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4301 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1343,(R Z5408 u90 90),Z1343,Z1343⟩,⟨Z2412,Z6298,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7567,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4589,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1694 65),Z5537,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z6561,Z2660,Z2660⟩,⟨Z3415,(R Z7825 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4952 u15 15) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1945,Z5809,Z1945,Z1945⟩,⟨(R u53 Z2754 53),Z6915,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4080 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1128 86),Z5227,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2191,Z6121,Z2191,Z2191⟩,⟨(R u121 Z2945 121),(R (R Z7286 u64 64) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4359 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5429 u91 91),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2439,Z6342,Z2439,Z2439⟩,⟨(R Z3209 u110 110),Z7640,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z633 78),Z4640,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1782,Z5564,Z1782,Z1782⟩,⟨Z2689,Z6666,Z2689,Z2689⟩,Z3472⟩,⟨⟨Z935,(R Z4974 u15 15),Z935,Z935⟩,⟨Z1982,Z5865,Z1982,Z1982⟩,⟨(R u53 Z2807 53),(R Z6988 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,(R Z4993 u15 15),Z956,Z956⟩,⟨Z2000,Z5872,Z2000,Z2000⟩,⟨(R u53 Z2818 53),Z7016,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4104 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u31 Z1137 31),Z5233,(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2204,(R Z6149 u108 108),Z2204,Z2204⟩,⟨(R u57 Z2951 57),Z7304,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4368 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5452 u91 91),Z1447,Z1447⟩,⟨Z2446,Z6357,Z2446,Z2446⟩,⟨(R Z3259 u95 95),Z7671,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z641,Z4676,Z641,Z641⟩,⟨Z1794,Z5575,Z1794,Z1794⟩,⟨Z2695,(R Z6682 u108 108),Z2695,Z2695⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z5024 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2028,Z5973,Z2028,Z2028⟩,⟨Z2878,(R Z7036 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4208,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u32 Z1202 32),(R (R Z5325 u90 90) u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2241,Z6206,Z2241,Z2241⟩,⟨(R u57 Z3012 57),Z7431,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4469,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u78 Z1536 78),(R Z5483 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3321,(R Z7717 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4717,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u4 Z1837 4),Z5706,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,Z6786,Z2716,Z2716⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5049 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2068,(R Z6028 u64 64),Z2068,Z2068⟩,⟨Z2907,Z7189,Z2907,Z2907⟩⟩,⟨⟨Z323,(R Z4272 u90 90),Z323,Z323⟩,⟨(R u121 Z1280 121),(R Z5372 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z6253,Z2334,Z2334⟩,⟨Z3093,Z7471,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z551 4),Z4524,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z5505 u91 91),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2611,Z6506,Z2611,Z2611⟩,⟨Z3376,(R Z7763 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4938 u15 15) u90 90),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u117 Z1909 117),Z5752,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),(R Z6873 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3970,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1117 86),(R Z5213 u91 91),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 Z2126 121),Z6078,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),(R Z7252 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4312 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u31 Z1358 31),(R Z5415 u90 90),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u112 Z2428 112),Z6309,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7586,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z599,Z4612,Z599,Z599⟩,⟨(R Z1736 u42 42),Z5551,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2666,Z6617,Z2666,Z2666⟩,⟨Z3424,(R Z7831 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4960 u15 15) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z5814,Z1954,Z1954⟩,⟨(R u117 Z2780 117),Z6935,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R Z5000 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2007,Z5910,Z2007,Z2007⟩,⟨(R u117 Z2833 117),Z7020,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4112 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,Z5282,Z1158,Z1158⟩,⟨Z2226,(R Z6168 u64 64),Z2226,Z2226⟩,⟨(R u121 Z2974 121),(R Z7361 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4388,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u95 95),(R Z5459 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u112 Z2489 112),Z6374,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3292,(R (R Z7681 u64 64) u108 108),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z681 78),Z4683,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1813,Z5579,Z1813,Z1813⟩,⟨Z2700,(R Z6705 u64 64),Z2700,Z2700⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5028 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2036,Z5981,Z2036,Z2036⟩,⟨(R Z2884 u64 64),(R Z7077 u108 108),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4224,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1212 86),(R Z5331 u90 90),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6222,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 Z3026 121),Z7438,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4484,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 (R u31 Z1557 31) 32),(R Z5487 u91 91),(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨Z2560,Z6453,Z2560,Z2560⟩,⟨Z3337,(R Z7724 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z735,Z4725,Z735,Z735⟩,⟨(R u68 Z1854 68),Z5722,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6818,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5053 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u112 Z2073 112),Z6037,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2911,Z7200,Z2911,Z2911⟩⟩,⟨⟨Z330,(R Z4284 u90 90),Z330,Z330⟩,⟨Z1300,(R Z5394 u90 90),Z1300,Z1300⟩,⟨(R Z2345 u110 110),(R Z6274 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3101 u108 108),(R Z7478 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u4 Z560 4),Z4538,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1620 32),Z5523,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2635,Z6526,Z2635,Z2635⟩,⟨Z3384,(R (R Z7811 u64 64) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4944 u15 15) u90 90),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u117 Z1917 117),Z5795,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),(R Z6900 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4061 u15 15) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1121 86),(R Z5218 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6100 u64 64),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u121 Z2938 121),(R Z7273 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4325 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1398,(R Z5420 u91 91),Z1398,Z1398⟩,⟨(R u112 Z2432 112),Z6322,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R Z3179 u64 64),(R Z7617 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4625,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u106 Z1749 106),Z5556,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2672,(R Z6634 u108 108),Z2672,Z2672⟩,⟨Z3441,(R Z7837 u110 110),Z3441,Z3441⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4964 u15 15) u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1966,Z5827,Z1966,Z1966⟩,⟨(R u117 Z2784 117),(R Z6958 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z5006 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2011,Z5957,Z2011,Z2011⟩,⟨(R u117 Z2843 117),(R Z7026 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4118 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1177 u95 95),Z5308,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2233,Z6177,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7416,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4405,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1499 u95 95),(R Z5463 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R Z6385 u110 110),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,⟨(R u112 Z3298 112),Z7691,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u78 Z689 78),Z4692,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1817,Z5583,Z1817,Z1817⟩,⟨Z2705,Z6725,Z2705,Z2705⟩,Z3522⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5033 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2053,Z5989,Z2053,Z2053⟩,⟨Z2893,(R Z7136 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z302 u15 15),Z4248,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1224 86),(R Z5336 u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2295,Z6233,Z2295,Z2295⟩,⟨(R u121 Z3037 121),Z7442,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z532,Z4497,Z532,Z532⟩,⟨(R u31 Z1564 31),(R Z5497 u91 91),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2583,Z6485,Z2583,Z2583⟩,⟨Z3352,(R Z7747 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z742,(R (R Z4921 u15 15) u90 90),Z742,Z742⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R Z6835 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3898 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1104 86),(R Z5194 u90 90),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),(R Z7237 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4296 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z5405 u90 90),Z1311,Z1311⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6293,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3105,(R Z7511 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z566 4),Z4548,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),Z5530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z6545,Z2649,Z2649⟩,⟨Z3390,Z7821,Z3390,Z3390⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z4949 u15 15) u90 90),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1937,Z5806,Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z6910,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4073 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1125 86),Z5223,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6110,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2942 121),Z7280,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4349 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1409,(R Z5426 u91 91),Z1409,Z1409⟩,⟨(R u112 Z2436 112),(R Z6333 u110 110),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3183,Z7633,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z629 78),Z4633,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1765,Z5561,Z1765,Z1765⟩,⟨Z2679,(R Z6650 u64 64),Z2679,Z2679⟩,⟨Z3469,(R Z7842 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u86 Z903 86),(R Z4970 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1975 u110 110),Z5856,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6982,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z5010 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2021,Z5965,Z2021,Z2021⟩,⟨(R u117 Z2847 117),(R Z7031 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R Z4195 u91 91),Z228,Z228⟩,⟨(R Z1181 u95 95),(R (R Z5316 u90 90) u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2237 u108 108),Z6189,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3002 57),Z7427,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4416,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1507,(R Z5478 u91 91),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6409,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u112 Z3307 112),(R Z7696 u64 64),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u78 Z699 78),Z4701,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1828 4),Z5693,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2710,Z6749,Z2710,Z2710⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u53 Z1038 53),(R Z5045 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2059,(R Z6009 u108 108),Z2059,Z2059⟩,⟨Z2903,(R Z7157 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z307 u15 15),(R Z4257 u90 90),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u57 Z1242 57),(R Z5360 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,Z6241,Z2316,Z2316⟩,⟨(R Z3073 u64 64),(R Z7452 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4508,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z5501 u91 91),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2602,Z6493,Z2602,Z2602⟩,⟨Z3359,(R Z7753 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z752 u95 95),(R Z4934 u15 15),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u117 Z1900 117),Z5745,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),(R Z6864 u108 108),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3942,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1113 86),(R Z5206 u90 90),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6058,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2930 121),Z7245,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4303 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u31 Z1346 31),(R Z5409 u90 90),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2413,Z6301,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7576,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4592,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),Z5538,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z6565 u64 64),Z2661,Z2661⟩,⟨Z3417,(R (R Z7826 u64 64) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4954 u15 15) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1947,Z5810,Z1947,Z1947⟩,⟨(R u53 Z2755 53),(R Z6916 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4085 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,Z5229,Z1129,Z1129⟩,⟨Z2193,Z6125,Z2193,Z2193⟩,⟨Z2946,(R (R Z7289 u64 64) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z384,(R Z4360 u91 91),Z384,Z384⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5430 u91 91),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2440,(R Z6346 u64 64),Z2440,Z2440⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z634 78),Z4644,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1787,Z5565,Z1787,Z1787⟩,⟨Z2690,(R Z6672 u64 64),Z2690,Z2690⟩,Z3473⟩,⟨⟨Z938,(R Z4975 u15 15),Z938,Z938⟩,⟨Z1984,Z5866,Z1984,Z1984⟩,⟨(R u53 Z2808 53),Z6989,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24954 ok24954)
