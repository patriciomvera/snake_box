import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s25292 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11678048302) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 9298239979323086733370) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 8117360107336654782484) (lf 15369543875) (lf 15369543875)) (lf 8523735143)) (node (node (lf 11476787339) (lf 963883575726948380) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 9298140911126400680014) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879339945998) (lf 8117459187627968741398) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8389566557)) (node (node (lf 84022336846697872777953286) (lf 8855473070163815612446) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 6789095450437302304780) (lf 132503030833321) (lf 132503030833321)) (node (lf 104576584825608357357895706) (lf 8117450185926272122912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260711)) (node (node (lf 33537319477269) (lf 9150620984139798331438) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124557991190806554) (lf 675618015739559950) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1908841) (lf 972880879913992252) (lf 1908841) (lf 1908841)) (lf 3342687))) (node (node (node (lf 1597579) (lf 15435874309) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 125358150811726) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 8560280123490093989908) (lf 5973286981) (lf 5973286981)) (lf 7584161841)) (node (node (lf 1171471) (lf 95668115193886) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 9298276025712291807322) (lf 103915728511141) (lf 103915728511141)) (node (lf 1974477) (lf 8117315074638915878938) (lf 1974477) (lf 1974477)) (lf 8523849849)) (node (node (lf 3825410071) (lf 102266124582956) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 8117306059743079727116) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353243) (lf 8117423166527531106340) (lf 16980353243) (lf 16980353243)) (lf 3473717)) (node (node (lf 52229017165851) (lf 9150566944242804670516) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 8117306060842591354894) (lf 68723570810925) (lf 68723570810925)) (lf 9150666052579048063176) (lf 3285391))) (node (node (node (lf 581639) (lf 1117004866834595916) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 138553095848026) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 8117288050842128351254) (lf 6107553867) (lf 6107553867)) (lf 8121131109)) (node (node (lf 2214731789) (lf 9371783745845017919518) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994319) (lf 846761398985261082) (lf 34637904994319) (lf 34637904994319)) (node (lf 14765555860) (lf 8117423161029972967450) (lf 14765555860) (lf 14765555860)) (lf 3293449)) (node (node (lf 14564139161) (lf 9372062976718496792620) (lf 14564139161) (lf 14564139161)) (node (lf 34638307680295) (lf 7305757406889440149516) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913288357382577635358) (lf 828759094768107568) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3522875)) (node (node (lf 52231030431759) (lf 9298086854736732602422) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216705591) (lf 7969849201842958352398) (lf 69823216705591) (lf 69823216705591)) (lf 1941707) (lf 3473789))) (node (node (node (lf 1253521) (lf 11677319196) (lf 1253521) (lf 1253521)) (node (lf 12416589993) (lf 139654889193596) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 6936804516513626652694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2039929)) (node (node (lf 10134659219) (lf 8043708244528061857822) (lf 10134659219) (lf 10134659219)) (node (lf 131404458745999) (lf 6789068428839538032652) (lf 131404458745999) (lf 131404458745999)) (node (lf 1549287205854838808) (lf 792721501656055840) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3293463)) (node (node (lf 837756402512576650) (lf 138550143057966) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308765289750364184) (lf 5682263785514463297550) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 128108474179749) (lf 7010609525898806263864) (lf 128108474179749) (lf 128108474179749)) (lf 3457359)) (node (node (lf 855771900802187406) (lf 136351925076026) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 140200551833759) (lf 7969687075554907602964) (lf 140200551833759) (lf 140200551833759)) (lf 7315497005) (lf 819742002660163614)))) (node (node (node (node (lf 155659) (lf 12482723845) (lf 155659) (lf 155659)) (node (lf 95119098552483) (lf 9372080998813587701818) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687948871) (lf 7969822183543728963604) (lf 56630687948871) (lf 56630687948871)) (lf 8523735087)) (node (node (lf 7453250302387237781643) (lf 981902372551442460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 9298276019115222040654) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 990874387702579222) (lf 13893165199) (lf 13893165199)) (lf 139104127525053)) (node (node (lf 84023517546408279781031942) (lf 9372026940224896368670) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855234388183685070992) (lf 8117261023746805940236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14765744330) (lf 8117540257918819696672) (lf 14765744330) (lf 14765744330)) (lf 3440941)) (node (node (lf 51131384602653) (lf 102266661453876) (lf 51131384602653) (lf 51131384602653)) (node (lf 104466222637226) (lf 7010456380421731205134) (lf 104466222637226) (lf 104466222637226)) (node (lf 66528037642341) (lf 8117459209618201296958) (lf 66528037642341) (lf 66528037642341)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 16107217008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 139651802185806) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646791) (lf 6936669408524805292054) (lf 1646791) (lf 1646791)) (lf 132507057856689)) (node (node (lf 113810124972175) (lf 8486285987109820284958) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304007577741) (lf 9371981942711529554020) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080977173958426768) (lf 8117360110635189665818) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3195139)) (node (node (lf 3825475609) (lf 113261241024556) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 7010555458514021908492) (lf 103916265447573) (lf 103916265447573)) (node (lf 16980353229) (lf 8560081975002093977638) (lf 16980353229) (lf 16980353229)) (lf 3506487)) (node (node (lf 34636831121423) (lf 8855274924974350483510) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 6936768483318561112078) (lf 103916399665325) (lf 103916399665325)) (lf 9150666052579047833768) (lf 3424627))) (node (node (node (lf 1630343) (lf 1135043454599921784) (lf 1630343) (lf 1630343)) (node (lf 3825541157) (lf 136354743648356) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 6789149499130388987926) (lf 13758980235) (lf 13758980235)) (lf 7852564533)) (node (node (lf 10805715087) (lf 119857371365406) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943850287122169894) (lf 972878681226281016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232775720983) (lf 8117459189826991996954) (lf 52232775720983) (lf 52232775720983)) (lf 3293453)) (node (node (lf 50029859676187) (lf 102266258800686) (lf 50029859676187) (lf 50029859676187)) (node (lf 11437260579666835947542) (lf 8560136003903971360780) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1810593) (lf 846773493277622320) (lf 1810593) (lf 1810593)) (lf 3547567)) (node (node (lf 88521357615255) (lf 9371927874227233570870) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 990869989656068110) (lf 69823216672815) (lf 69823216672815)) (lf 1663147) (lf 3383707))) (node (node (node (lf 1646745) (lf 1135009369000722460) (lf 1646745) (lf 1646745)) (node (lf 1400875) (lf 9150548943038434689100) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 8560117995003019984918) (lf 121509793849485) (lf 121509793849485)) (lf 8120901689)) (node (node (lf 1220629) (lf 9371873817837565493278) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 8117234002149041668108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1549304248486395928) (lf 7969822190140798730272) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3490077)) (node (node (lf 981886983751221386) (lf 8486430111093989425198) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614280873) (lf 6936642382528994508814) (lf 136901614280873) (lf 136901614280873)) (node (lf 1062977070777794724) (lf 8560136028093227171896) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490135)) (node (node (lf 10625473221738958618640) (lf 9371864826031473524794) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1144019321196298398) (lf 6493974571253223391252) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 16175177901) (lf 927828393717252126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13825064965) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 125358016593996) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 8117414150532183326740) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194319)) (node (node (lf 42334217805837) (lf 1144034160575987740) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 9298140915524447191126) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071970524325265550) (lf 6789122479731647971354) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139104060407996)) (node (node (lf 6715326495144419672198) (lf 95669054717996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 6789122472035066576908) (lf 3691421747) (lf 3691421747)) (node (lf 14698496154) (lf 1044923081460269088) (lf 14698496154) (lf 14698496154)) (lf 3457327)) (node (node (lf 51131384569869) (lf 119858847760436) (lf 51131384569869) (lf 51131384569869)) (node (lf 104466155389082) (lf 6493974567954688507918) (lf 104466155389082) (lf 104466155389082)) (node (lf 136905372803303) (lf 8560280149878373056580) (lf 136905372803303) (lf 136905372803303)) (lf 3457383))) (node (node (node (lf 565253) (lf 16644104312) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 131955757547606) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 693636812295585814) (lf 14564270277) (lf 14564270277)) (lf 958563)) (node (node (lf 6420178585566483398790) (lf 100066161770526) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 9372026979807314968678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832836805) (lf 8117396139432208695322) (lf 14832836805) (lf 14832836805)) (lf 3482023)) (node (node (lf 10805780631) (lf 126455380754476) (lf 10805780631) (lf 10805780631)) (node (lf 103366442524836) (lf 8560081960708442816524) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232909938719) (lf 8560118003799113007142) (lf 52232909938719) (lf 52232909938719)) (lf 3227961)) (node (node (lf 34636696870935) (lf 117659958689846) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916332548268) (lf 6936804512115580141582) (lf 103916332548268) (lf 103916332548268)) (lf 892971) (lf 3424633))) (node (node (node (lf 1187975) (lf 981871586225405980) (lf 1187975) (lf 1187975)) (node (lf 7046897705) (lf 136354877866086) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 8117315072439892623382) (lf 14698504387) (lf 14698504387)) (lf 2039991)) (node (node (lf 11879456909) (lf 136350046027806) (lf 11879456909) (lf 11879456909)) (node (lf 97318524510351) (lf 6124958620587021942796) (lf 97318524510351) (lf 97318524510351)) (node (lf 12617996333166656897046) (lf 990876586725834778) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3293455)) (node (node (lf 85231410240267290920763402) (lf 112161863598126) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091735) (lf 8117450174931155845132) (lf 105015777091735) (lf 105015777091735)) (node (lf 843875) (lf 8560172052492199690288) (lf 843875) (lf 843875)) (lf 3375437)) (node (node (lf 105014166282391) (lf 9372080996614564446262) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911309487) (lf 6789077440436839301140) (lf 105015911309487) (lf 105015911309487)) (lf 8389533805) (lf 3506559))) (node (node (node (lf 1006739467) (lf 14630469660) (lf 1006739467) (lf 1006739467)) (node (lf 3959775267) (lf 9371927886321861476428) (lf 3959775267) (lf 3959775267)) (node (lf 14832738445) (lf 8117414151631694954518) (lf 14832738445) (lf 14832738445)) (lf 16711884985)) (node (node (lf 10182836929063844724740) (lf 9298122870339612098590) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62125695688749) (lf 5903633720499123699724) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711885015) (lf 7969840204539308245024) (lf 16711885015) (lf 16711885015)) (lf 3178785)) (node (node (lf 51129505521691) (lf 8855401021365870575662) (lf 51129505521691) (lf 51129505521691)) (node (lf 1116994424628740248) (lf 5903633721598635327502) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 13208364209916567371846) (lf 972878680890736696) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3342681)) (node (node (lf 10805829785) (lf 8855401027962940342330) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 7969714097152671875092) (lf 13356277955) (lf 13356277955)) (lf 16980484301) (lf 1116979578067157022)))) (node (node (node (node (lf 1138823) (lf 14630469637) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 138552156323916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 8117450179329202356244) (lf 1646665) (lf 1646665)) (lf 17114718383)) (node (node (lf 918813498284261508) (lf 1117024657037197340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511147) (lf 9372062999808240975958) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695945) (lf 8117288053041151606810) (lf 1695945) (lf 1695945)) (lf 8523604031)) (node (node (lf 7896026205551422750854) (lf 6863008545114027376684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 8117288045344570212364) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 7010591500505180471332) (lf 68725718605853) (lf 68725718605853)) (lf 3244337)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 7969714093854136991758) (lf 33539064438813) (lf 33539064438813)) (node (lf 132506789388457) (lf 990910671586295896) (lf 132506789388457) (lf 132506789388457)) (lf 3441003))) (node (node (node (lf 1613957) (lf 17046683653) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 125358956118106) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638143177) (lf 6936696430122569564182) (lf 15638143177) (lf 15638143177)) (lf 811059)) (node (node (lf 7600842271574514024582) (lf 7600896314765679738910) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709976289488437388) (lf 792710506875322380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14765719748) (lf 8117414153830718210074) (lf 14765719748) (lf 14765719748)) (lf 3178761)) (node (node (lf 12416393365) (lf 139649520484396) (lf 12416393365) (lf 12416393365)) (node (lf 1499191) (lf 7969822179145682452492) (lf 1499191) (lf 1499191)) (node (lf 69825364418639) (lf 846767995719483430) (lf 69825364418639) (lf 69825364418639)) (lf 3391803)) (node (node (lf 52231030431771) (lf 138550679928886) (lf 52231030431771) (lf 52231030431771)) (node (lf 138551150149804) (lf 7969840194643703595022) (lf 138551150149804) (lf 138551150149804)) (lf 811051) (lf 3375485))) (node (node (node (lf 1187973) (lf 1134993975837704220) (lf 1187973) (lf 1187973)) (node (lf 15637749927) (lf 138554572243056) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 7305703369191469744150) (lf 51132458639373) (lf 51132458639373)) (lf 1892567)) (node (node (lf 1450129) (lf 8855355976573503766558) (lf 1450129) (lf 1450129)) (node (lf 131404458762415) (lf 8117206980551277395980) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430036119) (lf 8117315077937450762272) (lf 14430036119) (lf 14430036119)) (lf 3162391)) (node (node (lf 120407194820747) (lf 125356003328046) (lf 120407194820747) (lf 120407194820747)) (node (lf 855785096552431766) (lf 8117540246923703418892) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 107598678076773038304280612) (lf 8117540266714912718896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539277)) (node (node (lf 105014032031887) (lf 119859250413626) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866543) (lf 5903651739295679725588) (lf 140200551866543) (lf 140200551866543)) (lf 7315693645) (lf 229383))) (node (node (node (lf 10403029131) (lf 16643981340) (lf 10403029131) (lf 10403029131)) (node (lf 12550774955) (lf 9150548944137946316878) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 8117423158830949711894) (lf 1695823) (lf 1695823)) (lf 1040507)) (node (node (lf 12147957909) (lf 9298140884738121613342) (lf 12147957909) (lf 12147957909)) (node (lf 11216124826914660876304) (lf 8117243009348296425484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 8117423164328507850784) (lf 1794139) (lf 1794139)) (lf 3195173)) (node (node (lf 33537051025421) (lf 9150566940944269787182) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 6936651389728249266190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108608413863) (lf 8117450201319434911804) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 2885984291) (lf 9150566947541339553850) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 7010501419716539875348) (lf 1613893) (lf 1613893)) (lf 7584211047) (lf 11543085061))))) (node (node (node (node (node (lf 155653) (lf 12080021509) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 9372026955618059157562) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369609413) (lf 8560081965106489327636) (lf 15369609413) (lf 15369609413)) (lf 7449927759)) (node (node (lf 13624270987) (lf 981897974504865820) (lf 13624270987) (lf 13624270987)) (node (lf 12550758563) (lf 9371927887421373104206) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 891795195900248086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389566525)) (node (node (lf 84023517438318590189256710) (lf 9150620975343705309214) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 6936669403027247153164) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584816600607743361050) (lf 8560172043696106668064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309863)) (node (node (lf 51129505521685) (lf 9372026949020989390894) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559979) (lf 8559964868217642598414) (lf 105016045559979) (lf 105016045559979)) (node (lf 62129454243941) (lf 8560262131081817030716) (lf 62129454243941) (lf 62129454243941)) (lf 3514795))) (node (node (node (lf 1335443) (lf 15436128358) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 131955220676686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 5903651740395191353366) (lf 7047028805) (lf 7047028805)) (lf 16175194345)) (node (node (lf 43433863667727) (lf 7600842271570151194654) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 9372063002007264231514) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679505) (lf 6789194537325686030362) (lf 1679505) (lf 1679505)) (lf 8523849841)) (node (node (lf 5972893719) (lf 9150422824656682041388) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 7010510422517748121612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980353243) (lf 990882084283973668) (lf 16980353243) (lf 16980353243)) (lf 3408183)) (node (node (lf 18144022421519) (lf 9371927873127721943092) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 6789149494732342476814) (lf 68723570810909) (lf 68723570810909)) (lf 9150666052579048063144) (lf 3482023))) (node (node (node (lf 1171591) (lf 1135019265344110668) (lf 1171591) (lf 1171591)) (node (lf 3825541159) (lf 139652607492186) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 720658410059857942) (lf 13893214411) (lf 13893214411)) (lf 8121131061)) (node (node (lf 3288473613) (lf 112160789856286) (lf 3288473613) (lf 3288473613)) (node (lf 61027123601455) (lf 828759095103651888) (lf 61027123601455) (lf 61027123601455)) (node (lf 1761367) (lf 855768597904474138) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 7969822190145161576596) (lf 98967723868206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 30239992635415) (lf 7969840193544191967244) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913288357382309134366) (lf 8560118009296671146032) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3309885)) (node (node (lf 86441664369572614550798358) (lf 9371909859828724056118) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823216705583) (lf 8117423154432903200782) (lf 69823216705583) (lf 69823216705583)) (lf 1941675) (lf 3506557))) (node (node (node (lf 1384593) (lf 12080021532) (lf 1384593) (lf 1384593)) (node (lf 15637815465) (lf 7896134317226884448332) (lf 15637815465) (lf 15637815465)) (node (lf 14832738507) (lf 7010591492808599076886) (lf 14832738507) (lf 14832738507)) (lf 8121131097)) (node (node (lf 10403094675) (lf 8855364983772758523934) (lf 10403094675) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 6936642381429482881036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1549304248486510616) (lf 8560081971703559094304) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3326231)) (node (node (lf 981871590588432522) (lf 139649654702126) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11511308765289750265880) (lf 5903624714399380570126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 130307497435301) (lf 7969840217733447778360) (lf 130307497435301) (lf 130307497435301)) (lf 3490127)) (node (node (lf 855771900802154638) (lf 138550948364346) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 140200551768223) (lf 8117261028144852451348) (lf 140200551768223) (lf 140200551768223)) (lf 16175177957) (lf 10603446277)))) (node (node (node (node (lf 286731) (lf 12483338298) (lf 286731) (lf 286731)) (node (lf 99517145063587) (lf 113263388508236) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 8117396136133673811988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449731119)) (node (node (lf 1155085) (lf 1144031961552699420) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 9372062995410194464846) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714383) (lf 8560280124589605617686) (lf 16040714383) (lf 16040714383)) (lf 16980476124)) (node (node (lf 118208171548823) (lf 9372080983420424912926) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026328720) (lf 693631314737446924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14765744282) (lf 972865486751203360) (lf 14765744282) (lf 14765744282)) (lf 3457325)) (node (node (lf 33537050976269) (lf 112162266251316) (lf 33537050976269) (lf 33537050976269)) (node (lf 104466222637210) (lf 8117261024846317568014) (lf 104466222637210) (lf 104466222637210)) (node (lf 66528037642313) (lf 8117540274411494113342) (lf 66528037642313) (lf 66528037642313)) (lf 3359079))) (node (node (node (lf 106501) (lf 16107233392) (lf 106501) (lf 106501)) (node (lf 127005338443943) (lf 119861129461846) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 7010456384819777716246) (lf 14564270279) (lf 14564270279)) (lf 16175177905)) (node (node (lf 96217938911371) (lf 9150368773764572102686) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460010125) (lf 9372026978707803340900) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 792718203121172506) (lf 6107619411) (lf 6107619411)) (lf 3260675)) (node (node (lf 5972959257) (lf 117659287601196) (lf 5972959257) (lf 5972959257)) (node (lf 101716973625493) (lf 7305703363693911605260) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353229) (lf 6936804525309719674918) (lf 16980353229) (lf 16980353229)) (lf 3522871)) (node (node (lf 52229017165839) (lf 9297996782744185028662) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 7010555459613533536270) (lf 139100906021045) (lf 139100906021045)) (lf 909421) (lf 3473779))) (node (node (node (lf 598033) (lf 10603446300) (lf 598033) (lf 598033)) (node (lf 7046766629) (lf 138553766936676) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 6936723451720333836310) (lf 13893198019) (lf 13893198019)) (lf 2089209)) (node (node (lf 11879456911) (lf 125354929586206) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943849737030778894) (lf 5460875833932270125068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 891797394923503642) (lf 48934106488855) (lf 48934106488855)) (lf 3162383)) (node (node (lf 50031738724379) (lf 8855274920576303972398) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437233557518980268054) (lf 8117423153333391573004) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1777825) (lf 8117423173124600873008) (lf 1777825) (lf 1777825)) (lf 3260741)) (node (node (lf 88521357615247) (lf 9150620988537844842550) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 8560280120191559106574) (lf 69823216672799) (lf 69823216672799)) (lf 130857723052202) (lf 3408255))) (node (node (node (lf 1646761) (lf 13690830876) (lf 1646761) (lf 1646761)) (node (lf 3154485291) (lf 9298122895628379537484) (lf 3154485291) (lf 3154485291)) (node (lf 14832738501) (lf 7010609507207108591638) (lf 14832738501) (lf 14832738501)) (lf 66527500640313)) (node (node (lf 29139004465171) (lf 8043744273325080887326) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715618958) (lf 666609716973174796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777879) (lf 8117396142730743578656) (lf 1777879) (lf 1777879)) (lf 3522845)) (node (node (lf 18143888236565) (lf 9150512897748741242926) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614280857) (lf 7010429358823966933006) (lf 136901614280857) (lf 136901614280857)) (node (lf 127558718357668) (lf 8117423177522647384120) (lf 127558718357668) (lf 127558718357668)) (lf 3178841)) (node (node (lf 10625473221738958618640) (lf 8855364999165921312826) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1144019321196232862) (lf 6789122476433113088020) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16980484325) (lf 963857190736281630)))) (node (node (node (node (lf 1138821) (lf 13825531982) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 126457528238156) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 846758100114833428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194287)) (node (node (lf 80999653353768227677749252) (lf 1035953265466703900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 9371927891819419615318) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214409) (lf 6936696432321592819738) (lf 13893214409) (lf 13893214409)) (lf 139104060407996)) (node (node (lf 7895918115861830975622) (lf 8855220876281263800364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 6936696424625011425292) (lf 3959857203) (lf 3959857203)) (node (lf 1810525) (lf 6789149506826970382372) (lf 1810525) (lf 1810525)) (lf 3522863)) (node (node (lf 85837127663781805736280084) (lf 125356405981236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 6789122473134578204686) (lf 1548349) (lf 1548349)) (node (lf 132506789404841) (lf 972886377472131142) (lf 132506789404841) (lf 132506789404841)) (lf 3506535))) (node (node (node (lf 1155205) (lf 16912449541) (lf 1155205) (lf 1155205)) (node (lf 6715398561535624495238) (lf 136353804124246) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 8559982887014198624278) (lf 15638012101) (lf 15638012101)) (lf 958547)) (node (node (lf 7600770206283894702214) (lf 9150404802561591132190) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707655931444491223180) (lf 9298276032309361573990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832836757) (lf 828747000140202010) (lf 14832836757) (lf 14832836757)) (lf 3514795)) (node (node (lf 12416393367) (lf 131952938975276) (lf 12416393367) (lf 12416393367)) (node (lf 103366442524820) (lf 6936804511016068513804) (lf 103366442524820) (lf 103366442524820)) (node (lf 69825364451407) (lf 7010609516003201613862) (lf 69825364451407) (lf 69825364451407)) (lf 3277113)) (node (node (lf 52228882915351) (lf 119858981978166) (lf 52228882915351) (lf 52228882915351)) (node (lf 1135011022429913260) (lf 7010591488410552565774) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 909387) (lf 3449251))) (node (node (node (lf 1253511) (lf 1035914782559158300) (lf 1253511) (lf 1253511)) (node (lf 11342766245) (lf 138553901154406) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 747680007824130070) (lf 14698504331) (lf 14698504331)) (lf 2089191)) (node (node (lf 1187981) (lf 138549069316126) (lf 1187981) (lf 1187981)) (node (lf 105015240155303) (lf 6493893502061884063756) (lf 105015240155303) (lf 105015240155303)) (node (lf 12617996332616565440534) (lf 8560280126788628873242) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3178773)) (node (node (lf 102815008776339) (lf 113261375242286) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819308727) (lf 8560172032700990390284) (lf 12819308727) (lf 12819308727)) (node (lf 1876069) (lf 8117459201921619902512) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 105014166282383) (lf 112162668904506) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911309471) (lf 6936651393026784149524) (lf 105015911309471) (lf 105015911309471)) (lf 7584194637) (lf 3539327))) (node (node (node (lf 1812045835) (lf 15301640220) (lf 1812045835) (lf 1812045835)) (node (lf 3959775243) (lf 9372026965513663807564) (lf 3959775243) (lf 3959775243)) (node (lf 15906480269) (lf 846759199626461206) (lf 15906480269) (lf 15906480269)) (lf 136904835801273)) (node (node (lf 10182836931263069331460) (lf 9371909846634584522782) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11215841098488869093392) (lf 6493929530858903093260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777865) (lf 8117414157129253093408) (lf 1777865) (lf 1777865)) (lf 3211553)) (node (node (lf 15944730714125) (lf 9150548926545760272430) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424628641944) (lf 6124994650483552600078) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 13208364209916567371814) (lf 990893079400251448) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3359067)) (node (node (lf 10805829777) (lf 9150548933142830039098) (lf 10805829777) (lf 10805829777)) (node (lf 13624713411) (lf 8117288049742616723476) (lf 13624713411) (lf 13624713411)) (lf 16980484269) (lf 1134993976576671774)))) (node (node (node (node (lf 1204359) (lf 14630838362) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 139651667968076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 8117459186528457113620) (lf 4899528773) (lf 4899528773)) (lf 16040714415)) (node (node (lf 7527046280383705464964) (lf 1135043453861691420) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 9372081014206750490710) (lf 103915460059301) (lf 103915460059301)) (node (lf 1974479) (lf 720660609083113498) (lf 1974479) (lf 1974479)) (lf 14093884496544365527102)) (node (node (lf 1253401) (lf 100067101294636) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 720652912501719052) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718491165) (lf 8117396144929766834212) (lf 68725718491165) (lf 68725718491165)) (lf 3260721)) (node (node (lf 18144022454295) (lf 138550545711156) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860077) (lf 8117288046444081840142) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904835899561) (lf 1044953867785846872) (lf 136904835899561) (lf 136904835899561)) (lf 3457387))) (node (node (node (lf 122887) (lf 17046741118) (lf 122887) (lf 122887)) (node (lf 8486322024707295297670) (lf 126458467762266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 7010483406417541988374) (lf 1663051) (lf 1663051)) (lf 679987)) (node (node (lf 1140973581) (lf 8855274911780210950174) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 846753702403866636) (lf 1433647) (lf 1433647)) (node (lf 120960776175764) (lf 846761398649716762) (lf 120960776175764) (lf 120960776175764)) (lf 3211529)) (node (node (lf 14563877013) (lf 9150566939844758159404) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930791) (lf 8117396131735627300876) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641437727) (lf 8117423167627042734118) (lf 52232641437727) (lf 52232641437727)) (lf 3440955)) (node (node (lf 34636696838159) (lf 139650191573046) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 8117414147233648443406) (lf 1564735) (lf 1564735)) (lf 614443) (lf 3391869))) (node (node (node (lf 1253509) (lf 1144001175226662940) (lf 1253509) (lf 1253509)) (node (lf 11879653541) (lf 139654083887216) (lf 11879653541) (lf 11879653541)) (node (lf 12249124504285601153092) (lf 8117360108436166410262) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1892535)) (node (node (lf 1204243) (lf 9150503881753393463326) (lf 1204243) (lf 1204243)) (node (lf 105015105904783) (lf 5682263784414951669772) (lf 105015105904783) (lf 105015105904783)) (node (lf 118761685827734) (lf 6936768493214165762080) (lf 118761685827734) (lf 118761685827734)) (lf 3211543)) (node (node (lf 120409073901723) (lf 126455514972206) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136309) (lf 990868890144440332) (lf 66524279136309) (lf 66524279136309)) (node (lf 107598382910851810972958756) (lf 990888681353740336) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3359055)) (node (node (lf 105014031999119) (lf 125356808634426) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 6493947549655459119124) (lf 140200551866527) (lf 140200551866527)) (lf 7315693613) (lf 1105948))) (node (node (node (lf 11476770955) (lf 16912449564) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 9298122896727891165262) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 855766398881218582) (lf 43435743043599) (lf 43435743043599)) (lf 1007707)) (node (node (lf 810731505810817156) (lf 9371927861033094037534) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030849709) (lf 675616916227932172) (lf 132503030849709) (lf 132503030849709)) (node (lf 52233044189211) (lf 855771896439357472) (lf 52233044189211) (lf 52233044189211)) (lf 3227941)) (node (node (lf 51129237069837) (lf 9298140893534214635566) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 7010438366023221690382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407143297191) (lf 8560172059089269456956) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 11208532131) (lf 9298140900131284402234) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 7010510426915794632724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8523751535) (lf 11543830572))))) (node (node (node (node (node (lf 286725) (lf 12080685108) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 9298276008120105762874) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 6936804515414115024916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927727)) (node (node (lf 11476885643) (lf 1035941170838618140) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 9371981930616901648462) (lf 12550758539) (lf 12550758539)) (node (lf 13893198023) (lf 8117540252421261557782) (lf 13893198023) (lf 13893198023)) (lf 8389369917)) (node (node (lf 84023517546404981246148614) (lf 9298194927933650157598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 797232803100295312) (lf 7010456379322219577356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 104576584825607806998102042) (lf 8117459193125526880288) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375405)) (node (node (lf 33537319477261) (lf 100067638165556) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559963) (lf 5903651735997144842254) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500755045) (lf 990895278423507004) (lf 66527500755045) (lf 66527500755045)) (lf 3375461))) (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 136353267253326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 6493947550754970746902) (lf 7047159881) (lf 7047159881)) (lf 16175194289)) (node (node (lf 81604190059559036492267526) (lf 7895990176750040891422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 9372081016405773746266) (lf 103915728511117) (lf 103915728511117)) (node (lf 1974473) (lf 6936768489915630878746) (lf 1974473) (lf 1974473)) (lf 8523817073)) (node (node (lf 2214797333) (lf 9371783753541599313964) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 8117315066942334484492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810637) (lf 6789194543922755797030) (lf 1810637) (lf 1810637)) (lf 3424567)) (node (node (lf 34636831121431) (lf 9371981916323250487348) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570745373) (lf 8117315068041846112270) (lf 68723570745373) (lf 68723570745373)) (lf 8855486620552901755048) (lf 3359091))) (node (node (node (lf 1237127) (lf 1117012563415990362) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 126459138850916) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 8560009908611962896406) (lf 13758980291) (lf 13758980291)) (lf 8389566565)) (node (node (lf 3288604689) (lf 113260301500446) (lf 3288604689) (lf 3288604689)) (node (lf 25841409253391) (lf 846773493613166640) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 8117450182627737239578) (lf 48934106587207) (lf 48934106587207)) (lf 3195149)) (node (node (lf 1269787) (lf 9371756733043346669614) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8117414146134136815628) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810649) (lf 7969840213335401267248) (lf 1810649) (lf 1810649)) (lf 3309887)) (node (node (lf 86441664369572614550798350) (lf 9150566945342316298294) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 69823216705567) (lf 855762000834707470) (lf 69823216705567) (lf 69823216705567)) (lf 1958091) (lf 3539325))) (node (node (node (lf 1646737) (lf 12214255644) (lf 1646737) (lf 1646737)) (node (lf 15637881001) (lf 8043708269816829296716) (lf 15637881001) (lf 15637881001)) (node (lf 13758980237) (lf 8117396137233185439766) (lf 13758980237) (lf 13758980237)) (lf 8121032793)) (node (node (lf 10403111059) (lf 9150512888952648220702) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 7010429357724455305228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495359512) (lf 6936804522011184791584) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3277083)) (node (node (lf 981886983952621714) (lf 8855355985369596788782) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11511308765289616048152) (lf 6124985643284297842702) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 129757943210180) (lf 8117414170323392626744) (lf 129757943210180) (lf 129757943210180)) (lf 3424599)) (node (node (lf 855771350710796430) (lf 139650460008506) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 860289795624386718) (lf 693635712783958036) (lf 860289795624386718) (lf 860289795624386718)) (lf 16980517101) (lf 10604290078)))) (node (node (node (node (lf 286739) (lf 12483354682) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 117661435084876) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 828743701605318676) (lf 118211393151171) (lf 118211393151171)) (lf 16175194343)) (node (node (lf 42333143932939) (lf 1117012562409111580) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055082509) (lf 9372081009808703979598) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 1044917583902130198) (lf 113813078204559) (lf 113813078204559)) (lf 16980476092)) (node (node (lf 118208171532435) (lf 6715398563727063498796) (lf 118208171532435) (lf 118208171532435)) (node (lf 1080961229026295952) (lf 8559982881516640485388) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 120960977551514) (lf 990879885260718112) (lf 120960977551514) (lf 120960977551514)) (lf 3522861)) (node (node (lf 51129237020685) (lf 113261777895476) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844155546) (lf 693632414249074702) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 132506789404901) (lf 990896377935134782) (lf 132506789404901) (lf 132506789404901)) (lf 3408231))) (node (node (node (lf 172037) (lf 16643981317) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 125358687682646) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012103) (lf 7305604289999667413014) (lf 15638012103) (lf 15638012103)) (lf 16175145137)) (node (node (lf 113811198697611) (lf 9297942726354516951070) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304812884133) (lf 9298276031209849946212) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107586627) (lf 8560081968405024210970) (lf 6107586627) (lf 6107586627)) (lf 3293443)) (node (node (lf 5973155865) (lf 119858310889516) (lf 5973155865) (lf 5973155865)) (node (lf 103915996881045) (lf 8117360102938608271372) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909938767) (lf 7231952430489609371686) (lf 52232909938767) (lf 52232909938767)) (lf 3178809)) (node (node (lf 52231030448159) (lf 112162400469046) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021037) (lf 8117360104038119899150) (lf 139100906021037) (lf 139100906021037)) (lf 893027) (lf 3506547))) (node (node (node (lf 598041) (lf 927828389891653660) (lf 598041) (lf 598041)) (node (lf 3825606697) (lf 139653278580836) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 7305658333195195957270) (lf 14698537163) (lf 14698537163)) (lf 2040039)) (node (node (lf 1187983) (lf 126454441230366) (lf 1187983) (lf 1187983)) (node (lf 97318524510375) (lf 5682236762817187397644) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232641372183) (lf 8117540254620284813338) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 32437673615379) (lf 9297996778346138517550) (lf 32437673615379) (lf 32437673615379)) (node (lf 11437260579116744491030) (lf 8560145011103226118156) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14765719712) (lf 855780692532379696) (lf 14765719712) (lf 14765719712)) (lf 3260743)) (node (node (lf 105014166282395) (lf 9372026953419035902006) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 1044913185855619086) (lf 69823216607263) (lf 69823216607263)) (lf 1941613) (lf 3441023))) (node (node (node (lf 7379454317793767374980) (lf 13825064988) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 8486484170782192386124) (lf 3959791659) (lf 3959791659)) (node (lf 13758931085) (lf 7305757412386998288406) (lf 13758931085) (lf 13758931085)) (lf 13872496542763149099064)) (node (node (lf 29139004497941) (lf 8855401012569777553438) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 8559955859918876213260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 828750298675085344) (lf 14564384969) (lf 14564384969)) (lf 3490079)) (node (node (lf 18143888236557) (lf 9298086850338686091310) (lf 18143888236557) (lf 18143888236557)) (node (lf 833265998702641304) (lf 8117234003248553295886) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 129757741613220) (lf 855785090578890808) (lf 129757741613220) (lf 129757741613220)) (lf 3227993)) (node (node (lf 1297054836638023696) (lf 9298086856935755857978) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1144019320927797406) (lf 6936696429023057936404) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15906676941) (lf 981871589245796382)))) (node (node (node (node (lf 1204357) (lf 14362001413) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 131955086458956) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093574) (lf 8117423157731438084116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911023)) (node (node (lf 81000834017446539126980612) (lf 1117018059967332380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 8855473100950141190230) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695949) (lf 7010483408616565243930) (lf 1695949) (lf 1695949)) (lf 2089087)) (node (node (lf 7896026202252887867526) (lf 9371729710346070769708) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557187603) (lf 7010483400919983849484) (lf 3557187603) (lf 3557187603)) (node (lf 68725718605901) (lf 8117315080136474017828) (lf 68725718605901) (lf 68725718605901)) (lf 3178801)) (node (node (lf 85837127663780156267462668) (lf 126455917625396) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 6936696425724523053070) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803301) (lf 990900775981645894) (lf 136905372803301) (lf 136905372803301)) (lf 3359083))) (node (node (node (lf 1220741) (lf 16912523388) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1777865) (lf 6493974572352735019030) (lf 1777865) (lf 1777865)) (lf 958515)) (node (node (lf 7600842263877932630150) (lf 9297978755151535980574) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707709976289488486540) (lf 9372063008604333998182) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564237461) (lf 7010609509406131847194) (lf 14564237461) (lf 14564237461)) (lf 3547567)) (node (node (lf 14563877015) (lf 136350985551916) (lf 14563877015) (lf 14563877015)) (node (lf 101167217803412) (lf 7010591487311040937996) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232909873183) (lf 7969840207837843128358) (lf 52232909873183) (lf 52232909873183)) (lf 3309881)) (node (node (lf 34636696870927) (lf 131953610063926) (lf 34636696870927) (lf 34636696870927)) (node (lf 138551150198964) (lf 8117396132835138928654) (lf 138551150198964) (lf 138551150198964)) (lf 909355) (lf 3187075))) (node (node (node (lf 1384583) (lf 1080950779503951900) (lf 1384583) (lf 1384583)) (node (lf 11879653543) (lf 139653412798566) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 8560036930209727168534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2089175)) (node (node (lf 11879587985) (lf 139648580960286) (lf 11879587985) (lf 11879587985)) (node (lf 97318524477583) (lf 6936615359831718608908) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384967) (lf 1044919782925385754) (lf 14564384967) (lf 14564384967)) (lf 3195157)) (node (node (lf 120407194820755) (lf 117659421818926) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292311) (lf 8117459182130410602508) (lf 12819292311) (lf 12819292311)) (node (lf 57731139018789) (lf 891809489551409200) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 87421577519247) (lf 113262180548666) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866551) (lf 7305586274501646270484) (lf 140200551866551) (lf 140200551866551)) (lf 7584194605) (lf 229381))) (node (node (node (lf 1812062219) (lf 15435874332) (lf 1812062219) (lf 1812062219)) (node (lf 11745468587) (lf 9298276018015710412876) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 7305766419586253045782) (lf 121509793800333) (lf 121509793800333)) (lf 136904768684216)) (node (node (lf 99516071190675) (lf 8855419026968287068190) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 6936651388628737638412) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2040025) (lf 846764697184600096) (lf 2040025) (lf 2040025)) (lf 3244321)) (node (node (lf 33537051025429) (lf 9371909855430677545006) (lf 33537051025429) (lf 33537051025429)) (node (lf 1116994424494424216) (lf 6493929531958414721038) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 13208364209366475784230) (lf 1044936275599802424) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3391835)) (node (node (lf 88521290481808) (lf 9298122885732774887482) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 720657310548230164) (lf 13624729795) (lf 13624729795)) (lf 15906480301) (lf 1144001175697211422)))) (node (node (node (node (lf 1204363) (lf 15301640197) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 117661569302606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 8117540251321749930004) (lf 5973286983) (lf 5973286983)) (lf 1974385)) (node (node (lf 918828891447050372) (lf 94568603549726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 9371981937213971415130) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695889) (lf 8560009910810986151962) (lf 1695889) (lf 1695889)) (lf 17114718399)) (node (node (lf 1677910037) (lf 9297978762848117375020) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 8560009903114404757516) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810651) (lf 7010609514903689986084) (lf 1810651) (lf 1810651)) (lf 3309873)) (node (node (lf 18144022454287) (lf 139650057355316) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860061) (lf 720654012013346830) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803273) (lf 1044956066809102428) (lf 136905372803273) (lf 136905372803273)) (lf 3506539))) (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 131956025983066) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 7305631311597431685142) (lf 5302231115) (lf 5302231115)) (lf 13651140117477859147826)) (node (node (lf 2214731791) (lf 9150422816960100646942) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994343) (lf 76972458491916) (lf 34637904994343) (lf 34637904994343)) (node (lf 14765719700) (lf 7305766421785276301338) (lf 14765719700) (lf 14765719700)) (lf 3227913)) (node (node (lf 12416458905) (lf 9372026947921477763116) (lf 12416458905) (lf 12416458905)) (node (lf 34638441930775) (lf 828739303558807564) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364418591) (lf 7969822198936891752496) (lf 69825364418591) (lf 69825364418591)) (lf 3473723)) (node (node (lf 52228882882575) (lf 9371864823832450269238) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576148527) (lf 846754801579950094) (lf 34638576148527) (lf 34638576148527)) (lf 109412288176133264657432618) (lf 3416479))) (node (node (node (lf 1384581) (lf 11543085084) (lf 1384581) (lf 1384581)) (node (lf 12416524453) (lf 138555109113976) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 792716004097916950) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1761463)) (node (node (lf 1543675923) (lf 9298077834343338311710) (lf 1543675923) (lf 1543675923)) (node (lf 105015105872015) (lf 5903624713299868942348) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777753) (lf 7010555469509138186272) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 120409073868947) (lf 131953073193006) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 8560280119092047478796) (lf 66524279136297) (lf 66524279136297)) (node (lf 107598678076771388835266596) (lf 8560280138883256778800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408207)) (node (node (lf 720663361889681550) (lf 126456320278586) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015642808479) (lf 6789095454835348815892) (lf 105015642808479) (lf 105015642808479)) (lf 8389501005) (lf 136348502523932))) (node (node (node (lf 13624254603) (lf 17046683676) (lf 13624254603) (lf 13624254603)) (node (lf 11745452195) (lf 9371909873022863589454) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 8560145016600784257046) (lf 52232104501263) (lf 52232104501263)) (lf 1007675)) (node (node (lf 1237015) (lf 8486529181489698734110) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 5903651734897633214476) (lf 132503030849705) (lf 132503030849705)) (node (lf 104576584825608357357961290) (lf 8560145022098342395936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162407)) (node (node (lf 51131384569883) (lf 9371927869829187059758) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550600218) (lf 7969669057857863204878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 7969885255928744820796) (lf 15503777959) (lf 15503777959)) (lf 3539291)) (node (node (lf 11476983971) (lf 9371927876426256826426) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 8117315071340380995604) (lf 13758931139) (lf 13758931139)) (lf 7584211023) (lf 11677319173))))) (node (node (node (node (node (lf 548869) (lf 12214902838) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 9372062984415078187066) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834057990211) (lf 7010591491709087449108) (lf 47834057990211) (lf 47834057990211)) (lf 8523735119)) (node (node (lf 13624369291) (lf 1144027563506122780) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 9372026966613175435342) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 972859989193064470) (lf 13893197967) (lf 13893197967)) (lf 114852565098911132447113276)) (node (node (lf 84023517546408279848181766) (lf 9298239963929923944478) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080961229026328744) (lf 7969687071156861091852) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510733373595) (lf 8560181050895361425440) (lf 121510733373595) (lf 121510733373595)) (lf 3391789)) (node (node (lf 51129505521677) (lf 9297978767246163886132) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911211163) (lf 6789095451536813932558) (lf 105015911211163) (lf 105015911211163)) (node (lf 66528037642343) (lf 8560280145480326545468) (lf 66528037642343) (lf 66528037642343)) (lf 3457381))) (node (node (node (lf 1597603) (lf 16107044869) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 138552290541646) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512069) (lf 6789095455934860443670) (lf 13490512069) (lf 13490512069)) (lf 16175177961)) (node (node (lf 81605370651179753903570950) (lf 8043564129339985739806) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 9298194966416557129828) (lf 130304812916909) (lf 130304812916909)) (node (lf 1974417) (lf 7010555466210603302938) (lf 1974417) (lf 1974417)) (lf 8389599345)) (node (node (lf 3825410069) (lf 112161729380396) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447589) (lf 6936768482219049484300) (lf 103916265447589) (lf 103916265447589)) (node (lf 2072797) (lf 8117360117232259432486) (lf 2072797) (lf 2072797)) (lf 3473719)) (node (node (lf 52229017165847) (lf 102266795671606) (lf 52229017165847) (lf 52229017165847)) (node (lf 11658617006051033448476) (lf 747675609777618958) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 9150634525732254580904) (lf 3391859))) (node (node (node (lf 1368199) (lf 1144046255204073477) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 131956697071716) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 8117306065240637866006) (lf 14698520779) (lf 14698520779)) (lf 8389566517)) (node (node (lf 9731956877) (lf 117658348077086) (lf 9731956877) (lf 9731956877)) (node (lf 34637770711055) (lf 846777891659677752) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232775721031) (lf 882790195668746266) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 32437673631771) (lf 100067235512366) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437260579666835947558) (lf 846753702068322316) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14832836769) (lf 8117414165925346115632) (lf 14832836769) (lf 14832836769)) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 9298140897932261146678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307647519) (lf 972855591146553358) (lf 34638307647519) (lf 34638307647519)) (lf 1958059) (lf 3359103))) (node (node (node (lf 1384601) (lf 12482723868) (lf 1384601) (lf 1384601)) (node (lf 8560118009301034123428) (lf 9298086866831360507980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 828744801116946454) (lf 112713566560397) (lf 112713566560397)) (lf 8121032761)) (node (node (lf 84672462880915) (lf 9298086841542593069086) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781442908838841073806) (lf 7969660049559096819724) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900403601495359512) (lf 7010591498306157215776) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3473693)) (node (node (lf 981886983952621706) (lf 9371864819434403758126) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 101717107974313) (lf 6789068429939049660430) (lf 101717107974313) (lf 101717107974313)) (node (lf 129757943210148) (lf 846777891324133432) (lf 129757943210148) (lf 129757943210148)) (lf 3473751)) (node (node (lf 1318945) (lf 9150503897146556252218) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 8559982885914686996500) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16175177933) (lf 10604306462)))) (node (node (node (node (lf 548883) (lf 13690830853) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 119860458373196) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 7010609506107596963860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17114734831)) (node (node (lf 42333143965709) (lf 1135026961187029020) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538393350157) (lf 9150566962934502342742) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405532684431) (lf 6493974574551758274586) (lf 131405532684431) (lf 131405532684431)) (lf 16980345020)) (node (node (lf 118209782210711) (lf 6862972516317008347180) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961228892078224) (lf 6493974566855176880140) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 120960977551514) (lf 8560280130087163756576) (lf 120960977551514) (lf 120960977551514)) (lf 3408175)) (node (node (lf 51131384569877) (lf 117659824472116) (lf 51131384569877) (lf 51131384569877)) (node (lf 103366643761306) (lf 6125039686479826386958) (lf 103366643761306) (lf 103366643761306)) (node (lf 136904835916005) (lf 8560280146579838173246) (lf 136904835916005) (lf 136904835916005)) (lf 3424615))) (node (node (node (lf 303109) (lf 16644087928) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646789) (lf 8117261029244364079126) (lf 1646789) (lf 1646789)) (lf 1085498367919587504)) (node (node (lf 113811198828687) (lf 98966650126366) (lf 113811198828687) (lf 113811198828687)) (node (lf 6936768500368374268044) (lf 9372063007504822370404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586579) (lf 6936804518712649908250) (lf 6107586579) (lf 6107586579)) (lf 3416479)) (node (node (lf 10268893333) (lf 125355869110316) (lf 10268893333) (lf 10268893333)) (node (lf 846777897163456660) (lf 792710506539778060) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 69825364451415) (lf 8117396146029278461990) (lf 69825364451415) (lf 69825364451415)) (lf 3211577)) (node (node (lf 17044242358287) (lf 113261912113206) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971885) (lf 792711606051405838) (lf 139100905971885) (lf 139100905971885)) (lf 893003) (lf 3252619))) (node (node (node (lf 79791760605869320014184452) (lf 963857187447488540) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 131956831289446) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 7969741119849947774998) (lf 13893197963) (lf 13893197963)) (lf 2040023)) (node (node (lf 10805715085) (lf 131951999451166) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155307) (lf 5903597691702104670220) (lf 105015240155307) (lf 105015240155307)) (node (lf 12617996333166656897094) (lf 972862188216320026) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3260687)) (node (node (lf 50031738740763) (lf 9371783754641110941742) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 7969876222341210996748) (lf 105015777091751) (lf 105015777091751)) (node (lf 827491) (lf 7305793455477668479024) (lf 827491) (lf 827491)) (lf 3342663)) (node (node (lf 88521357582479) (lf 9298276005921082507318) (lf 88521357582479) (lf 88521357582479)) (node (lf 11732696719070832541726) (lf 5903633724897170210836) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 7584194661) (lf 3473791))) (node (node (node (lf 1138699) (lf 14362001436) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 9150566957436944203852) (lf 3959808043) (lf 3959808043)) (node (lf 15906611405) (lf 7969840199041750106134) (lf 15906611405) (lf 15906611405)) (lf 16712016089)) (node (node (lf 10182728842672787832836) (lf 9150548917749667250206) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1450033) (lf 5682272791614206427148) (lf 1450033) (lf 1450033)) (node (lf 14564384969) (lf 7010609512704666730528) (lf 14564384969) (lf 14564384969)) (lf 3522847)) (node (node (lf 33537319477275) (lf 9371873826633658515502) (lf 33537319477275) (lf 33537319477275)) (node (lf 1116994424628740264) (lf 5682272792713718054926) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1892455) (lf 8117459206319666413624) (lf 1892455) (lf 1892455)) (lf 3277145)) (node (node (lf 1297054836503805968) (lf 9371873833230728282170) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4765294659) (lf 7010483405318030360596) (lf 4765294659) (lf 4765294659)) (lf 15906676909) (lf 1035914784774340638)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 136353133035596) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 8560145015501272629268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114718415)) (node (node (lf 774698310208405636) (lf 1117019159478976540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238057828838834188) (lf 9372026971011221946454) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174932173) (lf 7969714100451206758426) (lf 16174932173) (lf 16174932173)) (lf 8523735135)) (node (node (lf 7896026205551489900678) (lf 98967589650476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959873587) (lf 7969714092754625363980) (lf 3959873587) (lf 3959873587)) (node (lf 51133398229021) (lf 8117360116132747804708) (lf 51133398229021) (lf 51133398229021)) (lf 3211569)) (node (node (lf 85837127663781805736230924) (lf 131953475846196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 7010483402019495477262) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789388489) (lf 8560280150977884684358) (lf 132506789388489) (lf 132506789388489)) (lf 3391851))) (node (node (node (lf 1351813) (lf 16912539772) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 139652339056726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1908937) (lf 6789122477532624715798) (lf 1908937) (lf 1908937)) (lf 811091)) (node (node (lf 7600842271574581174406) (lf 102265185058846) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709974640019669132) (lf 9372081032898448162936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832672917) (lf 7969840201240773361690) (lf 14832672917) (lf 14832672917)) (lf 3383707)) (node (node (lf 10805780629) (lf 138550008840236) (lf 10805780629) (lf 10805780629)) (node (lf 103366241058964) (lf 7231952416195958210572) (lf 103366241058964) (lf 103366241058964)) (node (lf 69825364451359) (lf 8117414160427787976742) (lf 69825364451359) (lf 69825364451359)) (lf 3359035)) (node (node (lf 52228882915343) (lf 136351656640566) (lf 52228882915343) (lf 52228882915343)) (node (lf 138551150198956) (lf 828740403070435342) (lf 138551150198956) (lf 138551150198956)) (lf 811083) (lf 3219847))) (node (node (node (lf 1646727) (lf 1116979577059786780) (lf 1646727) (lf 1646727)) (node (lf 12416524455) (lf 136355548954736) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 7010555464011580047382) (lf 1679437) (lf 1679437)) (lf 2089143)) (node (node (lf 1319057) (lf 8043699237328807100446) (lf 1319057) (lf 1319057)) (node (lf 105015240155279) (lf 7010402336126691033100) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564384919) (lf 8117306070738196004896) (lf 14564384919) (lf 14564384919)) (lf 3277077)) (node (node (lf 102815008776331) (lf 119858445107246) (lf 102815008776331) (lf 102815008776331)) (node (lf 12282290327) (lf 8560181039900245147660) (lf 12282290327) (lf 12282290327)) (node (lf 107598678076773038304280644) (lf 8560181059691454447664) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490125)) (node (node (lf 105014032031895) (lf 117660227125306) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911243935) (lf 8117243013746342936596) (lf 105015911243935) (lf 105015911243935)) (lf 8389501029) (lf 1089564))) (node (node (node (lf 9597722763) (lf 16107044892) (lf 9597722763) (lf 9597722763)) (node (lf 11611234467) (lf 8043744299713359953998) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 7969849206241004863510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1024123)) (node (node (lf 12147925139) (lf 9150566932148176764958) (lf 12147925139) (lf 12147925139)) (node (lf 11216124826914795094032) (lf 7010438364923710062604) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777817) (lf 8560136014899087638560) (lf 1777817) (lf 1777817)) (lf 3277089)) (node (node (lf 51129237069845) (lf 8855419035764380090414) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 6789077437138304417806) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 8117423179721670639676) (lf 15638257831) (lf 15638257831)) (lf 3440987)) (node (node (lf 2617548835) (lf 9371909862027747311674) (lf 2617548835) (lf 2617548835)) (node (lf 111063963566275) (lf 8560009907512451268628) (lf 111063963566275) (lf 111063963566275)) (lf 9298240007367613317292) (lf 1144001175831429150)))) (node (node (node (node (lf 1335435) (lf 15301910628) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 119860592590926) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 990873288190951444) (lf 7047028807) (lf 7047028807)) (lf 7584210993)) (node (node (lf 918828891648401540) (lf 9150359766565317345310) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059277) (lf 9372026973210245202010) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679561) (lf 8117306067439661121562) (lf 1679561) (lf 1679561)) (lf 17114710206)) (node (node (lf 2214797335) (lf 9371765739143089799212) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 7231862344203410636812) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853197) (lf 8117414159328276348964) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 34636831121435) (lf 9150512901047276126260) (lf 34636831121435) (lf 34636831121435)) (node (lf 33538661785629) (lf 8560009904213916385294) (lf 33538661785629) (lf 33538661785629)) (lf 136905372803241) (lf 3539307))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 136354072559706) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 7969714098252183502870) (lf 6107537483) (lf 6107537483)) (lf 8389599349)) (node (node (lf 3288473615) (lf 9297996769550045495326) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 855766399216762902) (lf 26941189316623) (lf 26941189316623)) (node (lf 14497120404) (lf 7969849208440028119066) (lf 14497120404) (lf 14497120404)) (lf 3260681)) (node (node (lf 14563942553) (lf 9298276000423524368428) (lf 14563942553) (lf 14563942553)) (node (lf 31339772698647) (lf 7010609501709550452748) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364353055) (lf 8117396151526836600880) (lf 69825364353055) (lf 69825364353055)) (lf 3506491)) (node (node (lf 52231030431767) (lf 9150512902146787754038) (lf 52231030431767) (lf 52231030431767)) (node (lf 34638576148511) (lf 7305766415188206534670) (lf 34638576148511) (lf 34638576148511)) (lf 1958125) (lf 3441021))) (node (node (node (lf 1646725) (lf 1116987273641295900) (lf 1646725) (lf 1646725)) (node (lf 15637749925) (lf 139654620758136) (lf 15637749925) (lf 15637749925)) (node (lf 12249124504285601153036) (lf 8560081966206000955414) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1144050660230742198)) (node (node (lf 1812127763) (lf 7896134291938117009438) (lf 1812127763) (lf 1812127763)) (node (lf 131403384938639) (lf 6493920523659648335884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248486510664) (lf 8117360113933724549152) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3277079)) (node (node (lf 120409073868939) (lf 136351119769646) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511025036863824265240) (lf 5534689832924518449166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 130307766132933) (lf 1044931877553291312) (lf 130307766132933) (lf 130307766132933)) (lf 3440975)) (node (node (lf 855771900802187414) (lf 131953878499386) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 140200551833775) (lf 6936669407425293664276) (lf 140200551833775) (lf 140200551833775)) (lf 8389500973) (lf 783713205641134110))) (node (node (node (lf 10403045515) (lf 1117004865827602460) (lf 10403045515) (lf 10403045515)) (node (lf 12550791339) (lf 9150566958536455831630) (lf 12550791339) (lf 12550791339)) (node (lf 12322920488879339946054) (lf 8117450180428713984022) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 2072701)) (node (node (lf 47832447049751) (lf 9150611968144450551838) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849681) (lf 6493947545257412608012) (lf 132503030849681) (lf 132503030849681)) (node (lf 104576584825608357357961242) (lf 7305793446681575456800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227943)) (node (node (lf 18143888187405) (lf 8855473078959908634670) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 8117243010447808053262) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1071984270166769830) (lf 891816086621175868) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3318163)) (node (node (lf 93469629776035) (lf 9371972912422530613306) (lf 93469629776035) (lf 93469629776035)) (node (lf 125907840311491) (lf 6936768486617095995412) (lf 125907840311491) (lf 125907840311491)) (lf 7584210991) (lf 11678031918))))))
set_option maxRecDepth 524288 in
private def p25292 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27204cc033013103ee01a80fa816b010c05a40b9808602e2089c0450225045602281148233011408c4117808a045a05bc043016d02c602180b08167010c059409b8066026a04fc033013d04460228110843300dc10c440580721012761c0431d853a4e2f18e929d2f17a474b4ecb81620204764c0830b953b1e52c896105e224da762c025003a11526d1c6010ae51d8e33c860709021a6c6d187629d8703342438ec2890b12141fa84109d87020c0594ec18086011c1734ebf8bb608141494ebd8092136a73fc021089e39fa75dcb4b182a05fc67c4eb982d605fc5844eb794a6102451a4eb59d6a060c0c38aea9d6b307c0bf8b5a9d672c545f7818d19f13ac664c8c41035e2e6a757c0190036058a756cc19198a05cc5a84ea78aa2181411085728e6f00d401c8ea68d6f1adc39b4eab807200d47474ea99d3a2f7a390c32305261c84385c7a30e153a9e27a84ba9d4b00d401b83369b5b09bc6d64ea38532172a750c5911d3f18343174c17895614bc27f475b8eb611fa3b0c7a30ec12d3660b8b4d02fe33f274ece9b162605cc6494e9b82d605fc5814e998cfa09bc1de83788f0f0c8c3c387a30e413a5e019803705f609d41594e958e221cf26e9cdd30c7934b616882d70721344e01b80391a2634c42aa8d2c8f1f1e3c3d9875e9d2716542b24e918f461e1a747c4f5097d3a361e589a68d7b1ebc35e804e9ce3013c73882069d171dac36cc7b50db13a263c887788edb139c3b687af1d0f1bd40f647a78f7a1e9c31e46d58f6e1b52742c04300921242741c0dd0205381609a81108d8b38143624e8182d2077273fc4130921261e1898317130d1c963d987249cfb19243d4c7b30f5218f273dc4a700d939e63d7876c8d971ed43654a7b9cf229ec5484e798a5e14e45404e7793c60f044dc4e758f221cf2739c7b70d8939c637c86ba89d313a435fc04f0d7e1dba37dc7af0df51dee066806c82cf14bc25584ff0ef61e0c39f87d106fa16d434d416582ce00740b24a7b8a6629ea737c2fb1cdb184c1744e6b86fa1d042824e69848e081a733c3f109711d063a087490ef91d963d987648f2f16f43cb847e9ccb1e0c3b14e6381b201b26eec67d0296145c6ee4e618e921d023c8c7a30f21387e33e83c11c3d397e33e8317077e0de272ecdc50f711d6e3dc87c90eb538962a88e249cb703fc1a64e59881215c272bc5e50d193946728838e9cab1bdc729c6bf009d39462e4850e8e631ebc3984e4f84be16a23cbc7970f7a1d7239ac77f0e69134625584d08f770f6434f46b78d6e1c123cdc79b0b791abe35787ba9c9b02445ad4e4b84fe172a724c27f07b20e42723c27f07b20e223b9c7c90ee53916307869e9c87028c5e4430b81ca0462183c30b00c60c1a720c3db0d3d38fe0ad85109c7b17a41dc4e3b8c22172a71cc44f089600a22bac5510ae938de12c82530acd1e5635b87950b7938d62de82c90f2e1ef43874e338d0e16f43dc87c90f291ace359877a9c631ef43ba4e2f810e05742288028888b112422280289b87370c3ba4e2d804a058a6dfce2b0f991d563d187548a5314a46df4e138baa1f1e21e809108bd1ce62e085668e2702bc13f83d705d11ac670987c688f7154439c873d0d5e1ac4387878d0f360b2c2ba847b0b791ad635a87129c571ecc3c74e2984de0b22713c26b05e20b221b8c3710b79389620485749c231a6c70882c89c4716f43bc87a30f3538861e983889b83370434d4e1f862e0de270ec26f062e0e0270dc5230d153866293868a9c2f13f43a8c45f0ee61f243a84e158ee6384e3e487b88e231e8c3884e118e221e8c3e74e0f817202dc00e8061022518561198615046d383602382330c2a379235fc7a10d7d382e1f88410843b00dc12981fb04393826023825505a608ca703c6d51c0b1edc3794e03822219740894df5806a04e403645798af210b46fa457b8af6172a700c1fb043533fe67f8d070836340a67fc41f084633fa6ffc2790b9537d60238df49bfb011c12b806c9bf7038c07d4df987ca18641f44df7812e026413a85f51bcf111c2e54001848e002c000828b040e379c1794df5846e009c2094df3827a07d26f8c049085a01b26f7c2ab012d0db6193836c9bdb038c19580fa9bd7025c04c85f5056137a61c28160812f00cc04b4de78e2e1be63db86f89bcb094c02381fb046d378e1698de1808e095411c449f893e01b26efc6770b5e14041bd87730c6a1adc3dc86868b5f19dc39b873f0d6e1acc3dc877b09fe140431985af0d0d37761bf863b0a05376e2f5868c9bb319e41e5869a9baf10dc0364dd59baa1a1c3dc86b70e6e1e941bc85b90c7937562d685b10c7a0de46e9c7a90f661cea6e8c51d1b9f13d42a64dcd8a3a36e23a9c679078a36f46d9869a8e131c243a98daf9b5e16ec2304dcb8c3612426e4c15502b200a26e3cda90a2211442084dc58f921cda6e1c6af0f9536be2f08dae9b8336cc1be4dab8a9e19242ed8daa9b7f17c43484dbd8cf20f140a3839904da0df26ddc14f0701070e07f81c287ff0ffc0144db9889a14226dbc2171b6b100c2b64db38f9636c63de87389b5f024414b4dad86260de26d5c2050ab936a6226851086e31ef43cb436f86e2019c1b74da7862e0dfa6d2c7c90f8d368e35987d0882f0fd420b4da18a4614226cfc40908fd168e0308067061d16862d0806b0b45) (q (ReplayFast.packedGroup 6 0x11442024fb984be16920e1c3cb03853ede19684ba9f6b085c2f782b09f670ae415a820d04f600a279dc5ef1e750f8608983e102293d2e03b80c7012e02643a780b10886186c7a54fb18192072c0fa40f181ba03c27d7c283071d3eb62f785669f57189c31185ca9ecb019c7b24fa9820200341114fa78c320f8c34f4f4b8bea3d2a339c6730b513e96035830c9f4717042e482b09f4317cc349447388ca11cc2e54f9f891202d27cec0dd01dd3e6e24484149f3301e404c4f9587e212f42358f9508093e5e04281629f2b10442c684a89f2711c404c474f80ee031c059404f80f6034c04c400f9ca6013c36f874f020a003c2054f9187ce02bc1f44f8f8a5e37027c6c139066d3e2e06582d71b593e261a8813306e53e1e2a187470dc537ae2138dea9f0b07dc1034f8385ae032c1824f8187462172785c38f071619447854f7f84f20e320cbc091032d3df6067809e9ef704c408b4f79819202da36ac6d50db53dde03c81629eeb01fc0b14f73818e027a7b8c3cd1edf182434d4f6d835e2e5a7b5c3ab0d1a3da62e1838e9ecf092c7294f6580c20c327b1c3d104fe0e427b0c43f08c13d7e2f983ad0d193d7607281129eb70c441a44f598b8e0e427abc5f30d1937563048dd49eab081432485589ea70c443d44f518b760e023d7c3970f5d3d3e13a82b49e9b09d41744f4b84ea172a7a4c4410c16120a7a3cdd91b8614027a2ce390b953d0e051843d05961ad42de4f418e321cc41b24f219e421a7a79cc6470bbe3ce24bfc60912fd059e0a581669df7191c77d4f3f873a16bc7664f3d8622191c79b4dd98c0e376270ac5dd1c29044609781109e77085c2b34f3987421a1a79bc5510f513cd61df8a029bdb182c6f64f33850a0e32798c7830f71395672a81e89e5f0c5c72d4f2d8b920ad2795c4410146182c2404f29862e0dea793c5af06f53c9609a81169e47095c11c4f218b8e0e2278fc3870b953c7627584bc9e3704f41b943fd87fa12e278cc14706f53c5e1c28164978f321c0d18bc6855b0ab42e54f1582620442789c2170bde15b2788c26d06f93c3e1c283e89e1b0e3c785c27f07d93c2604080b89e0f09e41c44f0580f6025a28fc4470a3d3c0e2c78eca9e0336842e08e1a9dff0fc42074efd880a12e2701c0e51c053bee1d186869df317ac3454ef784fe0bb277ac6b30c793bce03f80b09c6710f47194ef184f20e3a777c2650b513bb622084ab0f1a1e4c7188e650ed2141424181af09a53bae29384bc9dd30ba4175827d046d3b9e2678ee58eca1dda771c71d0d753b8609c80fa9dbf09fc1c44edd9c2a14026cdc07f017135d633486651ae935c66cd8d709c2b38543434edb820a1aae36c86aa9db313ac25c4ed78be21a2a76ac07f01653b4e07281609da313d433a4ecf8c321a7a765c5ed0806159275cc5eb1c313a6e7118e6a9d07033405b4e7f8ec21de2295c5f10a561a2a6cdc6671b3539ae2558515087e13f228fc51f0a1138ce33b826f073a38ca734c44109f9389e07281109c3b1aec70bc71d05f138462eb86869c1f098c2d4475f8ebe1d942674df7819602da6f6c26b0f0137ae1f884129bd30dc43c6447b8c1611ea6eec67d1cd5375633c8e109b8f19ec70b4dbb8cee37526d6c0431d95369e00c8e7e9b4710fc6ee41678cfa059a60bc0331bed1f260198dea8f7b01246e347b78cfa36ea3dac5511b451ece0c18eb88f63060474d47af8cfa36b23d6c03d1d051eae33c8c168f4b00bc73447a38bfe389a3d0c0451c1d1e7e1de8e1c8f3704e46f6436d84ba0db23ccc0791bd10df633e837c8aaf153c2ab45718aa215c2103c02f040d0fee01883fa812b00ac04a40938056024a082c03d0209040e01e8102821300f40844107807a041a080c03d020103c601680f0814b00ec05240a78076029a112c03f0449088e01f822281e700b40794227807e089a077c02d01dd1e2e33e8da68817010420545738aa215ca383c7bd0e0d1e0e3e487988e9b1f243c540118f4200423a5c7a10e951c063d087008e371e8438d46cf8f421b3a3a4c7a10e991bfe3d786fe8dbb1ebc36e472b8e921caa386c7490e191bbe3a486ee8dd71d2437547698f061da23abc7830ead1bb63c186ec8dd31e0c37447818f461e6a3bfc7b30f611c7e3d9871e8e8f1d1c3c047718e8e1dc23a7c7470e9d1d163bf87448e871dfc3a1471d8efe1c72381c77f0e051aa63db86a88dfb1ed437e463d8f5a18f23cec7ab0c791e663d2863c8b7b1e7c2de46c38f3a16f2360c7990b79013e361804e8d771b0402746b98d76013a355c6b9009d004635580108d5b1ab400846a98d5200426e0c3c30c1219e40a5826f1b813b3629b83c5029e0dec31d867906fa16ec2da869b0eeb1f2c3de87750a090de633e8378870319f41c0437b8cfa0dea1bfc67d06fd1a1e33b86868d3719e434d45018cf61402282c67b0a0913f633d84fc89ff19ec27f45038cf6140a2acc54f0ab1156e2a7855a8abb153c2ae448580921212702c0451c0939be13a8e6e8f7718643dd4e03808a380a706c2531c19185602386149c17012470547138c361c4a185c045061538061298e008af309642bc4dfb806a37ea119c047046508d60238234846f011c11b423b808e08ea209c049082510460248410881f012420744158092105220bc049082d08e60238238843700dc10d409d8066) (ReplayFast.packedGroup 6 0x434615a904d05c53d3615a904d1e99433e022804303c52a2e5518a8b0a5a2a6271bce37046d43367f185a90ac9432e2f782a10ace15b42198e0ea1930dcc19a50c781960c3a1ffc20f07fd43162b68fe30431430e3c88574a1830f4c1c84ac184fe0f5c1c84abb957642fc56045bd887e16f43c08e610ef2368a30fc70b0f02187c14a50bf80f20272388c7110e4d42f6106827c9fb3056c7ec411381c2044a85dc317029e12ac6e98f2884fb09f411681fea173175c3228558a16f114c01450b588a21422859cf8d066142c610681fea15f09e42f482b5215b12842538f98893f128c24f50ab8bd209e415850a9a1463eba805c26f0c0a19f480550a78b0a3a9a852c2750bd2172a0e2c6090a7e028c0e2869aa147007c01181629dbb10fc28a8edca14319e4304826f07861e0439e8779070218ec2814fcb85e209ac7e582949fa3007c13b901c80f7027403d8fd0a13f152c33a4e7b894a39ea84dc5831d4d423618983951e313e562148f949e87182c7a14007807a001a007c41d001d40a612490289ddb14d47764dc7887e371a1fdc41d07f5409e212908c9aeb047c81341c38a7a070a6b8cd751ae1424e18b909aa057048c8494095818602527c0c12320550b4621b82d08ce7099433943a187423e0226fc13509bd417612f905ca10310dc8405075875641d23fbc0c70fed40f6219903c9f0b08fc7c2501582da405272cc6031cb1376629f8dd88f5b04743d6479f8cfa1e7a3cdc0350f350bde05f82f7200b401438a503180ee40c27dec2531f7907ae06581eaa01b031c8064eff884e3bfa242c429090938360fd8e0c9c17109c7054e01806e380284ec61b015e0bb284dc26d07820de284cc1a3034e2eda1eac3d50711425e0bf8c049e9f0bec7a74f2b8a6a3caa3a5c5330a0113966e1869a89c7096c10c43fb82460fbc26583fb0e96139226fc4d70229013626f804d09c54256069809ea0bb10cc82e50938996037c082400f8082132c003c00f000e000c36f8104a1231844186508f89e2136a846c251025a1af2845c0d1012d1b162e385c9092107be36281ee8573034c15c50898ca61682843c2db0b951c6e06c830e8def1c6c37b5085819a02d26ebc2631bad420e04380850b9542063168e0ea097034c825421b804e086a22dc5dd087e145422d507f8b7616d47e2507d819636b283dc43d08b53cc677d83111e6129f6214841091d329f447988e90a5a23ea53ed07b14fa14d4549507b8a7614c454150798c32172a83bc13703e936666cc86650cd236741328d7285d7179470c42e385d6171c171507587121bb62e18692838b1bb40e2507381923b52376c6ed0fa141c6067809780f2025a7cec11d1f391dbe729876f09cd41be2f18566a0db4154080506b81762c9a834c5a11b6b17b46da5067833207d2832c06700c607d2831c1f70445418623980989cab047c72a505f81a6417a207c4290912103a82fc01d20953e4e0698f92857311c47cc42af855e170c15c502f827e40ba82ec5610b4d416e0a083729c0f033c04c41e99c0e07a282cc0cf012d03be09281a701dd415e132806ca0ab1cd437050538b8212427aec1c91eb9414603880bb014d413e215840e81df0374077504d80ee031c04c504b88da02623fbc74f07ae403227dc4fb036e05ec42847f58fee1fd403650498c2e1a7a823c015003601b2822c013003201b272ac03d03363952821c3f3080941060d38ffca07f01ec03e85caa07b1584202503b858e02927f3c2531fcd40e60ec8ef2a06f0a9c18350358a4e1a3a819c1351eb940c60638096a05f00cc067806ca05b121c24585ca9fdf0ebc7d0448f8c2e3fbc34f448d891a123c2e5502b8996040a04ac28d01291aee35d90298e6a0d7a7b3c02f024600f42128f669c0b0394702502784920cf41af5025804202d2811c01f01614086132825d0acd001e3a48e53000e102a7fac0c51fe90b462378627095107ae04082d1016903be0c181eb1c0e03ba6ebc0d91bad407e01884211ca51ec63d88adb02de2b8a80ec2b1056e034404c501b823a037408050198b0e291280bc00d040d1cce729866b0e660d9280ac0c100e6024a809c14b13c13e361b78f8d06e539c60fb8e70a023032c16b830ca01f00640288098a01b01dc05a500b8f021cf41bf500980c601841ba46e9826207440fa419386f6064c374873e89c3040c74584e0a00f160c52848938b0e16244495003825e400a802c6cb0149400e07080faa00317cc70c4fff803a02627fec11f02053fee04c8ff9803a03ea7fbc5bb0a0522662178404912f09943174895912a22642c188969feb1af47434ff39dc60bca7f8c21d05c93fbe0ec8490862b0bec31740eb81d60c541924fed8efa39841bd46bf8d7e13827f5c5bf0b860ba27f4c5ef0ac91d2e3a5876e9fcf07ec10c4fe585060e227f1c56d04be15927f0c5f5056d3f7e09d8dfa8c57032477946258c5618942e54fdd808a010c0f24fd99fb20e3a7edc15b07223f662e4851088eb12fc23a84bc9faf17947eac3ab0d19385673585151c2939662a88e589fa717bc15a4fd180f20e327e7c4470a213f3612d83048e2f030c17980931ce61c5a7e5c7950e093f263c0879c8aaf155c22d8fc78eae1e227e2c76108fd3f0e2f185950ace0cac33a4fc188063a4a7dfc5811d953ef60fd82329b6f17d46db4fbb888e))) (q (ReplayFast.packedGroup 6 0xefc78c4fb584da17547e44fa386b6250a7a6c3bf1e993a6618b8e989ea329342c48a5a9e8b17a485282751d2e0bec760862f22ea3e8a706c2eb14450fc61f884048bb336c471885d8862b17a43098314982f18447a244e18246138255dc18117ad1a5e25e84c109e610122eccf510a09148e2a785d90a4515662e284768a4719f4304826f0f010ac6291868e82b3467435081590d4a29641e082b11cc21f4c24d9196856346743508159233621ec3528a590d2e0f0418b916b07021e7c794893704d225841ca85e90c260bec4cd849b056218bc7da9197040216042508a4b0f9e2864748855882b31a848ce869506ee0ce40ac83e911a6147c7064159a33a1a843528a5902b207cc55d86970782464428e850b028a305a8c8d19d0d420f0473087d31b9a464255dd19d0d421a9452c84a11575056635286a1233a296434a8377067205641f488d3094238368ce86a110f6051c3528a590d2e0ce455d85e91c1a25843cf8e610fa63734104cdd9144d056635286a1233a296441b88350d2e128455d85e90a3a142c28490b50a9a05646e485c909ee40741048e7a982f17a418b83810f3e09a44b0861305f6142415a8453182d2aee350919d143221ec34b867d126e09b41cc916b0122178439e8dcd0a3a142c2848a27028a10ec3038abb0f01468621884c09b8745f42998dc2a33f01140858e7a8ab319042ec8558a33b1a5c81a51878c36461a8ccc53d1521464e13a861305f60b9234bc6a10d4a1a5c52c849b232516ce73087d30e7e1acc255852f0d3616cc28251938d421a5c1c983c123264664794919b9482052c43d51998d4239843e99197944e45f452051958cb2382a8c9c393078214748c98f29028a142a8c9c6a10d2e0f0473087d3232314745138dd922f6234c51a84eb0a1619642a684b91c16072426d518f8c260b9a8c6c4eb09b6196470584bea31713ac2a651898b0e39628c3c0af05cd4616291850aa3073be434585e5148d1a5e78086a520020e4c1758933147a424c295873f142a21dc3598517029610fc34b86370a051a5e0a5826d0cfa10fc2f085bd0d2e140288ed11d0a0546060a590e98a2e43a28bfc539145545f630385330d3545ee30385390d3525b6304896ca2f317042e2862ea2ef4134173496d8c0e25b28bac25f1cf53a9e3c88ea69fa709e47e95173825e04528b8c0a30a7e2f128b7c26b05e2444a7adc35b1eb53fde13c83049e9b0c5c33d814f05223d347fb437986f2397672e86869e870f1c2a88f42a2db09846fa440d881a0fda8b5c3992125430e01181608ecf430c3b3516984423a9c33383469dd3161c3cf8e751d4d0b8e17182591dd13d0e1108f429fef3fdc1c04ee581fe14c40a484d11dca13fa896c2590471374e110912c8f6f16ec2db8dd30f6d0a461df8317029e4472144c28905221e027eac3ab0712170c7ea46c38bb61b0a8b3d08302d1445e1cc826d0baa445a8b2c0791c0d458e05082eca26f110489b51618b8e0ad28afc5e30ac945762f482b2a16f42d485b8508a2b717a415a515984de0dfa8abc5cf0f01402e2a8900a843b08741734e0d85f638321d7c5f3075e1a32287c09d217e01f42874cdd82b6142a62bc5e50d15044e09781129757337462b81a3175538d62a88605044238d26e1cdc31cd145560f181df00fe02d2725c6131c95446685881fb2231429630990a4a2a740340ee515184aa0c128a7c6191c953e960328fa4a27f44fc1c8514d87b63f6a8a5cbc318f2068c67c514983162bf21eac27907a917ae2f5856ca28f154430184410f01451630983eca28740fc04e476f884a1dba8a0c15b1f9d44fe13c83b8a22f445c1bf513d829e051c448513b82e62c6289cc27f07ae0e32719c5dd0c1638ca89bc60b0f0144d62e482b2a267088c380c7010dbd44c60358234a25f10fc22f512d8bf2161c2b9512b8bde15a2894c5ed0ac93ffe0308ffe8d5b1c0c3565127889a1432892c07902d1448e0e681f4a2431dcc28150d182d632c27a6c73b0a0616dc3d448fb829623ea706c27521a23d3470682b0a23f1aac7fe511d8cfa1ddc3be87a91cc216e41c04eed88123bb472c511b9a222e7c0de8c44a16309dc85851198b82172415b488f828e053c44751178c721e026f3c5e71bcd44560d58ce6a01340246f951138122178414a511180ce0184182510f98222d140bf8cf2a21b338464781b3186930fe1308304973330fc0de8b98a2172e5461c81bd19e944260c5818d19e50fce1f98454a20f2e6c62081bd1a1944168818c7303562de2881c1a703462ef2880d09919da30dc0de8b92a133426463381ab16ed43fe6488ced036630da87ecbcf17ea06f45b150fb96362b3c0de8af0a1f309e41d4838ea1ef0ea478350f588821412879c1ab16e943c66ad81a718b543be031806106e52ace2c48ab2a1db30046548173165943ae6588ceb02da2cea874c43f0a05439e81f8098a1cb06040c28ae0a1c7147c0b150e1a03a01e415b47838f061e1286cc0d1013d3aee13083728ddb1bb41c74bdba1b22f6c0c18eba87ff17b42b283ff0acd437e1e88ede9c5b00847164f0d9e1a0e2a86ec3d71dbd436e032806903e93aee5ed8177191d3ace75d8eb30306061c5724bdb97b605c45f450d999be30040b58ca8a1af302c65881731675435606980969c03380417282ed04b6431a869c0d503e9) (q (ReplayFast.packedGroup 6 0x52c343863506fd1b0e2a7867d04da1b0a216c401043243142b585c10bc616a421683f685930ef474c82211d2a0b2280ec2830721339e19b833304ba3c6a59acb35180e05fc6734fe388021302712c6031c491d2e220874a9fa3146c2ee8efa958f0ea45634fa9878a14fc34d47978c0610242a88796811b02344dd4ea580ba00dc01a805b21912b1e7528ac69ea7194c46645858b1216145274e438a6a390a30ac03f0c293d46353895c9e9f1a9c4674f398d4e28c278fc5851cb13b4e255814f0a09071e0e38504958f2b1c87c41c78efa1bbc0e34e918bd23d3a738c39d10f92b1e56390f69cbb072c8394e3387860f244d34e2f8d42234a4e3c159138d27064f68159138138766df869a9a6f351c5dd82bf1a6d0dc613583709c1314641ce8dde8dcf1d543734dcb873a0f0472e47678ece134a6d7c583120536863518a569a7b146c7194c1781b212a2564c5311cd52b1e1c38f1f21c208347174aad8bce392a272c52f09ca1eaa41ec5fd0bfe25ba3e2c5870b062ab23dfce8317011e2e03f8ed2882710ac209478781aa0c3a3bfc4031fc6127a3a6c43720ad1c2628b87088e730c9c33a471f88261242384c5e10122371a226c44d1b411bfe28c808e8dcb147428446b9815e372c24c84128d53007c0118168859b09540fe82cd046519b63b084828c2b08fc738460d8dba1bfc7d443f580e202921a5c2a11fcd0c96065907d212202da191c64f022d0b161d68fa0856f04dc6fd424b84aa0bb2076c0910bc21c22046c08d14c203b475c8a4c840300740a8c06101f503b643e808d14c2187c4f280ed234a267418882eb0c82154c7a881511ebe24e20a8c39f0f0d03b60468a610c3e2794075c3ab20690236046887c802300443728150811b46b431f861f13ca0ce404684a11436177428d80eb14aa03b449c83a501221a1c3e08755236a117a0fcc0910bc616342b2856707f208046d740ed8c1a286c41f883b075243dc87c85e904f237fc0a290e12106080410b820d149a38bc5218659146e12ac87487791d2242e485785811c1215fc24d83f508a903ae250808d0c3e279419c856f01d624e41d490f90bd209e48708201042e379452691770b0a42e44b187850e9a429a075c0eb093628a2075c4a11436146c31f85dd074a1a1c3e087550f8d023e255852d1cd102368e1861f13ca19fc15b83b9133a0e8c18891a5067219841b7863f0942286c2ee86870f821efc3aa871f064a0c8c10082c5148610fc075808d011e117a075c5e9062218fc33b861f13ca12ac8d88f531e6e28a42a78a550c2229342c687391bfd02368d2861f13ca18fc19c866106de267415b867f0772128450d83a30bba1a1c3e087550f7e1dfc188871f064a0c8c07682c5148618540758725107a20e451b84eb011a1afc11f8347069613840a481bf1db902368d2861f13ca18fc19c866106de267415b867f0772128450d83a30bba1a1c3e087550f7e1dfc188871f064a0c8c07682c51486185407582870c3a19dc41e88390cda2b241258f3109361ae470e84ad145234f417d82a512c62ce489b808d03f21aa230ac63f0c2a19b4211845a8c2b108422d42c584f217a428e8dcd14520b1417d82a512c62cec0b98cb102b60e1446a83c71ad50b1621e82010566022c22f42b7933a0e8c18891a5067219841b7863f0c3e27948d9878b1aca24e415b852514350ade13c85e9074635945638677107e20ec22b85dd0d0e1f043df871f0646080428e90ab203a0adc7e88a4305f60c0400e8077207e18544b18c17176234ac162913714511e2e2ef83a3062246cc79c8d650f821efc3aa871f0646080410285250a3a293450d8a430bc615b404883f91ec1187e330833906ee056443e861f14c218fc3538a5b0f8a0dbc8d2899d076a1e2c49c907b2367146428d8a430a3e286a3c5c87d0bd2470c43e839d062e3594292851d1436290c2ee814b0d0e32bc3df87b90e3e3714191878b040209a487047c582b2187c53086a714b618fc43e87c50b0246cc2f48f3b09362934514854f0b0a295430691c3094218bc50d82fb1c66258a8d9c87d1272470c83dc26d0bbe0e748d947c582b2187c530887d073a18fc83d89390bbe09b43e28a1b0a3646ce34387b9237a46da3e2c5df073a14948d98e610f8a1a1c28c851f148541ee0ac861f14c21a9c52d887d073a18fc83d89631d3239843e291c30d0e175c2ee91b8a387146c8e0c4a1143541ee2f4827505f6126c51484a11436177428d843d0d0e1f04748875508be41ec04583f905663c4c10090b9149946fe38e82f2a37b05140a58a432377147428551b9949a36dc50d51b79b8a1e2a30fc15910fa19f429382eb14b6469c2958e191df2286c2e685f3149a24e42a7826d2366024439e861f236b10fc21e8a431b9a28a27b0c5171ec13ede6da84031f6d46ce13683990f1605140a5850b148545de309827505f645dc15a400389c2000c35f51b18a5a3852884c43f0f013d560bf91088ce710e43394f318c8e3cc23c3c5db1eaa08143c351af8b1a3b2a72ece5d1e5146b63538a5a9d6b3ad46868bf5031a2c6a6e9ce991cea374a8d5c68b2353170428451a787261a3a8d2c35b133916e63bb877d0f5239842dc837ea347088423d4fc980d23f228cec1fd0475465e1cc8938a32342fc04e84530a2145d60578dca9f9301842544f19862e) (ReplayFast.packedGroup 6 0xb42018db516a23064155832d218a007c01181511bdd1dee30b8e408abb19142ae432382660744191475f8812180c296844109561d7c23f401380261dea2cec0130b39418e00991b29b93004c6e4477f80261dfa80ac013233d3f2e00990b687ff004c1ff449f8026127a73dc0131cf5375e0098dd69f67004c7d94e39802638e2222c013088937f60098dfc9be3004c6f84029802600a2036c01300d93ea629c88e89f3f18242724f898a2a21c27c0c51b0a2e29027a0c05303e93cc61108dbe9def04847a082f89ddb0ad413d827902c13b963079144810f021c22a4e118c8a38426dfce251b7e45ea771c54f0c920c443d34e63802610d47314edb82420402704c14b1c113a962ff8ea4815b03040564e7f8a5a39fa1b8c67706e1185601786149d7f181c7d44bf18c063bb2227c0cd17e10fbe20d83ee8113113c044423f847e418a41ec5fb10793aae28e8cdc87eb02ec1fa462b839618aa754c67d21753a9e33e91169d4b17547e54e9f8cee3cc274bc4ab1dc939f61e69170801f048c007434b865a0d2a1d0c3a1074a0e8c48b4a75833a2dfa44dc2411dc64802446c1a9034a2e02424c64d1bc91d362c98e9e8d5b004c3a64225807e1ab4112484580be226c550851714e9017e02f851b0a2a22321d0c3a110c51f7642287dd0a32212272ac0dd1f01344e8258f9309752fc624480b2975b121431247a3a12a0264154903e8e0f09ac17887a30e0e444a577c65b0cba2b366f58415085612e2537c06500c616a2475c5fd0812161c43fc5710f1f1e3c23f483ba3760adc25e4835815e186c1eb8ef6905f14e429f88ea905304a40f64823887a17f423f481f80fe369a403c0d720ed201616082bf1a751ffe5d68ba5057a2f0a149c5d504d60bc414947af804200940b446b787520cc22b6c0cd1f3d15a605f80c315b10d4628f816886470d441918f8880bb05b402e428180f2438c7cc41ef8246040a056c16d03de4052044c281015a0222164c5e30b2a159a02fc87f0a3229ba02ec02b01823952009c56d1076004c32586571d49016e57781a3159900e6135839922261adc74c401380262fc4325882e8027004c41492030d4e20d201bc3970f5e0b2439e86211d4d00d60d481bb1869004e402856d002620ea00bc4ab0a05004e02e805b1d560dd40098035103d004e417801300ba017c2a986530b4d004e01b881f00261ffc00b805d0ca6195c11a8823100e0d6c6894037806e00e42b44d138442344a1d8c68b0be60ec2164c26f05912fc62b6883a9017088471245bd8cf616f22edc5db1d7d15b640588350ada0bac414456d901620d4352856d105d202e75591b486f3146c1bc47e587861eba3ebc3110065004e75580128e6f12ac384456d8a4e1cda2b4c5e30ad1004e009882f0d4220d4175882f10521a940094059807a3b6a01ac0370072178c2b640338a9e39f2009c83b00263e9c3f2401597e22c5c0b98c968027482c33f819900b6016401a8015002600e40fa87d71d1e1eec417880b02c2051c1ce8033076e3a5c3538828806700d40198ea8a41720d4901c5272405482631f8edd8bba3b72903c1b7035e310a902cb9d03662dc2901c035007213027b6cc951eda30ea7f6cfed09fd44ee5f9913b193144c65718bed02da2f7a75fc54f0f2a1c1475f46f7808e010c2e485c505d9109e37b81ec87e3109c1f8457b816a008400f8081010615ec8988410a04b054c5604429819a10a424490250821480615f82f2a3ff266c350899888170c5c1c043ef87de102a8fed133020147ee20f8e52a073032c81c46bf883a1afa37bc6f705e547e6310866714ad47de3328a568e2f090414782bf0e2d47d603882f6a3e7035c0fa51f18e061b428f7c0cf20ed299e09184cb0d7d29968f78a670a3229928f7c5170a362a027aec1311eb9138606f84e0a3db037c08151eb85820bda103c28d040d47a606b91d0a3cf188452c503985ae40e28f2c0cf23c704f489151e1827a434a111c243067e088a8efc043008e0bb28eecd2d076d476e0649076a27b0e141da48fb8ba2175c555485ba27a23ec42d51d9887e286a8ebc06900d60dca8e6d1cd14b547560468a5e9ce327947388a608fef125c3fb51d393ca0ef44dd507b888241ea8e8c13103e92a162fc85fd1509473e03280630b4947364b182f11271472e06481f49dd713ac77551c98b86171c31751c794c2296c3538a5ea38b10dc2d44da18d4236828e1c28502ae43028dec43f0882282a857c0d5187d1dee21a877a8e1f42bc3e547078e0e1c3a8dbc95705e224b289fd13f071508c60138231082146d6350882e8b1f17bc2c785668b3b16742cf806ca36705940b0801f216d46b6490809110cd414e2df90528887185c22184909b9342d46e4850a86e3177c1b851a59cde45de0508480a2c7277c4f186a713c107161e681c4a2af026404f85e9207d04460708110a26f35dc5a5818b18291c4672d871105953c461cc8f10a25f087c8b150f59d123892164c605059143262ef83a50d0d42e629d80ff19053cbe1df8f2e9cff11040478e7f090542be718874aa15705fc59f45d9833a2f121c0c52f095616cc2ec83810f9616d434d50a7895643d270dc5e51c35424629e869aa0fb160472c507b8a6a1402839c54f22ad36ee31b86310c7236ea82bc5dd0a2a44ba74ac39b0bbe09b439f87c30a32)))) (q (q (ReplayFast.packedGroup 6 0xec5b94047808e095403646d380762dfa128c4ab1e99088e128873283ef07dc11141e9a04641840d481a516dd04966fc908707c903ce12d8261065d03be016812501e61b4c36b86d915e603040f490f1165603bc62f8d2518b12cae6af8d251aa92bce5798b2f1656133481f40bd817a2e4405d8b0e975f068c0d38bae986b22dc1e088d495a7096c130833493032e4461a81bd19c102f606080bd15a525e64ee89d51cb2275a4b9c96b12e625e44558bf1130142ae30e90aaa18b16fc86650bb9006194c2d450b99d8e1a9c85bc93505e2257a855d1c71b421a9452e480190020bc43fd50918cae3c9280bc0bf01862b3a7cec0dd020907a609281e901e5299e01e8a669a8724bc17889589a5306ac0d18c8c9a4b01048fd4d1b81ca0452399c4250e652d9615e82c116c9345e0eb830a992f1fe44b14b178f5a1b547ce4615825a1852127cb1702f2325a122c2451a7e091c68d42458492093468b42419a52091412782411a6109166948d25048a350a694c24304a209346944d19863a0c8468c4d7585aa0954119472f84920cf46ba872d0e5e1b6437c90170201415682a835e9e673ccc014489f90ae024444f47b19d3a06143d84401880200a25cacb95192606bc61c508d82ea05e456e4e9d9d3a44c2830cc2b192a068c5c45023a04606d40cf81b116e1408e7b6819d03362dea004c2bf00112e068239023033606845c05047a08e408c9025047970a308c0de8c9aa08b074c7bc45bb844214ec20485ba9dcf12ac773808e9cb7278c3cf89b88e4f0eb429447118a9a1ab609e80d70d5913fe255853109fd19b613a85ef0b9513b627684be8b77028c3058e5b0e221c9c2dd866ca07b048c26584e68ac3010c009448d918e235429788c885330a64153848c8437158410d903ca01f4104089421388da034c217813720964254807806d0042084c44c4ff5807a068c7fa50418cba0442316c0d90c5a10dc254503f81ba4102811c19d240d40168468db321213ed60a583808ea714f43a9490fa0fe1e5a486c90d121d3dbe0128898918303f4758819b03462e2a42dc85b11813d860b8816b183d17e62a885f9123d3c861108706937b149c27a84b8924b0ef41e189bc921f243c4924e859d0a2d6c575817716153a167428cd1031a2f92742c17302f6307a22fc75508bd33be023825900d925a62ff85fd0bf225a25f7c18b030a2fd258ac49d093201b24bfc5c10b7e3a12440c52f0a662202407c80f162a33bc0c58bee901f25fc0c0880e9d4f153c48f4e33879221825a9cb47182605fc67a4b1f899207ba48fc39916a524662e185bf23bd243e48783c912312436486891e806300c4017802b163d381e81182329b9f052c3a54db7a08a411c0b44d9d9862068c5c64d1d8c0e1a6a5a9c26d0bc216f25a7c2db1d86172a48fc91f077a2452486c3c3078224323c1c3110f052cde3eb877695cb170c1c646ed87561bb218fcd1d1ac20c7c607497fa156303a416c5271b9d207613783c306f9206620488159f8a1de20a9c153071520460718162901f2fbc0c28ae49013062c588480384be099419a47a58d720f742e48e39045a42722c6c58d22bd1c668d084bc851718042fd897e80030a2c000400b817e1c6438a86fb0d961e9400580a4800302fc12382c105e6000480247fd84c20974157429d81a60a74355d03f20c1173e01580c31ca5155e01e902b083a1aaa0f7c12309ce3a2c0f745539e02255c2a985570a5625422abc5570d4e25822abc959087e155c27589550d4a258c3fe865312a6256c29688ea8aaf16242e786410aad1ff64ac85890c3a19042a786610c2e195c32986550d3e251c4ad85a112aa17e435389610a56254421f87fd095619ec2938e191b3a17cc298891111420f6c4a483171f691ff628b88608aaf149c21f84b907f2218428b85568ff338cc4a383c1129111a62e085c508d240fc70347e3942a0bc44a847898ef21df4306ce611d4d0026120860d0d9a0294004800b23f91e161ed8f208eb30d14269475787863dba386c43f0a2e13f2375c25b0661175e0a58f108abb180434d455b8752175a230c67b22110a5e07d802304310656015803116a62cdc3358b4e82a3156c4168819005600bc01687d50a32157440e875702a2203c2ee84610eb21d54375870d0f82065477d81450292052c40187e3101243e456087f90ffa09ac14b41518faa157440e87570a320542230c5dd08c11d5e3ea839307460e741d2880310121fe42ebc2171b6e09e42f790e121f1157628c85d70aba1e143c487730eae1184407864f102a023c24a88108abb00bc01885d70ab9054629281509c17165479d482186d237d240cc821103120e606984a89043208441684f50a3a12e46e68e0b0c9e156c40a881108121f5432588390a72147c4078d958a363652798c07902c135e621784a890771474419c4f5107637420a8c0310bda100c0a88d78904f0f6c722455b904220cc2ad90010ff1156e295802b00620bac413880f0baa149c77c881d0ab61e243ab8f31102237343ea8f6110313f1e2f08f608ab7173c2ad4f31805600c421e85d308b939060f881f300d937be20490b8850301841404343895614e4204867722f636fc6e187cd0d021d9479b834309a5160e1e48f3088c300ac018843f0a2a11822adc02f0062160c2ad4c199f8e36aa0a8c02b0062) (q (ReplayFast.packedGroup 6 0x154c449884b0ac730cc62245538ac63552218c7bb016210c40108ef90d2d03be21a82c50c2e194c6d386572092187427a85450a96004c2608deb09221b142e090430d16154c2d482592112354407380ef07c9154e30b84910b821b1432b90490ca6159c6f28d5107ca1a2c21880ef870a03ba218cbdb210d0b1630e84f50a8a10d42a5801309ba12a4066861d0ca629bc21882c50ca646847809086891f1a7c32b838507c90b165718b5f15be0b1462c87bb02ca3c041db42c5858a3c046af86e51e76171489e869e858b0594162914888632f6c28591a0876734942a990b680271514009868f09ea152c077cae3210d004e2a2843120920f6c27a86530c3a130438c8deb0026123c2e0868b01de383c67090bb076503be2188653098237ac009848f0b821a2c38c904320920f6c1d88f3b22e5004e30e84f50862194c2608deb0e3241242a583db0c2e0ec485d8013008a04d41f081db162a009424884050b8208542b340138c3a1c6482483db076242ec18c83930cae3e9c32981dd008613dc009823d15a62f6c8438ef9075e21844498d2519c603bc60140659f4e194c789917322aa1a7c03290c48863151421884c098030774258c4f3019a12a2218c54b086212c460090fd19563c0477c83ab1ed932ae32b8cab086213d4329861d09520334028900714de3f8c1db908d1e763db287ec4b121fa1a2c2df869f07b60ec287ec54b180212c432b8cab1f4e0ec489e8fe3019a4552600c4b10862152c7d39017076243f477c8405004200948428c00a1fb13d480b84310ca618741db84a9019a29bc6008f3b21e7009420243b187620ed280bc3db1eb33d6434f4f4d95c61f6a5edcbdb0c423d325d7c1d91b3526065d78980817b405c05e4baf975e43cc62e4b5f9d6a2d7c88381a720c12d7e87e81ab034e060c5af50fda1f6063487e4fb9a22e05b40b58ae096e72dcc8864cf799ee421a35bc55b1f721ada89ac399073a24da844c4390b524224670805504b235560ff8d548b770f1c2dd5069887216a412f906895b7063c66d817719251ece3d988c102e2061c56d5017818a405a581c18d031e2c0a895c17302ee05d45a251098bea0ad22acc5bf0ab10a8e151912a91af235c28d88d70a2e23e2871c2d71bed421e42988789d6323748438cf29d47027c3d84e9d91ce2c3635388e494eb29d4586818719a529d60b6817116b9214e353887a909b2134428884f0ebe214a1d9cd4f0765230674e913a900b3a8c4608a751d611ffe40287ff22c2352a746c391076d34a6668819b1911336e0c1818902e22f7a63ecdb902c92f3662081bb173529b65368bcd0312467a5e6cb0f0322337a536cd4719b6061c59347c594da1f125c1cd29179a2e0a610d0b51c59002609080089803077489a81e091bb23748848b4502da32e25f4c17d03222bf246ec16f0312438a46bc8dd0a32235a5f3ce8d184205fc5ae4a6d908a146428d858714d92b7e5f48c01030e060c56f4aed95da2f9c0bf8b0c91ff31f447f51b3850a02d2727ce4f16d93006596817f1801440e8818c28a34321d4438886d0ebe21ba799cfe502a63cca8cfc185165945ce1c283b6a2e321741788860a2c30b1c6935149a262234264ec175193131166228d11036632728a2c0e122e544d609a83e0a2631a9c4694009867e0022169c2d306192f360d38bcca11b45348468335076942368a68dc9041a0ed2751c8c1185d32ae09a8d1a96e72dcc0d3819b19550a9e1538ea29d3b1ecc5f1816d15d11ec63d88e9d211a45245ec5117960205fc5ee510f916e0e744694aed82d605b45765109830e05c458145ef8bde4332878cdeb098143be43c886306b62192871c1851611421e58c81791931418657c817f17ad40fe6208cf903623262402c8050ffd37e61ca83a313c52fa666f8df917d1408e19682b29b0f00640b04cf7989a2d2667b8d87169206245ae4d87830a061c6c34cf7963a33dc0c88d0ea033038432b8114a00f195c8774f2d8b823cb27aac5bf22c12b8e57190071eaa2b740c88bf295c72b8c0c2818103122ba2571d10f0306061c5714f55831e3d5458c500796263d545f64fe387b6078a449c61d11253d367a6889597ee2c740b98c9c9127224c44a42ad8856105214dc29b055913ee82388fd09f53db63d7840489f72c746878b9f1a2213ec64e4f4d8f663084746c183030e2bb2727c17f03062b626fcc18d161d36be0c68b1c9aaf355c49a495984c6431a2a9c55312b135861e28e8c9abf147c85a86969aaf246c30f8920950b17ec5424d559fc600a26a8c61905cd34ae6308d61068a34aa6a7c5c12269349667e82f1126933f6178891b1262374c4904ab387ee00a2553ceb7144d1f163e28ab3154d338621c8e4e98d3047c0948c68989b313480c8a4898fb34a45e681ad034e31f266ac23d0472090262cc8a105e22272619cc33033606846464c339866069c66a403792a228644d689d3131600dc50948ff973e338462248fd98b223fc2c388fc99c306ec67e455598fe322c2aa8c46984b0cf41a28d2e83d307a46124c598b1236ba626c589200d1b5e01e86d696df06ac5b745eb8b52168412f85ea8e6700f43994c259eda408c5c281bb18452dce61281a118b92cae0cd81a5034e330a579cc670342309a211c4231aa2106c6ab44238846107c6a74733808200fc62646d7807e) (ReplayFast.packedGroup 6 0x4941f283b105ba0ca41968266824b1eec1d58ff90161026e2a580130892019482484b31b7200dc02e868f1e2e187432586531df21684295813b0c2e1a2c2e085f30136158c2488413004a03ec1d5884b116e230c46688c90bf2227204dc8fd0c422dca02ec0370a96019400984b50cae185c824864b0892194c30e805d0e4e1a5c4498fe90ad6096c38d405d806e152c0328013096636e425a86170c961124329861d00ba10e48348a6f0b42026c22185ef0482421c7588f8102490906325861d076e1eec8a490b916e5017601b854b00ca004c2598db9096a185c824864b089204ec3298435092a1274221809b00ba09042b2856b12fe2c5410a83b915bd090630e85f708621c6204dc81f1021017625a8fe9055900de2a58065002612cc6dc84b50c2e412432584490ca618747d383db006e1c9c1838fa5092a3fa48008241209a121c1538cf6806f019482483db1f4e152c00984b31b7212d432b86170c961124329861d00ba10e48348a6f19c2168433985eb0bde026c1dd8241076e076484383311d623e0401b405d80ca41241ed8fa70a96004c2598db9096a195c30b864b089204ec3298435092a09040ec84890ac208f482682c51df21a3c80083930766108c6268ce318be32b402e8b30858b421c092898107620edc7898c4d14ea343c6818459163909066d381dd01c605a2092ca190d4e285a032c013024a112403280d10a960904162861d0ca613d43938ecb0a561d3c44942c5858a0192120c8d70482123a224c657228904962a58013096612d430e865309ea0194393813b203204942ac869f0cae1124765851f0a563aec1568dfb1e2e3abc198825b093d112625984b5024a13cc09d80d9008e3e9c183830d0bea015412d844908ee038c0ee448f9f4e454a14bc0e31eed0196258806509ea004c30e865320d2123c14b874f02262132258c0650c3a10d441c448f80ca0a5c8f78012852f01940098fa70cae40348a2854b01a607747f1824180f2038c1a88f9881df361c83140658026019427a86530c3a03bc834854b094614ac08982411daa1c62120cecb0a56194c15640ef8026019408984b309ea194c26e861d0a9609040778ef90d1e1a2c78085bf0d3e3c5c25884fb189a30cc5c14241887229bc25440ef81de16fc00984b30b82142434f854b00ca044c25a84f50276194c26e843504820ab478b89728483187425480630ca617bc2b58297065a2b7a077c54b0026019408984b3096a13d409d865309ba18742b38565086a12c4254806300a20ab40718dfb20c6195c3dd8239210e194c08982ad01c6418c3dd848f01de3c5c776824081df313447f80ee891f14247e585c52162123c12042ad989a158c8a44065898216fc34f8fa7002612cc27a86530c3a1e8c0e6806520d217c476585f522e6421c120cb4914da42dc2c48d4280cb195c7d38653098216fc34f83db0f46004c25985c10a120734156813b1bf612d427a84dd0c3a10d42548a6f200e019477c868f0be60e4c362824123411b1677c86c507663572362cef91899090662683b319c6061c59840658b7e1a7c0ec81cd07b62b7c32b8fa70ca6038c0b4801f047609048a2861d065a019401887c5108a1b1442947c5989a343c6ae8d971796322c6c88c6908363fd2362c84514ca1f1436286a7030e2a9c5ab47a3898216fc34f83db002612cc27a86530c3a1e8c83485f10bea152c1db8adfa10e26065a4862114d925ce6268b4923411e8e0098657228a18742a58c008983004c25984b50c3a194c27a85670aca1a2c3d1897307b607342608cf692e7004c25984b50c3a195c8a28fa70a9611240f1447788ee17240ff84448f47004c2598657228a3e9c25a861d0a9611240ee4567887243342d044c18026194c15684c08893033425880b5089211da260c4b30d1612d430e83b5076e03dc19682b31a9e09ec13b84771566015c04bc0510951004e2a280970026195c26f905f0981025e009856708e2025a393c4391c1d159e0098981012f004c04b80d10ace0b1204dcf731b4e026a2b3c6170f45119676782cf20f1025e2a280131302025c30b84350026034c4b9865308873d2c2324097886a004c27a8adf01a6025c4b986530c3a1d3c25490690acd025e2a2865321e2004c06989730ca610d404b86171e96110c232cda70131025e21a801309ea034c4b984dd0c3a12a42328bdb173e025c393914897b7194c7e78b82973f14240b24b83918a2324466875f118d2b7e00980cf027e07d44b9c01312e614944c0c46d0981235e7d383db11ae3f8a3eec7dd0d4e20da4b9c013209a004c2a580d31f32077246bd0492019224e8a48c4d0aa5213629587198ace4522009c54b0c3a13d4329801320d214ac76585250ca6421c6268be71a1e36bc5fb46c59a222e7c23e8d068acf260431085539706446a077c84d11ae1ffc4b986a71159004e30e801301de154c27a854b2092185c32b86970ca610d42a284c109ee37ac2b34697a0720b5c7c583e5206e3da22b3c6532102185c24885c12086159c12d8b150e36432c7a6455fa1c63b3c6fb455381de0b1630e812589e6305a077c013212213d42a2854b00260b1407790490c2e127421886530c3a1304092855f0b4110c65a78dac824b121c24e81251de61eec63e41258982010c32b90490ca62f6c073843107ca049416d82dd0112))) (q (q (ReplayFast.packedGroup 6 0x180c2968441102a2f9a172c2e514c22fbc1728a5b238e17445428677170628a452a85510812290c28c852d0dfe2e0483f87789707147427a851f1ba212e4411c1f31af1105e6bf8d7d099231b2107c20f04f90b9620b8a5917de105c41190aa819708b417280cb05d9208e4f18a85104629ec5fb8aa7144e2e0c5204823944e14e452984090ca239dc8bd87cf0ec2208c60ac51f143120be32889b8882f105c6d047598eb2389220bcbf517de0e7420b86510d4628f428c882f02cd105e351851d0dca147c20b8a230a72293c50a84091b2930063518a3097df2fbc32691c697df2fbc3268bfba15629625fbca2717ce29025fac6a313bd2fce4ea86ff13b12fbe3268da08b1f085c2c74bed8d4628f25f3c52d16c90de62ee837897cb05148dd4b6b8956052c2968b6b16c92f6e2558519029616da5ecc4ab029614b42dc8b64979f01846bc4bcd9ab635642638d5297970bec7379193214a41346f28d4e975714b422085051d1246225cfc519172312ac29684091cd23b9c3bc87910cca39625c1c441102916de32383a30d0e3a7c3dc85b722412e062208e23011d2ab63238edc8e730f5c7ed4445a04a0f5c5568fe50dee1112228c45308a21bdc01442c98592165439c4b79881215aa5bace751c492dbe28b816696d70c4c32185b98cfa16e25b2c14b214d2d5e255918096a70ec43474b23843e3892545cfb91515115601385e3041e172c6da8454963b36ec69e4b1b84fe3fda575c22f0cbd224e449917a95172fac5888173192106060c08b52912736cc40e418197de2c6c0c08aea85070a0c0ff40cb80fe032c0ea8a8b016911de449817f08ed2c4e28f8f99013201f42884b03977a359c6398d491a72002605f800895fb32d46078173167d2bc62e085c5088e439a56bcc93036630e2484c90915ae33ea4acc4c9098e30f238bcadb192a06fc611466d80e21c5a2c2cc4d148e161452b43758ffa0abc19583748c5318a44ac45978cda09d47f8406d8b32165c03640e79f5e0a14073802895bf01d40da91ea92132b5c4844add889e008420745d99a922ef415f8d38833f2b740cf85d895bb330c0d48b8c95af2b5c5958c31035a30aa56dc1b3037230ea56bc19f033631ea0cec19d03362de2568c33d1db50ff61fe802883472f1463d81a319f52ade3e5917a95170b541ac40ef81c603ba441c883179a452a111c223191529fe589817b192529d60918a7494db034c536909494eb04b461b4a6d9e0a11ca484cc9b0362310a45dc8bb121129966eb86749413034c7cc4909936a3cd448448bb936a0f041e588ba844704b41114a038b860b9a4e8c15b1ca1273e08986c48f930dac3e443a1874221ec49b839f13350e6e1cd913512420e944f1439b90ce21741cd887a86d3167c1b4867490432084770427784ee00a23bac77522f9102e73b840b137127365ce81bb188526062f48e3a92e7295c501861f139924fe8308c40924b221c25982ac91ff277c0a58a3c91fb295c4da835b132d235e7278b9a918347544ec89b302b228fa44dcc15198205cc5a54887910e2fd458d8173193511de23b82bd05822b4223bc47715ad224e5b28bfb057e2daa445c967124a27a2443c88717ca05b4575488782fe05ac58542e38c260b8c3174881910240fa441c883034a068c5e1488398f206a45bf4881910206940cd8cc0910330bc0cf8c7890ff21fc66f80c3163121fe06280c11659214e4d7835b1319213655b8a090c3e2742422c93f140a424c4e7430386020ee20f4c1e90fcd0bfe17e82ff00d90c06180830300d920be1e089b49023078c1c281dc8f930da403647c593be0f0c4ae47b3858247d23d1c01f21850b6613785bc859f0b3c16c85ca8acf441c2b38c8903462f220dbc1b7172d1d3e2888da908a602d2393c7f923a6325a339c673208e36740d38b6e8e3311e47d446c5a20a442a22cc66108b11a5e79182a685a709541694673828a2e022fcc67b228d17de20e903c823b14cc41740f1823a03c22f8c11d1f39086e12f821a881b112c20641f98bc207e2001c123000517be01f889a8bd709948e245898c263d122b5c60310fd00d65d5803516ea06945c84567834e06ac5bf429fa0620a7c816456590f21a9443e4559983633240b98b5489f7135c0f144c195e206345e744b1959e06345b1447d88fa3622247c33d0676314223bc2bf1645116635291d48893112444088830a722222224c88b112214b444344439516110c299852f14f1110e53f8539151d10d632d9144855b0ab421a8171030e2c2a21acc9b02f62c6a211c87d10e214bc43744138826108c21a8bf302de2f8a21accdb02fa2f62211c41315b6060464e441388262fb466d8c1088272b6c679816b19710ece00582f2858b0b141d98c9b02ee2fd21d9cf6103062f92162ccd1183e05ac68642ad96b633440b68d0c854f3ef4198424191821ecc1208afd031a2f62120c17b02ee2b720fecb6d15b205cc5c5412582ee2c0a04dc01f03fa1f22032c0651a5206840d38c2e80cb326462081b31a1901760668ef280b7051c0a489fa806f061c02d4013806e152c0328013096636e432b86172092192c22486530c3a017477c868f0d1614ac2d08f170be6425404d869709f631346198a751095026e032801309660174345897f0276192c58a849d0c3a194c77c85a10d1e00dc32b90490136) (ReplayFast.packedGroup 6 0x1e7a0acce450776194c32b8fa70c9605644eb84a1073a28744aa8379129a28320acce450776194c32b8fa70c9608b42698bd909560e740a58159088214b470485b11bb90566250815889a727641ce8a1f12ae26cc4228a3a845b194c32b8fa70c96147c11689d513ba180c2a88949101a269c4f089d3044218fc2ee851b087a38943c686af06e23f44343892113120e4c34b90b10a3a3722116c51f1c8a0eec32986571f4e192c116839d06f218fc26985510b5e26b44a8884584422dd474c45af873a177428d8d3d0d0e251c3dc83171b8a2f941bd44d392b6134c50943798cee26dc50b85dd17dd08b628f8159873a254c4d78a25141609bc18b863f06f1032e17280cb02b208b453085af13c520ce2048551095639a473f8b810ef20284134879116460bb22d7ca410b5e102e51a814b081516be52083dd146a052c53d8a270c0e11045b287790efa1d8473091a5126e44d4136837f0c72247c22dc4a1143108b6065822d0b5e27f44fb89ef0a321bfc3bc86b30eaa1f0c7388e11106627fc5038e9309420fe422d89e88b5f27644eb8519095614bc35089d50c0e110437f8dc30ef21acc1dd87610f86278430991a5076e0e6c70889db0c9a12842f18e9313ba274c8a18eff081246b45a0422d845a16bc4228a3723aa14641ce8a290dfe1acc3e18e951c2224e44a78a4c908b16bc1168a3707ba14641ce8a2908821bfc29687790d661d843e18e950ca2297c49c863f234a16ac34345af8b5e08b61ce88450a32052c4bd89c1143a08b44d849c1873a14640a5852f02ce1eac1dd83c10ef21acc3b08e95135e246c3038441234925ee28c83dd12f6287430384410a66373c3bc86b30ec23a548d2892a92f7052c28c839d0a5e1a843d587790d661d843e18e951c2225ac3038441234a194449a496b944a24a4510894f8b2a0c52422c0cb143e21145158313123a45ec3e58db10f9e1e444d9916b125a193418a907d147524761e089b2908b032c3288312872b1284507415982b2278c0ac82e5019629841ca8a7b146a289c5f386b30fa21d5c4b0439594f62a444bd87570f9638c45fb415985ca032c0ac83950c6a27f44fb89ef140e39c4419c63f236212844f4481d9c4a0b1c7a44395872a20744198a368a0718dc31c85b90a0520ce28c839d1452023c35987c31d2a384452f863f16d646c44ce91b9127120761ca85af8196290a1cac39d072a14640a588330a661a842d7881d12bd20ce4f6839d0a5e1a846e0896a872b032c189c6a1147d056617280cb02b20c4c4a789fd13ee27bc305852d08821bfc3bc87610c9a367c4ee431382b2275c0ac80cb13aa276425585191b8619443fc41598196056451b839d145219441ca8519029614b45f385af0d661f0c74a8e1112c6052c8ac8939149a0c4c705899c872b0e744e4897d1d321cf4326879110162a720acc0cb0ca2056450e8a2b0a660e746e0895482b30564419839512ad20ce1ce85190ff2059a1cac539073a37043ab87cb1b6208be74c89b2845b14cc18b83c11e4d05661ce8a1f1f1e254a065c22f13c608bc530822f146a08bc1ca88330196270473b917b0f9636c473b84a12376147437281451e2208b448e913502b22112116c5c90c260bec7608dc9045a076457582e6819712848dd851d01961b92291c9b90b06294a1cac22f13c608bc5308a35182a289c8dd86e50b8217244b081450a7210f422b875711261f3c1c98395226a148c870899b042e292a4e0c9c1151108be11788331387279431ac6a113c108be1178635094246ec28e86e51066032c4fa8a990c3e270a4fac9b102b228ca117ca010c6a12848dd851d0dca20cc06591d4845b464c1178bca819717240aa83dd08a2184c1ee80cb045a09f48c982ed0f360edc85f89f4940318d4419839d0a3a147c4b4853913f6146c3508d8510620edc1da8dc9216242f457549fb8d42285a4fac1cb15c518d631a8833146e1a8451949ed8d4229e231ac63510661da231ac833138a0e748dd86e5028a10ec44991d50cb627b452a85dd073a154431a900a93db147c8dd8145073a286c449c3c31125271651489698d4228924a6c63f09a520ce28e84f50a3e42d425e84b910663f0c44c46358c6a34f23b4c9630d831a844af44d3873a146c58e42e585ca2714360896913ea27b450089fb0bfa12ac296844117e625341f186530c962774502840923121e343c98e311cca1da4282848309a6051405080fd03c92fce220852d140217f4329865713ba26ac204878f84421e3c7124b839cca11fa4b4c6c10ca628d45208a53102a289a360c9e3146a29647d386530cae25a428f867d14a6289c4b089b91432154413782210ba610f43608e2b1c49271617289c51706275c7d386530cae28c41ce85d1145628bc50e89551362052c220831720152e0e5c189cb94621a9c51949c585ca27144e58fa70cae2fca60bc519150b2a140474bf38ca62f664ee89a713aa25245f98a85844243d24e5cb8322c52716172839d0c962a1432b89c514ae288c31f89b5062e2f6451e49c58cae3e9c35386530ba20e7433b8bef138a26fc40a89ca950b0b943258a850ca63e9c52b863f149e288c4ae85510a3e34f450a4a858c960e743298a851f4e174433b86a717df28944af8a5104de0ef48d18e98950b195c35389b685cb0b9451b82e5146a0b9460048158812)) (q (ReplayFast.packedGroup 6 0x274c4a48cfd0cf610fc1358e3485cb000c4f2800313ae017c0aa8003200214ac4e989210122113429389d90a5e145c1724217957a388a01cc6a513cd000e0aa805f00063c047d3852b007240041758a2b125625545068a3107320bc41bc40398c2e14ac34f83bb0ca63e9c32b864b20020bac01c814b042e0e6449989351222246c7748930842f052c10b83dd16ae1df473085d71e52246a1eeca15135a25446e98a12842f24d450b827d14ad00e63298fa70cae192c78082171366255c51d8a3f05d6374c51e400380be0bac0018039146d0de613691130e0a1dcc6e28da28073000c02f8155007240042958a5b1272286c13ec5d516ae145c21f80910ea1000e02f82eb00be055401c8003200214ac13e80390a5e40043528a151266149c28b809105cb42545ad427d829628c4506892b0bf6145c117c43f123e0e64065400380be055401c90010006295c51985fb029613e42958a17045e24d421f87888007017c0aa80392002052c27c81990a5609f42938e191d7213d4225882d0b8225fc24e8651097207c47be849907e2226458a87c9097a414c8ba87af047a19d48a281d30c521fe465e8c2b04b21ccc5828cbf194e1074061800284fb052c27c852f0a56149c70c8eb909ea20b42e0865109720fc444c905322ea1ebc0e987f9198500e601c8dcd05d628f210bc3991259083e1788954807300e42268a2a8073113401c8a3f0d4a290a01cc52b1c3217cc84a897f0b823ae4293844d09ea112c416849d0ca212e424c83f111321f2482991750f5e19d431481d3236e2f34107891d121a222c4e4803912f9083e594817b194d055602f8155042e3e9c329865713ba083c17282eb13d627c44a589a90c061024220852d0f1d083e30e80130a4e083a10bc15500be0bac4ef805f02aa275413e82e50a5638642f989e50a661a9410b42958baa0bc4135829485cb38642e086e513b109f6175852709ea083e295820e842f27cc4f387371245055602f81550ca63e9c78085271c320bac800852b206a16fc2e683930d3e0eec10780131c1a28f40a5821706fa1cf439f85f90d662f9c54a421784da09bc489420f8972208c2a6415580be0b9429382eb06f209f45438a9708963fbc10b8973127a196c55885510812180c0aa8a9f08822f9c48f87790d6629cc3c886c30ae23efc55541558a4e3fbc17591850dca0554107427d85d6149c2258fef0a5638642e086e51446181c4999183147a3a9c50a420f8b8a17241ee820f1c0209f21bcc05f0a4e110c2258fef232e085c70c85c10dca28a42fe837908a1085e17585270a563be410b868e88a317f45518a991282052c220878917cd09f61ee827d08a1110e02f82eb0a4e3c042698fef0a563ae481a86a5042e28fc50b893508861c242558a32842f13d410b45038d4a28ca269c05f0897149c5a9420f87ba083c228440b8d4a28fa1c0c6a514490b96295852705d60b942058f010702296a205c39307323e8449943818f8a0e044b8896516de25da1c0ca23146223fc44942e58a560b921bcca29146e290c1c0814b08822f9c7f787790efa183449c42e58a4e0b9478091a706f2297c205896f12ea259c4be84ab0a5a2dac38489451fde2452205c83d04de286c2e98eb9148629342a785bc870328dc5218b6b13390de641e837886ff1a944af43798d4a400475c8a49126a285c7538a3e85cb0bac29384f51df22d4c3478217897212f419486750c9a10cc8e784a8819718c4281405f80be278c10b8fa700be032c10b86571b9a125417242e982f632d2172d19b146a25845208a1916ae1d0472d42698de220a210bc0cb00be085a116c1e31a36078210bcdcd045a02bc30d821704d20f7432d82e503e607c424c85490a960de42e482e9008e4272134c84d081609a210bc22d092a13d4326821703e215241bc85c1089620dc2a484f5162a12e444c859b204219d21bcd1751cce1ae210bc22d0c9a186c0578dcd0932369c10b804500363a0210bc22d09ea1934328837f092a1274057861b0932369c04c8dcd042e29841bc8a40842f112c24c849d09ea125405781dd228a12fc3d88899076e0ed410b87c906690de673b844b0b92170430d86a922ce038c25f88991c6e461c1bc87c906660cd415083b686f3052c1bc437f815e37348ba86b91bd61ebc0ee9145097d0b961ee80af219e078417281e286f3261c1c08a3484d309a4550422d892a08b2134c9c7154908b66e6919b14c228d44b08a4114320f0c28b8f9e80bf032c116849b00be192c8b1405f8cae192c6e684951f4e017a117ca1716ae28fa02fc9cb00be18fc1ce82690bba146c34387b90ee637145ab822f12ad09a63538a1480bf295c02f85d1073a19dc50b895f136e28fc5ab826f0bfe0ef421f87791b761e02116c0cb093615cc52d857313ca15cc7388379019617446e691c7137628dc5218317029612ac5ed899d045a258c24a8a1b23021de43be86b30b721e447308e950c8a0dfc7948939149a09a42da83bb1e76163c84e858109a62952116cdcd148614642e8826f0bfe0ef46dd822c8aeb1d048c0457386f2032c3518bf51b9a26d418b83c1147a3ed451844d3843e15ca1bcc6511b42471a172c7af01ca1e92116c5bd02b3125450d40cb85ca032c7d386570ca605644f18a3512c2289c4dc8aa714a6182c11085750f1a38c46d88bf717ca) (ReplayFast.packedGroup 6 0x110429686ff0ef20e5452840ab8a32267c2db89be80f70f6c8a6864b1c8a017e51e86a7147d00ce03d8a6100f628d40fc800300be01ec01980ab07ae43dc27c8a7b0956116c3848936815728d4560814509f229ec2558a270882181c1448504806701ec02f84f914f6000c0fc8033146a0f5c27c82950a2e02ac1dc8445143102ae28984a123260c5473790a51086096405583f31cf613dc25c429587ae289c2208607011e1de43b091a508a900ce03d8a3500f6017c00181f9052a145c27c8a7b144e28645fd8441095619ec4cd83dd149600cc28283ff828a2b0214ac05f00f60a521cac409121d0a5627c8a7b144e1104303808f05131de45fd87610c9a3adc23f41f980f6017c001828914c207e41ca8295146907e627c8a7b03f228d44b085170956289c1ff896d1432296449b826b17f6110433d86510592148c8be8f030f9e41cc52543ff888243dc87c83bb028a1dd20fcc1f914690a4e3288bfa851301ec530807b146a01ec02f828905260e5628b845a8527017c255807b09f229ec513808f1b861de44b087910ec20a4a14aca2712c2023c3bc87910ec212ac6e184f914f60a4e164865b14a63adc40e428980be01ec4b684f914f6000c1ca8293144e1104763830714b212ac1d08961077219ec5628289126e1de4752817b0a090a4e27c8a7b144e2fec13c8517095619ec4cd8a1907ba292c14980338eee00cc188882e852725842208517095619ec282814521820a4c1648ab68527148c4cd8a1913723c0c221428987721c2c4b083a1126e0a541498ac505110e5602f807b03f3289c0fc8bfa859325841e489b883f312ac6e18961079220ba03dc05f000601ec22581f9146e2b040ab90dd07260f5c87b851909f228a437f87790d661d543e18e110592184c1ff89390bbe4324226863f155e2ad42f1858d235e0e521ffc61307ae13e41ff892f0bbe19342268aa887ff178c7498e4b09420fca164d1c721ba0e4c28c8e1107ae43dc28c8939149a296c7098a1b09ea134a0fcc0031582051486e83930a3207e450e86a10e96300451986b30f86384427a82c9145907e60018ac102ae051486e839307ae43dc812827f0a3213e429786a10f561de435987550e161f0c70884010882181c241861308a20ffc49a8a4914a207e42508a1687ff193452288250bc6165474983ff1c95120e0018ac10a3243741c981450f561acc3e18e110ef21d543518da1148e13d424184d38a4a3eda241c00307ae43dc4998a150122415a200c813144a163c510861308010ffe1ff83f28897000c03d83d708aa000c02f807b089628dc1eb85191452110429686ff0ef21acc3b087c30906471c8d29193062a16ac3018efb0aee2692241c6ff0d661f0c3bc87610a5a110428c8483234a0c542d586030b223bec4d244838dfe1acc3e18519133a3bec2e88a5a8897000c03d83d700be112c22ac3b91dbd112e00183d708961104303853308aa263c60084a1234a28343ae86af1fa11156299860708820f5c28c86ff0ef21acc35187610f8646946d0899707463f447088a1507ba291a225ca1d050e14bc350858f094225ac4c68a0b0c8a0e8c70a407b80be000c269844b08aa28dc4b18a290dfe1acc3e1852d00f624e222ac003145243dc1e98a3712c6475437f87790f2226ec405864d14a9112e28c844b143a14cc22a89551256120c03dc4410a3219ec2ef90c900f618cc3bc8e68890714cc220867b0f821ee43b984fd0c6e15cc4954455a1ee43e41dd81450e961acc3e8917c8897146433d84ab0a5e1a8422584410dfe370c3bc87770d660eec3b287c321ee11544af8483126911563c886510ae2251c326845512b515c61e484831235112e29785190cf6254c4b4858f0c12112c49483a50bbe09ac2b890c91c2218c45108fc1141646f474d45718c121ee46d2869b079219444d7444ba1ee43e41dd81450895134e02f84d30ae228dc4ce8a290c8e0e8c8d891c08ae3017c2698a37133a14641d1864714521bfc8d886b30f863bec8e385d111f60f7453944d380be166c2698a1d131e25542b884a1141915c629986a114663f443dc8da50ca226c41e48d1c89a71464255852f0d4216b437f8dc30ef21d843c884d312860f244c2865b0ae22652269c6ff0d661f0c25585190cf6134c7e883110942285c32889ac8b5b263429783a30c8e38542508a0a8b37017c60085190956163c6e186a31b4225741e486511369163e3518a228ae7177c6f6457188122072269c7c30c8e3bec2d6863c8907177c03dc07b21911156204875880f718c46f6405f8006017c7558a4080bf000c02f807a872b0fcc725405f80be000c75586a3143e0c4c5158a3d072a146c21e85391036181c328864d136628ec2c1895704fe40941eb90dd1582184c1c9815708a21f047088a39080311542008e9288a310243b08791090644bc712405f8006017c03dceab1485017e00186a31d56287c1898a2b147a017c1eb83d312ae26cc2c1864d1475017e25085390c0e264402f8a0f087a3f443e087b90ec236948bd865113660f244ab91a5077201ec4968091168d1136296867b0c0620ca225ca1d1f3e254a221cee314950f7627a8525080612e202fc39307463f644c8400380be055400182e520020bac30b852b0ca61a7c1dd8fa70cae192c7808e19206a17341c989dd13c2277c4ec89a71242))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc0b58b06825704ac53a44fd99e213f465b4573804e008c208806901f515c632c918d082201a46fd452393aa289430f89ae8a07140c6a2452190122faa281cd6318de2ee40048d3489fb05b45a141fb9a322fe418d8c06813707ec04d43c9879224e2270cced02fe2cf2269c9e106b6269a265ca1706b626b2241cce9181205fc59c447f90a6289222eccaf180a05ac672445b817e17ba22ccd65195e05dc60244519b02132c639444b9976304c0b98b46881705cc60843dda02e000a1cfcbff164e05cc652409d82e63072019c033013a0e06001803307b61a7c2df8e18813b027481a42c98592298216cd0a512850a4e1e98fda840b17fc16c41f99bf226241ce899a81db131c2668c6e81d705ac5b6407b80f6298204fc6131065027601982eb0066102c075800305263d7c1cf81f90a56027c1ee838101da470c04e84430896145c72640ed9df20814076851708972854222c6a5142d03b677c867908b203b44cb8a31230611444da40ed8e1212ac281409f8066000c70c85cd0a563be414981f9072606644de84f507f23bfc25e86512006027c22280ed040a116c28b844b179e37ea22dc6791316283450889ad0956153c32487831b55112e22584598cf2262c5068a11135a11462558b37011d112e048870916122d645aa8af909561074270420588a2246a076c679143a26345058929144226bc2558517040a1f5c0764445943e24b44c88a0f1472024421e8c1908b9110e49a86a512650e061c08a228817149c01943c992360f24488439f945228dc49c8a430a5a12ac29587091435027e04e8201013d07e60fc85330a5e28721bfc37f073e061c0b88afe873f32a40b68b2c86ff323c66f817b161d0a2e875828b030e05c4580428b85163242178c2f106fe060c0b88bdc86ff434460542f1992233ac0bb8bea851705ec58841f9a2fe287a075c033000603ac01981f9000508a6599909719c9085e12083851d6507e6175847f1ebe125411483d32386027417881f9060e085c14542f18ca208a2145ca43147a24b450791b701222cbc34c8b2884530bc47af849508fe112c84a837f0452258c488895d12aa25442ea80910a5e12ac28b8dc6845319ec183839f0516110c21f840b1462293c499852f0956154413585e10451110e4d68927141a284c22287e3044209ac2978dd48817116c48d8eb908a10dfe1bf8956873f19ec52a899d143624e452d8551073e102a1bfc991148628f449689b31476283c1cf83c91e410bc6175864d08fe3d7c24a865b05e1085e10b896306fe257210bc67b060e110c3048459146224cc50a852f095609ac21f80910bc2085c38644598d4a24d422d8a1685e3112c178895d08b2257a178c30706de475484a848305e223f45188933142a14bc0488b3c85e3475417884591269120e51e8459147d110e33d899d143624e452d91cd073e110a178c36f08b60bc44d6898b141a285c1ad852f1a8111fe290815b224d116e178867b01222ae4597840b0a5e0e7c4c744518cf6245c4958927125e0c4429784ab0a9e192477a870c888b286c1e489ac8527148466e4033815600cc0acc77b000502ae01981590156126c14942299c461c320fcc713060e20d4114871a815700cc24d815917f6000c01980ab02b207e422583071d8e11142288003006602ac0ac81f90896111432683bb1d8e28d452c89b914a6258449b822104d637542978a4122823f6450c83930e0d11467ed8a35059229042978d4c888b0564530444381222ae4205c091087e3a920fcd0f70ab643e432683bb07ae056c5208a61051628d40fc852f1c3907e652c89b91496294c84d896082b300cc0ac81f9093610063288da083f300cc0ac8651080105660198159088607e21eec40b147907e68ea8159815600cc0ac849b0066000c228803303f20a26351895c83f318240fc86a3180226d429783c90d361f2c7188e6b07b907e6351828882b302ac019849b000611440fc867714b6258c49c85d10bfe0e941358dcd148614640ac87050e161f0434386310f2a12548ec4159a2de05620fcc0030ab643e4326815b028a28dc5218a5b12c612ac222878d1c6207e222ac3a51269112e1eb80af0e26112c41a445187ae02bc389883521ee112e2d182550f0e08b2222c9bb14aa426c526421f83021a6440740ab815600cc10f849b17f5087e3288003006602ac5308679146a266c4dc864d14a611141eb8835092a3f6c10f8de51432290476f843f0a2e12ac29783b909fa1de43bb87910fae1ed42258a4a888b294c1648dcd148212ac297855d0f9638c43868444889716047d64445892a2862055c03301561004221c49b1b41100624d91c6852b26444d9835b147d02ae01980ab09360a543518c01132e14bc1d186471c2a0f7624a8a14852b1a8c24d82899b9a28f2055c0330936267452d80030066193405585190ba23bec52a8a370f72154425587731d3e26ec1e9913f028a07e687481588157290c0ad8da880f70e8c4ce4033800600cc32583db229a194c03d8f591c8a051451a8a5914ba294c52084ab1756289a03dc0331f4e00cc00183db0ca6192c03d80ab1c8a272c28c81f921ee1a9c2e88677144a24d44af8a51088214b413587968157000c019807b07b6194c3258f590cae39140a289cb0a3202ac0fcca5714462e4452740ab8d4e174425586770156) (q (ReplayFast.packedGroup 6 0x140e1db8e8d158246ca0a3c149028e2762078c6d501e113f62f185e71131132e0b68b24813b2d6404e8ccc896322bc468835b116111de61d8af702da30aa22cc6891c7908d61ac865b0469112e58688e2885b061c75981a903761304441418791ae061c25844298bd2183c06990e6884b052c45e44118c4247da1ebc38d0cd235a21c6c6670cca358a127c52b049d080605c8201016d0c0e30d8d0885670084202424f9df23bf2114c06300ce3fea0b7c4fd049e06140b78b068433227c46d41eb8b2e3f9a04dc09b0465078e7998157005100ce16082bd08ed00c6019864f006600c432e836e82ff2cc4601817f19c50766572868c824b199434b410da0262302018c033006204340f8812482eb2cf4659817318190436019810d006104962958eeb1d72149c27580fb1ede12e2086c527231500fe265898a806300cc018803f008a042c0f1810d007e04940e482b2824b00cc32a803f02160114018812508ba129418141258066195401f9003021e00c422e812503ae086406884a11f310496019810d0caa117401f80452006042c01885bd02ea1ec2086c0330c9e00cc01f810d03a219540e481f9076a400c08781250896076457e4125806600fc08681d10caa072401880d503f20ed4801810f0b721524092838d23aa0a5473b86990a323612086c033007e042c0228031021a078e2788a64821b00cc32a8033006200fc0869003076a043c0f181d703d608660c081d9101d07ae06891250a3e3e620f1c033006200fc80183b508ba042c02287b1082605d629290d9094a0c0201fc03f0066193c2b8412582ea11640be818f17b901b633484e6807f00fc01980310cb213ac2a684db094a126c28e8bad082207ac010802503ba078c1c38168806300cc3278031006604941da83b90caa197413c822919ba08640368045021a400c0e481d11d0a16ac80e858f1c72260422e4219843200c40e48125076a0ace0e8913e843300cc32a845d006600c40f88229043219aa092c03103e600cc0cc806d021e400c0e481cf03a21954355822908ba42ac0928521071a0acc306438d981e32d40bb8d768567087c1c642298a9200c210fc2791e09086607d84eb003a412c25c406d80da16220f0ca5d13360d6c4dc406d806200fe01984eb0a92126c23340318066193c019865508ba00c41dc8033076a1974036913d04f207840ad90ad0bd20acc250849b028a00fc32a839309d6405412f82190aee475210cd1d50b1e0a548ff8d7109962ab452e41e180620ed401983b9007e19aa0ecc69923a901b6019864f0066195422e81d9006600c41da83b9007e09e432e86550bd2126c0f0806d110e2a2c159858f1c7e45e412f901483c3142c2d182c480db1bfc0f083d70bd2042c022865d0a8a3e4c25384a1202a007c314806c83b300cc01883b5077200fc32a881103be11741eb80330cba195435c849b110e2a2c2c784a70e9d00fe80188110cb200fc7ef8dfb0852153426d806900c21c4c2428525214a12a201fcac10b6900c6019864f0066195422e8033043e197432a86c302ae056c018803309d6344c24d82288063087c36181570066197432a84c320063f7c6fd86590a9a136c034806700c2046c25b8f93093615cc20885f900623b7c8aa4031846e056c0cc83d7070e07648ad80bd1606140c21682190b1e169c0188ce519aa109401f46c38066087c2de91390b6a1ec4292804f071d16d6801842903b9087e019864f043e162601985718caa11768e38da117f5087e2b8900308ba1c142b8845d03ae00cc32a810f23aa400c086821f0a3a449222ec0330caa15c408791d52006042c0fc87b108ba1bfc8ff81e109a60f9c36185890b691b0e0198655052a052c65d849b0b1d15c601986550d86077c0f185710dfe060440786990cba4752382c4a114122b8a361c0330d8615c433546c3806619540ee86ff0f621b0c2cd46ff89424132361c0a1077612cc32c865d09b647547c884a50f7a148c46084410a661d8a35cc7f720991aae0fc8f7f07410e7e1cf8d2b18d60cfc699457789c21a6459a44838cce199424144ed885e13b200ac57700291a6e0bb8b848d2f2bb444a442989d6136c32c84288cd7126c8c6457189363f7c2a684db0a3a1ebc2b846499a42352c1468b4a8c5318a4119463d97aa05ac616406d85563e4c133802100da226425f46298e9a08ea30dc16d16b118363fc91d4873f34ac19e833b189504962d58afd0c1a04941cf44678972465426d43f388ce0fca247cc25091e3192306c5ef226d17e60fc83a104f2456a2f7cd651a8e2eec5a285d7849a1eca0c3c18703062b2a23bc477171d171606986aa8b7b166c209900303ba3bc48184009801232c2213cd65196205e459d4125849a109c0928bde8a4339bc7828e6c884f05ec56f8ad4818b0314213422986de06042c7822921ca1482270c4e1181914862908ce48b732bc42884425884a10846bd45b59f9e46422d8c4db0b5f1964208440b968a102c65c41759aca302c0ba8cb0801330bc5c58ca9001232822d6c9471f46257a2d5d0d70b5605ec0bb8ae08b572c040c68bdc8b470bc42c7c58f0529166e75888dd17d229fa2c7c47f0a6647522c6c58d0312060c5e9458d957631c20cac66b0edd05460ca8150807f07b437a86bd007e00f46248c55189e19ac3b645778aee2b9c0b68be08aef) (ReplayFast.packedGroup 6 0x824530865d03860fa415a81c70a661dec24d88e68413023c08681c309f205942898a61041229ec15a86510e82278c3878a26856b39dc1f48cc28413298424d845d0ef619441f481c6838705240a588be821b023c289810d041202ac32e86590c9e070c22e8a53143226e452e8a27056a45f46e187cf0f9a1f2c31d87910e4a38c48b4874b07fe258215ac43f07760b245e58ac1126e05142f080910ea21d2a0e1c0ab0c9e070a104c10d011e144c15a837b07ae1d04289865d029214dc50c843f0a021acc3e8820887af1174253874109f229ec0a4871907ae09fc35987d104123d8c1e88e2d1daa021c3128e6c841308244dc437b821a023c289864f0c9a194438288d2856b126c22e810d011e193c27c86510936144c37f8a58821b2984047c525011d02860a4907a811f144c04780ab0cba028415a84f90d42193c31a8da1136e04341ce83c109360c5c29185331e4d0ad604780ab0c9e196405080310a261a846d08a1709362894299837b07261154783827921f217a40eb82b9056a0f1e5d684da86f70dec2ee86871dba1f040a2875521f2415c048893486f718cc32287091492156c49a42d98cba1fe2050c08f015619743fc80aa811f023c05082d906f619443a0437b8a2614dc3d986510c690b6627c81650a260fa40e3910f118622c445b85dd062e052c6e583c106f618cc2ba41c7829214dc6b08cc2814313e438580a10ca2235473887590387126c22e40a189f205941f488d523aa067c82684770222221c298864f146d023e28981c7078e023c328874102921a8429b8da1142e46f451285010c0e1de43aa876120ae120479580910142257c49a83d11cdd023e1e381c70a26023c3a081490d4214dc8de89b71e8e2892047c3c7038e144c32781c3094e129432682d909f212348de88c7119a2314047860110310b6627c864f0cc2144c29b83fb0e260ae4716830b010e3b5435981430fa23dc422c871b07460b641d0445987723c5c852866b03450f1e0e383c708b219742898a3714be28a45c8865b14a9116632883c7a3aa071c24e84a7094a235424e84f90c9e23a4330851302921c4c25b87791c5a0c2c76a8761010e050c03d86c508b23c5c72581a312c63cac1e341438f9219d40a1859c893b193c33085130d6e13e447485130e66052438984b70ef21d543b08a5b143610fc82b8a29093a17f48bb449d861628dc4dd87f70e2e0ea40c29104838f144c24d849d101211740e1c64f09f21a8c3068733180226d42ee843f029214dc2558ac90b6e0f2c07f8dc70e12071c3be8997011624cc05086ef07521f8c0e1449d8936144c24e88098ca2117224ec49d0ff3193c8ea449d89361adc24e91d48d6f286c2ee84f90e66052451b89bb0b6e267224ec49d093612643e486750c9a1adc27c873314361fde51b8939095614c438443fb8a26052429b83fa896f13e428988e907f7199c3898697199e326c58586b3096e044c0c287c3198e30c43398e1107f62b7466547e3830a1c6a3ebc40910e91f1671988648f7b231c45888a1101623323dcca250d4e288a1e3c3c7135d1ece0a48f3e8687421c43b409f90e221ac437886d10ca21d42ee86070686160c1dd809f10c11eae1db8ea28f2f23e43cb88be8f4b23d435388f68f2f23c4473881512091e568a489068f1f110447547838f061a9c74e88bd11ee23bc40a89028f13452446747738ee6228a3c1c8f514ae23b44718b91120108be0a5822e8eff02447e3477b91aa233c35188d28e67235437f88ce8e0b294c4dc8a350292180438246b98d721cca3bac3850d89165e2c085968ecf18ec3b34773915622a44538b9111491b0e361884f0a5e21423b7c5a310f51c3e447870f1d7d168e2d1887c8edb34742ae88848ec729744dc861f13c5078e7f281e28ebb17a45638ee521ed1d665148a1b14be14d4904445588aa297210cc8ef0432132457a474f913a0e94469418181c606023a6c8d50e8338bc46843cd879a257a39fc0150cd22a2a39bc5e904ea0bec8118e908e672a6c2988aa487af05241eb472f94ee14f4470471b939e060238cc3d70d661f447b8896087af14043d5843f14d50e361c683d71b05050e07c81428e2f0ce407f830b18851c4e0a484ff20f6140421f8a62872b0e543bc45b7895616da385c14910b5059e1e281668e0f052455647058796139237fc5fb0d46234c4dc8a41146a0f2c0a484e48dab192c05546c38a6e14f444446b98a6e4662355c6ab173206ac0d38b7c8d572f1c6854125824a005234bc667110d083e107892a83432b5c0d081a7185117e648485f90e2e2cac615447792121c5c59581ad08ed06e66188afb02da310a0dbc85710b21a9c42a41b5835a1c5a0cfc1b7033e06e40d681c11709067e0db819f193606d45ce41b78d2e1aac0db8c948d5706840d58b888d2f067c67d4667a09a199c339468990960f2c432466b8796251a333c1171ffe0462314c58f10f9186e50d860d94321a8c50a4557823e155a2fcc1a115b50fce261871880fb01f41f94557834a1cba091c1230aad17b620e8a668bcf17b43bf45bd877e3aa22dcc3c5200916d60e781f48b4f0e744f045a38d4221e22cbc87110ea212c4378bf110d9163e43b86a310f5162612f83308aef00c40fa437987320de22b9c0e51e61148632c823685eb3ef419a42e39fd60b8a005c00b05e9))) (q (q (ReplayFast.packedGroup 6 0x36f41e285b2822f0bac275816f05d613d408b42b580621bb4172429b8322062487d4289855a37ec75a427792c20a2413b427b826e12f213bc9830d46258a10cc27b04ed06de0ee81df07c602d20abc157091906d633f874c8303151400b415782ae290c29e8a2a82ff300454b416f802621da0abc5370a6228da0a8c909036a17e2095c29b0591047647483f311d20474297853711bd04962f48dfe823342947618e6e822f21f4076c8770d4a21e2069c5d30bc224ca05ec4292129005e2938016811f0524212405b91b61a9446c40338ea616e449d83af1341005e0478653002e3e9c32b803300b6195424d84a10006218443d867710ca21b4433887510d6034c437405b80b6023c00b8033013f195400140878c9e000a01ac64b0caa05641a140338cae3e9c329864b07b6195480b90491c8a0ae40ab90851fc608b48a2806900ce3f2409985a9047211ac894834300d2019c2d4803121ee3d9401a848302fe2d3476380331ea100d652b90b7189a05fa00bc08f002a00d4043809f1096195c72283e50936194c2528655082a12844378017201e046428e80250c1e194c25f8ec5080a178c23280bc802f19cc76190a5076e0e6c00b40d38aa2180c13785dd087a37a44054087806a005404786530f76195c04f84a70caa183c24d84a11d06021c80781170232019c28e80251d8a104425f84fd017b165c31740878ce6212a01ac0350a3a059201ac015011e1eec32b805d006a027c32a864b094239141858387010e212c05e86aa810f141c7168086817b3eac2a9866510f1027e00a805b873a0d0a01ac7bb00ba195c32984990936192c32a830b036e06048438a56802b147400a4017882e03b42284015813e023c2898015073a005c25384a50caa183c2508e4522ae195c06980bd07ca00d4469805b0ce63b0c85283b70736068465d40bd9c8a183c32987bb017a3a0c33988f9115a241447388b5150a23c2069ce451c5a05940dc830b010e0e1c7d588d30d5629743328552802f04ac00b84a308c611bc23880d30ca61e543398a5d201e04942f5873e802f04ac3298fc9002e195c32a87971f92045c3398ec3019a157c0698b7305a2479c2b140178f76195c7418795002e19ca095c6530cae1e5409585251f9104ae71381b90d5629743328181086e154a00bc655022d005604f808f073a0054292801681a73a0c059808120f1005e2898017094e19543078e450cae0eec069910f056a18fc09588c882870ed439b83b68257231446391b11185034e1f280350776455c0b286731d8610c485285cd0c4e0edc1cd856302de06843328a3f028e46f46ef89e0806b059480781190f563b14852401782ca00d474180170caa194c2898782806b195c0a18ece802f3f240cf8673201e005c06980991072007427683e0802b149400a4017910e017c29a87b8802b027c04787bb1d06195c1ce86530a26005c25384a50caa183c7229157006a02f433988c91d0619cc20a8015025605444688219239235c41c7832906dd08662c088c5118e23348de8b78825718b48b6812b02a3231429688c6825735c446840bda01e046425f87b1004a3b1420283830bc6172a01ace831c5a428c043830b1e2e0e1c11d862522b63eac2e585cd006a1d3c05e8151025623da0a8c63f0d0e1f043aa84588257240c47288ef04321d7a05ec5d90ee500d635586c50aa6199422a40178cae005c0a18f58802f195c3dd86530a26051401a86550f4a112c22080bd002e1de43c887bc817b11dc47740358cae194c3dd90a304763a0c7e48e270dae0ae435584490caa00d42548d79083210dc8eb8fa502a233541ff812b017a13a2224c657028719540a143fb919a22c411088a0802b005444388c70992131c31e8958873b192c04742b5916622f447288f711de0e740a583170a5a3c9a04fc51d013d060635583fb0cca0ad204fc08f2092195432b864b092a126c24c81431482412432a86170ca6234c51a85310302027c1ebc0ff1371060615c8e2d21463c5c40f81810051050e1dd805f0286059422483d71e71112651988d10a62027c07f89b68287050c2248f3888ef1a9c476444982860f5e7a786a70a6226d422483d68287295c8a48a330956295c2e88513029214c427f86b30f863bec50b89b713321c2422490f91269023e0a1808f0a3a2902224c0ff05720c2c38b8afb18f6061478b8c72856b3bbc2a94143856a050c047844888b32314461889d0bba1f1a224c51d0c9e0c4a0a1c51d0285104658d862487ff0c2c0dc83fb8d5619a488041438286023c1898a4287e7047439743d781fe027a0a1c51d02850dee436886f0b0621d214dc53d0a7e287210dce8305c22d3a0a1c37b011e21c424d84a10c9a050c10d86510156264450789b31192287c7e886b11bb1086e4488a931506268c5388a9d01560fcc21e8fd10c0610243ad4143894a129c32884a102861f248a28675066a0ccc74786230b2a086c821829a86f70ad4047851d17d90b2651b853b14510ad6047851d148500d606c80cd14de00d435584110aa506e60668ed4813f199c34b81130371023e047887b011e144c15a849b0942027c32785a2813f19ec27c844910fa1a8443c864d0ca2027a15ac08f0c5108260a78dde811f149404741c78a6e043629988e6811f023c08681c7015619743278762838f043427c808f02ca) (ReplayFast.packedGroup 6 0xb160188876842b128475a8a090589070e88890d2828f192c7d381c313c6149c23b8657098622dc4d3886701fe044c780816513b2051c28b8c2e8387278433f81c3042a37344ea44658a92060210ac477087a3e9c10a853b116d085623c84c30cae18647d386531d9e277445b9163134e0eec204860301fe2e0c39487931eb625e478f89890b0219944ed915f0bc641bc77f862f042a364c2328c82838727644f1847703863e9c246865709061202246c52d0a6222e2241c8b701fe269a240c4771cd61ddc3b287790f2227840e184c309a219943298978838711240b289d9089211dc32b81c30a2a120445b89a710ce137474b44818986195c16488b7134e219c7bd853101fe052461841c3898626ac43488bf01fe145c0e185311d2e30c426e8f7b059111de32a89d68227044c79284bc88e3085c0c3c18703823ad2008c4ad095e00421b3c36704220cc2237c42d239111ae2e385c3019a36b2232c1350611118e28e844b8a9a0d0e40384bc803300641a142e580320b92164c0190591086600c8218888f00643ae40178032005a0c0c0190301005600c801483c700640f1442d80321ab21fec0191c81039e00c80e6878b00641fe43a58032208217fc01905fd0c0600c8300873b006438843098032398a15cc019205d07a600c859c812f00646e440578032179a02ac0191f95014e00c849e80a3006473d40498032375a022c0191f65010e00c8df4805300a400cc465012e00641ce87db00623f5400140198032011402484710085012632a8653003201143f9839d03d2014402b90491d9e195c254851f07890116021839d03d21f6c02980510092011402a80570062433c7ee854b0a920ae426d8db701561b5487b846f061220043ee844b102d0e7604b842d074a07a43ed805300a20124022805500ae0ae46db839d070a111c25485290156423c22e44478fb60124022897f088e15143468476888f1f6c4bf869309190ae60f487db00a2015c0ad80030572147c2a28db9095110b61d2805300a2448a1d2c46b0fb6014c0288049008a152c2a484db06c207d204bc0190fcd010e0f4882a8037090457183850859006604b851f0332014c028801b0032010c022816303ea19ca04bc09700a6014483340978332010c02286731d5e373402b809703d3014422387db00a60e940f4867f08c6193c05581f488ef136c055444788d61f6c22380190036058c1d281e90cfe1232223c4770a26142423b84471ba2120223bc4650922120c1d281e90cfe1f6c0558dd108ed12462358043008a159c28386e489031f6c0f4851b0902120a246c4650155120e1d2883e834f069c5cb44818d422102235c043008a07742404463874a11ac0f443c58fb61f843f787eb0fd21f7c60b87ec874b183c0f487db0086011432a849b1c8a055423183c509020e741c287e70d8a0e9434285670ff6141c09243c588c61f6c32a8043093639140aa801b003201140b083c488c71f6c32a849b1c8a118c0aac3db02a90e76029805100360064021804500aa015c0b18fe31b6d07a641b801b03d200641ce816109050e7670d8c5700a2014c02a81e900ae36dc021804503ba1f6c0248045073907a63ed81e91fae00c20f4c1e91c363aba0f4c48d00a601440fa8043008a07a2246c5e509060e14346448380a2014c0fa8481808601141e244778d421fc2239c2cf07d911be1ec846e88e3014c028805500ae1fd435187f288df1bdc48c914e84131454104446b907e1a84418446589d60ae2231c0511e8111664fd8a1a88ab14fc29a8aa4833743fc57981a7033632ca228c8790b4e29721adc87906b6218a224c49b089219540ac88768893195432984488897316c6ad84c91ab111267d3844b0c3a00d432584490c2e1a7c34783db07260564430886710f2374c43a444b8c3a149c01a44498cae19540ac88648887263c4d8835b146510c67c4886a885312440218ab2884b07e443d81f904a20e5c433425183f2218a0a7c14f09560c5c1df82510d063fb220bc07f0d891056639819b19e9104626b8f24845f145c11743ff81ca3c521f9c13b1c050f8e18c803085c310dc67742db800602ac7ea8030849f077c0ee900d05b60b84239402581f6009412743e1806221f21eec3ed1dca0b9a1e2c6730fcd0ebe61a83cb077e27921cec0310a8e136c00183dd1ed602aa1b0c3dd02dd0d0e27582c885cb195400982c885a313c400942c9802e1532078c0f10f590ae60228ebc856b0eac01842899bb63d5c497416f856a02aa08bc1cd21f102e67848ec9017103be8dd851d01de12f201cc12120da0d82019c1170a4e1a3c01983ab00621a2c2e185bf05d613dc27a84eb02de152c780828900720e1434f8156807300c41c8808f0516055c009803882df1a2c2f9852b2129023e1a9836e8073195c47e40338a4e1a2c2e085090a4e1a2c2f9852b212a045c27585270d1617cc29582eb006600e40478a150026286a047c00302ca02440478a3d0026290a047c5171612052c0a488b6807324cc00989388067149c34585f305d613d42218695022e13ac00185270a560bac27a816f14ae17ec019808f007105be08b84eb00060bac35288cf13be28c451e88ff02dd00e602d8a150d2a0ae401c403391ee27e40198a8e807300e44f4408f82ca145c0488b09011e1a9438542b98bf61a943a98a6882df)) (q (ReplayFast.packedGroup 6 0x73c0258655013a1a6416c40dd89d602bc233409d86322d6c64481791b0a0cb41948d231ae60924036403b80762be2045c43919dd01b606f833d024241545684059a3b600e201dc17918e100e601d824101920bd401c833900b2037c036819903a6226c19e83450b5604f402584c3011637f420c84ef23ae027433081ee81172c940b98bfc8097012c1c5800280db3a1412080c903ea04fc04e8df30b56046c01d82f500b2037c0d984c902061b8c3b88669009901665eb817315f1012e018800302de41d487c81590a0500e601d8241019200e444d81d30dd207d46f9813f0b560274334805902e62be40258b5520563a2c2fb404b8482032401c889b0dd200ec02c817315f244ac0e98df30b5607d409f809d0cd2046c832804b21da09341b1872d0db217c42648e8480b3090406480391136074c0fa811b0dd200ec5eb80df00b204040d98c1e80b300ec574817908160904064803911361ba45eb81d31be616ac0fa813f013a19a408d90650dc21b8c39a87710bee156402590ed049a0d8a025cf830532438a01cc03b0482032402c803903ea06640e783611d0a2f5c261869901be012c0844039848204c409e813f17ae16ac04e80df036219a401c8319006222c432888d080b3090402c813f0979016601d8173048203240fa8199039e0d847428af909861a6480d804b8dc21b8c3a287470a82052c1e7403b848203245848be3007607d40e78c2f0116027427583608077046c1208131185e2f8c584803b01ba065408286e30ee204fc04e813d0b56062c205804b00da01620cac241027e0274098831b185d01b6033824d049232a40fe8c9e8097012c0364059823609040988c2f17c62c2401d80dd020a1b7c01e813f013a04f42d5802b019201640ca901f083a334c756855909123e520fec2a1218e444462b91dc811703a4045819900623a1418c84c901e100ee074808b048205cc19c82a500760324123889b03fa02741918c2f01ba0cf41a285ab194204f46fe841923ae3a143308b1e864703a4045803b04820bd606481cf23a107f612080c9027e07f42da8c2e83fb091c44d81fd067a16aa123c24103a60f0a0fec241019204fc6f981d311360d841a284ef1bfa328201dc0e90116090401d854b013900ee0b980e90116090401d8247064630bc17a817301d2022c120803b048e0c8c617813d0316102c19c836d193e07f405d82a50f5a1b7c7b3842d19a50c8e0e8832285eb05cc18d403b81d2022c1208247054a05cc1ae86e9185e00ec17a86cd0dba1eb4261836085eb03a40458247048200ec01881730b560d743748c2f067e32840fe807101760a9419c80a505760bd201dc173011603a42d58241048e0d743748c2f067e32840fe807101760a9419c906503ea04fc04e803b0d9a029415d82390ca60fb201dc173067e328405d803b054a0ce404580e9005a1b7481387ad1caa0c9a1aec08b01d20d92193c39919a5091e074808b03fa0d7404580e911360a9419c818b081609040b9813d07fe07d40188319064e327c1238ca91d76192c327816e848f02ec1608247051a0eca1ffc08b06cb035c120435d811603a444d81fd0482035c074808b048205cc2d5833d185e04c419d8ca1024e0a9405d803b067200b40fa803106320d94654804708320bd415d8ac107ea000c36684c309de39e435e809d06ba139a1b2c0bb0076175c12682c107ea1b3439886bd06ca10642c58cef19a50a96152819901d2022c0b983c38482032419c906503ea37cc09885ab185e0cfc19e8ca111360b7470342a581d2022c0b981fd03320f0c1528c2e878703a404591e904810e662ac84c30af10c6e2648cd0854b06f466842a385760afc3158b7e81e7096c13082a500ce01e41cc80f304c2319412d8c47054a31c418d826320960a8c2aa89928733038c19880fa852f033c589829686470c8c0318df286fb41bc44c42c3839e403a144c4d9086a37aa13ecfab20dd083e0e483fe840b35b40de8bb281a711dc0a5851701a610fc10283991222083c8e690a1078618dc31886392239083e23b8205073224cc488837707360e4c2408288840b11dc065822f040a17fc2fd827d12c61954107420588ee032c117826d012210fc069851702962574161837d08be1cf2065c517087e052c06580d312660814488448184de17fc21f814b0cfa41cc39e879f0cae246a23bd17110ed0f860f183e10c3a18a21f0c64b07c111162dd80ff0a7610243b343e183c6421a1d6c54d1f9247ca0f1c1e310da10f443c8565075a194c32a887511d621ba1d6c86d03c615941d68f0110e10eb6296865510dd078e293861d08ae13d441680d71af212e20a9c15303c50d6e3eb886c8623152400b42c585f609d48ae40258a623b4a008c01121b61bb40198203026e0092101c033097907662228a1a80230bac23b80111ed600c2008c20303b200441d582c484070f6c43e4011802239241d583e080230eac01880110cae21f2008c481075600c4430826b0bfe0eb48b883070baa0e4c0cc8377090621f4246864b10c6219443887d50fb221b443c831106b619ec22086430e422b0c6518ea50f021e74101807300211236325836e890700c4224887c89030eac01883ad10b911de81a8ac108ee17ec1d683931ed600c433c886122e22174135886310e214ac75c886b10e610fc2ed44779ed6) (ReplayFast.packedGroup 6 0x1c063804b09ae11b425c400d800a001c063800d01ba012a006c005209a12548064007800a40c482685f500ee031c7a5803103a6076c7f790f9000e003480683e7001e0d9c209849309160a740218330801f413481885f5053d0036002904d1e96074c0ed80af049d001e0db84970069001600e8007003e001401c805b185e003c64c80310b360ca46588129065a327c1248b0901820c640cc81ed0de21bcc37a86d90df21cc41af8339067e0034650401f82de0a82006c4c30cb23ff46f1800d040e0dfa00ec005001e326401c80070062166c1948cb102520cb464f82491612030418c81990056330400e835f0e623a1a00ec33902520cf419d8c2f1942451426c81090986332466680410d7d003e0038039000a074c06480310096003c6548655003a03240e98cc10cba1c9c1c583ab21f20c1c24d8502803b032416181d31982197400e850b19a202bc32a801e80b313ac233401f803e26ca007c039000a0324161800703a63304025865d003a142c66889b3001e02bc32a801f935e14cc4dd401d985e04dc19e8345196232846fe864f23ad003e00280070062074c66082ef0192012c32e8b09128e0af46508fbd193e0a3448d82af0752195439340078072476c0028039201e30bc5848c990b36003c18c832d0652327c6588059000e00741bf828d0aae330416e8e82803b0b546fb400780b2001401c859b001e0ca4658832d193e09248078c2f019a3344893800706720cf466082dd0162007c11d86590ca6055a003cc2f19a2122466484cd019a11e45848c990182047c00e8007199a107c09d808b19a5016600280390b36003c1948cb1065a327c18c8b091932403c617811f19420cfc02c848919a2019466484cd03fa041a02ccc99018230bc19f8c991d060aec11f80650dfa09a200ecb09193203040378c2e801f00145848c990182166c01c900f185e00ac02c8021003a3b8407d8cb100d204ec666806d001e328419f806f201e30bc2f68cc90b5e103a007c039000a166c02c801d1dc232c403680fb0276333403080670106007c5848c990182403c617811f01020dfc007820105760b7416f888103d6327c14680c4801f007c58480c108f202241198339001d02066ba82d5067202dc037c479001f003c2448cc880db090c124824d1942327c1a58ca880b300145848c99018200e48078c2f0056016477080fb1962018409d80b1199a01b4121824d19420b54654406d889e17b466440598072036c0028b09193203048078c2f023e00f40158cd100ca153409d84b5198a13ac56e8561199208f420d84cd223d001601c8059032a166c0028329011e19c4164405b83b6403a002c195051602042e085c30152016c0ca805921c60dfc126887f0072403c08d812101be033474180b305760b74010806d067e01bc1818005016a2b7453e84c30ade04143808226800b048c8158005226501be0ca8039201e046c02c8e8305ba01b419f80cd016601bc00e802121c621fc1bf812101be00f42cd813b01f6019419684eb020205cc56e809480b706541458039010202a4807811b0242037c23c816d09860ab403281030dbe1b8c3a487470a86122424d849509b6423c05a84b507de016c6808b51012202b20b6c039032a0a2c04080a9201e046c0908039032a403c0b6811b01be122424d80b5055a019426688f3020623b437187710d4a17dc47784f5060505b623c81950236037c34a82ad00ca122405a84cd1f0e040a05acd0502da2d52054c5c30b8202d4054816f82b205ba054c19500b2076c08d80df0072166c018832d02e60c640cc824700da065402c81db0236037c09081990986040c36c86f10b82170c05a80a90072122424d829909b6423c1bf887f0276022c41491f91a1d02d60ca80390b3600c4196817300b2076c08d812101be00f418c81990542033426181030dc21c0c0fb80b5048e0084037806d05320dfc43f809509aa119a040c1950516166c02c8039036607bc0cc803103b60c64196811b02e600f406f8121019a0a8426181030dc21c0c0fb80b5004201bc0418081048e01b42bd829906fe21fc04a42a182aa05ba04ac249005e1b6c36f86d91ce61bc47298419054212a422b809503da2c62150c4a11f560df44148cfe85331894169424782420cfc08081fda0521b820fbc2bb05ba07dc03641ef80b2086c0d9c059036206cc22481950b36016481683831f2106ce32b865d00b205bc0d8c48b169e11ac816419580b200e4064813703a607d2084c4d706ae451204ecd3b091e31e419f8d6a80b300e402c8b4b02da33e406481370aee016401c8b4b02da33e41618c7901be04dc06481791aee0cb41948d6b013a0ce419f8d3b03ea00e41618c79024200f409b80c9033236340ca810302120b546f086590095042669082491696352c3248108832b130c26484cd1b163624215857d1f35042606186e10dbe1c742e782f9083218846778d8e813b016401c8b4b02da33e41618c7902f235dc1948d6b02420cb469082490632037c04e819920aa3b6a04ec039169605b48ed8cf880db132c66c405980b2166c03683b10722170c345913e80db01642cd803906320cb4194828b013a04240b9824900da403c08d417399ae05b4590411b95f205b46204109a01e220204ec059055a077c34c8361021e19543fc40598072032402c81990062)))) (q (q (ReplayFast.packedGroup 6 0xf8c58b40c99f06404416b85e90649030e051895e816b02d405189630d42258205aca290d42289a053ca2912d2289a04dc3cd14bd016e02d8a42812b07040df8b7e812700c48f940798b7e280a01ec03d144501266c681bd1785011e5b48ad5031a2eea017c279071e00a48b28f07039a033c0fa813f052e11d2014c02f09ea00a201eca270d4628a2017c029005e19d413c82c901ae02d41c4402f855e09e48ad80291fa6097c21b864d0b4900b686e83d31f7900ae6b38c61037a2ec2014c2790052456c800845c805309e48ad91091e5a3d5478383db0caa194c1c780291c8e18ac86d854b08ca308438f83ac805309e48ad864b1fa6194c2d083d50caa00ac014858506660b242598013169221da015c7fd20b60b22014cf0707aa09e41c786551a2e194c32583db055e391c7de915b1fa601742d085850aa612c41fd8d30801b159c14d86c48003142c000802920720122000c0290a1627446388001012a2f5c006908b15f2062c425804723c2159a006c001012a142c4e88c710056310486980d5027a011c03c8af905523e6457882cf09420032015c095005d003606880f306190006049800d18b600f4000400d98b62dfc04a800d012600b4023400d812a2f5c04d8c5b0a160e1c5bf89d118e200bc620800d15f20abc7e98f5503160874015402f93a2079c2c6802e81370254285815d066e083402a40958a162744064802f012731c4285807915f2147c50440498a1627446388f4b15f2012403cc18b030a2f5c0648c40809331c462d89d11e962be4147885d1e5a1422014c50b02be05747f290b50051011e6328c7117ae0ccc18e8862807b31c4147803d15f100ae4308fbd005500f6285907113a2212c8188566800331c45bf8c5b06ee142c0af8001188200f442e4001817e000482c8bd715f2062c038866d012631443648743074e0c641908fe7188d00f6638818521aa2be2017c567109500b61e8834f10c200ae15f8c50801b316c5bf80bf007a00b46388287019e47948b28c65024e0c741269065001a3fcc35d845b05760ce404d8c50801b106415c8c85084211b463f4001826e038c15b80c9001a00ac00090f7005e0584869807f18b60abc023879b18c900060068c71019204dc0248c5b0002472c064800d18e2012462d802b15f20a3c63c8b7f058224447f58edf0d260e6a023c0c918f22dfc160802b15f20034638828f0186093417987150d960fd40e08c88800303240158af9001a31c41478c7901860adc18c819903962dfc00082c1008e311a024c2b701c604dc86980d50396012403c838921ba2c6c85786ea80f30e6c0b48c570d220214183830f0b7e092a024c2b11fb60e6a017c1cb16fe0664064802b18f2003415b8049005e025c88c850880930a1c57c80bb18b60abc16080478f360fd463286d1049a46fa017c137001a032401580e3056e43dc3d78219005e152c0248f3b012900be8848fe104b6014a015c2b701c641c48b2807921ee0d42006c2b701c6003457c907122ca01e41d48350801b0adc1948c65065a311c0648c79026e201c0cc81cb007a2dfc03880bb0056316c06a802f050e011c628800d058e40ec8f8823e808f035412a8047094a1e1a017c0bb00e2066418c802f0d8e1b3404983f52076029c15d8c5108f2454402c83a9000500be124802f0df63e146288047083213cc35e812d190900ae40381cb16fe02ec0cc82b7065231941968c4704920c64146802b076503260e68806805700f4632802b16fe02ec1518c51056e0c6409b854b01ae0b841118c84818f175c5c540c588b22862060c20518c502de1e088668153193c36a80a91cad00f601e86d28087128425384a508ca010a05ad1e3071d02c605884f50a26128425384a5008702d42f19021008612f205ac4bd074a43cc25c40b189ea144c76884bd0b3e014409b82c8815f10c443d40ad90fa0dec43040a9856a000a04ec6a110bd021e3258998806f079c2a6403383ce20140b880368023004401982c88023020410182b701021a3c8c280110761020604380810d161794347839307563b5c7f78ef9142a291c04e91ab147902764ef89330a2e0de411780d3013a296c3008a4f0cb2277c0018a3102ce233a04ec54f0c96195c32a8fa714ae26d451888cf0c8216f2043c68b0b821b947f78ed70d1616fc53680810bca1a3c1d58ef9010e027432e864f0caa196446085a10b0a0764048851716b90276040868f0756000c019844a810f020434585e50d1e0e4c1d58ed71fde249c490892d0196021c44e809d12562d5c3be8e611e323b3448d8657127102767f786550cba193c6ab408781021a3c1d58fef0006021c7d3865d1aad02563d788990971021e040868f0756021a044c65707c9020634585e510ee1a2c2e6868f07260eac76b8fef1df20204435885d10e6219c0f1826d0c9621f42fd8089011f194443240898a9e387c39e84611b9a21c2040c68b0bca03b4347839307563b5c77c886b10e621f4433887903c6153c3208f010caa195c224887110de21942de884a80ef038c02a406f816e18446d6406d80da02fc835406d9752030c56a40698bba10fc104405b86262902025c21715c500761c1801c808305640aa403983ae0fca00fc1d50f1500761c380e6801f04e41ba400d891e0272003c1fb063d00160038f4b0009001e002904d001a) (q (ReplayFast.packedGroup 6 0x3444db80fb144a00d432a865320920b948a48a3314a21eec7bd80ff12be373411080df0a62314c8968de3191a188462e40fb8c3a117432a809f00f2174435386770c3a117451980fb0166453480b865301be051452884ab0a5a11041ca850481f701e43538a330c3a1174009847901a226dc04f819901fe14ec3dd82c912be3dec05187be81a3187432b845c813f187422e865700f21a9c4f085d10cee187422e89b7013e004c51980d112be3e9c8a480fb144a373406f80f38a6203ca07dc53b01e6118c02f40f38cee053c340802481a30aec0798a2501a2194c52840f3806a0f9482440d1936e08844f0826f077a11ec2288e98813f18742b840798c3a117432a861d08ba004c51a809f006a195c172914914ba034403c8f7b0f7626e48b1867d08c6037c29880250cc6321a04fc61d08ba194c04f40d18c3a1174068809f006a41241f28dcd01f6037a04fca530c3a117400980f32376118c0ad809e81f703ec30e845d2292297403c8a3513722584298865305ca294c7bd8587044232348968c5281f718743dd845c81bf187402f8a40803f11946dc805901be119466e850b0392007c0eb84fb059103e61078e050591037e2758dcd0a3a037a07ac1970dce1dfa04fc09f10f5009618b83bf09561edc01284ab052103ce52e8a27148228d4296878e81c300c487740dda01e039471382810095036e33981dd1095036607084de819b196417140ad815a33045a581791aed02b60568b3f02fa2c12056c19105d1019e01880031fae453405540618c1e373423186e523761a7c27b84f308a60e1404583e4808b004c16440398a32028200bc01700720c4200bc0670072033400b838f039a153200bc0cd1fae018405680390b8e09e402291c9070e29b406c846f0662005c12f805081b3166c3b740cd80ce00e41c480450a9a472421b846f0662097c1fe406780ce035c6f98807066501e61eb8a3480df3b0c0668e4b00dd0186030806780720b22030c657015a1e144038ce6802b1954033865d00f200e4030838f002a389c32c80dc80f30184312838f0712005405680391dca0fb471385cb01f201e408280f32165019e030838f071200e408040618b8e170c00a805101e2225c07885c70b860cc412f862e808b036400ec0f116350056056803900ce01847eb80fb050a09fc32e8659002a042c022838721662c6c8e4905d002e04e409e801d081a42140ee4017870e01841998137043e1dbc00b859a808b042c32c865d04fe09e403080ad02a603d41998331026e036c02240f5821619640308067027a3e3461f8045a39241742069154802b03ec7eb8061015a00e400a8139027a087c00b8ae30edd0056081838b01f609fc2358fd700c202b401c8333025e04dc07a821f1f2e01143b780150019040e07d827f0cba0fb207dc38f071200e407d8101839a0b2207dc65d01f60fb41c440fb871e019c05680390c26437486f90b301e61964080812f01f5040632c8613066604cc07dc0f9078e0b9a07cc07f089e136a079d0df0cb2379206ec48509b502b6056836b01f20cca056c03906d2014202ac0ad10c900e6079813b00a204ec0808039239209942c4403981f6041425980dd07120e3c2a580e30072017472b84a11412040c19581ff00a9040e198820b00ab02cc02a800d015e159a07dc13b020203ec06e90df1c8e3c342758102820b095c12983308207184c259849b1842197c8278593045615fa080c0f1061103ee328867106622124337864b01f604ec06e91c922f20e3c0718ee507da0b9c03f81b9089e158410584b5085103ee87b83891dbe19c4337833101b6472206ed0dd01ba0e240a985c9050a03cc09d84b3096a0fdc2b684d50a96126c577822c81e70ccc19b814104ba0142078c2610dd5037627583db1fae02ac27a876e81b703647e640b790fa02dc43240d38f8a21f2059c0b3119e03b405e82eb0e8102f605e864f118d02f607680dd0166233c32688cd008a232407880bd0956036c4628e690ef21e4472c858101a5036e02288c9095602cc467864d119a03b4078884b0d2a125c461870d0d661f442ae80db11a61c24328889d11623d7c1d740db808a232405988cf01da03c406e864d119a212c255870d0d661f442ae87790f221ddc33d80db01a619444658581116219143da83411e6d03c634a864f02ad03b646a80e78166233c32a88c70c96234417588d3008a232424d88c5109614645c88f5281bb004426e80b3119e011446484eb09ea231c3a680dd1186039c29680ec81cf02cc46788d3008a23242558e6b0eee1d9426780e701db126c46240dd8166128446740bd8022234c02280bd119102ce05988d100221874325877a817b146442540b3a26200462938010808b03740598045119e0b4423140b39e021e24022c0dd1c36234c28e8db9118a42d428f85090a16230c2e0843b08a603b446386530cae391423188cd116213dc27985510c06022c45083e5101605741c2878d109602f435783711fa2227445783010089022e2e4805105fe018c8bc80b301163542076c65501b9039e2048f5281bb0374780877a81bb037417588d281bb03740da40df80b2410425e40dd8a3a373446288d509ea12e432786510c9a044c4638eff1162233420480b1008632046b7833f067a36fa06dc59509ea034e021867481a3194c85540cb81e2) (ReplayFast.packedGroup 6 0x16947dd82590a220a0c0af83c500c5000651e851d013e19340ce8dcd159a059c19c80bd0332044c051812701fe000408f803d0d0a31b42048a4e824f06740bf811e817b02f404f8eab1479027e32581670672069c45d8a3d033a047c1f4816f013e14746e684f50972044c01e8eff02fe0c5c08f867701fe31dc63a8c79157e101c26284090d0a1a043d487a70e761f343918e5f1e523a6475f8f2f069209c4139814d108e049a0d3c19d02e600920cec01f1479059e4da865714b604a6200811e824f090c11240578c9a293a029c0571b6a3b2c12f84030a4a12ec27b805280af100c29284b90276015a082cf790209001e003832f10c5043e7a581a10f62476c1c98f4b021e166c03f80e302c63b0c284410fa3b60602014d039005103ee055802481df0d641c6839f136d037e4e18128816f04640a040898b320142043cb95033a440a024c04918f101e600f80aa8007000c01240558c7e021a012c86f004a130c433812d10fa01e4430826f011221742ef817102ce194432680b71b9a0152044c02510fa022429c886d0936059a044c287004a21f403c88610c12219c09687570f961f4c6d887e50d4205c4351864d0ca221d4432822101f501e6012816d004a01e409688670112217413685df02e202de01284c3084621c443e812d094221ac3268e6b10ea037c3bc4089804a130c03c842310e217a417d8171062a126c75084a10b0221b443a835b237a15aa03cc02502da009443e8079094221ac328864d016e21d43008dcd10da0d6c29c843d22f63f143e7407982e2009603c810f10ee022401280ef09361b9427b84f308a6022a012c871011204b403c884b10ce19f402683df0c9621940128878811301e4044410f80f2022402684c3002604b403c884b10ce0f7c43280ef01e621c2012c63f004901e63258079089204b4433867d0cae1284436886510d6177421e8fa70ca6218443a826f0c16202c2a88de88113022402640ed8cae05c2073cf5901ce03b40f881f302da05c40f48ed081db3d6416d40e79eb20b6c7ac816d02e213d4021406180c2118c2a581b90d89036e1ed804d9d9e1954026864b1c8a043c01a800310ed013672286550cae194c073904901ea013451840a3821e0f6c32b8655024e0b2479283d90c961a54051849b1d06036c0d3836f031a440407640db8146043c34e84a1094e455c1ed83d909363a0c32b81270592151432a8f250d2a036c0d880ec83670e1400b8dfa836319cc1c2800c81b7212c06d85670d0a1dd2051c12705921954009864b023e01e432586550cae043c09382c900260f6c2a284dd07b2028c3298183136a013424a8db9142a28f428d8e96834f043c1ed86570caa049c1648f250d2a005c1c2867301d9049e08783db024b152c2a48342822f152c1a1410fa092028c329864b021e4534413803514ae28f408f8a4f14462e7c03c410f8f76192c01a90490146195c329869501da3914026c9b512ba293c0268a228147043c325865501460f647d3808d023224aa051c10f0cae194c3258655022e1a741ed892b011a17a4092849b0172049c4aa89b1145e02cc50e822101462e9c29a8a2b0942111c1b784431745049e8968de122f1045e32586551c8a0232027c04f1b360e42087c6550c9602343298655145e1eec4aa826b024e177c33b86571362209c25080b3141a3d0c24d8a1c8217184c2f482750b8a0b12026c2210c0a1112002c005009a0902066c11721ed023601a8a3080fb06f40d3404f84fe3c22008c05b0332004429a89c4809b06648078804806f193c00ac037021e042c26181990a9a007c0e881cf0caa05c40a080310936405425084a5019a023400a8d8b1786363425e84b9009a1dac365804f16964144144847c809f084c027904b00fa09f4159401583a219540e4810f0e4e00541c8880315a64722046cd9903621a6404641b19b1619a43328d6b073a363a01bc64f006a00dc52b849b00b100de01b8c410c9e3214334866518ca322c132865d1e3506860d084151975034633b8f3c8023004406840a78022029a01ec0110079065e008861a818b004406240af802202ba0cac01104a106460088424831b00440f041438022050a0c2c01104ed060e008878882fb0044228407b802201ea0bdc0110d7105ce00886d482e300443b7416f80221dea0b6c0110c51059e008858e82c300441d0415d802207e2055c01101550566008839a82af00447464155802245ca0a9c0112279053e00891fe8283004422e413d80220eda09cc011143104ce00889b8825f00444b0412d802221ea094c01113c5049e0088a3482470044530411f8022296208dc0111481043600883b8821300441da4107882e058204fc011013e277a082c7a11b360542075cb9b100a2e2c80780ea82072e140bd8ace8187040c0c1869a816b004405a80c280b7004402d410396c605c45b041018752005a07ac64b006902060d8821a802b400c04083bb0caa043c107810101d2142c0e781e7021613ac25c864f07f210bc22e805b0942031428b80cd0e4e43e400a839301ea0f22066c2ff019904060698ac1016d03ee1de831704de1ad439582cb1c520d1c1a680bf049a3bda06fc5510c021182031c06b00c612a2068c0d108aa2a040e38a8c81a323e4086890a813f279435189e280f321dc01ac0110c3a117403c86a7013e))) (q (q (ReplayFast.packedGroup 6 0xbc0c6800106de004402780b3005200f403d9115176501ee0e081ad172500f61078390805303040e081bf16ed00460c6800506de000401e900300f602cc00891db0052066a008c07b0166063401e9003000a0dbc0009101026e024c008407b831a018e018806280df020c2439084807b00f4008406381b605c201ec465031a00c405983bb000a0dbc000802f00de018c0de803d03060374178406f831a00c4002836f00023d2c01485aa80c72ed45b38177031e2e1c0a98bb0807b31945e88177031e309c0a98c60805f00bc0c68011006202cc002800106de00f4049813702623034633806f176e06ec0318d6d1ace063c0c58d73167a11a415480a308e501be8328f4b019201bc0ba402f831a004401880b3000a00041b7803d012604dc098802f18ce018c5db8f4b02ea054c037c62b009a02da031c1af037632cc0a98d6c809f00d4037403d831a00141b78001002200c40598ced007a06a40d28bb718ce3d2c80184e0807b0634008800500020dbc01e8ced006202cc6b6802901f2426201ecced006202cc0cd8cb3200605ac6064011814605c2002c005033a195c0ca80b3002206340ca8657007a0f440ce8005009e0e145d7814502e201ec059806300b6029c0a783a3025e05443e581c51c6206240504063832a195c01e83d1033a013c1c28baf00c602ca03dc0b300f60044031c0a7016a2ef2027c65702e200140ce803d07a2195c0ca80b3031a013c031865d0239018e02d80a7029202d45c6405582ba029a027c0b31e9641141008011110d001632b800502e100ce1dd804b200606c2002c005031a024c031851d04f5001628e80350122153401e83d1033a06540598657014e02d401a83bb031a00147ef8a09009500160598005201a03ac061813b04520142002c0b30096001480182010066040a014c3851e9600a201ec03d057603b413c838907260e4432b8195016606340ce80a7009e39f40c0865d016604ac4ce82bb0136190c091805520060adc0704055814e00d40a280b3018a016c28e80550a96051a062cedd0a32390c29280c483030aec05980a7016a013c0c08bc5003e00420c0c0b3014e02d40278181172e402486d906500c63d745d9823517820d6432d82310cd22efc55a84091465060601a81e7024606045e1851b0122031201ec657032a065c05b803c833b00d404641978cae258c32b80b7032b063401880ec832347848698137066506361d48035002d057623c80b480df032c03741519ee204ba084c4f50069041e3cc81531e1e038c1a9833481c322344e64095870a005a043c15103be02ca02ac51d097901260248095179206ec64440418082021c0b2851d00aa03840848041010e0154059815d020e15cc7a586c4820f042402a810708ca2b8a083c05502ba042402080870166400c0718106830f130449f4185830e3aca089c05f035a07045b8408782121194089819100aa0104059859b0826400c7a58086830704c404941138a920154070c0e104f6024a070c05500c704fc049406186aa104202ac0550caa009202ac1710c9e0092020c031004a195401880250c9e00c40b8403f80f2009201cc0410049000602a800123aa00e414a8dcd08fe181c0c686a1136e00d403180f3003e110c0a78dd90f961abc0b885b91fa218d4062827f0225000601c8295006a19540004039831a00fc8ea814f00c200fc8ea80e1096214dc0a7818d00721254062870702e100e601f91d5031a1a844db80e109620f2c23f917d0f9638c401c817080ab0384059403f806a0154048803e80c30e8c0b8400180c200020bfd18f000105be413800081130224000410b821600020b6c1b3000104060808000816302c400040a981520002033c0670001059e1ee80008087010c0004017802e0002037c06f0001022e045800082bf0df4000414da2ba00020a3c2150001050e0a180008233046400041418e6e0002094c61d02d9049e1808000823f41bc00041139bce0002028c05100010416737800081ff391400040f78b220002079c6130001035e3078000819717a400040bd8c3a0c1a04fc2fb000102462508000811b126c000407d85fa0002034c4a50001018e6e680e108fe16b400f84b100d247541f6806280d3013405183e480c7041473e40558146018c32a80550885018e0c68195072e134a02ac04d031a018c224847f2362191c02a40638776063425883e50a6201a40a340618146013403080e107c9018605181911f4e12c46e6851d022601848dd400390c2018c054800280c704bc06d8768807b1b040974003830a192c01a8001807a192c01e8655011a000405189de80030004001811f007a03cc32b89b480bf06fc03e40578332032a020c0410155014e27a851d097a20ec85a84b90a3e22642a680d71b9a10bc7e184a8807b296c094869502da000408f8519000626d41e581490d42295c3278c0109ca180402b40038166000c0b681410c9e02aa001c04d01b6195402080248003000c08f800100bd000e000800301460502001c19d000600040a08dcd0a3a00040ce81670672194c0898acd030628c45118def149d000651e883b013e02f40cc8a3d0146059c19c819d0a3a044c00083a9126600f4029850f033a059c08f816d032e024428d8af901fe05fa01ec09f000228f428e84f5097a0cb419480f7097219346e686750866) (ReplayFast.packedGroup 6 0xb22002c003006a00cc00a800501520244058864f01660c2c009801b110642fc00fc06507d9004e0018035015200cc327830b01663d2c022400580260054002804b000602cc010807f003e000c072800d02c5008602380b2800b005400290d50005005601f80139e3a0132001c4650026013478e84650005003e0f3800b8066037c01c805b062e052c30f817d0325000e001800b019e04dc01a8029001e00c40558091212a014404c82111db200840af80891131003e00591ef0005002e00c8012801300d401484eb0155000e01a80910026006402a80310632066401a8033026e01740548029009a07cc2618025002a000c0368b451776351c004832b23ae0dcc6fe8d1f047a34dc146800a801332e45a28073177601b40188199006a00cc21385ef015a074401d812123da1b7c36780a50576005c1f34003826e00c40cc80350066009c5848b8b195201c4001842700be093405682f703a20aec1538008800732a401991d7001e37f40ac80031941009e0198179165a2b6403a802723ae003c6fe8159164a000e56082bf0005009e0188199006a00cc213824d23d60bdc05682bb057e0f9c592802d066100560198137006a02a4012804d0052017401884eb00a2005c03e801501fa00f2012c54b00ba015409b804d03e6009c030802500620c6401a8029065a0ca403180cd060a098c03381d1023e136c1f88ed880cf013401981e501fa036401b4063806a00cc09e83e70e4e00f41438127178635ac5a58d3b1a42036420c80bb0c2a362a012c0350049018601a8033059a19646f18de1020a055a013c03106520cb402684c3006a00a4054805d00aa066401982450cb2018409e8ac10006018c0ab81d100ce44b411c823b023e01ac01384051db1019e1228035005200cc004806718b6349c69f833f0071019e0338069051a2b6415f8b2480d32e8415f8d1480cf15a401a80331236019c5d28b7f067e2ed2033c2bf1a5e314409091ed1c2e1b82031c383233a1ffa030c0310632066401a8033050e03340a0814d07ce1c9c8ce8d211786352c3ff80bf00150176285805980c6046c28b813880ab00d400c81cf00a70134046805880330064026403d87ce00f2027c4eb0b6101361c080aa806b119401a811702120b22022c01f009500d601a864f02e500ce32880450066004a023c47115c500ce232804d00a60f441c28035009e01140598047002e435402e8032808f013402983d10c56013c8388385006a195c02280b3100e023404a8055008d014e01a804508ca045c022804f0166023486a81b9030a403c008404782c2011a027c651008a001401f404d807e011632b865d015500fe0118012804b2b040a1401f9d6a06b40df8186803b04b400e869502e20034438804f0122007c012801d001a1b0c01f886b1cd61acc3e88651011a1934344876c804b003401f802510e100fe00f886e804b013c00f8025007e011442e810110c6191c13c8091003a12ac297886b1cd638543bb83931c422194068804c808b007c012801d000a027201fc03f011e00340278339007e02c402285df003e007434a804f10de21c443684ab1b860eec06980f3089a01363268874808b013c046403f90f21a8400e401f803a1a543278170803b013c014887c800f007c00e8006805f00347ba400780823f9415b80d51dbe3c1c8a880bd215e070c271802900620724003835901a5007600f80d5005e00741c4402f832207c4017801f009a03ec130803f0cba0dca01fc04d0c9e03ea017c191003e013400686a901f613ac0c881c9003e19740f880d509b603c46f8864f0cb208dc0774023801a059200fc1cd21a604fc06a907708ca12f2006c01f00c2003428e91bb00d2045a00fc0530069003600f800d008a00a2006c00d004600bc0338069004a1ce4232806f0a19008e011802f802637340dc800c8047373403c806907c23f3c435400d859204240118061005e02cc0068010805f008c03481dc801b008c23285670ce602445048061007e0034017403f8ce606640308155070a00fc1558106807f19cc0cc87a3004a01dc5af402380f6119404b854d004604d408a8657052600fa03dc01320660b22034c07902b6007c0124065819609d4085809f023202040bf83e91092001201cd1d5136e1a840994029805205bc32a8039009900a6051802880c7146428d8a0e805301840b28012802300a4008406181fe028c32b80d7237614748d48dcd0dca420c034806109ee018c04583e480c7195405180670049018628e91bb0a9a0734231405f9962031c654403d810e152401e80b3010e013402f80ab01ce009202fc03d0166079427584db0912119a01ec199002500be0b881290161004e09282c90166004c3398061033d004e00c8013014602cc01e900f00260b2402f802f1e96018c0b891bb0966249402d80650a3205ea031c13b010e1944785866f0ce20fb41968d2d05ba099c2b0405f89ea0012009c2c9007a403c0598019004a043c09e8041010e3d2c00983e907d6194401a81428027004c06b808d0282032c05c403d859213ac01e402f821a00ba027c0f5025100f6232854d08ca3d2c1208025007a10447b1835508d60e4201ec4651e9613d4120803d0166019401a8091015d00f6761850c805f05840d040298226017c5bd81ab1875004607081a2800b06340318279000a)) (q (ReplayFast.packedGroup 3 0x1c04f8160801700cc001820f006a1194048808d001a397400580b300b20122007c54b006a00cc83280431e35002e0198003041e00d40294009806a002400180a90045002601a80290016002401f400b8006004400581371f62038c019820f006a003401f80ab0f5e1aa40b481cd010a0234027846700d6144c290800f0e4e03cc176400f801603a40078010801700cc001801103ce010401a800d007e02ac0e681cb19ce04f40828727002a002c0098465006d005628984bc802702ac26180568023001401a8028800b119400c8003000a038c01780b30026001401981110021004e01983e9000a000c01a816d0276) (ReplayFast.packedGroup 2 0xe8035000200a400240018012000c01a800b070a001c00b8000800f000c00581cd006600d4014801e800305840068011006a000c00581cd001202cc0148007070e00cc0b3800f20ca0e1410790a9046e00ac00080f7213d00460018035011a3972003c0090006002c0e68033006a00a41f683850322))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25292 : (runProg 6 (evenMask 217) (s25292,get4 s25292 0) p25292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h96 h104 h106 h111 h112 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25292 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4204 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5582,Z864,Z864⟩,⟨(R u106 Z1746 106),Z7114,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z213 65),(R Z4850 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1065 117),Z5730,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2001 u40 40),Z7274,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u64 Z3170 64)⟩,⟨⟨Z514,Z5047,Z514,Z514⟩,⟨Z1221,Z6768,Z1221,Z1221⟩,⟨Z2319,Z7464,Z2319,Z2319⟩,Z3503⟩,⟨⟨Z664,Z5304,Z664,Z664⟩,⟨Z1473,(R Z6914 u111 111),Z1473,Z1473⟩,⟨Z2666,(R Z7760 u111 111),Z2666,Z2666⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4449 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z5602 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1833 4),Z7168,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u64 Z2877 64)⟩,⟨⟨Z281,(R (R Z4924 u32 32) u96 96),Z281,Z281⟩,⟨Z1113,Z5835,Z1113,Z1113⟩,⟨(R u112 (R u104 Z2070 104) 112),Z7328,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5102 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,Z6802,Z1305,Z1305⟩,⟨(R u112 Z2377 112),Z7535,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3568⟩,⟨⟨Z709,Z5394,Z709,Z709⟩,⟨Z1518,Z6955,Z1518,Z1518⟩,Z2713,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4504,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5630 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z7198,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z345 4),Z4978,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1137,Z6253,Z1137,Z1137⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z7366,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,Z3357⟩,⟨⟨(R u68 Z592 68),Z5191,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1352,Z6841,Z1352,Z1352⟩,⟨(R Z2424 u48 48),(R Z7640 u111 111),(R Z2424 u48 48),(R Z2424 u48 48)⟩,Z3596⟩,⟨⟨Z725,Z5462,Z725,Z725⟩,⟨Z1566,Z7004,Z1566,Z1566⟩,(R u117 Z2740 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,Z7238,Z1949,Z1949⟩,Z3052⟩,⟨⟨(R u65 Z415 65),Z5004,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1175,Z6737,Z1175,Z1175⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7431 u111 111),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3428⟩,⟨⟨(R Z646 u78 78),(R (R Z5245 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1417 u32 32),Z6885,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2602,Z7688,Z2602,Z2602⟩,Z3684⟩,⟨⟨(R Z755 u111 111),(R (R Z5518 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1598,Z7063,Z1598,Z1598⟩,(R u53 Z2763 53),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4369 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z891,Z5586,Z891,Z891⟩,⟨Z1782,Z7123,Z1782,Z1782⟩,(R u53 Z2821 53)⟩,⟨⟨Z225,(R Z4868 u78 78),Z225,Z225⟩,⟨Z1082,Z5750,Z1082,Z1082⟩,⟨(R u104 Z2010 104),(R Z7287 u111 111),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3204⟩,⟨⟨Z519,Z5053,Z519,Z519⟩,⟨Z1231,Z6775,Z1231,Z1231⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z7479,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3530⟩,⟨⟨Z668,(R (R Z5327 u32 32) u96 96),Z668,Z668⟩,⟨(R (R Z1495 u89 89) u125 125),Z6923,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2677,Z7778,Z2677,Z2677⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4454 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z948,(R (R Z5607 u32 32) u96 96),Z948,Z948⟩,⟨(R u104 (R u68 Z1851 68) 104),Z7178,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,Z2898⟩,⟨⟨Z316,Z4932,Z316,Z316⟩,⟨Z1118,Z5856,Z1118,Z1118⟩,⟨(R u104 Z2079 104),Z7339,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3319⟩,⟨⟨(R u4 Z563 4),(R (R Z5116 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,Z6820,Z1326,Z1326⟩,⟨(R u112 Z2388 112),Z7576,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3578⟩,⟨⟨Z713,Z5427,Z713,Z713⟩,⟨Z1531,Z6972,Z1531,Z1531⟩,Z2717,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4724,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5640 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z7216,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4983 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1151,Z6513,Z1151,Z1151⟩,⟨Z2196,Z7379,Z2196,Z2196⟩,Z3378⟩,⟨⟨Z603,(R (R Z5222 u32 32) u96 96),Z603,Z603⟩,⟨(R Z1364 u59 59),Z6846,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7649 u111 111),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3620⟩,⟨⟨Z732,Z5487,Z732,Z732⟩,⟨Z1571,(R Z7031 u111 111),Z1571,Z1571⟩,(R u117 Z2751 117),Z3881⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4824 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1023,Z5677,Z1023,Z1023⟩,⟨Z1959,Z7246,Z1959,Z1959⟩,(R u64 Z3071 64)⟩,⟨⟨Z440,Z5011,Z440,Z440⟩,⟨Z1179,Z6744,Z1179,Z1179⟩,⟨(R (R Z2268 u42 42) u48 48),Z7439,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3456⟩,⟨⟨(R Z650 u78 78),Z5263,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1435,Z6891,Z1435,Z1435⟩,⟨(R Z2609 u113 113),Z7695,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3722⟩,⟨⟨(R Z779 u32 32),Z5531,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1602 u96 96),Z7070,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u117 Z2783 117),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4425 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,(R (R Z5592 u32 32) u96 96),Z901,Z901⟩,⟨Z1814,Z7133,Z1814,Z1814⟩,(R u117 Z2835 117)⟩,⟨⟨Z248,(R Z4882 u78 78),Z248,Z248⟩,⟨Z1095,Z5794,Z1095,Z1095⟩,⟨(R Z2029 u111 111),Z7296,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z540,(R (R Z5060 u32 32) u96 96),Z540,Z540⟩,⟨(R u57 Z1239 57),Z6782,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R Z7486 u111 111),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3540⟩,⟨⟨Z672,(R (R Z5344 u32 32) u96 96),Z672,Z672⟩,⟨(R (R Z1499 u89 89) u125 125),Z6934,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2697,Z7813,Z2697,Z2697⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4460 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,(R (R Z5621 u32 32) u96 96),Z958,Z958⟩,⟨(R u68 Z1859 68),(R Z7185 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2916 57)⟩,⟨⟨Z328,(R (R Z4953 u32 32) u96 96),Z328,Z328⟩,⟨Z1124,Z5865,Z1124,Z1124⟩,⟨(R u106 Z2173 106),Z7349,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3335⟩,⟨⟨(R u68 Z577 68),(R (R Z5122 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6827,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2414,Z7586,Z2414,Z2414⟩,Z3583⟩,⟨⟨Z717,(R (R Z5434 u32 32) u96 96),Z717,Z717⟩,⟨(R (R Z1547 u78 78) u96 96),Z6982,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u53 Z2725 53),Z3860⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4743 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R (R Z5644 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z7223,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u68 Z372 68),(R (R Z4988 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1158,Z6718,Z1158,Z1158⟩,⟨(R Z2212 u59 59),(R Z7392 u111 111),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3388⟩,⟨⟨Z620,(R (R Z5235 u32 32) u96 96),Z620,Z620⟩,⟨Z1373,Z6859,Z1373,Z1373⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7665,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3671⟩,⟨⟨Z737,Z5508,Z737,Z737⟩,⟨Z1590,Z7042,Z1590,Z1590⟩,(R u53 Z2755 53),Z3885⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1041 53),Z5686,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 Z1965 104),Z7253,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u123 Z3088 123)⟩,⟨⟨(R Z464 u42 42),Z5027,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1186,Z6749,Z1186,Z1186⟩,⟨(R u112 Z2274 112),Z7448,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3469⟩,⟨⟨Z656,Z5281,Z656,Z656⟩,⟨(R Z1443 u96 96),Z6902,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2634 u59 59),(R Z7724 u111 111),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3732⟩,⟨⟨(R u112 Z791 112),Z5555,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u65 Z1689 65),Z7077,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2787 117),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4437 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,(R (R Z5596 u32 32) u96 96),Z911,Z911⟩,⟨Z1818,Z7148,Z1818,Z1818⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z276 u78 78),(R Z4898 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1104,Z5815,Z1104,Z1104⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7303,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u64 Z3221 64)⟩,⟨⟨Z545,Z5088,Z545,Z545⟩,⟨Z1288,Z6789,Z1288,Z1288⟩,⟨Z2358,Z7513,Z2358,Z2358⟩,Z3547⟩,⟨⟨Z705,(R (R Z5349 u32 32) u96 96),Z705,Z705⟩,⟨Z1508,Z6941,Z1508,Z1508⟩,⟨Z2705,(R Z7843 u111 111),Z2705,Z2705⟩,Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4465 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z968,(R (R Z5626 u32 32) u96 96),Z968,Z968⟩,⟨(R u68 Z1864 68),Z7192,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2927 57)⟩,⟨⟨Z333,Z4968,Z333,Z333⟩,⟨Z1128,Z5981,Z1128,Z1128⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z7358,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,Z3351⟩,⟨⟨(R u68 Z586 68),(R (R Z5126 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1341,Z6834,Z1341,Z1341⟩,⟨Z2418,(R Z7594 u111 111),Z2418,Z2418⟩,Z3591⟩,⟨⟨Z721,(R (R Z5441 u32 32) u96 96),Z721,Z721⟩,⟨(R (R Z1552 u78 78) u96 96),Z6996,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2732 53),Z3873⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4749 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R (R Z5648 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z7231,Z1942,Z1942⟩,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4998,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1164,Z6727,Z1164,Z1164⟩,⟨(R u123 Z2235 123),Z7419,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3422⟩,⟨⟨Z640,(R (R Z5241 u32 32) u96 96),Z640,Z640⟩,⟨(R Z1388 u89 89),Z6874,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2582,Z7678,Z2582,Z2582⟩,Z3679⟩,⟨⟨Z745,(R (R Z5513 u32 32) u96 96),Z745,Z745⟩,⟨Z1594,Z7053,Z1594,Z1594⟩,(R u53 Z2759 53),(R (R (R Z3999 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1058 117),Z5722,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z7261,Z1977,Z1977⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u106 Z482 106),Z5034,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1208 u32 32),Z6760,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,Z7457,Z2295,Z2295⟩,Z3489⟩,⟨⟨Z660,Z5289,Z660,Z660⟩,⟨Z1469,Z6907,Z1469,Z1469⟩,⟨Z2649,Z7744,Z2649,Z2649⟩,Z3738⟩,⟨⟨(R u1 Z817 1),Z5563,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z7086,Z1712,Z1712⟩,(R u53 Z2807 53),(R (R Z4137 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4261 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z869,Z5583,Z869,Z869⟩,⟨(R u106 Z1755 106),Z7116,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z214 65),(R Z4851 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),Z5731,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,(R Z7275 u111 111),Z2003,Z2003⟩,(R u64 Z3171 64)⟩,⟨⟨Z515,Z5048,Z515,Z515⟩,⟨Z1224,Z6769,Z1224,Z1224⟩,⟨Z2320,Z7466,Z2320,Z2320⟩,Z3505⟩,⟨⟨Z665,Z5309,Z665,Z665⟩,⟨Z1475,Z6915,Z1475,Z1475⟩,⟨Z2667,Z7761,Z2667,Z2667⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4450 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R Z5604 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1834 4),Z7173,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u104 Z2891 104)⟩,⟨⟨Z301,Z4926,Z301,Z301⟩,⟨Z1114,Z5836,Z1114,Z1114⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7332,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u4 Z555 4),Z5112,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,Z6809,Z1310,Z1310⟩,⟨(R u106 Z2380 106),(R Z7561 u111 111),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3574⟩,⟨⟨Z710,Z5396,Z710,Z710⟩,⟨Z1519,Z6960,Z1519,Z1519⟩,Z2714,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4508,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5631 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R Z7199 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4979 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1138,Z6449,Z1138,Z1138⟩,⟨Z2189,(R Z7367 u111 111),Z2189,Z2189⟩,Z3359⟩,⟨⟨Z595,(R (R Z5195 u32 32) u96 96),Z595,Z595⟩,⟨Z1355,Z6843,Z1355,Z1355⟩,⟨(R Z2426 u48 48),Z7641,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3603⟩,⟨⟨Z728,Z5480,Z728,Z728⟩,⟨Z1568,Z7005,Z1568,Z1568⟩,(R u117 Z2741 117),Z3878⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),Z5654,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z1952 104),Z7239,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u64 Z3064 64)⟩,⟨⟨(R u65 Z418 65),Z5008,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1176,Z6738,Z1176,Z1176⟩,⟨(R (R Z2265 u42 42) u48 48),Z7432,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3430⟩,⟨⟨(R Z647 u78 78),(R (R Z5246 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1419 u32 32),Z6886,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2605,Z7692,Z2605,Z2605⟩,Z3686⟩,⟨⟨(R Z756 u111 111),(R (R Z5519 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1599,Z7064,Z1599,Z1599⟩,(R u117 Z2780 117),(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4370 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z892,(R (R Z5587 u32 32) u96 96),Z892,Z892⟩,⟨Z1787,Z7124,Z1787,Z1787⟩,(R u53 Z2822 53)⟩,⟨⟨Z228,(R Z4875 u78 78),Z228,Z228⟩,⟨Z1087,Z5751,Z1087,Z1087⟩,⟨(R u104 Z2013 104),Z7288,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z526,Z5056,Z526,Z526⟩,⟨(R Z1232 u96 96),(R Z6776 u111 111),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z7480 u111 111),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3531⟩,⟨⟨Z669,(R (R Z5340 u32 32) u96 96),Z669,Z669⟩,⟨(R (R Z1496 u89 89) u125 125),Z6928,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2683,Z7787,Z2683,Z2683⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4456 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,(R (R Z5617 u32 32) u96 96),Z950,Z950⟩,⟨(R u68 Z1853 68),Z7179,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u104 Z2901 104)⟩,⟨⟨Z321,Z4934,Z321,Z321⟩,⟨Z1119,Z5859,Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z7340 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3323⟩,⟨⟨(R u4 Z564 4),(R (R Z5118 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1328,Z6822,Z1328,Z1328⟩,⟨(R u106 Z2391 106),Z7578,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3579⟩,⟨⟨Z714,Z5429,Z714,Z714⟩,⟨Z1533,Z6973,Z1533,Z1533⟩,(R u53 Z2721 53),Z3839⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z986 4),(R (R Z5641 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z7217,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u68 Z366 68),(R (R Z4985 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1155,Z6713,Z1155,Z1155⟩,⟨Z2198,(R Z7380 u111 111),Z2198,Z2198⟩,Z3382⟩,⟨⟨Z609,Z5231,Z609,Z609⟩,⟨(R Z1365 u59 59),Z6852,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7656,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3637⟩,⟨⟨Z733,Z5500,Z733,Z733⟩,⟨Z1572,Z7032,Z1572,Z1572⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3882⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),Z5678,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z1961 104),Z7248,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3072⟩,⟨⟨Z446,Z5021,Z446,Z446⟩,⟨Z1180,(R Z6745 u111 111),Z1180,Z1180⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7440,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3458⟩,⟨⟨Z653,Z5265,Z653,Z653⟩,⟨Z1436,Z6892,Z1436,Z1436⟩,⟨(R (R Z2610 u113 113) u122 122),Z7701,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3725⟩,⟨⟨(R Z780 u48 48),Z5538,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1603 u96 96),Z7071,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u117 Z2784 117),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4428 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z903,(R (R Z5593 u32 32) u96 96),Z903,Z903⟩,⟨Z1815,(R Z7134 u111 111),Z1815,Z1815⟩,(R u117 Z2836 117)⟩,⟨⟨Z249,(R Z4889 u78 78),Z249,Z249⟩,⟨Z1098,Z5795,Z1098,Z1098⟩,⟨(R u104 Z2057 104),Z7297,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z541,Z5069,Z541,Z541⟩,⟨(R u57 Z1242 57),Z6783,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2348,Z7490,Z2348,Z2348⟩,Z3543⟩,⟨⟨Z675,(R (R Z5346 u32 32) u96 96),Z675,Z675⟩,⟨Z1500,Z6935,Z1500,Z1500⟩,⟨Z2699,(R Z7824 u111 111),Z2699,Z2699⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4461 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z964,(R (R Z5622 u32 32) u96 96),Z964,Z964⟩,⟨(R u68 Z1860 68),Z7186,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2917 57)⟩,⟨⟨Z329,Z4963,Z329,Z329⟩,⟨Z1125,Z5866,Z1125,Z1125⟩,⟨(R u106 Z2175 106),(R Z7350 u111 111),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3337⟩,⟨⟨(R u68 Z580 68),(R (R Z5123 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6829,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2415,Z7588,Z2415,Z2415⟩,Z3585⟩,⟨⟨Z718,(R (R Z5435 u32 32) u96 96),Z718,Z718⟩,⟨(R Z1548 u96 96),Z6983,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2728 53),Z3861⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4746 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R (R Z5645 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R Z7224 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4989 u32 32) u96 96),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1160,Z6719,Z1160,Z1160⟩,⟨(R Z2215 u59 59),Z7393,(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3412⟩,⟨⟨Z637,(R (R Z5236 u32 32) u96 96),Z637,Z637⟩,⟨(R u123 Z1374 123),Z6861,(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2560,Z7669,Z2560,Z2560⟩,Z3674⟩,⟨⟨Z739,(R (R Z5509 u32 32) u96 96),Z739,Z739⟩,⟨Z1591,Z7043,Z1591,Z1591⟩,(R u53 Z2756 53),Z3886⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),Z5704,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 Z1966 104),(R Z7254 u111 111),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3098⟩,⟨⟨(R Z466 u42 42),Z5028,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1203 u32 32),Z6752,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7449,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3470⟩,⟨⟨Z657,Z5282,Z657,Z657⟩,⟨(R Z1445 u96 96),Z6904,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2635 u59 59),(R Z7727 u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3733⟩,⟨⟨(R u112 Z793 112),Z5556,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u65 Z1692 65),Z7078,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2788 117),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4440 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,(R (R Z5597 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1822 4),Z7154,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2848 117)⟩,⟨⟨Z277,(R Z4901 u78 78),Z277,Z277⟩,⟨Z1107,Z5816,Z1107,Z1107⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z7304 u111 111),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R Z3237 u59 59)⟩,⟨⟨Z546,(R (R Z5089 u32 32) u96 96),Z546,Z546⟩,⟨Z1299,(R Z6790 u111 111),Z1299,Z1299⟩,⟨Z2368,Z7518,Z2368,Z2368⟩,Z3548⟩,⟨⟨Z706,(R (R Z5350 u32 32) u96 96),Z706,Z706⟩,⟨Z1509,Z6942,Z1509,Z1509⟩,⟨Z2707,(R Z7846 u111 111),Z2707,Z2707⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4466 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z969,(R (R Z5627 u32 32) u96 96),Z969,Z969⟩,⟨Z1871,Z7193,Z1871,Z1871⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z335 4),Z4975,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,Z5989,Z1129,Z1129⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z7359 u111 111),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,Z3352⟩,⟨⟨(R u68 Z587 68),Z5169,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1346,Z6835,Z1346,Z1346⟩,⟨Z2419,Z7601,Z2419,Z2419⟩,Z3593⟩,⟨⟨Z722,(R (R Z5442 u32 32) u96 96),Z722,Z722⟩,⟨Z1553,Z6997,Z1553,Z1553⟩,(R u53 Z2735 53),Z3874⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4750 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R (R Z5649 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u40 40),Z7234,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z387,Z4999,Z387,Z387⟩,⟨Z1169,Z6732,Z1169,Z1169⟩,⟨(R (R Z2237 u105 105) u111 111),Z7424,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3424⟩,⟨⟨Z641,(R (R Z5242 u32 32) u96 96),Z641,Z641⟩,⟨Z1398,(R Z6878 u111 111),Z1398,Z1398⟩,⟨Z2583,(R Z7682 u111 111),Z2583,Z2583⟩,Z3680⟩,⟨⟨Z748,(R (R Z5515 u32 32) u96 96),Z748,Z748⟩,⟨Z1595,Z7056,Z1595,Z1595⟩,(R u53 Z2760 53),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1059 117),Z5723,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1990,(R Z7262 u111 111),Z1990,Z1990⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z487 u78 78),Z5035,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1212,(R Z6761 u111 111),Z1212,Z1212⟩,⟨Z2299,(R Z7458 u111 111),Z2299,Z2299⟩,Z3491⟩,⟨⟨Z661,Z5290,Z661,Z661⟩,⟨Z1470,Z6908,Z1470,Z1470⟩,⟨Z2658,Z7746,Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u65 Z840 65),Z5564,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u42 42),Z7098,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2808 53),(R (R Z4140 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4262 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z5584,Z882,Z882⟩,⟨Z1761,Z7118,Z1761,Z1761⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z218 65),(R Z4854 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),Z5746,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2004 104),Z7283,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u64 Z3174 64)⟩,⟨⟨Z517,Z5049,Z517,Z517⟩,⟨(R Z1229 u96 96),Z6770,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2321,Z7470,Z2321,Z2321⟩,Z3527⟩,⟨⟨Z666,(R (R Z5314 u32 32) u96 96),Z666,Z666⟩,⟨Z1476,Z6917,Z1476,Z1476⟩,⟨Z2668,(R Z7763 u111 111),Z2668,Z2668⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4452 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5605 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1838 4),Z7176,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u104 Z2895 104)⟩,⟨⟨Z302,Z4928,Z302,Z302⟩,⟨Z1116,Z5837,Z1116,Z1116⟩,⟨(R u112 (R u104 Z2073 104) 112),Z7333,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u4 Z557 4),Z5114,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1311,Z6814,Z1311,Z1311⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7567,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3575⟩,⟨⟨Z711,Z5411,Z711,Z711⟩,⟨Z1520,Z6967,Z1520,Z1520⟩,Z2715,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4640,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5638 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z7200,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4980 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1141,Z6453,Z1141,Z1141⟩,⟨Z2191,Z7373,Z2191,Z2191⟩,Z3373⟩,⟨⟨Z599,Z5207,Z599,Z599⟩,⟨Z1358,Z6844,Z1358,Z1358⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7647,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3611⟩,⟨⟨Z729,Z5485,Z729,Z729⟩,⟨Z1569,(R Z7006 u111 111),Z1569,Z1569⟩,(R u117 Z2744 117),Z3879⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),Z5655,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z1954 104),Z7244,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u65 Z424 65),Z5009,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,Z6739,Z1177,Z1177⟩,⟨(R Z2266 u42 42),Z7434,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3446⟩,⟨⟨(R Z648 u78 78),Z5254,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1420 u32 32),Z6888,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7693,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3719⟩,⟨⟨(R Z757 u111 111),(R (R Z5520 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1600 u96 96),(R Z7065 u111 111),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u117 Z2781 117),(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4372 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R (R Z5589 u32 32) u96 96),Z895,Z895⟩,⟨Z1802,(R Z7125 u111 111),Z1802,Z1802⟩,(R u117 Z2833 117)⟩,⟨⟨Z237,(R Z4880 u78 78),Z237,Z237⟩,⟨Z1088,Z5752,Z1088,Z1088⟩,⟨Z2016,(R Z7290 u111 111),Z2016,Z2016⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z532,Z5058,Z532,Z532⟩,⟨(R Z1233 u96 96),Z6777,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7483 u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3534⟩,⟨⟨Z670,(R (R Z5341 u32 32) u96 96),Z670,Z670⟩,⟨(R Z1497 u125 125),(R Z6929 u111 111),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2693,(R Z7791 u111 111),Z2693,Z2693⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4457 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z954,(R (R Z5619 u32 32) u96 96),Z954,Z954⟩,⟨(R u68 Z1854 68),Z7181,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u104 Z2904 104)⟩,⟨⟨Z323,Z4935,Z323,Z323⟩,⟨Z1120,Z5860,Z1120,Z1120⟩,⟨(R u57 Z2100 57),Z7341,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3325⟩,⟨⟨(R u4 Z566 4),(R (R Z5119 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1331,Z6825,Z1331,Z1331⟩,⟨Z2412,Z7580,Z2412,Z2412⟩,Z3581⟩,⟨⟨Z715,(R (R Z5431 u32 32) u96 96),Z715,Z715⟩,⟨Z1535,Z6978,Z1535,Z1535⟩,(R u53 Z2722 53),Z3840⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4740 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R (R Z5642 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),Z7220,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4986 u32 32) u96 96),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1156,Z6715,Z1156,Z1156⟩,⟨Z2207,Z7388,Z2207,Z2207⟩,Z3385⟩,⟨⟨Z611,Z5233,Z611,Z611⟩,⟨(R Z1367 u59 59),Z6854,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7657 u111 111),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3647⟩,⟨⟨Z734,Z5505,Z734,Z734⟩,⟨Z1573,(R Z7034 u111 111),Z1573,Z1573⟩,Z2753,Z3883⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),Z5682,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z1963 104),Z7250,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z3076 u59 59)⟩,⟨⟨Z452,Z5025,Z452,Z452⟩,⟨Z1181,Z6746,Z1181,Z1181⟩,⟨(R u106 Z2270 106),(R Z7441 u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3465⟩,⟨⟨Z654,Z5266,Z654,Z654⟩,⟨(R Z1441 u96 96),Z6897,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7702 u111 111),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3727⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5540,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1604 u96 96),Z7072,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u117 Z2785 117),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4433 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R (R Z5594 u32 32) u96 96),Z905,Z905⟩,⟨Z1816,Z7141,Z1816,Z1816⟩,(R u117 Z2845 117)⟩,⟨⟨Z251,(R Z4891 u78 78),Z251,Z251⟩,⟨Z1100,Z5807,Z1100,Z1100⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7298,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3211⟩,⟨⟨Z543,Z5072,Z543,Z543⟩,⟨(R u57 Z1245 57),Z6784,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2356,Z7497,Z2356,Z2356⟩,Z3545⟩,⟨⟨Z677,(R (R Z5347 u32 32) u96 96),Z677,Z677⟩,⟨Z1506,Z6936,Z1506,Z1506⟩,⟨Z2703,(R Z7827 u111 111),Z2703,Z2703⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4462 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,(R (R Z5623 u32 32) u96 96),Z966,Z966⟩,⟨(R u104 (R u68 Z1862 68) 104),Z7190,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u57 Z2918 57)⟩,⟨⟨Z330,Z4964,Z330,Z330⟩,⟨Z1126,Z5867,Z1126,Z1126⟩,⟨(R u106 Z2177 106),Z7353,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3339⟩,⟨⟨(R u68 Z581 68),(R (R Z5124 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6830,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2416,Z7592,Z2416,Z2416⟩,Z3586⟩,⟨⟨Z719,(R (R Z5439 u32 32) u96 96),Z719,Z719⟩,⟨(R (R Z1549 u78 78) u96 96),Z6988,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u53 Z2729 53),Z3866⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4747 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z7225,Z1919,Z1919⟩,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u68 Z377 68),(R (R Z4990 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1161,Z6721,Z1161,Z1161⟩,⟨(R u123 Z2223 123),(R Z7395 u111 111),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3413⟩,⟨⟨Z638,(R (R Z5238 u32 32) u96 96),Z638,Z638⟩,⟨(R u123 Z1386 123),Z6865,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2576,(R Z7670 u111 111),Z2576,Z2576⟩,Z3675⟩,⟨⟨Z742,(R (R Z5510 u32 32) u96 96),Z742,Z742⟩,⟨Z1592,Z7046,Z1592,Z1592⟩,(R u53 Z2757 53),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),Z5705,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1968,Z7258,Z1968,Z1968⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z469,Z5032,Z469,Z469⟩,⟨Z1205,Z6754,Z1205,Z1205⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z7450 u111 111),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3471⟩,⟨⟨Z658,Z5284,Z658,Z658⟩,⟨(R Z1446 u96 96),Z6905,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2639 u59 59),(R Z7730 u111 111),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3735⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5557,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),(R Z7079 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2789 117),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4445 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,(R (R Z5599 u32 32) u96 96),Z914,Z914⟩,⟨(R u4 Z1827 4),Z7163,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2859⟩,⟨⟨(R Z279 u78 78),(R (R Z4908 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1108,Z5831,Z1108,Z1108⟩,⟨(R u112 (R u104 Z2065 104) 112),Z7305,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u123 Z3255 123)⟩,⟨⟨(R u4 Z548 4),Z5100,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,Z6791,Z1300,Z1300⟩,⟨(R u112 (R u106 Z2375 106) 112),Z7522,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3550⟩,⟨⟨Z707,(R (R Z5351 u32 32) u96 96),Z707,Z707⟩,⟨Z1510,(R Z6943 u111 111),Z1510,Z1510⟩,⟨Z2709,(R Z7849 u111 111),Z2709,Z2709⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4467 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R (R Z5628 u32 32) u96 96),Z970,Z970⟩,⟨(R u53 Z1874 53),Z7195,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u4 Z339 4),Z4976,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1134,(R Z6017 u111 111),Z1134,Z1134⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z7363,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,Z3353⟩,⟨⟨(R u68 Z589 68),Z5189,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1347,(R Z6836 u111 111),Z1347,Z1347⟩,⟨Z2420,Z7638,Z2420,Z2420⟩,Z3594⟩,⟨⟨Z723,Z5453,Z723,Z723⟩,⟨Z1564,(R Z6998 u111 111),Z1564,Z1564⟩,(R u53 Z2736 53),Z3875⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R (R Z5650 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1947 u40 40),(R Z7235 u111 111),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u1 Z389 1),Z5000,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1172,Z6733,Z1172,Z1172⟩,⟨Z2242,Z7425,Z2242,Z2242⟩,Z3425⟩,⟨⟨Z644,(R (R Z5243 u32 32) u96 96),Z644,Z644⟩,⟨Z1403,Z6879,Z1403,Z1403⟩,⟨Z2585,Z7683,Z2585,Z2585⟩,Z3682⟩,⟨⟨(R Z753 u111 111),(R (R Z5516 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1596,Z7057,Z1596,Z1596⟩,(R u53 Z2761 53),(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1062 117),Z5724,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,Z7263,Z1995,Z1995⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z493,Z5042,Z493,Z493⟩,⟨Z1215,Z6764,Z1215,Z1215⟩,⟨Z2316,Z7459,Z2316,Z2316⟩,Z3498⟩,⟨⟨Z662,Z5291,Z662,Z662⟩,⟨Z1471,Z6912,Z1471,Z1471⟩,⟨(R u123 Z2659 123),Z7749,(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z3741⟩,⟨⟨(R u65 Z849 65),Z5565,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),Z7103,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2809 53),(R (R Z4201 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4318 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,Z5585,Z885,Z885⟩,⟨Z1776,Z7119,Z1776,Z1776⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z219 65),(R Z4858 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1076,Z5749,Z1076,Z1076⟩,⟨(R u104 Z2007 104),(R Z7284 u111 111),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3183⟩,⟨⟨Z518,Z5052,Z518,Z518⟩,⟨(R Z1230 u96 96),Z6774,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2330,Z7472,Z2330,Z2330⟩,Z3528⟩,⟨⟨Z667,Z5325,Z667,Z667⟩,⟨Z1487,Z6921,Z1487,Z1487⟩,⟨Z2671,Z7764,Z2671,Z2671⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4453 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R (R Z5606 u32 32) u96 96),Z942,Z942⟩,⟨(R u68 Z1848 68),Z7177,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u104 Z2897 104)⟩,⟨⟨Z303,Z4929,Z303,Z303⟩,⟨Z1117,Z5855,Z1117,Z1117⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7334,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z5115 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1325,Z6819,Z1325,Z1325⟩,⟨(R u112 (R u106 Z2386 106) 112),Z7574,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3577⟩,⟨⟨Z712,(R (R Z5418 u32 32) u96 96),Z712,Z712⟩,⟨(R Z1521 u32 32),(R Z6968 u111 111),(R Z1521 u32 32),(R Z1521 u32 32)⟩,Z2716,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4717,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5639 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z7211,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z4982 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1146,Z6493,Z1146,Z1146⟩,⟨Z2194,(R Z7374 u111 111),Z2194,Z2194⟩,Z3375⟩,⟨⟨Z602,(R (R Z5209 u32 32) u96 96),Z602,Z602⟩,⟨(R Z1363 u59 59),(R Z6845 u111 111),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u112 Z2493 112),Z7648,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3613⟩,⟨⟨Z731,Z5486,Z731,Z731⟩,⟨Z1570,(R Z7028 u111 111),Z1570,Z1570⟩,(R u117 Z2745 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1018,Z5661,Z1018,Z1018⟩,⟨Z1957,(R Z7245 u111 111),Z1957,Z1957⟩,(R u64 Z3070 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5010,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1178,Z6743,Z1178,Z1178⟩,⟨(R Z2267 u48 48),Z7435,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3455⟩,⟨⟨(R Z649 u78 78),Z5257,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1422,Z6890,Z1422,Z1422⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7694 u111 111),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3721⟩,⟨⟨Z758,Z5529,Z758,Z758⟩,⟨(R Z1601 u96 96),Z7066,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u117 Z2782 117),(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4421 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,(R (R Z5590 u32 32) u96 96),Z899,Z899⟩,⟨Z1813,Z7128,Z1813,Z1813⟩,(R u117 Z2834 117)⟩,⟨⟨Z243,(R Z4881 u78 78),Z243,Z243⟩,⟨Z1090,Z5793,Z1090,Z1090⟩,⟨Z2022,Z7295,Z2022,Z2022⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z538,Z5059,Z538,Z538⟩,⟨(R Z1234 u96 96),Z6781,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7484,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3538⟩,⟨⟨Z671,(R (R Z5343 u32 32) u96 96),Z671,Z671⟩,⟨(R (R Z1498 u89 89) u125 125),Z6933,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2694,Z7792,Z2694,Z2694⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4458 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R (R Z5620 u32 32) u96 96),Z956,Z956⟩,⟨(R u104 (R u68 Z1857 68) 104),Z7184,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R Z2907 u128 128)⟩,⟨⟨Z327,(R (R Z4939 u32 32) u96 96),Z327,Z327⟩,⟨Z1123,Z5861,Z1123,Z1123⟩,⟨(R u57 Z2102 57),Z7343,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3331⟩,⟨⟨(R u68 Z574 68),(R (R Z5121 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1335 u89 89),(R Z6826 u111 111),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2413,Z7584,Z2413,Z2413⟩,Z3582⟩,⟨⟨Z716,(R (R Z5432 u32 32) u96 96),Z716,Z716⟩,⟨Z1544,(R Z6979 u111 111),Z1544,Z1544⟩,(R u53 Z2724 53),Z3854⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4742 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R (R Z5643 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z7222,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u68 Z371 68),(R (R Z4987 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1157,Z6716,Z1157,Z1157⟩,⟨(R Z2210 u59 59),(R Z7389 u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3386⟩,⟨⟨Z615,Z5234,Z615,Z615⟩,⟨Z1372,Z6858,Z1372,Z1372⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7660,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3651⟩,⟨⟨Z736,Z5506,Z736,Z736⟩,⟨(R Z1576 u32 32),Z7038,(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u53 Z2754 53),Z3884⟩⟩,⟨⟨⟨Z175,(R (R (R Z4829 u32 32) u78 78) u96 96),Z175,Z175⟩,⟨(R u53 Z1038 53),Z5684,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z1964 104),Z7252,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u123 Z3086 123)⟩,⟨⟨(R Z462 u42 42),Z5026,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1182,Z6748,Z1182,Z1182⟩,⟨(R u112 Z2273 112),Z7444,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3467⟩,⟨⟨Z655,Z5267,Z655,Z655⟩,⟨(R Z1442 u96 96),Z6901,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2613,Z7714,Z2613,Z2613⟩,Z3729⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z5541,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u1 Z1663 1),Z7073,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2786 117),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4436 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R (R Z5595 u32 32) u96 96),Z908,Z908⟩,⟨Z1817,Z7143,Z1817,Z1817⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z275 u78 78),(R Z4895 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1101,Z5813,Z1101,Z1101⟩,⟨(R u104 Z2059 104),Z7302,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u64 Z3219 64)⟩,⟨⟨Z544,(R (R Z5075 u32 32) u96 96),Z544,Z544⟩,⟨(R u57 Z1248 57),Z6788,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2357,Z7508,Z2357,Z2357⟩,Z3546⟩,⟨⟨Z678,(R (R Z5348 u32 32) u96 96),Z678,Z678⟩,⟨Z1507,Z6937,Z1507,Z1507⟩,⟨Z2704,Z7828,Z2704,Z2704⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4464 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,(R (R Z5624 u32 32) u96 96),Z967,Z967⟩,⟨(R u104 (R u68 Z1863 68) 104),Z7191,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u57 Z2926 57)⟩,⟨⟨Z332,(R (R Z4966 u32 32) u96 96),Z332,Z332⟩,⟨Z1127,Z5872,Z1127,Z1127⟩,⟨(R u106 Z2180 106),Z7357,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3341⟩,⟨⟨(R u68 Z583 68),(R (R Z5125 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6831,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2417,Z7593,Z2417,Z2417⟩,Z3589⟩,⟨⟨Z720,(R (R Z5440 u32 32) u96 96),Z720,Z720⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6989 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2731 53),Z3868⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4748 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R Z5647 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z7229,Z1924,Z1924⟩,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4994,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1163,Z6722,Z1163,Z1163⟩,⟨(R u123 Z2225 123),Z7407,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3417⟩,⟨⟨Z639,(R (R Z5239 u32 32) u96 96),Z639,Z639⟩,⟨(R u123 Z1387 123),Z6867,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2581,Z7671,Z2581,Z2581⟩,Z3677⟩,⟨⟨Z743,(R (R Z5512 u32 32) u96 96),Z743,Z743⟩,⟨Z1593,Z7049,Z1593,Z1593⟩,(R u53 Z2758 53),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1056 117),Z5717,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z7260,Z1975,Z1975⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u106 Z476 106),Z5033,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1207 u32 32),Z6755,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7451,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3472⟩,⟨⟨Z659,Z5288,Z659,Z659⟩,⟨Z1447,Z6906,Z1447,Z1447⟩,⟨(R u123 Z2648 123),Z7737,(R u123 Z2648 123),(R u123 Z2648 123)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),Z5558,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7080,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2805,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4446 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5600 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1828 4),(R Z7167 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u64 Z2868 64)⟩,⟨⟨(R Z280 u78 78),Z4918,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1110,Z5834,Z1110,Z1110⟩,⟨(R u112 (R u104 Z2067 104) 112),Z7316,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z551 4),Z5101,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,Z6798,Z1302,Z1302⟩,⟨(R u112 Z2376 112),Z7527,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3566⟩,⟨⟨Z708,Z5370,Z708,Z708⟩,⟨Z1517,Z6944,Z1517,Z1517⟩,Z2710,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4468 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5629 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z7197,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z340 4),Z4977,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1135,Z6197,Z1135,Z1135⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7365,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3355⟩,⟨⟨(R u68 Z590 68),Z5190,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1349,Z6839,Z1349,Z1349⟩,⟨Z2421,Z7639,Z2421,Z2421⟩,Z3595⟩,⟨⟨Z724,Z5461,Z724,Z724⟩,⟨Z1565,Z7002,Z1565,Z1565⟩,(R u117 Z2737 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4765 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R (R Z5651 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u40 40),Z7236,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u123 Z3050 123)⟩,⟨⟨(R u1 Z398 1),Z5003,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1174,Z6736,Z1174,Z1174⟩,⟨(R (R Z2263 u42 42) u48 48),Z7430,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3427⟩,⟨⟨Z645,(R (R Z5244 u32 32) u96 96),Z645,Z645⟩,⟨(R Z1415 u32 32),Z6884,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2598,(R Z7685 u111 111),Z2598,Z2598⟩,Z3683⟩,⟨⟨(R Z754 u111 111),(R (R Z5517 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1597,Z7058,Z1597,Z1597⟩,(R u53 Z2762 53),Z4056⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4846 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),Z5729,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1998 u40 40),Z7268,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3158⟩,⟨⟨Z512,Z5044,Z512,Z512⟩,⟨Z1218,Z6767,Z1218,Z1218⟩,⟨Z2318,Z7461,Z2318,Z2318⟩,Z3501⟩,⟨⟨Z663,Z5303,Z663,Z663⟩,⟨Z1472,Z6913,Z1472,Z1472⟩,⟨(R Z2662 u113 113),(R Z7751 u111 111),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3756⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5576,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1744,Z7108,Z1744,Z1744⟩,(R u53 Z2810 53),(R (R Z4202 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25292 ok25292)
