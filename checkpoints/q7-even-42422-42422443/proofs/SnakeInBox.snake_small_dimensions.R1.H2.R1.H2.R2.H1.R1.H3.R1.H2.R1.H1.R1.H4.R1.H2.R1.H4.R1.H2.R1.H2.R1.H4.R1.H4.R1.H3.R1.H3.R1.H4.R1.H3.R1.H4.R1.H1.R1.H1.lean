import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s38577 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8389566549) (lf 936831191234347030) (lf 90117)) (node (lf 55528894341157) (lf 810742499852582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592311) (lf 9371783759039157452854) (lf 4362592311) (lf 4362592311)) (node (lf 9076770979996205891734) (lf 1022418281489170468) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1646745) (lf 3162371) (lf 855771894291857440) (lf 1646745)) (node (lf 12550758563) (lf 14228185172) (lf 12550758563) (lf 12550758563)) (node (lf 55531042054213) (lf 9298113881832055013440) (lf 55531042054213) (lf 55531042054213)) (node (lf 1827031) (lf 1022435875822960708) (lf 1827031) (lf 1827031))) (node (node (lf 10403111059) (lf 3473717) (lf 936849882932019256) (lf 10403111059)) (node (lf 3557187619) (lf 7822257251347178405932) (lf 3557187619) (lf 3557187619)) (node (lf 1663115) (lf 8486529212276024311894) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 7674521152677973508110) (lf 1908841) (lf 1908841))) (node (node (lf 981886983751221386) (lf 3359067) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076653869361651925158) (lf 981902372551442478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698586323) (lf 124804099702798) (lf 14698586323) (lf 14698586323)) (node (lf 15906676909) (lf 7231862348601457147924) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1138823) (lf 7986798679) (lf 6493974574551758274586) (lf 1138823)) (node (lf 8412526040113757855876) (lf 1105966) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200686117051) (lf 131953610063926) (lf 140200686117051) (lf 140200686117051)) (node (lf 977398781112287384) (lf 1022424878693253158) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 13624369291) (lf 3178765) (lf 8560280130087163756576) (lf 13624369291)) (node (lf 97318390292621) (lf 1144034161180262490) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172896167501956) (lf 9298194946625347829824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 122060556402896) (lf 999920070199853148) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 12147957909) (lf 3506491) (lf 8560280143281303289912) (lf 12147957909)) (node (lf 31339638579221) (lf 116559775957036) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724033677) (lf 139652607492186) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461608) (lf 720654009731645454) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 120957017686156) (lf 3424615) (lf 120957017686156) (lf 120957017686156)) (node (lf 101717107974313) (lf 7084369478396991160372) (lf 101717107974313) (lf 101717107974313)) (node (lf 102762089264516544363790356) (lf 124804502355988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089199) (lf 882786895388966932) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1220741) (lf 2089211) (lf 8191183115727181119514) (lf 1220741)) (node (lf 8486322021408760414342) (lf 1080966174076698682) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592305) (lf 9371864826031473524794) (lf 4362592305) (lf 4362592305)) (node (lf 1810525) (lf 101161714024504) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 3178785) (lf 990882084149493796) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1144046255204073479) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4899528773) (lf 119860458373196) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 7674638245168773726220) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1253401) (lf 3342661) (lf 8117450202418946539582) (lf 1253401)) (node (lf 134702322458773) (lf 139649520484396) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966988943) (lf 9372081028500401651824) (lf 14966988943) (lf 14966988943)) (node (lf 1958125) (lf 7010591488410552565774) (lf 1958125) (lf 1958125))) (node (node (lf 6375858203) (lf 3457393) (lf 6375858203) (lf 6375858203)) (node (lf 33539064422427) (lf 8486367063997741006900) (lf 33539064422427) (lf 33539064422427)) (node (lf 134704470204565) (lf 1022425977131155478) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 693636810013884438) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 335897) (lf 8523604031) (lf 7231871362397781671968) (lf 335897)) (node (lf 12416524455) (lf 1144019867394883648) (lf 12416524455) (lf 12416524455)) (node (lf 106115624272048) (lf 9372026955618059157562) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810645) (lf 124808529051708) (lf 1810645) (lf 1810645))) (node (node (lf 10805715087) (lf 3326247) (lf 8191345251910836518950) (lf 10805715087)) (node (lf 106114751766697) (lf 11543101484) (lf 106114751766697) (lf 106114751766697)) (node (lf 15638012101) (lf 9371909876321398472788) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 8560226075896518934540) (lf 1892455) (lf 1892455))) (node (node (lf 12416393365) (lf 3342673) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407757334) (lf 1080966172666970158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712333) (lf 1022425976460066828) (lf 1712333) (lf 1712333)) (node (lf 7584194661) (lf 5903633724897170210836) (lf 7584194661) (lf 7584194661))) (node (node (lf 1319057) (lf 3441021) (lf 1319057) (lf 1319057)) (node (lf 68723839311931) (lf 119858847760436) (lf 68723839311931) (lf 68723839311931)) (node (lf 119311441748167) (lf 1022407286104293408) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 6789140491931134230550) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 286727) (lf 7852433461) (lf 1044917583901851670) (lf 286727)) (node (lf 99517145063587) (lf 11543830572) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523358271) (lf 9371810780636921724982) (lf 8523358271) (lf 8523358271)) (node (lf 48934106603593) (lf 1022424878559035428) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1006739467) (lf 3416479) (lf 8117423164328507850784) (lf 1006739467)) (node (lf 33538124898341) (lf 1035945571099918422) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115941660810297348) (lf 9298122889031309770816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587355) (lf 1022431477910601798) (lf 17114587355) (lf 17114587355))) (node (node (lf 14161240211) (lf 3473719) (lf 7674701319752812838968) (lf 14161240211)) (node (lf 3959840803) (lf 9297996777246626889772) (lf 3959840803) (lf 3959840803)) (node (lf 51132727140421) (lf 126458199326806) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454227529) (lf 8559964868217642598414) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094669) (lf 3490139) (lf 10403094669) (lf 10403094669)) (node (lf 9076653868811560468630) (lf 14630469678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134467) (lf 1022435872199081998) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 8560036929110215540756) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1204363) (lf 17114783975) (lf 7674566195271317061658) (lf 1204363)) (node (lf 56628540203047) (lf 954862086109429812) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019871287689398) (lf 9372080996614564446262) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 104576584825608357357961290) (lf 1022438072832983078) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 9887652990688889487364) (lf 3326221) (lf 6789194542823244169252) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 15301927012) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 138551351017536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122060287901856) (lf 5903597691702104670220) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 7822230218758660702340) (lf 3277117) (lf 999903577189630012) (lf 7822230218758660702340)) (node (lf 33538930286613) (lf 9371909854331165917228) (lf 33538930286613) (lf 33538930286613)) (node (lf 8707854109071898132676) (lf 131956697071716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992018976014504) (lf 8117288046444081840142) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 6375612443) (lf 3211625) (lf 6375612443) (lf 6375612443)) (node (lf 106115288703145) (lf 7527109350565335220276) (lf 106115288703145) (lf 106115288703145)) (node (lf 121510599237843) (lf 1022431474555158548) (lf 121510599237843) (lf 121510599237843)) (node (lf 7584161873) (lf 7231979442191768993812) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 188423) (lf 8389566557) (lf 999883785980313626) (lf 188423)) (node (lf 2751782949) (lf 1144016568389681157) (lf 2751782949) (lf 2751782949)) (node (lf 4362575921) (lf 9371900854828492554298) (lf 4362575921) (lf 4362575921)) (node (lf 68725718556749) (lf 1022435875017654328) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1187857) (lf 3293473) (lf 8191345250811324891172) (lf 1187857)) (node (lf 1450033) (lf 16912449543) (lf 1450033) (lf 1450033)) (node (lf 5436416069) (lf 126457528238156) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132933) (lf 828739301277106188) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5972893719) (lf 3260743) (lf 8191345265104976052286) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 864790088797028398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14966907023) (lf 1022398488668962828) (lf 14966907023) (lf 14966907023)) (node (lf 1941675) (lf 936826793187835918) (lf 1941675) (lf 1941675))) (node (node (lf 6375858191) (lf 3424627) (lf 6375858191) (lf 6375858191)) (node (lf 94905178124558541550600218) (lf 9371810779537410097204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9002984002601856041108) (lf 1022439171270885398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958547) (lf 8191048005539336503318) (lf 958547) (lf 958547)))) (node (node (node (lf 1187975) (lf 1148555360443678942) (lf 6789194540624220913696) (lf 1187975)) (node (lf 15637749925) (lf 963882479503720524) (lf 15637749925) (lf 15637749925)) (node (lf 106115221553312) (lf 7822338327135587500096) (lf 106115221553312) (lf 106115221553312)) (node (lf 139103053717709) (lf 124809334456380) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 11879456909) (lf 3522861) (lf 8560118009296671146032) (lf 11879456909)) (node (lf 132503030833297) (lf 7084360466799689891884) (lf 132503030833297) (lf 132503030833297)) (node (lf 1663051) (lf 8855464092651374805076) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 6493920524759159963662) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14564139161) (lf 3490133) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091751) (lf 918839882200645678) (lf 105015777091751) (lf 105015777091751)) (node (lf 1974481) (lf 1022439170599796748) (lf 1974481) (lf 1974481)) (node (lf 8389501029) (lf 8117243013746342936596) (lf 8389501029) (lf 8389501029))) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 125356405981236) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610110881943) (lf 87967574491168) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 7674638250666331865110) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 548875) (lf 16443547861) (lf 8191210135125922136086) (lf 548875)) (node (lf 99517413531813) (lf 1144008872412823596) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341807) (lf 116560447045686) (lf 4228341807) (lf 4228341807)) (node (lf 1549287205854838808) (lf 1022438072698765348) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 9597722763) (lf 3547567) (lf 8191237162221244547104) (lf 9597722763)) (node (lf 26941055082509) (lf 1135024762902249558) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 9298140903429819285568) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967087265) (lf 1044959921408114758) (lf 14967087265) (lf 14967087265))) (node (node (lf 46732801155093) (lf 3227961) (lf 7674728341350577111096) (lf 46732801155093)) (node (lf 12148170915) (lf 105564659515436) (lf 12148170915) (lf 12148170915)) (node (lf 100344827939109294114947140) (lf 139652339056726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960348811304) (lf 693632411967373326) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14832378005) (lf 3375461) (lf 14832378005) (lf 14832378005)) (node (lf 31339772813337) (lf 15435874350) (lf 31339772813337) (lf 31339772813337)) (node (lf 8043744303020015894674) (lf 1022399588717477908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735143) (lf 8117360107336654782484) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1597587) (lf 16577781943) (lf 6789194537325686030362) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1144013270325116980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 139650796044470) (lf 9298023806540972556346) (lf 139650796044470) (lf 139650796044470)) (node (lf 104576584825607806998102042) (lf 124806381404208) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9887797121270329483268) (lf 3277077) (lf 8191147092427720228900) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 15436128358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503794375) (lf 8043735291414593568844) (lf 15503794375) (lf 15503794375)) (node (lf 811075) (lf 8191020978444014092300) (lf 811075) (lf 811075))) (node (node (lf 118207768879251) (lf 3522881) (lf 999907975236206652) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 9371927868729675431980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 9372081021903331885156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909411) (lf 8117306060842591354894) (lf 909411) (lf 909411))) (node (node (lf 4228128783) (lf 3342697) (lf 4228128783) (lf 4228128783)) (node (lf 864792845495992472) (lf 8855274923874838855732) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 117112149942421) (lf 1022405086409916438) (lf 117112149942421) (lf 117112149942421)) (node (lf 111225344864161882050265136) (lf 8191291198819703324692) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1237127) (lf 114852565098911132447113276) (lf 8191210137324945391642) (lf 1237127)) (node (lf 3288670245) (lf 963875882433953856) (lf 3288670245) (lf 3288670245)) (node (lf 4362543137) (lf 9371909862027747311674) (lf 4362543137) (lf 4362543137)) (node (lf 1810651) (lf 104460248924220) (lf 1810651) (lf 1810651))) (node (node (lf 5435957263) (lf 3195173) (lf 7010591501604692099110) (lf 5435957263)) (node (lf 35737416622121) (lf 17046683655) (lf 35737416622121) (lf 35737416622121)) (node (lf 7047094345) (lf 138552156323916) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 8191183108030599725068) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3825475609) (lf 3440973) (lf 8191345269503022563398) (lf 3825475609)) (node (lf 34638441930791) (lf 1144013269854748718) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071978771065159822) (lf 1022407284762116108) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958059) (lf 8117423154432903200782) (lf 1958059) (lf 1958059))) (node (node (lf 10551960982613441822734) (lf 3252619) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 105015911211163) (lf 9371864822732938641460) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232775721031) (lf 1022413882771505178) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 6789122477532624715798) (lf 974899) (lf 974899)))) (node (node (node (lf 1187973) (lf 9408965512754617893054) (lf 8117360113933724549152) (lf 1187973)) (node (lf 1400875) (lf 13690830855) (lf 1400875) (lf 1400875)) (node (lf 13624713411) (lf 8855355995265201438784) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 1022424880303865918) (lf 1826911) (lf 1826911))) (node (node (lf 14027202705) (lf 3457327) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 1080969475564863656) (lf 8043591158634331406380) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6107521091) (lf 9298239993616737894484) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 8191020979543525720078) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 50031738707979) (lf 3473751) (lf 50031738707979) (lf 50031738707979)) (node (lf 135802102669479) (lf 1135012667535654958) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432081) (lf 1022399588314824718) (lf 14027432081) (lf 14027432081)) (node (lf 8389500973) (lf 6789122476433113088020) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476967587) (lf 3473791) (lf 11476967587) (lf 11476967587)) (node (lf 11658630518499585720364) (lf 9298239976024551850036) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 122609976631447) (lf 1022425977802244128) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 8560081966206000955414) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023543) (lf 8191327228716233981974) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 131950455947310) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216672815) (lf 9371909859828724056118) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564384969) (lf 1022418281623388198) (lf 14564384969) (lf 14564384969))) (node (node (lf 10403045515) (lf 3227913) (lf 8560226086891635212320) (lf 10403045515)) (node (lf 90673421184014633310388236) (lf 14630821978) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 9298185939426093072448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832836817) (lf 1044959922079203408) (lf 14832836817) (lf 14832836817))) (node (node (lf 10182981059645083369476) (lf 3359035) (lf 8117504242315940200504) (lf 10182981059645083369476)) (node (lf 12282388627) (lf 8043699245025388494892) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 126458467762266) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 8191048001141289992206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 990879889287708812) (lf 3506533) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11511025036863824265240) (lf 1144046255204073518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51133264076821) (lf 1022408384810631188) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114734831) (lf 7969822183543728963604) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 172037) (lf 1040507) (lf 8560081968405024210970) (lf 172037)) (node (lf 127005875314855) (lf 1080963975053443126) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592317) (lf 8043699252721969889338) (lf 4362592317) (lf 4362592317)) (node (lf 9224371956933029675162) (lf 1022435874480783408) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11611021453) (lf 3211543) (lf 8117396144929766834212) (lf 11611021453)) (node (lf 34637904994343) (lf 16107217008) (lf 34637904994343) (lf 34637904994343)) (node (lf 127008023044291) (lf 8486466156383682871372) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 7674566187574735667212) (lf 1859779) (lf 1859779))) (node (node (lf 963853893275631750) (lf 3195205) (lf 999920069864292412) (lf 963853893275631750)) (node (lf 99517816152213) (lf 131952938975276) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966988999) (lf 139653412798566) (lf 14966988999) (lf 14966988999)) (node (lf 811083) (lf 8117360104038119899150) (lf 811083) (lf 811083))) (node (node (lf 4228079639) (lf 3457387) (lf 4228079639) (lf 4228079639)) (node (lf 1531963) (lf 7527136372163099492404) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 82470016352278) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 8560289130689348747284) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 204805) (lf 139105000063196) (lf 6789140497428692369440) (lf 204805)) (node (lf 7046832169) (lf 12885991488) (lf 7046832169) (lf 7046832169)) (node (lf 106115691389089) (lf 9298185936127558189114) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853197) (lf 124807723647036) (lf 14832853197) (lf 14832853197))) (node (node (lf 3288604689) (lf 3162407) (lf 882796790993616934) (lf 3288604689)) (node (lf 62125695672337) (lf 810742494416715820) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564270279) (lf 8412679184486756958292) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 8117423153333391573004) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10805780631) (lf 3211601) (lf 8191345279398627213400) (lf 10805780631)) (node (lf 34638307581975) (lf 1144014369366392878) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418129) (lf 76972458213388) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056363) (lf 8117540248023215046670) (lf 2056363) (lf 2056363))) (node (node (lf 1297071879269580816) (lf 3219847) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1126002723126591642) (lf 9298113875234985246772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232641372183) (lf 1022431474957811738) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 7969714098252183502870) (lf 679987) (lf 679987)))) (node (node (node (lf 1253521) (lf 8389533761) (lf 7010591498306157215776) (lf 1253521)) (node (lf 3959808043) (lf 963886877550231636) (lf 3959808043) (lf 3959808043)) (node (lf 14161633475) (lf 7896161332227578953792) (lf 14161633475) (lf 14161633475)) (node (lf 8523604055) (lf 1022439173955239998) (lf 8523604055) (lf 8523604055))) (node (node (lf 1812127763) (lf 3260721) (lf 8560226095687728234544) (lf 1812127763)) (node (lf 8855301943827363070096) (lf 7084369473998944649260) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14698520779) (lf 8412697199984778100822) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 6493929531958414721038) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14698111115) (lf 3227993) (lf 14698111115) (lf 14698111115)) (node (lf 105015642742935) (lf 1135019264605519918) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107603027) (lf 1022408384407977998) (lf 6107603027) (lf 6107603027)) (node (lf 16175177933) (lf 8117288049742616723476) (lf 16175177933) (lf 16175177933))) (node (node (lf 8338730055520019054755) (lf 3211649) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356244535) (lf 9372080995515052818484) (lf 35738356244535) (lf 35738356244535)) (node (lf 135804116066455) (lf 1022439171941974048) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 8191183113528157863958) (lf 1728691) (lf 1728691)))))) (node (node (node (node (node (lf 548869) (lf 8389566517) (lf 972859988790181910) (lf 548869)) (node (lf 88253503491431971867082756) (lf 810742499986800684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956087) (lf 7527136373262611120182) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002144061472918) (lf 90166597746724) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1646761) (lf 3195139) (lf 990879885126238240) (lf 1646761)) (node (lf 12550758539) (lf 1135023663390621780) (lf 12550758539) (lf 12550758539)) (node (lf 55531042086981) (lf 9371900858127027437632) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587351) (lf 1022438074846249028) (lf 17114587351) (lf 17114587351))) (node (node (lf 12013723795) (lf 3359031) (lf 990893079265771576) (lf 12013723795)) (node (lf 3959873587) (lf 7896044227642150830124) (lf 3959873587) (lf 3959873587)) (node (lf 14698504387) (lf 125358687682646) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 7969669057857863204878) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805797013) (lf 3391835) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651925142) (lf 14362001454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916739) (lf 1022424877082640398) (lf 14295916739) (lf 14295916739)) (node (lf 16980484301) (lf 8117306064141126238228) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1204359) (lf 7986798647) (lf 6789122479731647971354) (lf 1204359)) (node (lf 1368103) (lf 138547525812270) (lf 1368103) (lf 1368103)) (node (lf 140200686117047) (lf 9372026953419035902006) (lf 140200686117047) (lf 140200686117047)) (node (lf 1794139) (lf 1022425978204897318) (lf 1794139) (lf 1794139))) (node (node (lf 7453250302387237781643) (lf 3195149) (lf 8560289137286418513952) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1035953267547095140) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 999920078052524192) (lf 1022439175968505948) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 14295441557) (lf 3522875) (lf 882809985133166652) (lf 14295441557)) (node (lf 33538661834773) (lf 9371900847131911159852) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306155323533) (lf 9372081016405773746266) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 7010483402019495477262) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214813719) (lf 3457383) (lf 2214813719) (lf 2214813719)) (node (lf 101717107974297) (lf 7527091336166825705524) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762974726248130400632852) (lf 1022421578950361108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 990873288056471572) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1351813) (lf 2056411) (lf 8560117997202043240474) (lf 1351813)) (node (lf 1035927981128999046) (lf 12483338298) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738222010417) (lf 7896161328929044070458) (lf 35738222010417) (lf 35738222010417)) (node (lf 51133398294605) (lf 124806918275128) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 3154255887) (lf 3211553) (lf 999889283538452516) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 1144046255808168048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416071) (lf 9298140910026889052236) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 7969786150348663422988) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1677910037) (lf 3162439) (lf 8117504245614475083838) (lf 1677910037)) (node (lf 828761849185206420) (lf 9372080991117006307372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16040730767) (lf 139654889193596) (lf 16040730767) (lf 16040730767)) (node (lf 1941731) (lf 8117396132835138928654) (lf 1941731) (lf 1941731))) (node (node (lf 4228046863) (lf 3482023) (lf 4228046863) (lf 4228046863)) (node (lf 32439015923739) (lf 8855301945472603127860) (lf 32439015923739) (lf 32439015923739)) (node (lf 9003002018649834406084) (lf 1022431474689376278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 7010456384819777716246) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 598041) (lf 115457101795695841518534718) (lf 7674593220167616217120) (lf 598041)) (node (lf 15637749927) (lf 1144019866924613639) (lf 15637749927) (lf 15637749927)) (node (lf 106115624272032) (lf 138550948364346) (lf 106115624272032) (lf 106115624272032)) (node (lf 16980353229) (lf 118753900298300) (lf 16980353229) (lf 16980353229))) (node (node (lf 11879456911) (lf 3375405) (lf 828759092486406192) (lf 11879456911)) (node (lf 132503030833321) (lf 1135001672419229740) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564335817) (lf 8412697198885266473044) (lf 14564335817) (lf 14564335817)) (node (lf 65427989127207) (lf 8191345237617185357836) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14563877013) (lf 3375445) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 12482723886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16174948557) (lf 1022431474018287628) (lf 16174948557) (lf 16174948557)) (node (lf 8389533805) (lf 6493929535256949604372) (lf 8389533805) (lf 8389533805))) (node (node (lf 1581217) (lf 3473789) (lf 1581217) (lf 1581217)) (node (lf 33539064504365) (lf 9298140896832749518900) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441748119) (lf 1022408385615937568) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 738672806287671318) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 548871) (lf 16980549861) (lf 7231979443291280621590) (lf 548871)) (node (lf 99517413499043) (lf 1135001672419213319) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148527) (lf 7822338321638029361206) (lf 34638576148527) (lf 34638576148527)) (node (lf 48934106603545) (lf 1022425978070679588) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1812045835) (lf 3449251) (lf 8191210140623480274976) (lf 1812045835)) (node (lf 24741897609229) (lf 1080981567373705302) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289283) (lf 9371909865326282195008) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114587351) (lf 1022435875957178438) (lf 17114587351) (lf 17114587351))) (node (node (lf 7748434236364146507923) (lf 3506487) (lf 8117423177522647384120) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 9371783753541599313964) (lf 3959840787) (lf 3959840787)) (node (lf 44535388872717) (lf 131955757547606) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227497) (lf 5903651735997144842254) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14832328853) (lf 3539291) (lf 14832328853) (lf 14832328853)) (node (lf 1515577) (lf 1135026961187029038) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 1022438071222370318) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 7305703368091958116372) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1335435) (lf 17114783959) (lf 8117288053041151606810) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 12080685108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019871287689398) (lf 7527136375461634375738) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 104576584825608357357961242) (lf 1044959919260631078) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 9887797105876965343236) (lf 3178773) (lf 792723698397610020) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 1135032459483644004) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027736550504451858438) (lf 139650862661696) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 120960776274080) (lf 7674485122781442850828) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 1237015) (lf 3309885) (lf 990899676335603772) (lf 1237015)) (node (lf 64325524332597) (lf 8855419034664868462636) (lf 64325524332597) (lf 64325524332597)) (node (lf 8117504253868195217548) (lf 9372026978707803340900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893027) (lf 8191075022739054264334) (lf 893027) (lf 893027))) (node (node (lf 2214780943) (lf 3228009) (lf 2214780943) (lf 2214780943)) (node (lf 106115288703129) (lf 7822257255745224917044) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311307530437) (lf 1022435872601735188) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584161841) (lf 7969849205141493235732) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 319495) (lf 8389566525) (lf 7231979445490303877146) (lf 319495)) (node (lf 3288670247) (lf 1144016568389681159) (lf 3288670247) (lf 3288670247)) (node (lf 4362575905) (lf 8855401027962940342330) (lf 4362575905) (lf 4362575905)) (node (lf 14832853205) (lf 990893079735795768) (lf 14832853205) (lf 14832853205))) (node (node (lf 1140973581) (lf 3326241) (lf 6789194543922755797030) (lf 1140973581)) (node (lf 35737416622125) (lf 16912539772) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973286981) (lf 131955086458956) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132901) (lf 7231952416195958210572) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214797333) (lf 3293511) (lf 8191291225207982391364) (lf 2214797333)) (node (lf 1098977826827436180) (lf 981883680853491758) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1071978771065159878) (lf 1022399588180606988) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958115) (lf 990869989521588238) (lf 1958115) (lf 1958115))) (node (node (lf 10551960982613844508694) (lf 3473779) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 94905178115550791936065562) (lf 7822338320538517733428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003002017000365523092) (lf 1044959918186889238) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958515) (lf 8559982887014198624278) (lf 958515) (lf 958515)))) (node (node (node (lf 1253511) (lf 1148555360443678910) (lf 792721499374354464) (lf 1253511)) (node (lf 12416589993) (lf 981896878013235276) (lf 12416589993) (lf 12416589993)) (node (lf 4765294659) (lf 7896125303430559924288) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 122052435230780) (lf 14832804045) (lf 14832804045))) (node (node (lf 14026940557) (lf 3359023) (lf 882802288551755824) (lf 14026940557)) (node (lf 132504104607913) (lf 7527082324569524437036) (lf 132504104607913) (lf 132504104607913)) (node (lf 5167996995) (lf 125358553464916) (lf 5167996995) (lf 5167996995)) (node (lf 108202919607636519910162470) (lf 666610814203101198) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 981890277923356718) (lf 105015777091735) (lf 105015777091735)) (node (lf 1712273) (lf 1044959917515800588) (lf 1712273) (lf 1712273)) (node (lf 7315693645) (lf 8191029990041315360788) (lf 7315693645) (lf 7315693645))) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311925) (lf 9371972909123995729972) (lf 68723839311925) (lf 68723839311925)) (node (lf 135804250415303) (lf 124805307662368) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 7969786155846221561878) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 286739) (lf 16443547829) (lf 8117450180428713984022) (lf 286739)) (node (lf 125905692598437) (lf 105562176487470) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705583) (lf 9371900852629469298742) (lf 69823216705583) (lf 69823216705583)) (node (lf 1549287205720621080) (lf 1022439172210409508) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 10403029131) (lf 3383707) (lf 8117459193125526880288) (lf 10403029131)) (node (lf 33538393350157) (lf 1144031962157006934) (lf 33538393350157) (lf 33538393350157)) (node (lf 125907840344261) (lf 9371927879724791709760) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967054545) (lf 1022435876628267088) (lf 14967054545) (lf 14967054545))) (node (node (lf 10182836929063844724740) (lf 3277113) (lf 7969876246530466807864) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 9298023798844391161900) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 9372081014206750490710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960214593576) (lf 7010456380421731205134) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14832377997) (lf 3391845) (lf 14832377997) (lf 14832377997)) (node (lf 35737953542185) (lf 1135033558256893998) (lf 35737953542185) (lf 35737953542185)) (node (lf 1744981) (lf 1022401787740766228) (lf 1744981) (lf 1744981)) (node (lf 7449927727) (lf 8560081965106489327636) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1597603) (lf 16577650871) (lf 7674638252865355120666) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1144013270459334708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 122610379350227) (lf 1022424879364341808) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 9731940491) (lf 3293461) (lf 828752495416639524) (lf 9731940491)) (node (lf 1062946280693907596) (lf 15436144742) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 127008023060679) (lf 116561923440716) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 7010438364923710062604) (lf 811043) (lf 811043))) (node (node (lf 118209782161559) (lf 3547567) (lf 999913472794427452) (lf 118209782161559)) (node (lf 93091568025196665124454420) (lf 125355869110316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854109071898083468) (lf 131956831289446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007727) (lf 8117315068041846112270) (lf 1007727) (lf 1007727))) (node (node (lf 6375612431) (lf 3359083) (lf 6375612431) (lf 6375612431)) (node (lf 833265998702641304) (lf 102266661453876) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 121510599237829) (lf 1022407285433204758) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192074417) (lf 8560226080294565445652) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1368199) (lf 1139548161054703836) (lf 8560226083593100328986) (lf 1368199)) (node (lf 3825541157) (lf 1080969472611582016) (lf 3825541157) (lf 3825541157)) (node (lf 4362477601) (lf 119859250413626) (lf 4362477601) (lf 4362477601)) (node (lf 139103053766869) (lf 124807320944700) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 2214731789) (lf 3260709) (lf 7231952430489609371686) (lf 2214731789)) (node (lf 62126769446959) (lf 17046757502) (lf 62126769446959) (lf 62126769446959)) (node (lf 7047159881) (lf 139651667968076) (lf 7047159881) (lf 7047159881)) (node (lf 130307497435301) (lf 8560117989505461846028) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5972959257) (lf 3457357) (lf 8191345275000580702288) (lf 5972959257)) (node (lf 65425170178103) (lf 864791188308672558) (lf 65425170178103) (lf 65425170178103)) (node (lf 1071978771065127054) (lf 1022408384273760268) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1859787) (lf 8191210130727875624974) (lf 1859787) (lf 1859787))) (node (node (lf 1318945) (lf 3309943) (lf 1318945) (lf 1318945)) (node (lf 1126004372998078634) (lf 8043735278220454035508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 65427317923927) (lf 84669039607834) (lf 65427317923927) (lf 65427317923927)) (node (lf 1007667) (lf 720658407778156566) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1253509) (lf 8523849841) (lf 8191147090228696973344) (lf 1253509)) (node (lf 3154485291) (lf 13691314252) (lf 3154485291) (lf 3154485291)) (node (lf 14161584323) (lf 112163071557696) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 1022431477373730878) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1204243) (lf 3522863) (lf 7969930285327948841008) (lf 1204243)) (node (lf 1080961228892078224) (lf 98967589650476) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107521035) (lf 138552693194836) (lf 6107521035) (lf 6107521035)) (node (lf 135805324288199) (lf 5682272792713718054926) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12550627475) (lf 3490135) (lf 12550627475) (lf 12550627475)) (node (lf 135802102669463) (lf 1144019866924613678) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948553) (lf 1022401787338113038) (lf 16174948553) (lf 16174948553)) (node (lf 7315497005) (lf 720657308266528788) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013838499) (lf 3506559) (lf 12013838499) (lf 12013838499)) (node (lf 11658900736126696767540) (lf 9372026952319524274228) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 118211661586583) (lf 1022431475360464928) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 828744798835245078) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1138821) (lf 8523800679) (lf 8191345243114743496726) (lf 1138821)) (node (lf 8412490009117514285188) (lf 376837) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341879) (lf 119858981978166) (lf 8523341879) (lf 8523341879)) (node (lf 14564384921) (lf 91266109374502) (lf 14564384921) (lf 14564384921))) (node (node (lf 11476787339) (lf 3260681) (lf 8117540257918819696672) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 14630469639) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 9371972915721065496640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832836769) (lf 1022438076188426328) (lf 14832836769) (lf 14832836769))) (node (node (lf 10182981059645284720644) (lf 3391803) (lf 8191291218610912624696) (lf 10182981059645284720644)) (node (lf 12550824099) (lf 112161729380396) (lf 12550824099) (lf 12550824099)) (node (lf 112713566560397) (lf 131956025983066) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 6125039686479826386958) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 120957017735316) (lf 3539301) (lf 120957017735316) (lf 120957017735316)) (node (lf 11511056563710617518104) (lf 16912449582) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 48933972254741) (lf 1022413882368851988) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974511) (lf 8117396136133673811988) (lf 1974511) (lf 1974511)))) (node (node (node (lf 303109) (lf 1007707) (lf 828746997858500634) (lf 303109)) (node (lf 127005875298467) (lf 12214902838) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356228145) (lf 8855355991966666555450) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956933029609626) (lf 999895880944042032) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 13758505101) (lf 3408159) (lf 8560118002699601379364) (lf 13758505101)) (node (lf 26941189316623) (lf 16107044871) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503909063) (lf 8855401037858544992332) (lf 15503909063) (lf 15503909063)) (node (lf 1859747) (lf 8117288045344570212364) (lf 1859747) (lf 1859747))) (node (node (lf 7896026202252887867526) (lf 3227973) (lf 1044956066809086012) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 9298239971626505338924) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730823) (lf 9372081023002843512934) (lf 16040730823) (lf 16040730823)) (node (lf 811051) (lf 8191147080333092323342) (lf 811051) (lf 811051))) (node (node (lf 6375563287) (lf 3506539) (lf 6375563287) (lf 6375563287)) (node (lf 34638710399027) (lf 7822284277342989189172) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311307415701) (lf 124804636573718) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 5903651740395191353366) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 204817) (lf 1139548161054703836) (lf 738678303845810208) (lf 204817)) (node (lf 7046897705) (lf 12885426183) (lf 7046897705) (lf 7046897705)) (node (lf 106115691323553) (lf 126456320278586) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353243) (lf 108858295500860) (lf 16980353243) (lf 16980353243))) (node (node (lf 5436088337) (lf 3211559) (lf 999890383050080294) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 837764092583591980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15638012103) (lf 8855401042256591503444) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 8191210129628363997196) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 12416393367) (lf 3244369) (lf 8560289170271767347292) (lf 12416393367)) (node (lf 93694038668630720082395158) (lf 864793387331960878) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1513254010118275088) (lf 124803965485068) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1663147) (lf 8191327224318187470862) (lf 1663147) (lf 1663147))) (node (node (lf 12953329817) (lf 3375485) (lf 12953329817) (lf 12953329817)) (node (lf 9224227823600260169882) (lf 9371900851529957670964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038939215151126) (lf 1022435873004388378) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 8117288050842128351254) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1384593) (lf 211114689265728) (lf 8117396142730743578656) (lf 1384593)) (node (lf 11611234467) (lf 981901276059746388) (lf 11611234467) (lf 11611234467)) (node (lf 8338874188302428700867) (lf 8043735284817523802176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070935) (lf 1044959920871243838) (lf 14967070935) (lf 14967070935))) (node (node (lf 10134659219) (lf 3309873) (lf 8560280138883256778800) (lf 10134659219)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 13758980235) (lf 119861129461846) (lf 13758980235) (lf 13758980235)) (node (lf 8781695141208057757862) (lf 6789077437138304417806) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14698373275) (lf 3277145) (lf 14698373275) (lf 14698373275)) (node (lf 135802505322647) (lf 14227767342) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107619411) (lf 1022413881966198798) (lf 6107619411) (lf 6107619411)) (node (lf 16175177901) (lf 8191075026037589147668) (lf 16175177901) (lf 16175177901))) (node (node (lf 1351717) (lf 3309953) (lf 1351717) (lf 1351717)) (node (lf 35738356244527) (lf 7084387493895012302902) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076798002144061571270) (lf 1044959918857977888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 8560117995003019984918) (lf 9224480056518695862450) (lf 9224480056518695862450)))))) (node (node (node (node (node (lf 90119) (lf 7852564565) (lf 990874387568099350) (lf 90119)) (node (lf 88255274378863047984037892) (lf 864785695515344940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 9076798001593970114710) (lf 124805576097828) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7379454317793767374980) (lf 3227907) (lf 999887084515196960) (lf 7379454317793767374980)) (node (lf 1417261) (lf 981902375571374166) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 8855401031261475225664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2089183) (lf 1022439174357893188) (lf 2089183) (lf 2089183))) (node (node (lf 14161207443) (lf 3408183) (lf 999900278654730296) (lf 14161207443)) (node (lf 3691405347) (lf 8043618180232095678508) (lf 3691405347) (lf 3691405347)) (node (lf 14698504331) (lf 9298185951520720978006) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243913) (lf 8117243010447808053262) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805797005) (lf 3440987) (lf 10805797005) (lf 10805797005)) (node (lf 9076626847213796245654) (lf 1135024762163740718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916691) (lf 1022425976594284558) (lf 14295916691) (lf 14295916691)) (node (lf 16980484269) (lf 8560027921910960783380) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1335431) (lf 7986667575) (lf 720660606801412122) (lf 1335431)) (node (lf 30239321546787) (lf 139646432821255) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200551866551) (lf 138550679928886) (lf 140200551866551) (lf 140200551866551)) (node (lf 52233044189211) (lf 1022431475763118118) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1155085) (lf 3244301) (lf 6789149506826970382372) (lf 1155085)) (node (lf 97318390243469) (lf 1035953267681312868) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 9298239982621621616704) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 122060556402848) (lf 1044959922884509788) (lf 122060556402848) (lf 122060556402848))) (node (node (lf 117110136316053) (lf 3195197) (lf 936853181466918972) (lf 117110136316053)) (node (lf 29140480991253) (lf 117659287601196) (lf 29140480991253) (lf 29140480991253)) (node (lf 121509793800333) (lf 126459138850916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1049465172316979368) (lf 7674566188674247294990) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214813711) (lf 3539303) (lf 2214813711) (lf 2214813711)) (node (lf 106115288719529) (lf 100067638165556) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726246480931749908) (lf 1022424877485293588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211049) (lf 999880487445430292) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1613957) (lf 2056379) (lf 855768595756974106) (lf 1613957)) (node (lf 1035927981061849222) (lf 12483354682) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738222010401) (lf 116560715481146) (lf 35738222010401) (lf 35738222010401)) (node (lf 68725718605909) (lf 1022424879901212728) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 3154239499) (lf 3244321) (lf 8191291207615796346916) (lf 3154239499)) (node (lf 91277957943850287122137102) (lf 16912449541) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973286983) (lf 9371927886321861476428) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 8191147079233580695564) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214797335) (lf 3211591) (lf 8191291221909447508030) (lf 2214797335)) (node (lf 1098979476296319140) (lf 819754091852234798) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14966939847) (lf 16845135932) (lf 14966939847) (lf 14966939847)) (node (lf 2056429) (lf 8191183109130111352846) (lf 2056429) (lf 2056429))) (node (node (lf 6375530511) (lf 3359091) (lf 6375530511) (lf 6375530511)) (node (lf 94905178124558541550665770) (lf 105565196386356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8117540287063797563540) (lf 1022435872735952918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367650955440) (lf 7674539171474529533974) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 598057) (lf 140204310388927) (lf 8117315077937450762272) (lf 598057)) (node (lf 11879653541) (lf 1144019867529101376) (lf 11879653541) (lf 11879653541)) (node (lf 106115624206496) (lf 139650460008506) (lf 106115624206496) (lf 106115624206496)) (node (lf 1810637) (lf 124809065988156) (lf 1810637) (lf 1810637))) (node (node (lf 14026940559) (lf 3440941) (lf 8117396151526836600880) (lf 14026940559)) (node (lf 106114751766673) (lf 1144008871808188460) (lf 106114751766673) (lf 106114751766673)) (node (lf 15638077641) (lf 119860995244116) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 5534689832924518449166) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12416458905) (lf 3424597) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091763) (lf 1135009369000722478) (lf 105015777091763) (lf 105015777091763)) (node (lf 1712329) (lf 1022435872064864268) (lf 1712329) (lf 1712329)) (node (lf 7584194637) (lf 675621311992741908) (lf 7584194637) (lf 7584194637))) (node (node (lf 12953329817) (lf 3506557) (lf 12953329817) (lf 12953329817)) (node (lf 68723570860085) (lf 9371927873127721943092) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610110881991) (lf 1022413883174158368) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 7010510428015306260502) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 155659) (lf 16980549845) (lf 7674701301061115166742) (lf 155659)) (node (lf 125905692565667) (lf 1135001673158066220) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341815) (lf 112162400469046) (lf 4228341815) (lf 4228341815)) (node (lf 12691760790363645214744) (lf 1022431475628900388) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 2885787659) (lf 3482023) (lf 7674728328156437577760) (lf 2885787659)) (node (lf 33538124898317) (lf 14362386518) (lf 33538124898317) (lf 33538124898317)) (node (lf 125907840311491) (lf 8855419045659984740416) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967087321) (lf 1022438074980466758) (lf 14967087321) (lf 14967087321))) (node (node (lf 1220629) (lf 3522871) (lf 8191210153817619808312) (lf 1220629)) (node (lf 12282405043) (lf 8043645201829859950636) (lf 12282405043) (lf 12282405043)) (node (lf 51132727140365) (lf 9298239994716249522262) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807456308923179341512744) (lf 6493947546356924235790) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14832328845) (lf 3318163) (lf 14832328845) (lf 14832328845)) (node (lf 35737953558581) (lf 15301640238) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698569923) (lf 1022439170734014478) (lf 14698569923) (lf 14698569923)) (node (lf 8523751535) (lf 7674638249566820237332) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1597579) (lf 17114783927) (lf 8191075029336124031002) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 12080701492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650863194298) (lf 7896071256936496496698) (lf 139650863194298) (lf 139650863194298)) (node (lf 104576584825608357357895706) (lf 1022418282294476848) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 81000834017446539126980612) (lf 3195157) (lf 7231916400593078714404) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1144039658604183652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12027736550504384708614) (lf 9372081002112122585152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 827491) (lf 6493920523659648335884) (lf 827491) (lf 827491))) (node (node (lf 5838921751) (lf 3326269) (lf 999906875724562492) (lf 5838921751)) (node (lf 31339638464533) (lf 119858310889516) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 138553766936676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893003) (lf 8560009904213916385294) (lf 893003) (lf 893003))) (node (node (lf 4228128791) (lf 3260777) (lf 4228128791) (lf 4228128791)) (node (lf 7084382990303170461848) (lf 7896044232040197341236) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311307530389) (lf 1022438071625023508) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129454063665) (lf 8117423157731438084116) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 581639) (lf 8389500989) (lf 7674701303260138422298) (lf 581639)) (node (lf 3825541159) (lf 1144016568994218042) (lf 3825541159) (lf 3825541159)) (node (lf 35737953509409) (lf 117660227125306) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853197) (lf 1044959920468590648) (lf 14832853197) (lf 14832853197))) (node (node (lf 2214731791) (lf 3424547) (lf 8191147093527231856678) (lf 2214731791)) (node (lf 26941189365777) (lf 17046683653) (lf 26941189365777) (lf 26941189365777)) (node (lf 7047028805) (lf 9298239989218691383372) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644037) (lf 7674674273965792755724) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3825410069) (lf 3342663) (lf 8191345268403510935620) (lf 3825410069)) (node (lf 1098979476296204436) (lf 12080021550) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 999913480043151502) (lf 1022401787203895308) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056431) (lf 999877188910546958) (lf 2056431) (lf 2056431))) (node (node (lf 10551960982613844508686) (lf 3506547) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 94905178124557991190806554) (lf 7896125296833490157620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003002018649834291348) (lf 1022405086678351898) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974947) (lf 6125039690877872898070) (lf 974947) (lf 974947)))) (node (node (node (lf 1384583) (lf 1148555360443547838) (lf 7231916398394055458848) (lf 1384583)) (node (lf 15637815465) (lf 1080976069815566412) (lf 15637815465) (lf 15637815465)) (node (lf 97322144410151951708749891) (lf 8043699256020504772672) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16980353237) (lf 127550328954940) (lf 16980353237) (lf 16980353237))) (node (node (lf 11879587985) (lf 3408175) (lf 999895880608219184) (lf 11879587985)) (node (lf 132504104607889) (lf 7822230229749414133804) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107537483) (lf 126458065109076) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 7674512145478718750734) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 6107127819) (lf 3408215) (lf 6107127819) (lf 6107127819)) (node (lf 135802505339063) (lf 1080969471201902638) (lf 135802505339063) (lf 135802505339063)) (node (lf 14027432137) (lf 1022398488803180558) (lf 14027432137) (lf 14027432137)) (node (lf 7315693613) (lf 8559964871516177481748) (lf 7315693613) (lf 7315693613))) (node (node (lf 87650737709102135901454371) (lf 3408255) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723839311917) (lf 126455917625396) (lf 68723839311917) (lf 68723839311917)) (node (lf 119311441649815) (lf 1022421579755667488) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 8117360108436166410262) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 548883) (lf 16443416757) (lf 8191237156723686408214) (lf 548883)) (node (lf 125906229469349) (lf 126452897726510) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 117659958689846) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 1044959919126413348) (lf 14564384981) (lf 14564384981))) (node (node (lf 11476770955) (lf 3178761) (lf 8560181050895361425440) (lf 11476770955)) (node (lf 33538124849165) (lf 1080983766396960858) (lf 33538124849165) (lf 33538124849165)) (node (lf 125908377215173) (lf 8855464081656258527296) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967054497) (lf 1022438075651555408) (lf 14967054497) (lf 14967054497))) (node (node (lf 10182981044251920580612) (lf 3309881) (lf 8117450199120411656248) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 9371810775139363586092) (lf 12550856883) (lf 12550856883)) (node (lf 100344827939107644646129676) (lf 125358956118106) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404901) (lf 7674539167076483022862) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14832279693) (lf 3424613) (lf 14832279693) (lf 14832279693)) (node (lf 94298575369917379513745432) (lf 16107044910) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 46734814781461) (lf 1022405086275698708) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735087) (lf 7010591491709087449108) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 7158066364012550996100) (lf 1144050110474928310) (lf 8117360110635189665818) (lf 7158066364012550996100)) (node (lf 100616656707747) (lf 864791193073483830) (lf 100616656707747) (lf 100616656707747)) (node (lf 35738356260913) (lf 7822338323837052616762) (lf 35738356260913) (lf 35738356260913)) (node (lf 122610245066907) (lf 1022425978875985968) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11610988683) (lf 3326229) (lf 7010591500505180471332) (lf 11610988683)) (node (lf 1062944631225090188) (lf 1144040758115811430) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430036163) (lf 9298113888429124780108) (lf 14430036163) (lf 14430036163)) (node (lf 1876195) (lf 7010456379322219577356) (lf 1876195) (lf 1876195))) (node (node (lf 118209782145171) (lf 3490115) (lf 1044949469739221052) (lf 118209782145171)) (node (lf 101716973740197) (lf 9371972904725949218860) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966989003) (lf 9298240003512342544486) (lf 14966989003) (lf 14966989003)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387))) (node (node (lf 6375858209) (lf 3391851) (lf 6375858209) (lf 6375858209)) (node (lf 864792845495894168) (lf 9297996781644673400884) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134705007239381) (lf 1022408384944848918) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507191877809) (lf 8191345242015231868948) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1630343) (lf 139105000128748) (lf 8191345245313766752282) (lf 1630343)) (node (lf 7046766629) (lf 1080969472745799744) (lf 7046766629) (lf 7046766629)) (node (lf 96716463925156082222497824) (lf 9298140900131284402234) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 14832853205) (lf 138001460478012) (lf 14832853205) (lf 14832853205))) (node (node (lf 3288473613) (lf 3309861) (lf 8191183122324250886182) (lf 3288473613)) (node (lf 62125695672361) (lf 1144052852273938439) (lf 62125695672361) (lf 62125695672361)) (node (lf 13490512069) (lf 9372081008709192351820) (lf 13490512069) (lf 13490512069)) (node (lf 134705543946405) (lf 855760899175579660) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5973155865) (lf 3490125) (lf 8560280156475442823248) (lf 5973155865)) (node (lf 31339772698647) (lf 981884780365135918) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978770662473870) (lf 1022413881831981068) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1859755) (lf 8191237152325639897102) (lf 1859755) (lf 1859755))) (node (node (lf 4362346521) (lf 3449251) (lf 4362346521) (lf 4362346521)) (node (lf 1126004372998078618) (lf 8412670159695316156468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232775720983) (lf 124804905009178) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 7010483406417541988374) (lf 811091) (lf 811091)))) (node (node (node (lf 1384581) (lf 8523849793) (lf 8560081971703559094304) (lf 1384581)) (node (lf 3020251171) (lf 1135019265344110668) (lf 3020251171) (lf 3020251171)) (node (lf 13624729795) (lf 9298077853035035983936) (lf 13624729795) (lf 13624729795)) (node (lf 6376087639) (lf 1022435875420307518) (lf 6376087639) (lf 6376087639))) (node (node (lf 1543675923) (lf 3211569) (lf 8117504237917893689392) (lf 1543675923)) (node (lf 1080969475564863632) (lf 9297969755648862617644) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1679563) (lf 139652204838996) (lf 1679563) (lf 1679563)) (node (lf 128108608413863) (lf 5903633721598635327502) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14698111123) (lf 3178841) (lf 14698111123) (lf 14698111123)) (node (lf 105015642841239) (lf 954875276826345518) (lf 105015642841239) (lf 105015642841239)) (node (lf 16174948497) (lf 1022405085873045518) (lf 16174948497) (lf 16174948497)) (node (lf 16175177957) (lf 7231844334202947633172) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476983971) (lf 3539327) (lf 11476983971) (lf 11476983971)) (node (lf 11658900736126696718380) (lf 138550545711156) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 122609976533143) (lf 1022435873407041568) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 7010591492808599076886) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1204357) (lf 8523800663) (lf 8560280124589605617686) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1089582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 125356540198966) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 124805710315558) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624270987) (lf 3293449) (lf 8191327234213792120864) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 14630838362) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670170696942895236) (lf 8855473088855513284672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832771233) (lf 1022439175700070488) (lf 14832771233) (lf 14832771233))) (node (node (lf 12147925139) (lf 3440955) (lf 8117540271112959230008) (lf 12147925139)) (node (lf 12550824083) (lf 9298077842039919706156) (lf 12550824083) (lf 12550824083)) (node (lf 121510062301381) (lf 9298239996915272777818) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388457) (lf 6493974567954688507918) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 120957017735308) (lf 3359079) (lf 120957017735308) (lf 120957017735308)) (node (lf 11511056563710483300376) (lf 17046683694) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 51132995510293) (lf 1022418280415428628) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718439) (lf 8560117993903508357140) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 565253) (lf 1007675) (lf 7010591495007622332442) (lf 565253)) (node (lf 819747502366670982) (lf 12214919222) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356228129) (lf 112162668904506) (lf 35738356228129) (lf 35738356228129)) (node (lf 9224362949183415074970) (lf 1022439173015715888) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13758734477) (lf 3490079) (lf 855774093315112996) (lf 13758734477)) (node (lf 34637770711055) (lf 16107233392) (lf 34637770711055) (lf 34637770711055)) (node (lf 8486466154191170060422) (lf 117661435084876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069))) (node (node (lf 963870386017198214) (lf 3260741) (lf 1044957166320730172) (lf 963870386017198214)) (node (lf 134702591025317) (lf 9372026947921477763116) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027382927) (lf 138554572243056) (lf 14027382927) (lf 14027382927)) (node (lf 614443) (lf 8560081961807954444302) (lf 614443) (lf 614443))) (node (node (lf 4228079631) (lf 3539307) (lf 4228079631) (lf 4228079631)) (node (lf 34638710399019) (lf 7896071253637961613364) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704738771093) (lf 1130507970141470742) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587536) (lf 6493947550754970746902) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 335889) (lf 2089087) (lf 8117306070738196004896) (lf 335889)) (node (lf 11342766245) (lf 12886007872) (lf 11342766245) (lf 11342766245)) (node (lf 106115288670369) (lf 131953878499386) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 124807857881148) (lf 14832804045) (lf 14832804045))) (node (node (lf 5436219409) (lf 3227943) (lf 1044926379994873894) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 864785690750468140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027399365) (lf 117661971955796) (lf 14027399365) (lf 14027399365)) (node (lf 9003056068993060733092) (lf 8191237151226128269324) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14563877015) (lf 3260753) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 918836583665713198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1513271052884049936) (lf 1022421578413490188) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 9224444023323630321834) (lf 8191345238716696985614) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1319065) (lf 3391869) (lf 1319065) (lf 1319065)) (node (lf 35738222026805) (lf 117659824472116) (lf 35738222026805) (lf 35738222026805)) (node (lf 103367511432038389123694614) (lf 1022438072027676698) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 8191075027137100775446) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1646737) (lf 211114689167424) (lf 8191183119025716002848) (lf 1646737)) (node (lf 12550774955) (lf 1080980467862077524) (lf 12550774955) (lf 12550774955)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 1827035) (lf 1022425980218163268) (lf 1827035) (lf 1827035))) (node (node (lf 10403094675) (lf 3375413) (lf 8560289146082511536176) (lf 10403094675)) (node (lf 3691421747) (lf 9371765739143089799212) (lf 3691421747) (lf 3691421747)) (node (lf 1663171) (lf 9298140915524447191126) (lf 1663171) (lf 1663171)) (node (lf 9076843046387410583718) (lf 675618013457858574) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 120409073868947) (lf 3293529) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 1135023662652096558) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151171) (lf 1022418280012775438) (lf 5839151171) (lf 5839151171)) (node (lf 16980484325) (lf 8560009907512451268628) (lf 16980484325) (lf 16980484325))) (node (node (lf 55528357437477) (lf 3342721) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 7527109351664846848054) (lf 4362592315) (lf 4362592315)) (node (lf 8191327264458147414166) (lf 1022408385884373028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 855766396733718550) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155655) (lf 7852564533) (lf 999881586957058070) (lf 155655)) (node (lf 88255274414891845003001860) (lf 11543814188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823350956079) (lf 9298023804341949300790) (lf 69823350956079) (lf 69823350956079)) (node (lf 1777753) (lf 1022421580024102948) (lf 1777753) (lf 1777753))) (node (node (lf 1138699) (lf 3260675) (lf 1044923081459990560) (lf 1138699)) (node (lf 26941055131661) (lf 1026938371845161046) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 117660629778496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070935) (lf 1044959921273897028) (lf 14967070935) (lf 14967070935))) (node (node (lf 12013756563) (lf 3424567) (lf 1044936275599523896) (lf 12013756563)) (node (lf 3691405331) (lf 102266124582956) (lf 3691405331) (lf 3691405331)) (node (lf 1679437) (lf 9371972927815693402198) (lf 1679437) (lf 1679437)) (node (lf 62129454243881) (lf 8191029986742780477454) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14832378011) (lf 3473755) (lf 14832378011) (lf 14832378011)) (node (lf 9076653869361651826838) (lf 1080983764853276718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698602707) (lf 1022431474152505358) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 747678906030800916) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597575) (lf 13798732086115580952630) (lf 7010483408616565243930) (lf 1597575)) (node (lf 30239724216359) (lf 864790088797028359) (lf 30239724216359) (lf 30239724216359)) (node (lf 105565935583414) (lf 139650191573046) (lf 105565935583414) (lf 105565935583414)) (node (lf 52232909840411) (lf 1022435873809694758) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 42334217707533) (lf 3260685) (lf 747687702123823140) (lf 42334217707533)) (node (lf 130304007577765) (lf 15301910628) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 9372026958916594040896) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 122060556337312) (lf 1044959923018727518) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 14295670933) (lf 3244349) (lf 990896377800671292) (lf 14295670933)) (node (lf 33538930286629) (lf 9298122878036193493036) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886822541) (lf 9298194966416557129828) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110232232) (lf 7969714093854136991758) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 4228128795) (lf 3178857) (lf 4228128795) (lf 4228128795)) (node (lf 106115288719513) (lf 7084387492795500675124) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400518164) (lf 1022425976996937748) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 1044916484390223892) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 122887) (lf 2072701) (lf 990876586591354906) (lf 122887)) (node (lf 1384489) (lf 1135009369739460666) (lf 1384489) (lf 1384489)) (node (lf 4362575929) (lf 9298113878533520130106) (lf 4362575929) (lf 4362575929)) (node (lf 68725718605901) (lf 1022431476971077688) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 79174434898054) (lf 3277089) (lf 8560226089090658467876) (lf 79174434898054)) (node (lf 91277957943849737030778894) (lf 16912523388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7047028807) (lf 125358016593996) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 8560081960708442816524) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3825410071) (lf 3227975) (lf 8117540274411494113342) (lf 3825410071)) (node (lf 1098979476296319124) (lf 837768490630152238) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16040845511) (lf 1022395190134030348) (lf 16040845511) (lf 16040845511)) (node (lf 1941707) (lf 855761998687207438) (lf 1941707) (lf 1941707))) (node (node (lf 6375858199) (lf 3391859) (lf 6375858199) (lf 6375858199)) (node (lf 94905178124558541550665754) (lf 9298023803242437673012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002018649834406036) (lf 1022438071759241238) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085497268139327664) (lf 8117261029244364079126) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 79791760605869320014184452) (lf 140204310257855) (lf 8191102054232423186464) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 954875280248963148) (lf 12416524453) (lf 12416524453)) (node (lf 869299194036617376) (lf 9372080998813587701818) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2072797) (lf 120952923586620) (lf 2072797) (lf 2072797))) (node (node (lf 10805715085) (lf 3457325) (lf 8191183127821809025072) (lf 10805715085)) (node (lf 132504104607917) (lf 6862999537914772619308) (lf 132504104607917) (lf 132504104607917)) (node (lf 15638143177) (lf 9298140914424935563348) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 5903624714399380570126) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14563942553) (lf 3473749) (lf 14563942553) (lf 14563942553)) (node (lf 101717107957911) (lf 1144016568389681198) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948553) (lf 1022438071088152588) (lf 16174948553) (lf 16174948553)) (node (lf 7584194605) (lf 7674521155976508391444) (lf 7584194605) (lf 7584194605))) (node (node (lf 12953329809) (lf 3539325) (lf 12953329809) (lf 12953329809)) (node (lf 68723570860077) (lf 8486529193584326639668) (lf 68723570860077) (lf 68723570860077)) (node (lf 135804653084887) (lf 1022418281220735008) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056439) (lf 8191102048734865047574) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 286731) (lf 16980549813) (lf 8117423158830949711894) (lf 286731)) (node (lf 125906229436579) (lf 1144008872278605868) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705591) (lf 9371864823832450269238) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691760790363645214744) (lf 1022435873675477028) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1812062219) (lf 3514795) (lf 8117450185926272122912) (lf 1812062219)) (node (lf 33538393350181) (lf 14362402902) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377182403) (lf 119859653066816) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967087313) (lf 1022439174492110918) (lf 14967087313) (lf 14967087313))) (node (node (lf 46732801122323) (lf 3211577) (lf 8560145035292481929272) (lf 46732801122323)) (node (lf 12550840499) (lf 8486367059599694495788) (lf 12550840499) (lf 12550840499)) (node (lf 51132458639373) (lf 138552827412566) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282128667113555558440) (lf 6789095451536813932558) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805747853) (lf 3514795) (lf 10805747853) (lf 10805747853)) (node (lf 31339772813353) (lf 1135032458745249838) (lf 31339772813353) (lf 31339772813353)) (node (lf 14698569875) (lf 1044959917650018318) (lf 14698569875) (lf 14698569875)) (node (lf 7584210991) (lf 7969786154746709934100) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1335443) (lf 16577781975) (lf 8560009910810986151962) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1135006071204577332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139650863194294) (lf 105565599039546) (lf 139650863194294) (lf 139650863194294)) (node (lf 104576584816600607743361050) (lf 96763667513392) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 9887797121270128132100) (lf 3227925) (lf 8117360116132747804708) (lf 9887797121270128132100)) (node (lf 1062946280693907620) (lf 1080990363332509798) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430052551) (lf 7896161338824648720460) (lf 14430052551) (lf 14430052551)) (node (lf 843875) (lf 7674512144379207122956) (lf 843875) (lf 843875))) (node (node (lf 84023517546404981246148614) (lf 3350935) (lf 972886377069330492) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 9298140892434703007788) (lf 33538661720085) (lf 33538661720085)) (node (lf 8707854109071898132620) (lf 139653278580836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 892971) (lf 738668408241160206) (lf 892971) (lf 892971))) (node (node (lf 6375612439) (lf 3309929) (lf 6375612439) (lf 6375612439)) (node (lf 864792845495992488) (lf 8043618184630142189620) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 121510330785989) (lf 1044959918052671508) (lf 121510330785989) (lf 121510330785989)) (node (lf 7583965233) (lf 8560181044298291658772) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1171591) (lf 8389369917) (lf 8117423161029972967450) (lf 1171591)) (node (lf 7046766631) (lf 954868683179196480) (lf 7046766631) (lf 7046766631)) (node (lf 4362543153) (lf 9298122885732774887482) (lf 4362543153) (lf 4362543153)) (node (lf 16980353243) (lf 1130531062167699512) (lf 16980353243) (lf 16980353243))) (node (node (lf 3288473615) (lf 3178789) (lf 8560081975002093977638) (lf 3288473615)) (node (lf 62125695688749) (lf 17046741118) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973352521) (lf 9372026965513663807564) (lf 5973352521) (lf 5973352521)) (node (lf 134705812644005) (lf 8117396131735627300876) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5972893717) (lf 3375437) (lf 8560289157077627813956) (lf 5972893717)) (node (lf 1499191) (lf 1135006070465789998) (lf 1499191) (lf 1499191)) (node (lf 1071971074081079438) (lf 1022405085738827788) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958091) (lf 1044913185855340558) (lf 1958091) (lf 1958091))) (node (node (lf 10551960982613844475918) (lf 3539315) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 105015911276699) (lf 112162266251316) (lf 105015911276699) (lf 105015911276699)) (node (lf 1761367) (lf 1022408385213284378) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 6493974572352735019030) (lf 974931) (lf 974931)))) (node (node (node (lf 1646727) (lf 1148555359906676926) (lf 7674638256163890004000) (lf 1646727)) (node (lf 15637881001) (lf 13691297868) (lf 15637881001) (lf 15637881001)) (node (lf 13356277955) (lf 8486421113790339317824) (lf 13356277955) (lf 13356277955)) (node (lf 16980353229) (lf 127558583386172) (lf 16980353229) (lf 16980353229))) (node (node (lf 14027071633) (lf 3440943) (lf 8191210149419573297200) (lf 14027071633)) (node (lf 864788446778294416) (lf 7896017206044386557996) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5167996939) (lf 131955623329876) (lf 5167996939) (lf 5167996939)) (node (lf 131407277777095) (lf 8117234003248553295886) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6107389979) (lf 3424599) (lf 6107389979) (lf 6107389979)) (node (lf 101717107859607) (lf 12885426222) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948557) (lf 675618016075104270) (lf 16174948557) (lf 16174948557)) (node (lf 8389501005) (lf 6051252713483388846100) (lf 8389501005) (lf 8389501005))) (node (node (lf 11208532131) (lf 3441023) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 131953475846196) (lf 68723570810925) (lf 68723570810925)) (node (lf 135804250415255) (lf 1022424878290599968) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 8191147084731138834454) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 548899) (lf 1135041811574325428) (lf 8560226081394077073430) (lf 548899)) (node (lf 125906229502117) (lf 131950321729582) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 9298122883533751631926) (lf 4228309039) (lf 4228309039)) (node (lf 119311441764553) (lf 1022413883576811558) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13624254603) (lf 3211529) (lf 8117504229121800667168) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 14630469637) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377247941) (lf 125357211287616) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966988961) (lf 1022439175163199568) (lf 14966988961) (lf 14966988961))) (node (node (lf 83418980840614172431630340) (lf 3326265) (lf 8191237175415384080440) (lf 83418980840614172431630340)) (node (lf 12282388643) (lf 7822338316140471222316) (lf 12282388643) (lf 12282388643)) (node (lf 100344827939109294114897932) (lf 9298185953719744233562) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 8117261024846317568014) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87971266199692) (lf 3457381) (lf 87971266199692) (lf 87971266199692)) (node (lf 11511056563710617616408) (lf 1135039055815114798) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 51133264076869) (lf 1022407285298987028) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 106501) (lf 1024123) (lf 8191147086930162090010) (lf 106501)) (node (lf 127004935774371) (lf 1035927978913873974) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738356260897) (lf 7896125300132025040954) (lf 35738356260897) (lf 35738356260897)) (node (lf 9224371956933029675210) (lf 1022431476434206768) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 13758472331) (lf 3162391) (lf 7305739405685070168100) (lf 13758472331)) (node (lf 1062946280693858444) (lf 16107044869) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15503777987) (lf 9371900864724097204300) (lf 15503777987) (lf 15503777987)) (node (lf 1892579) (lf 7231844329804901122060) (lf 1892579) (lf 1892579))) (node (node (lf 819738705199775878) (lf 3178821) (lf 999917870841004092) (lf 819738705199775878)) (node (lf 101716973740181) (lf 126455380754476) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027415695) (lf 138553901154406) (lf 14027415695) (lf 14027415695)) (node (lf 909355) (lf 7969786151448175050766) (lf 909355) (lf 909355))) (node (node (lf 1812127759) (lf 3441003) (lf 1812127759) (lf 1812127759)) (node (lf 864792845361676440) (lf 9371783757939645825076) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 121510599237781) (lf 1022413882503069718) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057856689) (lf 8560280123490093989908) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 204807) (lf 139105000128732) (lf 8560289133987883630618) (lf 204807)) (node (lf 3825606697) (lf 12885426181) (lf 3825606697) (lf 3825606697)) (node (lf 106115691389105) (lf 125356808634426) (lf 106115691389105) (lf 106115691389105)) (node (lf 139103053766861) (lf 107758783856700) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 5435957261) (lf 3326245) (lf 8560118003799113007142) (lf 5435957261)) (node (lf 62126769446957) (lf 1144052852877934716) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027399367) (lf 8043744303011894837332) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229124) (lf 999876089398919180) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10268893333) (lf 3178833) (lf 8560289163674697580624) (lf 10268893333)) (node (lf 30239992635415) (lf 12214255662) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 1022418279878557708) (lf 1712209) (lf 1712209)) (node (lf 2056395) (lf 8560226076996030562318) (lf 2056395) (lf 2056395))) (node (node (lf 4362346513) (lf 3187075) (lf 4362346513) (lf 4362346513)) (node (lf 1126004372998013082) (lf 116560312827956) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 48934106488855) (lf 1022424877887946778) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 7674566193072293806102) (lf 811059) (lf 811059)))) (node (node (node (lf 1646725) (lf 8523751489) (lf 828750296393383968) (lf 1646725)) (node (lf 3959791659) (lf 1144026464598868044) (lf 3959791659) (lf 3959791659)) (node (lf 14161600707) (lf 9371864829330008408128) (lf 14161600707) (lf 14161600707)) (node (lf 8523604059) (lf 999903577525436478) (lf 8523604059) (lf 8523604059))) (node (node (lf 1812111379) (lf 3244337) (lf 8191291214212866113584) (lf 1812111379)) (node (lf 1080969475564830864) (lf 9371756731943835041836) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 13758980291) (lf 9372081013107238862932) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 6124994650483552600078) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12550627467) (lf 3211609) (lf 12550627467) (lf 12550627467)) (node (lf 100617327796375) (lf 13690830894) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167571) (lf 1022407284896333838) (lf 5839167571) (lf 5839167571)) (node (lf 16980517101) (lf 7674566191972782178324) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013854883) (lf 3178881) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 135804653068439) (lf 1022438072430329888) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 8117396137233185439766) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1335429) (lf 8523800631) (lf 8560289131788860375062) (lf 1335429)) (node (lf 8412526040113556504708) (lf 376839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691405495) (lf 126456051843126) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564368537) (lf 1022421580158320678) (lf 14564368537) (lf 14564368537))) (node (node (lf 11476885643) (lf 3326217) (lf 8191345248612301635616) (lf 11476885643)) (node (lf 97318390292645) (lf 1135026961925505114) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 126456722931776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14564335777) (lf 1044959922616074328) (lf 14564335777) (lf 14564335777))) (node (node (lf 14295408787) (lf 3473723) (lf 8191345261806441168952) (lf 14295408787)) (node (lf 1482805) (lf 9371864818334892130348) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 138553095848026) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 6789122473134578204686) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 120956615032972) (lf 3408231) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115288719541) (lf 1144052852273938478) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726248130400632900) (lf 81370504724500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1958119) (lf 855765297222090772) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1155205) (lf 2072827) (lf 8117396139432208695322) (lf 1155205)) (node (lf 1035920284480454790) (lf 1135007170716205110) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592313) (lf 9298077849736501100602) (lf 4362592313) (lf 4362592313)) (node (lf 9224371956382669815962) (lf 1044959919931719728) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 7527046280383705464964) (lf 3522847) (lf 936838887815741476) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 1135039056553410672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1646665) (lf 8412697194487219961932) (lf 1646665) (lf 1646665)) (node (lf 59930430971941) (lf 8191093036038052151308) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 963870385950048390) (lf 3293509) (lf 7969876249829001691198) (lf 963870385950048390)) (node (lf 134702591025301) (lf 138550008840236) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040845521) (lf 139654083887216) (lf 16040845521) (lf 16040845521)) (node (lf 109412288176133264657432618) (lf 828740400788733966) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6375563279) (lf 3285391) (lf 6375563279) (lf 6375563279)) (node (lf 34638710399003) (lf 8412580087702768582708) (lf 34638710399003) (lf 34638710399003)) (node (lf 134705007206597) (lf 1022424877619511318) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587504) (lf 6789095455934860443670) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 598033) (lf 8523735135) (lf 747685503100567584) (lf 598033)) (node (lf 11879653543) (lf 1135012668274344000) (lf 11879653543) (lf 11879653543)) (node (lf 869299194036617376) (lf 9298239979323086733370) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16980353237) (lf 114355853721660) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731956877) (lf 3309863) (lf 8191210143922015158310) (lf 9731956877)) (node (lf 91882494649641645491159056) (lf 981879282806931500) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14564270277) (lf 9298122900026426048596) (lf 14564270277) (lf 14564270277)) (node (lf 9003074083391570215076) (lf 8191291194421656813580) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805780629) (lf 3293521) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 981886979388424238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716465226405969936) (lf 1022424876948422668) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941613) (lf 8560289127390813863950) (lf 1941613) (lf 1941613))) (node (node (lf 12953329809) (lf 3416479) (lf 12953329809) (lf 12953329809)) (node (lf 35738222026797) (lf 9298122882434240004148) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610110882003) (lf 1044959918455324698) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 8560009908611962896406) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1384601) (lf 211114554949696) (lf 8560118000500578123808) (lf 1384601)) (node (lf 11611234443) (lf 14228168788) (lf 11611234443) (lf 11611234443)) (node (lf 55531042021443) (lf 116561118134336) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114587355) (lf 1022431477776384068) (lf 17114587355) (lf 17114587355))) (node (node (lf 12013707411) (lf 3424565) (lf 855785088431390776) (lf 12013707411)) (node (lf 3959857203) (lf 7084387488397454164012) (lf 3959857203) (lf 3959857203)) (node (lf 1794251) (lf 9371927891819419615318) (lf 1794251) (lf 1794251)) (node (lf 9076870067985174806694) (lf 7010438366023221690382) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 120409073868939) (lf 3342681) (lf 120409073868939) (lf 120409073868939)) (node (lf 7010591510958326464662) (lf 1144030862041055278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 78071969841166) (lf 14430150867) (lf 14430150867)) (node (lf 15906676941) (lf 7010501419716539875348) (lf 15906676941) (lf 15906676941))) (node (node (lf 55528894308389) (lf 94567060062252) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356211759) (lf 102266795671606) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076798002144061571222) (lf 1022413883442593828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 891795194289553430) (lf 8389566565) (lf 8389566565)))))))
set_option maxRecDepth 524288 in
private def p38577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ac17a8be102f6457217ac2f50cee2fda7f2c26d05dd0bd632b87510ce221147f28be10cea489a178c2f500f60bc27f2c657169a0a0c140875b0ea219c44228a2d145645741e8817d10e21c844158829174a04fc5ee8bed048a04b420b82291fc9195e32b917109fe2f828b8d1710cea2f7232bd17117ba195c33a8be08caf19c4422865702f618fa32bd1f30cae2fdc33888450fd621a28f9c65723e545c632b8bf7105619c442287a110d1195e32b884522e20f6c33b860382f62f822fec6030fd617f28b8c7f90cf22f7418e831506361fb43388a2d145645c433b8be102fe00d425a91f70bcd48ce3cd875c8caf195c8b8523193aa27ba917c50109fa00d232bc67917ba19c44228a2d0cee2f8427f817f0b0e18dc3278bf50cae21d44398bc517de107c2b48551018e01e403d80e301c20ecc234522d897615542a580e5018d48ae35786eca2e3211433886770cf22f848b88bdca4531adc3cf84bb105e1bfa8e1c4f52385489e5ee9225905621a2911c6b70d7608fa910c1e5074e118a90fc6290faa1cfa90ec89313661cfa90dc73f058226d44ef88eca433097c17751638eda1ab441c841f169a2e94139916f234526264c491632345223e4478988a42f02f415a521593be260a909c5052423140c01a520f89f613dc01a5197a32e260a906c7030dd1482e35c86bb0069254e4e18952a313198c8c45201908a1d248f8c66710b1470e3c391bea2ef15e4321862891e71ad4405877d0db12246060854e8f131ad43c091be83ef1e845fb81f717ea195e43991768ca70fdc20583d3176508de44888f283ef194c0fb87a117ee206c40f8bed04722e920fbd1f303ee194c12e82630cae2fa43568789044628b43cd8bef046e2f143cf8bed048a2d348f882350dd22ecc4d089d5082623bc8e142378f3621dc5f74235862a480a0fbd17703ee194c5a68235174a480411b8bed10460974131865717d21ab43c4822323e2470c374920991de481e4ea89a0a4030fdc2059200a387194c3c487510e82088c90291c315e5481613982cf0581194e3298b4ca40347945d951f18e021c0c32b8be8a3cf21cc5f751e58ea21d341e946538ca647ca1d8c3b10e7d194e3298be10cee479c900865317c220ec0fb81ef044628b43cf879b04862fbc8f891e30f1247949018bb308264772901c7510e9a107c1e951e584f2479420f8bb2a3e31d443a082c9059e47c2900c81b103e2fb411d8ba4a3bb218c8ee82c0a3ff1cfc4c389c3137147f643a8bc4a3f721d45fa46538ca61e7c5f651f984f20c0c1e651f78c0a47d60ae81368ca7194c40d91f38f422fda329c65317ea1e6c5f786e10e9a28b44398bf7048620b443c8bc5084619fc43651f1855e2bca8f6c87317ed194e35791e703de1e2411186530dd21c0432b8be90e0645da32bc74b0e8247b2329c99d1126194c5eb865722ef1e6c5f746538e9a1d04406865310a5195e3d186e10e961d048f8865717d21b648bb86de8caf2644357874d0e82201438187610d86120c5e7865710a547c64c886af0e9a1d043fe880b17d21c0c3b086c309062f3c32b8858a3df197c8b251ed90161b628f5c6290a2626044f5894ea3d31ebc3d490fca3cf28b43cf823ea3cb1d443a6827917660c541e951e390ee2f128f0c98113d6276a8efc9c311e1477647889c313e1476e07d8128847b014c11e51d988760e528ebc39b00ce244c44dc9bf11351bc602986f1047d0d36021825d03de08721a1c3430fca0d328eac05304be08f28e9c8ad23a3276446151cf861e0f4a8e6c137106604e21c1c30d0705179e3f687f90bf5177e2ef85e70ff5472e3d7855ca39301040b08084a3771bd426d91baa38f07bc10d821910260d1a8e2c1ef0435470e12f825d055d47062a291c1097a14e42378528a383135426b8528a37f211413e875c80030044000859b090946ee02991baa37b014c13080848887095c2218394a377090401984bca373015426d8084a1331eac3d79098a36f1adc42088290ff546d60c1834aa367063c1a547d38fae1f4c3e8873f0dd226d44ef899e91a3276446851b184ba014c0f78240a35f014c12f82429287275c4a151ad8ada02128d5c83712322484449888f13b62624315862d0f921cb442851a98fb218ba8d3c27d056a06341ec51a5907e1df44058854a34720e440f841b10c546862728084a33f467c42889db112624644e283c50e761f6a8cfc72b0e5e1f6c1e2919d9392275448e519b8b02192c8c1c8430cfa460a8ccc9eb1231465e44489eca2bb457431f5123a2463b542859124a2eb21148ba51798d5a201c3b69178a32b1d241e95193861e0d2a8c8c9810af2120c44989630b3d463e3568483100a145436380a503f60ad236bc6b50dad216e1ea83d70fca1d2442d518d85920a6a8c5c127033546263c1885892632244498518782de0f328c2c12d03951a1e42185870d0e460e27f8636a303210c2c3868709fe18fa8bfc6b5092e1b7a8bec9ed1237277c48d517b85fe0f128bcc2010d8d45de2708726a2eb09f41eb517382de09e431587d9079945c627f85870c7d45be39f89ed0763277c4da43af876201fc1d7516d86060f2a8b5c83b0af219143145169907605bc1e4516793d627a28b2c80d10b5458e44789f2a2c318f43fc83d8a2bf18f48aec58d0b1e00d2390c82d10e11c7e38f80830e41) (ReplayFast.packedGroup 6 0x4b41b14911891600d2449c84523e10bd617a8b4c8c0709ac1db42f591260bd430148898ac6153a17ac911112605ac20e8795107207dc17a90df130622244f68863103a27a286fc1f705ea18ac2bd89e98d022f72488c91113d22fd43238bcf0ef2479a4f4c911108a1e0c5e789818c8648e45eb49118c822114488885917e924464888893108a28b45158647179e05cc0bb920b10e62fbc27a92329223190444981f7145a28ac3a4875b05020a0c4888bf50c8e19145e78bd70cae05cc01a848b0a6214a40c486930b89244644983d10c8223c2449c845130219044498bf510b22604320889317ea216c4888be10f2a217417a88450e921e0c3c2877d07b22f3c5798be9062a13b48b1842e9127224c8fe49b5862a10ba449c91117c226043228bd70c8e2f3c320915f03c627a40ce819b1126029405e80bb11c62bcc13989b4a1ab13d429449b58ee21904516884f10e60a6c5f782c90ef215bc23487c70d5609bc30e91c8930324445f082f5136a43545fa8875178a26048af50d5936a24445f0879510720bd442290d5130622244f691a3174a0c5490083d8936b21144da8bf510b2215c3a487e507b126d64888be10f2a20e417a8a2d145621d44398bc517de437c57982730ee2457c4f68889136a13a42768bcf0ad21e6c8b087790a5214bc3de87c3017609b48cac4e1010945860f2819b02c61aaa8afc79505ea21148d1923f174a0c541ea49b5930626d490f50df85ea21145168a2b04fa45d43bd82e707b248fc15982af0fca1fe418d831d13d227b405288931112253c4c190df179e13b43b7862922d614542bd8bd708fa2f7430a85c2a1bf15bc90785290f8e09a4368821ca1ab43542bc866d17ad435631484ed0cde2f3a488ca2d14561944329c8450ca60f648b0831b063a484a478c84510ae21643f291948ddb226c0334653908a1d6c140828322bd1186462835793a224420fbc1f717ee2d341ab841d08c10d5e8f18bf503ee2fdc1ab8b4c88c3118417a88f1229107de37681f70ea2478c5fa82f5108a1e643ce8bef169a2fb443c8bc5084221b43f6882d174a194c86f491584d21c9a376d0d517ee118417a8b4d0dda23c420e914891e321148f18bf5246a2f1417a884f23ee44a2376d0d517ee2d348f18bf506af1bb41ab91fc911b25f4445c98d12290d5e1fb879508c2478c5fa925317c220ec17a8a2b083e48fc5d289ed13de27c440f8889111622344c189c712de23c41ab81e30d4a181c7508bdd0c2a186c5eb85790c8a18ac80d816b23b6066a750c57b0bb50d5e095812d17ba0d5c5eb861524910d5e41d85790c8a20048b58ea10c561f6c39e81b706ae0b1a376c3f717ee2d343ca846123c62fd49298be110760bd440c886313da27bc4f88889111622344c189a111e247ec5ee8833105e2e942178bed0d5e08a437684a3249a04ac2fe861517ae15e4322916b0c561cf40db82c6a49b078c35286150bde2f5c322901aa3f70bd45fb83f7169a1e549298be11076206443189ef111625bc230857b23f6107c5d2812d0bb6181c0f186a4a3f747ec5fb50d585ea21144378869244a10845ee8b4d178a28b4414882d17da2e941d7812d0452493486a8fe708a204f40ac9066a49b46bc122802f027e3fbc2278ff8a3f72f148f191faa4771bd439251719126238a230d1e317ea494c5f0883b05ea1184579877122e22fbc91d8bf710ea2f1492d924d130e22344dc8665179e13b45a6879504e647dc73b873ea49b0bd49298be123c649345fa525ba3c62fd49298be105ea260491f523ba3c62fd417a88450f32495c5a6886f105220b42108bed174a2f1411483ed0596436c8d790eca2e3478c5fa884510f22f148b8923f10e62fdc437886d0ea2463e3f683d2a2e3478c5fa925317c20bd44c0c9ed1112260c9264461a3c62fd442284610e821dec5f78879178a21cc91d446184fa19048f18bf524a62f8417a8845249a1984332898113062f5c5e78893111213b43b7894f132227b48c78be924b62fdc2308bef10f22f1491f917107a5118617a925317c2478c5fa924d130622244f686411302224c4ed8665179e1dbc41d866117ae20044a784ed04fa26448c78be924b62fdc5a68851108a118492b8bc50fda20a44168447234e2fb48d88ba5075e08a486a525ba3c62fd443a8873178a2fbc230c27d108a48fc17383d3055e11842328315042605941d951e38cce478a92cc9b90e7d495e3cc8868a3c7494c5f082f5108a469442c885723122fa43a087490eee1e143ee87e5179e2fbc579886907a613b45fb878d22c6478a929c17b24a5495632788570fc618da91ac87510f248d2929c84524a61414328863aa4a728ac5169211108a494c1ec523f884248fc5fb5253908a1d6c140915ca42321143fc831b063a484431f525190022f5a4eec88913b9493e3bd856f0a5d4936330866517ae2f3c276916aa497125c2945231a46225ba924c57f0bfd491e3f287f90b8d490e3c39242a48b09f4921c0bd056549064f58980a47f0bd420f8b4d174a48f63ca91a2a4772fdc210886ea47320343368856a46f21148c4485b908a216a91acbef17ee489e3cc886ea3ef0fdc8fb5203825a40428fbc845169a105c20e8ba517ee0c549018720a3e7040409f50df8452437a8b8c7ed10d9195e2c1858500690bd632b828305021d6c3388845145a)) (q (ReplayFast.packedGroup 6 0x18f6421863c90af20fc42b41f98d7607e223dc6b908f51bfe35b86fe8273014409c413b80a204ea09fc051027d04f6028813c818f013c06340bf807e02fa094c041025104de02881368db31ad436c46dd8d6a1b7237ec6b70df91bee35b86fa8df31adc37c46f78d6e1bda10cc043043108860218220843b010c10e421f8086087a24dc045093512660228498893f011424f449d808a1272250c04509410f4e42283d287ab21141ea43d7908a0f5a1ecc84507b11b6e35a86da8dbf1ad436f4859907e216242ac83f10a9214e41f8852a5b720dc96d50df9086437a911c05324454bae1f3816f235645a2974c84125d122064408018a5d31a14434409d818e026c04e875ca5cf1ea47f44b3b96764b9c5b882cf16254b9e16982d715c52cee6528b9705962cea972c4bd0d7211dc3fd52e38eaa0a0c14087fb25c316242c58034a5bf1d5496f5275829e49d296fc7530146482a871d0e320ee113c83550e388a2114c87150b78342066c04980bea14b0e349568201216e1b9485252dd8eda080414b52db907620e469152d980aa17f296bc7931036218a8add15b21921b048a652d58f2a1e445c9505da11e1b0482e526f805a140493752d384fa4b460c282b2a59f1e6c27a8550a59b40ac7ed81b71e514b2e3cd92c98ac61f0a374c6af0f26208c11486e8a58f0b9c15b5171829a475a48cd1711231482690482c0a58b1ffc3b486ad106e264447e89db0d8e0ccc2ce8850a5870b9c13e82b0a14f42cc7f18355214d4b06198829712032404473c9c311cd4afe01f80450ade14ca869c79b0ad2154a4d2c3ff05fa0e343568793104608a4869835d0e02243437489331349434611490d0a2f709e48bd52bd85920b02926c79b24994aee3cb87bea573109494852b78af619cc31545e18bc21fea95ac5390bfd4ab610092aca553080495452b3907a09e420583c4a563479c9525295807e010c94a52af8cc2172a956c76d0d5a201c1f482fd071a1b14955c331132f265c4e18900a553201c356876d059609cc1f486c5052e4a9e4ca89d511c94a1e1659286a54b0bf41c6835ca5471d443e152a1a3be247a94fc6610b8946768ce87daa53b1a0435448eb93d623aa94dc2011c094a661248e2aa52f15bc3328532a4e3019c93880b0a52b09f415a52938ac61ef2948c79910d54a3e3df875105614a361968f88a1a7010c02290a521ae1b04869528b8f2e1be2944c79b24b94a1e13982c0a50b270c4cb4bfb882a106c5fd52838f221b9a44cc9d11132019a91ac55d246a019a929c06724a6080a940c99513aa278292fc15b010922de4eb88b695ff059492f49c793be271c3ed4a93952621d45284ae9a4fe2bfc1f28ae8a4ff0f9c1f78ba6a4fb03640ec5275807a166c93a811524f725dc456c9d9115949e657b927787ca2c2a93ac4cb0c2549ce03380a924e3499444b51d1918a0762451d1d1114549be25e8554a4db206c4118c28920f2754483526b900e27264ea89c90fb525e64e88978a4d301542a7526792b249964ec88a2a4c71d5c3a68550a4c3059c92fc0ed010949762b487bca4b703bc042525581720aca929c8d1112d49362b487c2a493184c44dc067113625ea91ad235113148fe4bc923593a2256a90fc2e90109484e4208845085948060728084a3f715d404251f182d202128f7c2ed05d602128d4c14702aa176a2e6c3c913d218c22e2c5c50fc617328c7c31d0636483a8b0c83b060605bc8c3862b13d3248c499898a93732104414879d10d526de41289e8936720fc8f749a1a31e21aa4b7c9d512dd26064c081f7176526068b08bf50f0a2bcc13b877d17d21ab43c18bcf0eee2fbc41e875f0e8a1d044c089b317ee21a440c8829105a2fb45d2878b23e22f84276873f136e27544d0920d04522d324d9d16117ea1e0c5e789b309da47c45f049b3a2c22fd43bb8bef10ee2f143c689810f0a2bcc13b877d17d21ab43c18bcf107a1d7c3a2873f136626e44f589c3123e47c45f091a90cce078c91c86a710ae2f5c2ab87fd0c86120c28b51f781e202128f8d16117ea26048b6c7470e8a49524c0c9810cfa2f824c0d16117ea1e0c5e78745130245b28f6c933124545b68b08bf50f062f3c27686710f0a2bcc13b877d17d21ab43bb8bef107a1d7c3428bf70f1a1cfc4dc89c3130e05bc3165161a2da2bcc3bd8bef23da21cc8b051eda2da2bcc3bd8bef23da45b4579878117d21ab43bd8bef0e8a1d044378869244a0fdc40c8829105a2f745f68ba50f160c0c5a6812d04520d8c90691e79212268e4e189a2a2db20f41f3916d13d6276c8f38bf723e22fbc43c8bc50d0a09dc3a2874110de21a41fb842310522e945a68bed23c608a43c9891f23be48128f8c75f0e8e1d143bc8775179e2fa43ff88510c8219243238bd717c2160433f8636a3cf45b44f589db07ce20f43af887317de1de43ba8bcf17d21ffc42886470c922f848cd8bd6a2db09dc1f3883d0e8e1d1448c916d17c2479c5fb8415079205ac328867d0c75479e13b87450e82478c5d2882d0d1221a28f1c83d060610341e2516d923209dc1f3883d0e8a1d040b79169235245b41fb8bf7174a20b443551a9882a45a228bc6ad1322253c36382950a2d458e8cc89da85eb20f41fe816f05ea0f1c39e91a885eb0ff48b441f783ee0bd48b0c68517ed457e905875ca1bf1d4c3fa863c93d3) (q (ReplayFast.packedGroup 6 0x478a49ac16f060624d29cbc927115e044a9cac13f23e6040c1ea5393900233ba9c8c89f13b54e3e18189b6a71b04b47504935a2ba18ac39d893498bf2e5c62f8cf104f215e48ae538b8eb60aca66dc57b0af2336a9c4c12d104a3a829c3c303078d4e160ae813c839b07349c1c8bf13154e062bd827922b94dfe1308242a2bf1d043a489a082ff1f743f291e510d505f60bf817d07a2457a9bec815024e171a9bdc81109354de640a8346a6ef05941da5019861e0d1a7add01903563d6a9bac159026d4dce10b87810dbd4dc61ef827707914dbe2bb859ea6db09f41e9536b89f2196431e5369861e1fea9b3c27d239d4d9614082830cad4d8e10582aea5ef13e497b53618ac21934353535f8976152a9aec47309314d6e414879d10d14d663c380bd0a5d48c640489c88bb748c42ed49339266256a9abc6610d554d560bd83d8a6a705ec329535189f219340bd863ca69f088c25186fe9223049c18889110b954d36241859f0a224d2e4a98966a693139c37b534784c61ca29a2c1e10d554d0e09181a0a683098c11e533f8202473299ec1e30d514cee33386a0a67312144978066a66f1df44058852a66b02742a753339072105417f8863138e27b249ac88f12694cc624192c6a65f0264063532d8202056c09b532b84de1c8a994c27d07b14c9e1378726a64b09ac1d65323a42a45aa990c6610b8d4c7e4b78984a63b47843164923882a248c4c152f589fe47e43f592f4a4ff1dac93f52c78c864b1c4d5531b842e0d1298cc9ed242a26aa98bc65d0d5547868f08850a62b1dc442853138cca1aaa988c02d018d492e2b084f50efe1974925530f8efe492a986c66710ad4c2e13b85cca613158427a854aa60f203442b53058d864c0e2cf896913314c063bf8811092e1b5a8ecc4ff23b14bfe3d092248cd31e0c3348852a5fb1e0c3378852a5f715ec32392f989da18a297bc64d0c6d4bd63288636a5e7099411052eb84da1c8a96bc2e505c20212963c59f258725944c252b990561a0c8fc52b7820204da941c5fd0bf6162c09b527f89061b0a938c76910a149be13c83cca4b309b4393522d8d0a47e22a6c74f0a99485e23784bca40b16cc31051f98f4221a28f5c3b1133d47763468868a3b3193c31b51cb9102221a4d5c4ed1355471e3cf922ca38300dc93845cd907a173228bc76d0a2d469e41c91dca33f20ec8f55187908a469a8b9c41122e545ee41b919ea2ef09dc975409d809e02728b0c02124dd4576206916095ff210c8ae49fd8086471a4d0c841134127ee12b91d893d701548e049df899e472a4ecc83d230d275e41c92d693ab0fb493f49d390824ae24e8c83d22f5273e3579282939b1dec96349cb8ef64b0a4e2c26b15fd270e41c92b693831e3c90249bf8f0e485a4d6c40b23f126ae41d91768003132c00046eb8d5e1baa1e4c83d07911b0e35686c2822700e408946e78d5e1b9a102c03b0409081e01d8206840700ec1014487807a121a242c03d0909122601e8488815b00dc05640af806e02ba054c037015102ae01b80aa816300dc058412f809204ba08bc039022d08b6025822c845f012c117422b809608aa119c04b0465046e01c811a8463012c11841198072046208ac0390229129e02684a68953013425444a5809a1292256c04d095912ae02684aa9327277c4c9489f93d6227a4cec9eb133925ae4f5896a920727ac4814019937e006249ec9bf1279234e4df88d2914f26fc453498f937e26b247cc9bf11f125764df895c929326fc4a4488593a222124a3c9d1135524ee4e8893a91bb274446e48af93a222ba499c9d1128d2436499890c91d324cc47448bf926622fa236c98f08d925ce4c7897292d3263c4b44955931e255245ec98f117926f64e19258932b270c4e041ed93aa07b247fc9d511fd25964ea8964928327544ca492f925e25024d8c92f136125fe497897e92c324bc4b0498d925e27f24a6c92f1299209e4c68826935f26344d7492b931a24aa47dc98d11f5237e4c688de91ab263446a49bb931a27ea441c9d9110524e64ec8938924b2764492488193ae220246cc9d711b1209e4e988268fb7273c3ed4935939a1f6a466c9cb0fb5227e4e287da8e7f26f439f489d93761cfa236c93508d907b646681ec80cf227c0334897913a019a44ac89700cd221e44a80668033221c00c4885910a0062441c88300314bc6241876b100a145405282b525df07ec3634923924624cc4fa8862a41b1e2c357920c930719dc20a816f078e1f6441c83c90e7a1f4439b886313da277c4c18630878b20f41e243cd907a0f321e3c83d078d0f2e41e83ca90a320dc42848639072218a316c83b0c5918c641d86308c5320ec314462b907618aa317c83b0c5d1b1635686c48d8f1ab436351f580a247d2948c84125214a2e35b928aa59f158c96752cb8ef24b2a922c78724894afe3bc92bea44f210491352579082495a912c8412449473602891cc8de3097c37852ed84ba08f28b2c83f22c948e641f9238a3b701048ed51f380a247ca8c4c83f2311473e42291cea38b09748e251bb84c646ea11fc053047d09060298240848b014c12244bd80aa12f2436c84110d921ae420886a90df21044374869908221a2438c84110e11c8642087208487014c121421b8086086a31dc8430c7518e6421863887b721141ed463f908618fa31bc8430c6d) (ReplayFast.packedGroup 6 0xa041418afea9bb15ec3184721884a1c82a5ac4832969536e1338220a9b303c43de515f8f8a07ec8af54d78eee4f629edc57f27b54e9e97d8647274d1f1e8f787c58f8e1d043e252938ef24a4aa6ac1590271534e25d8cbb29a2181437f91f504c600bc11e52118c7e141490854d1897620bc2fd54cf8c6a194a8e8c89923a153363c082b2a99711f436153e5908a4f92a1dc27b04fe50ea8bfc81122fd532613282eea98f19ec97b54c581e20bbaa61c2d7052d530618a83d2a97f1c543cb87bca97b186c35452258f324892a5dc68526b552e69ae849908de17eaa5bd285130d52d63618511296725544cc54b18642227aa57c67f10d152b61348220a957138425054a9908220b4a53c30d0ff5529613b83c4a1ab158486a518588364612a51c7ed06895286189811d068d527e15b82b3041609fc01a549d8b0219549be52ef88fa4bba9d1c7812745526e15e822aa9330cb41015497820a040c3fd54958056524e07080c68a6705742f681388a5714cc3a3852aa9230c6c14083d8a91f044ca46c3952917222c45954898dca08b2a43c7810db1521600280aaa90700dc06b88868d931b2428f849aa88b511444a54818e921d6c2974001800202aaa3fc44b03b151f619d8128a8c313843bc9460a8f71c9ca3cc7750e4951de34c87c291f7204c36f4553821a0cb42cd85c906922f522a6c54d0aa50b7644b88fb05b951d620383fb07fe3002a2ed45d119d4fd603f93f4a8df51bc08a54738fba1fac2e354718e821d3c297546f925e22d2a36c4c7113151ae04182f6a8d320b443645238e8e1d6c1574519901e214a1c3c5190a461d721bfc3870fda0dfaa33c26f189551960a780f50bae04baa31c9a311995186364849aa8bf0c4418b83b2a8bb2364116542b81be50aaa2dc6d10939041e08387faa8b303d408a5457810e02a2a2ac6cf0439514e3688728a8a3044ca27c00d015151361b983670ff5512e227839ca8934fe408a544781ee0452a22c8ad0229510e1039441845e2364467543f91aa22caa1ec35503d608baa1dc313006950e63fb87e9070950de132821ca86b20540938347069650ce133821aa32b01148ca5431899e036c91a4bb5908a20fc4ea8bb5285f2f1c58983e318612ed6422883f285e2bd65da83df15e950be422883f285b0fa41ee8b08a857024405f5429849608baa13c66526b1509658883e7185d339e2bd857719cd508e41d88391a41508606780cd20dd507e06d80d11e393e0601c803d00763e024afc9af12bd389e7458e270dca3a7aa0ec5990229506e0719213013950661b5813ca82f505c59f83e1160d505e1f683df18c550565fb880919e9504e13c82c2a42f135490b541183d6080aa07c2a504352ba66d7832f1c292b9e07182ee93ab2ba44ea83e107d62b9a49ac651126950360ac813ca8171e7c11d86fe926b24d468d5409883a501e3ca8862a80b06dc79154038e920f629e3c401278d500617e939ca75720049d553ff862a107c1ea531590024c529fec3d507ae1fb43a8886aa7f71dac9dc53f9914e22c29fbc2ff07ba0f1a9fac07905ed24d63338934a7c713b428a53c7825a20949f753b78f0a215249ad3c7276e4f1c3428d41126a102444789f3172e1e54431881d27c54fce06b855f24ce02b29f8c10102714f1e49a8875278d4fbe1c682fd06bd4fb6096835ea7d720b4212886aa7d309e48b453e7884e21aa9f2c3150ff524d649a8ca2a7b720543fd49358cce24d28d3c795234d336e18a841f07a532ee3cf882f09761bda625c4e70e5130ee10088070d8924d69ed89350c821a0461d857b19b6312c32e816f197530ee320862b0c5205bc2768c3aa76f4edc9f1c6811a1924d63118935083e0c5432086810cca0f540b58cbaa7b71a149ed8681111e27cc62e8d3f082a342c40e93af10c54de61cf830d26f14f861f289d0a7b7188c49a888f13ca1a449ed8d3ca7bf107c9eec39f08c54f6e18a841f26da1904231839f16724e7c5f7515f8e021b120bfc42102fe457c42a53d9901e21529ebc39f27ab0c3468e53d3882209e44ec53d18e5e21429e7c7a110d54f360b783caa797080419853c98af218aa9e3c6851a7d4ee624186c6a767085c1a5515d885e4e6a68ec12726f1333613282f698bf0c0c206915c926b24d468e8ccd184219043308c5e999b24d468e93b3184247946a086610cca33c466693b913554e0e9c181ca90df1e8443753c5845226da9e1d22f0eb91f6e48687da926b24d468d531b90264c6a9e0c43108c524d63308934a7634b8c1ec493598424ec449a8d3ea77f158427a935f8f3e4d7a9dec7390c514e7e4018771273d4e4e1148fe6926b4ecc610939326b624d29c9d3b323cb1084436886f0fda479297fc091006924d69dd92ff0cc220dc320939319b624d462e4c3b8cca30ea9ddc8231a654ee644789f323461e545cb53b78af6190431484ed0cca33329d9d3b31a354ed64f791a2a7671a146108d3f0cc24ec63328cef199626ac44789f323464ebe3ca8b94a75b036c0ec53ab8ede21429d4c8251a154e9e3b791e0a74b055c09b515d9316223c8f689f313b21cdc8d1498982de4574315873713114e8e10b86d8a743207c4c2888f139227cc39891a2a3cf479c1ae539f87de21429cec6af104627229cdc30f07a94e6614183d6997718b431584ed0af632ea8f1c27707ce)))) (q (q (ReplayFast.packedGroup 6 0x47c613591f0acb7126c01680beacb3099410c56578bde04eab2ac9c7120a0d72b29c4cf01ba221ab28c4e30c41593e8f78726abc31384af0564d8b6217043fd564b8ba2592ca7dd4fb0c19592e2e884a4ac93020c03e82a5281e591e01580beac8b020c03e82eeac8707ac10256418f360bdab1fc7470aa15076368821c890b03dc0a7941c801700f449d889900161212b1ec0e3265d58ee196811a9147228c0ec563988a60762b1bc7410ea20abab1ac04501d614840429633804e126aafbc0eb2bed468613691a081433f4c0d28efc813f028404f875cabf32044afc56318f764962b17d00703663bf2b16c31100691b4e27a852e8a3f147c369849aac5700cc10d56298f3613d43bc875cac4f1dbc27686470a21496e0ac925aac4b13242cb850929df53bc242562390564a429b4c84526d119be3378518ac434ca48df961f82ee05cc905561d8ef24b3cb0dc0e301394dbe324936eac330c341a256178eee26cab0ac78f0585584e357878b2439584642b8859101e26028c2c7e310a522fe8c288bf13ea468ab07c315083e4db2b06c6b90d6a1272b05c39f070558263bc826d0f7646542945607899256f623595bca8b3050ca2c560582b60dac09b56038dda58064bd8610abff1264ae484710a9557f63cf94e8abf74994ae255f98eea1b6266cc6c119b157de29080be820f042408355f58a1a57ce04495f2a2ff1dfc8bf55f3819602aa151c2a30eb957c626c8084abdf22a44b0855aabdb253403355eb8202065aaf4c08b2b8d0ade01480c6855b0ab43a482b6abcf250c25255e590621c92af1c1672b2d57863688724a9df53bc30655df82d20ecaaeec4a92b2a1222a94d5291169576e37a8240abb31a042ff55d789c21272aeac4db0979574e10c94f9043957460b495cf89ce1882ae6c5cf0279572e4ae855cab9311bc26a8498ab8f035c28580aaab8b022c055468b8d1621b2ae1c4c3094957061378084ab7f525c09c437586ea0dec3fd55bd8bb21292addc0fb02710d961b683650ff556e613491b8ab6f160431c55b584de0edaa36c04d28d956ce00e8023010956c600d802101090cf619e83350ff5522e261855aa8a34994a284443829a0ca4221948b023556be28780aaab5b11c424d499f938e267c91545258a4a16cc24c55ab866a087219fc26f0e490cde0948337067e1feaad4c79f0df1569e0a59446812b025404b875cab4b17a4acc55a38072076446188c5115a568644c80070229567e368849aa8b71384a2d480d84ba2032acec07b010602fc0168498a88b00e4a22559b88d61b9425340ad8112142c056559982ba4fc2acbc03f01ce02122a1c5370a861d72acac9391289564e1ee83fb13a156463ba9288ab1f03dc1968112a8a71384a29558d8d9e0d32ac5c15d0bd204e2ac4c0f7029e166493dc11524f61832ac3c5f1020a04e2ac2c10123e9560e01580c6ab0309240f58206aaff09bc13386d88007252437680030949468607891a0aafb00f426586ecaaf7203c405821caaf31e14abbc7e110a955d62eb8dca93271b144c9899eaae70264905557195d239baab7c4831d0d55ae3aa956aaa9b014402994389c0355347008e43065e3672ab6c0cd1b0d55ae15a9551056555a66ca814f1be9559e28580d70161559635b952f0906332cab1c7031991558635a8be8aa93042c9055299aa923a1c2648e989bfb37f494c8e14a8230cbca08555f82a6052c6d5555d91620452aadc0df2ab302440635557808600fc15a555581a6554e04580a8aaa31ad435d9436aa5703740678d8697db54ac5f6554f865e2f52aa6d54d1b420c9c6cb554d86520cb47024dfd84aa093c6fe554b807a00ec704554989a2133473f525383d6494aaa3c0d301b6358aa28c8ad28a1551607182f6aa870cec74e55418096011c6bc42dd8f5a0b72a9fce171c7e092c7154e1784b2093c70b45e589b21792a9ec7bb265554ee6d385d71b2149d607b9274aa731e8c995553780f601e41db55358102020c1db55338d3a214aa98cda30b3639c2a97c6b50d6e33bc676cceb0e0633b2a96c703193d54ae3818beeaa5325fc3094bbf97762efc2418bb8aa4f1ad435b826f0e4a02041db4e9d8d6a1aec74e5525a33223f2a91ce471c8a142c6ab55218d8237baa8fc169076d4ad63f487f5256a1802a8ec59d17a9546e2738724aa331cf431755178d6a1aec134821ca60b1dac2419304aa2b37bc2cd8df4aa271ad435c85b3093954464d788968bcb1adc35c85e509790b7615d82dca563208c1ff86e904524ac2a87c51d2a1b137424d550b85c609bc3df54ff808253faa84c7032a0f38546d7832d1c99541674c87af1c7d540e11f83849d3b099c10e4e8f9d1e379c2278de49d1f11442298e2c9b933a3c74e85d71b91540612f823ea9ff03f4049920aa7471f8442943c7931647b41e3417582f205d401a523b90264e8a44dc4db2475223644d860c8c1f0e6c446860ea9fb225c44589faa9f725244bd54f98f021b5aa7bc15d0bda04eaa7ac15d0bda53ce26c8620a477098c91d54f188de1272a77c93d12f517e62f985f90ff553b61308240a3b7055c8ed480d83de0862334c80d0cd153ae18d828107a553a637f93410ded539e36f82690dad53963bf848d0dbd538e3c382b4a1db3b5c861829121d9538607480f10a59537e070932ea4231fe49084aff8eb6) (q (ReplayFast.packedGroup 6 0x20949f65731aa6239d2b97c4cb2c055c462419710ae1f1a8c0cd86072e1d5cb60db8f5cae5720948bd5729a33249041f0864505e95c9e02980550dfd5c9659697211a315c8e2e8922aae4308a44e0571f83520694314873d05855c7688e81a913555c6e0f7823eae3300e401e85a4ae2f256c49d848690431abc410571589fe19f431d571382de44744f493f6ae2316949f1810d014a065a3d3c483100a1ab427686430eca4a144a989bd24fe1e9c288570f821a168ab86c3fb04f20f22b85c76d250a239cb85829b08fa0294295570b8eda1b0ab84c0bd2902490aa59d4b327c55c1eb1b87c0ae0b27f41a153e38c864f8aabfc81326e648ec10b9119263655fc27082ad0172472218cc31900693b3623e810d0b493b2e76685091d955c0e040807f0e51598eb31911cae03247431787391391208641089c8adff53d42a654e38cca02f488994e2ad170c44b4556fd8af21e3c13c883d0eca4474b6f87cd0fae5bdab7dc271137948463d09210adf303f409456f7907a26144c589c923da1cec1e656cf89be126288ec6432d9d17360b785cca22707740908f7a9f2f444c7cb911cadeb20f40b796df8c8613b4b6f54e38f0e1d44a3894e32aae08448d64f2da1463cb40e28fdead1709ecb4556f38e8e1d6c15a521189ea4842b53d6a703015bc6021803f05595bbe0c080fd03415bb605d80b7018d59a62bc816f0c8613b4b349168adcf11ccb7356eb8ada1272b74d37324765b9e2708498adcb158436953b38062060288cc81327653b3e88c850b1d9d5b2e32196caadc701fc03c82eeadc303a405f56dfa3fe5b3ab6ed073204206ec7e756db84d60bbab6cc20b05695b5e0c4833b05593c9e7ec81c51e4d42167908fd3038a4212b02c1012c09444e88e85990b3a444ab36cd3d05a62e6ab17cf291fb6071484f4f4dac5e06bc0d58f4ca1cf439cb364f9984220d0a7cbcf970b2e3e62b36d07d1fa2071478f50e7acda3fe40d98efa9ef7199405e81a09ec3408c83e81bb1fa13b9e7b08f7b038a3b9a872cbf5071a3092818d03121ce189487252118ac2154257fcaff24220f627d5c59d1f55149e3f5863e8a37146c293875cadab1abc41182292ca95b2e40284832d965b3e2bc96ceada7261cb68d28512a64bc2b67c4ed0c5d5b3644f8990ad9752dc36356c98e9e14a2238c471093d5b1e13583b4ad8b137c24e56c38f064352b60c1a101d242da841cf4b210606ac802473f837e1cfc11b82c2ad7f11c424c56b3885e0f52b56d6b32d5a2cf2b5ecbf7071a309ab5dcc2907fe2e7ab5cc16302514d2631094f326915ade3818d3aa66b1d443aa875b26695ad60ae8138ad670b5c1658b98a23b44747cd859b22295ac62bc862ead5f572436b84db29cd11e623c8590ad5b0b4c57245e78bce47d430254e7a9ce1c9c36b56ab8c4205740b4837ead5314ac2978045241d5a9e0168590ad4b20ec2bc89c6ad470ed41a456a185ce5a7e3bd87c2a9471f74a51536384f64d8ab4ec87319dd5a6e2068c12ad3321d467a569782b604e2a0cd419027a055c1a35695860605bc2bd919d270d5a4e40f8c10ad231da43ff86c48b1f19442c7417d89fe05f22c7d68f02ea18e431d858f0a0a00d2b47c58d0a0618dab46c4f9017a1e1c298566f806a0154b37568b841607e2b44c30f26514bbe2b780bd290214ac97789bea35b15c48d656878f3619f42a856858ef609f415756838ffe33ca904c2292412593ab40c26f0e51530e1ee876129862464a52567f87d20b2cb3ec27325b94fae9f587512cd5530e1008277298559ee2b084f5284d531e32893528b0f161ca635679862a0f62a1bc78729c650dc159531d89da191c98e516da2da21624c9c7610e06264cb27567791d2279ab3ac69f0f8947ee2b991faa3cf208c11491e72c9f1c0c37454a585fe0f8ca5255a384da593a4cfc6af133d53be0a595a28c1f055430753b1908a4ec20bec84502f9533e26594ee866f058419b4003809a000aa47c14d291d50c60a99430a74320e49d052e3908a4b8a972c05525c9467e276919ea2e720f48b9536f90024dba45fc679117d18ce31994ce931319dc4c449238cee248a963c579258d4cc6402933093fb09744fe5671860659c2b37c79d2cdd58ee0a6963aac6b1374b1a525b80a2496ab0cc39f2c31563e0a6958eab371334acd40ad81a202b2a08c2492821542e3bd950aa913093ca44549984a65262a3dc4e728f524d6338893498bf19dc62f53618cfa4d820f6c6b303d9481626f920488db1ac423649df81ba277ab2bc15d2cad578613495e0a83b09a4a0e46c989ca1b22b18c4e52c61147e26e851ea8ab09a4a2a55ab84ce56aaaddc1572b75514e1349452ace709bcaef559f89c2567aaedc2632bb5149626f8524aad71d0cab5547d82c251f2a5fc775297d502e418940aa81f0994a07542181a25082a0fc0dd283d50660ad9418a3b319f48ec49cf9036273a4d6c83d1359274e41689d2a9e31354a78551389be544a9b9c81326e54bb60f792eca38b010c8e2567184ee103c1e2566f905253a2b36c1ab035e3d12b35c425298158b6189962ca31f483c8c7817307b159a6490888f0c5d49ee0a7927aa9cb204c10b89bf29ca09fc13d8035062604741a556678cb64cdab32d5c90ded268621089a0acc727a41e55661a32e218ab2fc30d073e4c6ab2ec8310dfd) (ReplayFast.packedGroup 6 0x1d3c31b472b8af219149de88510e561cb44e4898522d55d9e0f18665017a1e1c7bd819d01fa5d9aaebc5790c8a5c0227bc56f0a5e14aca3884f72bae4a4ac25c7ab1c5d5cae206972ab093137c31056c98ef21ef4b0487c2a783078c9e046838d0620ac43653c18ade1aacb6493c10c41611e1348342b08b15bc33297cf0d425b2493051e38ee2478ac21c3e3168521b6213886cb083078c35297e32fd201cc03c816308d206841a182a5216d60fe2b086a6b07b06ec1b141f583ea0912c1dc26508d14d2e9a58514b07310341e65837860610340d183ccae9b1df4ba653c183b64f02c1ac7150db5471e8e387470dbd60ce3338858ae031034b8052b386064aca912c68324490f1613c83c4afeb20bcbfa583188de126ac0ec91b242a6072adbc81129f1532e3cd854e963b1d9458e47c18f8214a438094caa7871e6c9e146558caa56da8c5c661231560be4a684a6b05b171c2e5861d093560ae0f7941cb0531ab43b59820b04f15bca5f582589fe19f431f58238e9e14c2c10c83d0f2a09e44de581f907a09dc3b389bc9db7143476d581d8c621cf44ec518183ba194427f867d0f3615a48c0854b0d42466ca79581b89be172ac0cc1e326c15b263bc856f09ce137cb649292a6334c6443158178c862a0aa3dc5690d5211a492687c50e8e51eac0ac61d0d55604e13787c4a8f74d7c137947ab02350acb7085010aa15fe633097f8b01f15a4bf6580d88fa172a9e0c3ab2781602e1d591fab0131854c03c6810d41601642b87e323b1600e407930cb003199cbcd516d8c9e45b2bffc67919f95ff633097fc939f128c4e757fd8afe18549be57fba3da27d4490888f0af619cc43187350c615fe630a86a4afdb1944bf6545d83d6517410357f78afe5fda3bbc77724995fde30a94d0afeb12ec30257f38f364a4abf8c0dd11295fbe32881e30ad25fb633e86a6afd75a843df871923f5193632697ccafd35f8c0b486a4afcf01ec03c83b2afcb078c23457e38d4a594435357e1853e0a9c3ae57df8ca21a1a7ccc1831f320212beec33b03415f6e8ea8468afb303f4b5c57d785ce5f563bd924ca8c71abca3186e8afa7268c37457d18c3247ba259c717105e1e5c25986f6af9f1994be6c56f0d4d5ece1c582c908d14efe34093beae1f5c3c0ce85572f655f2e0cd8fdb023a048409b57c9816e13ec29757c58efe483cbe28034a99b09f4a6657c782ae04eabe2c48d0a515f0e13e82eeaf8307ec0868342af7709e48b157b1af62214abb2c67728115cde3cd97688ca705ecb9b86532eca067401080692d1202fabb2c17b2e6e066c32980232f755c06181883b02de5bdcb8095188a4f1a2427f85272ec95efe3bd87bea2c7458c1e251e387ce478c8b1d16310a15e463cb9790a33b19d48ce57bd91fe0cc29a9c65b26a55eee0358128a3ff1abc3c991feaf7314a427294e6af6f09ac8e457b580f20bca25ac4b508f55ece0528512af631f8c31b57af84ce58dca85435d84522474483835ca77b27844ed89c924824ef2bd6d497027d5e463ba9790aa3354641e657ab8cee4672121c263048546762068303107a15e40b796f70c621ce639e8739233a27621e0c3c113795bde206830302de5bda9ecd1cf0e924f62bd4c761059e30ecbd3d2a725b95ce6418973888cf0b241c58466aa4b0bfc13b82010796549419957a58cee4c64a0457a393e65022bd0c95d12255e7e3c28858af3b27244c28628a587168c9618628a7731dac9dc927f03f61c04b1b87beaf371ddc42c5799a3322642bcbc30d073e0e02bcac80f10ad5e4638a87bea2d305bc3229169124247b444789e72f215e4e1738464af23214439696b0a3031a1c0c39180af1f1d4415946d78eea1b5abc6c77b056548ae3c8922aaf1753ac11f54fd84ae53f2b46c6592d195dde3b089bca79b46649e653e983360684049818089df20b4211929089d710449f4431989de13acbbb4317862e0c62bc4c80f276d14163ad85030a0a555c01a57878eee214abc2c4dd0a955e0e0fc8034aeff196c42b87e30fca5dfabc0d16711c55dfe0bd865b07b21d6c31e577d808601041a555fd897620bcafe577b8cee4c62b69d6d322395de63f68870accb1e5cb32521b8d5e1e4c114921aadf705ac88e52f192a64a14356876b2df64bc2766c7811d99599638a96650dad5dde18583091102233c101571387fa5c4abbac16f209d5dce90a93bc8e7720f448d873aaee320c4945576f84ba08fabb6c5632c521b4c294976b817653c499a5769ac3a4b2abb3c09f030151ae03e946aaecb1a248fc466f8f0619ba39dc73b138d1b4e3bc85630da55d8e7a8900f03564222bb0c56309ea4d62bafc30f04fa58844df820b231d5d7626e84a0aeb704340b5819aaeb305bc88e57578f421c82baad6f30a6159ae13e966aaea70c3409083a3068d5d4626f84a0ae9f05bcb7e566984ee0f7c1fe9668877b0ef44de574d808a010c36f53318af24cc2ba5c06900695d260bd819ca84f13e4a134ecd842e23ec7669118a5c720cc971574780aa4b842fc810aae8b22bc4ad5743885e4db2ba0c15b0c053316324864519895cfe29796ebadd614c2b9ec7530ff55cae18188012e555cee0868198ae731e7c37b4821900220dc2bb88208e771cec3eb83c4ae5715dcb955737807e01040cc57358c8a4f22b58c6452d615cce18783d8a7db))) (q (ReplayFast.packedGroup 6 0x1f8c1de83bb15962b1c6798d3d19521d841cf845f18c60c2469b8703103619dc0b784152632218c66889f113da13d42b092851346485436286c3241a1b9c9e481fb08fa088c251864106864354295847b023a1d2405b978286130eec4078ca908be318c1a08d3d0ec22054679857915922b141de834f03b620e4356831f0ffa1b849048b9b1a1e104c40e867310c627c44f79821139213c427983090616220c44288db114a249c209886313e2477c473931904f21d8449183f5059e2704a09822f2be607f414c445f873e1f943ee841f08be582cbcb92090fb10eee0ed8873077548263cf88130fc61f7434094d109761864a0598b48fb356ecc5243bb877a0eec1a0876903b620e435688150fca1f746778ca318ba0e7c66d841f08be4ffc138960b2f2e05acc5296df2b764efc66543bd83b61e349d743bb86821da40ed86ad0ffa1f642bc864510e60ef466592091a16207433983bb02de5cd21ddc839130a223c4e489e513e621441dd8862a4134efc699881b0cee05bc20a96612e690ef61a0876903b61ab43fe83bd1a165dec90443bd89da20e440e867325f64e9c98c83bd130d48260ed83410fc61a0433b84152662218c303881b29a234ca3ecc1db102a5a723d3c8771a791cfec52979683bf19d497d41dbb1520d04356880f102a34fc67a8d430ec220dc0ed8c650fb234849048cd309da077c0b5968916824e6cb9983f704e21e9c5ce89870f1e0b3c39f89aaa413203c6a18d3f24124d2643c8caaa413076c63287e50fba48241cf841f2c1e5e5c9ff8cdb3132199412f97050e921d6c17981890ae214ba904cc2703b631945ce84171a7e1e3c1a0881515a62b3c3ee975f03c619945a08273059e482469c93bf0ac21e7c355934900fe01e40b482f32fc91f660ed8c6515a62b3ca6341db868234fc4078d43102a33d43f181db19a60c64c558d20863305bc0efd11d130e4a144a994ae83b7203c6a181df07ce2d04bb48cab07722b4c56787e10fbe5d9c05e87e30fc21f7c3ee968d26d6076ca1341dfaed232ac1a08d3f101e350c5698ad1159e2b3440a8cf5063e1ff43f187e10fbe1f745ce878f082209e48b48d210fb22d0418c8cd32d1a4daca1380bd03b7076c26e833d0756077a18cc8370ec21ab432497cb10a2458c38589e3250a26f418c93fa8fb31ff469f976919562e74208881519ea203c6a1827922d234841a087610fc662746698649090621448b191e313c627843ec8c27250a25942d2839f2f824feabe5c64924fe4a044285769901e350c43c8d3eae2315e4b8854e9896e53a2b8fc6710aa152be241927f0f52589a681c6650d4d0d0640983411a2a628c6818d2910e652bc697523dafca0cf4b1b4f99ae0a0e12681c8130682460468a434190262a9c554881519d6628c3ef85790c8a62a4697887310ea34a464b8341313e62bc0f18c1d07520eac4c491fb18ae473c3a4928908ca1d2417691b926690d061fb8813314662a46978875192e21cc694881519d619143f087df0cee1e6c2b483412d425da45998cc722ee26ac62b888f083e27cc5c6923d18390d0633b83f70c8a15e43cd85690d025a846818b33103a45dc62b841f171a30743ca97a5281204b44e18cc713e227b40b592cb23be4854164845b2e3e1994be541db8cb202f4a13968d09ba076c0d083410242077e96b82ac83b7076c0ef8f98b16b1bfc37b94e904721ca2bafc7872ebd62ce26d82690e51534e3cf94d2b1631edc3ae575fa9c65d7a22fc7e50fba0e7c20f93ff2f2e5e2cc52825f0306117ac57c1e308c562b63f198ab8ca2460abb3d4e32ecd62a63ee922cb09b199405e878709ed52be3f187dd0cfe6134a5758a78f86139439258a5ac1e5c124e1c6732cc2270ac51c813101e34b2c50c6810d4d5daebb590d4b13f078c9ee5181a302603ac4ec67d25ed626e13c8b9ab133078c22f58978e0634b2c4ac9db22ce5022c49c77921a90a2e1458514aa2354443885891935652dc9fd588f8f42152ac46c54b3117136425e588989fe1a2431b52558ef6495217cc0ed05f14fe69fc9458b10f02640c0588589221712c41c6812b75570627295c0b1031f7442a587f8b02192e3258636b0fb15a4354587b85fa20244e358798e0249fa257c4af0a99575627e95d4a4a70924929564181c65904b0d587789be011402780e323e161d60dd8ff6b0e717ac2a65871a4fe120ca59586f8ca261a2c36c5630a51592e262964ab0d7049c40a834ab0d305ecb8a57bda73e0fbc10097bd13c1322e33a8c8ab0cf05acb9958658d5206443505863824e205480c58618cc24df2c2bc4cb099e589a8c6c76d09ea158c369879b0f8202948c652c98ef24b22a1dc12726e6615c88c848f2875617e07a9444b0bb13b44de585b8ce21a92c2cc3e507c22f22bd7c2e32f5d5176124945cad0f15a4b4357f78d025fda9fdc80527f548ae40d922aa52f1de494b527f900a49fab41c8052d0530ee3b68c3aa64f139c99355ab83e656aa2a9c38b0aa524463f28910b0af1e040939373042e0ad488c848f016a58b2c2ac07b0e514aae3b68c3b04024aaa8b2c7790f7d19b6336878522c9614e241936e86bb0c0c1ae92b2af6319fc327985310a65ec43ee874f295d614e33f87410e8e52bc3f58636b0a305a41da584f88d20b9c85b580b88d21f0c1d4980aa5eb19fc97a584d8ca2) (q (ReplayFast.packedGroup 6 0x260a32cc3090fc648241d8c649315633020fec1db0ad207f4144c65903b507f697889f113da203c942834106121da441b81db0d5a20543fe81fd18fe32cc91e8f9919ca2c842768b7b0f2a09cc1d841fd86124bc44f889ed101e213c90a89ef12ca4a140ed83410ffa07f452e8a5918e6120c9fd927f03f61c043e282890a2e181c9b7859f0b4e321c2bc810d0c32323c1a18651138a1a9a28bc6a10ca2323c33b89aa851348543f18671135662ac64741fd86124bc44f889ed101e213c90a89ef12de25948ef8953250a459c1a0876903b61e8c40a87fd03c63e6433d8651231a1aa494b92cf152e2cb46608a9b09064fec93f851705120a540fe828f09a614545c48735083a1a041618cfb0186182c91a52cf8ce20c240ed87e50fbe15e44d59735163605ac1f38681187a32f418583d9103a30343a4812d249a177417684a326694a5e338830906824a5c4d58b1b07ce1a0461e8cbd061620749c68c0ca52f3304241936f0d0233ea8c6c7fd102a0d040ed830903c61da47cc867b0ca2181c346915f15322a74660848324fe4dbc3808cfb0f8a460e30d97d0a2bf078c18481db06821ff43f285790b46167c086848316360f9c61e830b181a19dc9c49735197a05aca3d82ed259d19ee35386ab0ce2181c33d915f0af25cd4bad85a2a2bf2a64660848324fe169c380810d2d821f1233dc6530cf6457c1f38b1b30a62c928afcc3d30a63132407c9dd1236239c942834106121da43fe87e310a21904904880f22be19248c18cc0a2bf20543f1918319c9203e0ed92bf102a204cc2687e3101e29745888c8f298e4dac617816b04ee10541e4480f9026076c3bc8815309a0d043fe880f165a2e24139918c9f330b9c8af87a6901f078cc54834106121da40ed8813102a1ff43f287e30fba1de49a8936b25ee161c407919d09ee4f04ad28189073e3e6291ec1db102a31fc53f8a8106121f8c3f087df0fba531c0f18c4507ce2c84173923d252d4826320830903b62054977877924124352978c30910ea4bc29a7d7f509764d7ca058135245d4bc697898a9159e2b4c632934f298e34829a7d2f1315231945698acf102a33d41a083090ed2076c3fe8645269e21441f68b410ef609f4b44975f02d6334c27696d2a69f62a49788c650612205467a86450af22b4456683410ed2076c3d187fd0fc2278c4f089db250a254c4b292410f364c4c5a083ed269e334c27684832f964fec3ec85110a2a167c12a814f09a2035c91a534fb1521f840ed8309102a33d43cd9313168215a41a087fd0fbe5fcc96596290e020b2413886652e154c4e3bd9689237e05ac27496b0a5e362a41a083090ed220543fe83e125e24c4c67a8d210c8a2144b9489daa62721d418452f186120f84c5483410ed21ff43f18875173a4bc40b5970d23da279c428864123054bc63f19824a5df19143238cb2a59f0f640cb819b0506199405f520d8ef6483294bc77b150229fc63f920d85ce602a407c66525dd0c2640783093152350a8cec56f26250f06412919c8613203c5cd841d03b6203c3fe83410f462b14564881519e60c241e08d1f0cee189c66886598cb248262b184f50f361de440988150fc21f7ca78854f2c364b2a32cc56309ea1de432c47c18ac613d43cd92cf0a965bb4a7892968cb3199429443c1901e0f046318ac71596531a1e0c80f07821f0468f86590fc6460a3e0c80f17361f046878679103a50244f69215102a33cc2bb81db07821de440987e10fbe05bc9e486310c8213a4bb647c18782203c5cd92091a3e19dc0b787c113ae4efc69b47c1901e2054679857903b61de41a087fd0fc21f7c4f889ed250a48549e486310c821cb4274879b0ac61f04340961ca413161c1e0c80f07823342442c7250f890f0640783410d5a0c245cd87950ed6205467996f507811f662bc84830c8616923d3c77b2c6e1f0a39fc6590a51189e27686430af21dac24188390d5a62444d59331130e26149428953137a259493f85150a221e442d2825509a2035c0a795108613203c1848b3f04e62e6a184c80f06122e6a22fc48329664fea184c80f04f2318cb44816b03b61dec40a8cf30612347c2bc873d0e6e20e45638acb068219dc31889872ebe334432192f08613203c1848c630fca09c49aa4309901e626a0edc80f03b60c241e0d8ad1a3d076e0ed83090fc621ccc558d1a877b234c48943bb8ca2078c353430b8fca1f749ef839f083e4ffc0c1873e8613076c40783090f4e076c43a830983b620541dd969d0776076c184830b10e63082185c1db103e0eec1a087fd102a203c184830b10e631745ca83bd2f4a332a1dec1db10e615840ed8b950f2a204c40a87e50fbe19dc8d189ed242a5cd40b583d90e921994bb5948087771ff440a880f0682076c184830b0fc21f746798d3d184a318c2bc878d103e2e6c20c83bb19a219dc8d189f113de477c4d1896f2c9e34dc3cf93bf2386343c59f812d13824d3c2ee43bb97365e94679430b90721ab418583bb19e634f461285790f1a207c20783031392227c4f7899110c619cc68793bf197661e466843bb90e633bc610881f2f550c2e356830b0ed221cc41c8cef184234cc2bc8645103e103c1818791139223348bd891d130a27bca8c88630c4e0f02185c83919e634f46128d370af2207c181870328c62e6a184c1db0682203c40a87fd0fca) (ReplayFast.packedGroup 6 0x5e468d86750d0a5444a0c8fe723624dfc1a248bba57234fa410c2fd10120e34b2a41cb9a7e072c6108683905a48b20e5cd3f0d0a0ff42198d3f039634f41f081791a3605bc9c38921111e2474181834f077220ec9ad86831a664eec68586af104215ec33a969503be33bc31887ff199613a4694877f2901072e181834f07fa05e468d816f077210cc9ad886d0d064eec3ee8d0b25fa15ec33a812d1996607427688bb120a18c40e5835f131611148f6938685831e4c160568790ea34f2b2fc26b05e558766518c2117de0ebc1c6910ca10305e468d97f72bfa4efc67790812df6332a0bcc6510cfa05e2929c1db2cbe58649298d2882f35c548b68d3d2c1634fc0bc8875194615841dd417982f605e48b68d3d2c1634fcb0e966190ea328ab0ecccb18ba2ae455e858f2d1e58745f7962d2cc25f7cc20566183b61604093982d041e0d2ab0ed60b1a7e45b469e961d07ca44e4324919b19dd587633c86871a15582e27f867f0c6e1fac91653cf90ba20b49e7538f881a4e3aacad595095155fe063932f273154661a78d0b025a105c33a95111f8605bc62e9175273624d459c8bef1ffa216c1f78d3caa2340448f9813d027e503482880790052422c06394c7834a3d4aa59c1df19954a963d08554a50f0294b9d490d883a2e521e6c6730af65fecc0e83cd13da1cdc431423787fe08dc48692a517de4d9c9438b38a903204432e84972f724c029e7d3cf1a7d51a626b84bca84f0bfc4019162a783207433c88628c7f210cb9e863ea7730f8cb0853af9036218a9b7c23b2cb90d76411835ca46315e4918536b8d5a5dda0fec27903f9232635b86b50e490316069815103b2230c46288c924ca0d5c4dd80a9073a031412b961510f94d564f19351a50a30ea959c76b0ffe4a8632388508583102c959822925420b02989c26f07654bde0ed92ed047a09841a252f184d2086a840c31b05020f6a7b2c12d1fdd3bae7b281ab1dd53d1e7a3908103563ff279fcf3f03563fca90dc271059e486a967c2730596486a3e7d24122ce18b431587350f9e218a4d0c7991341434620b90d0a52f024c01a44078f2a101c431525383f64fea91ec1db008601041a4520983b601d4021804100e65a8a8c6c20f238a460e37f98b30df145ae2119468a2bf1e04abf4f998096494a7acc7872ea92a6e2bd816f0c6125c61f38b1490bf031c2a648158eb614a2409c23d07525f6a407cf290d2a3d6239fc4f90ef215bc39f47c181c64862361c6770cf2335a32cc79b0a95194e14e80d5052d145e0b5915c88c305440ec846107290ec627f96868683078cbf2880f08c90c2e3cb877b2de25faa184c39f2fc90a26bf986d325965d840748fe483fb10441e441db8ffa20541a081db061262a40fe92f119560a248c08cd315a62b3c67a8d210f3615a4b508b41061626ac0ef86711a224cf430d861923de078ca3d430b890619243b48987111e4a144a989e527f64f8c14a885083fb4bc40fe830b03b60ec42b78779102620543f087df2c524b2c176865326690ec60ed8813102a1f0433883b10a2e2dba329c66529e2435228bc79510c6275c40e8c9f277e321a1d8c41d16dd0c2e0fe92f10762076c40a8c7f0616078c42f430b902a32cc1848b21315a339418583e70a2d0c2e40a8c7f188a0c2c5bd96932ec9145e1a083090ed2191c3fe885113c613b440a982916f50ec60fe92f106820c243b488150ffa1f8c32c896712e2261c4f185170ca60ec43618850952f18fc348863c8d871f8c40a8309076262b40ed81e310be2c6c59689ab0ad219c4361485f90261f8c3f087df0fba1dec17396f108d20cf41d483ab0f4e58dc8fd85730f7e5c9c392480f873e10c2329c1db0ad20c241a08769102a1ff43f1865310a20ec697783b08ca70a14184881507ce203c32092ef0c92078c61e86531981203e4078671259e1a0433e8cfb103a50245c4480f8fc662ac361c30903b60d0499e860722be330454c8a9d09064dbc0f18cfb230651ea28bc1db06120d043b487fd14ba296463986490906214436183e7185e531c647857909da45ac2cf86710c0e15a428b46c383b62c443bd834118e6120c1848769106e1ab43fe87e116de1e543cd85692512493438082c90d862644475885f101e13a427f921d191e09e49898c2e90bf19c433e89ab191d203e3ca91bf0aa230bc06084132825196697881fd0cb119ee5ab840f16c519664a9928506820c243b486590cf6120c9fd8a9b101e0a2c942834124fe1c049fd803b03b615a494487c50e8e0b2454b81db0f460d043fe87e30f2a217c50f86271f312a5e8ef834106121da441b81db0d5a1f8c3ee89bd09da2a5c7ccd8ab17112a5e2b4879b083a0b0c16080c104465a1c2a8928b0ce2275c68c480f8ffa0d040ed9285152e49fc38087e51f321d043a387490ad21f141768ae10f2a203c583830b07b22bec997971f2345203e1a0830903b61ff43f182793156203a7ccd28903b52a6e52d9285068249fc38093fb0076120c4a983090ed2076c3d187fd0fc64a243bd8b11051662ac64786770c4d2a5e3bd82e727710a2e39e828a901f4a143b488370d5a26f42768569191e3e64596467b8cb231cc5378a730cf630f418594c716ee303466087950cee468a33dc1e314de29cc1a083090ed2076c3fe87e30f3662ac9068cc116360f9c42889db2332))))) (q (q (q (ReplayFast.packedGroup 6 0x35ac06988a30155457601d825323a1437e5f78178818b031484081790d6e1aec8ed943921be08fc03f812901fa2fbc6e58ddf03c6068c6fd40c582f21fdc3f0834503f62fbcb48899111d61adc35a871f02f22fbc84081e31bf6393473787e10fee0d143aa8cdb063e10cc35d989f2fca0fdca078c65173a35ac1f38279018933be35d86b919dd437e6859438a1031adc35a871f210143063a19576a10305e45f786b50e861ae43f089191a5e26cc97e8cf5093e55bc6694d339a662f227e6cd9b0b3638ca69fc7430fc2064c4294d3384023852694c1930a51342e131922297df1adc5f74cef82ea437a665c18707b1328e26f960c98bb2dcc1678b1497df2dac5cac7031a712dae35a8d2e9673099410d4b0d84022cf255ec2ff100e09dc10092dd12020cc255dc6b70d6a1c7a55cc1012ae52ade3cf84bb2cb92766194832d2181275e13997a893071f0c4b9c4e5119124666a193491a7d24364398178921703b4b6d490989c6480245fcb6b059e2c3245dc7412c7d222643a8ac690431384aff47cf8fba1f8c182465f89fe4a92318c79b00aa013c27a88888bcf1e74414972689e31e6c3a385350f79109626c84e30a950d8602195b8860f098411e4117822e004c103430580a2015430242d18fda179a166c17b0a4d0afe07d93a4846f0154af841cf883610745ab41cbab262464b3f4179957a2ae40bc8d1b039619dc0e78c21046e33bc15f8ca3059a0c1462e8415060e34f4168864522ee2fbc3e78b3903b60e7c4c8961929425d4c929820b0422332c8d68665241e4d62183c1cb060a317420a82cd02f2346c11b8cef0af219dc8c486672f3e332cb088b3909da0f8c9854305857e328c0e78c212c1e2ce4166823719de05e468d81cb0cee24340f18cdb0e9260cc69e86450f9e276c9cf93df17dd0b3615f8ca3039e30840bc8d1b02d605bc9ff8c5c857f0b3415f8d3d30062fbc4c388e70cce5e7c99b8b95167259fc69442cd859a317415f8d3d046e33bc0bc8d1b039619dc4d5923719950b3615f8d3d30062fbc0e5840902f2346c0b782cd27ed08de11b8bef060a34f432f9794860b072c0e78c21046e2fbc9eb9660846f072c11b8c5d082a0b4469e866d16720b34a5242d1839605e468d83e513060b3649091ed111e27d45ca81cb082a05e468d867713ae5024699881d059a342a11bc237039e30840bc8d1b039619dc55e8ab9247234f440182bf1946078c9ff960f083e336c0bb8173167253ac3a4875b07de1dc401a931d1996118c232848b074a538417942bf90ea072a11bc1791a3605bc62e816b039e308418a81cb07b24ffc3a48ca313665a1a0e7c1cb103e106c0bc8d1b0cee073c68582bf046e317462f8303059a34cc3c891a3124627b448d981d13b215e413b8cef16725ff43368bef07ca34f2166c1791a364efcbfb8ccb2eb233ba11bc1cf1a16072c40f834f02f2346c33b885d172a1e54a0489ed13ea48541668ca3085e420411b82291a650b365ca81cb103e05e468d8677281227b43ca82bf039e342c0f182d1059a34f2168c1cb103e106c0bc8d1b0cee462491c8ccb263233ba166d2150d0205e468d81cb0cee5cd4bfc8cee857f073c68586810396207c20d834f02f2346c33b8abb156e05ac0b78c5d172a50244f889ef23be268c48382cd0866078ca4895fd1a66091411486e920ce48ac0d281a3098e0afc1b080d904b205448e842cd8396106c1a781791a3619dc42e842f22ba58720e7c1cf17290b1627a85610a9d073e09681791a3615ec0e5881f083619dc55d8ab70f2a50244f789ed13e625bc90a88bd271a177426282c50452089c0e788bf0c620744066815309e20b1ec178066839f05e468d81cb0cee207c2bd812d281227bc4b785dd09460b141148d330f3e088c37f87ed044e4e3426289f3117a27b490a89f123be1e542e7841b069e217455d8ab702d605bc62e9329167209cc168842f08660b1c06081cf0586054c16691d085a305e468d816f18ba05ac1a793952a310b1e0bc8d1b02de31740b583d90e921d6cc19854f1a7a1584a5942c58396207c0bc8d1b0cee50244f7890713e2477c3ca812d0b9e106c1a7885d15762adc9c7836318ba0bec17e8bef03b60b140b5986704e20a048ae939b058e4bdca0c81e3034a3f32162c41b025a207c33b940913de241c1b18307060a15ec4b78361235217749c684c513e622f44f692150f2a22fc31881d1019a1cf427884f3234e220412b8886839705e468d8d3f0396328c1628c5d02de0b44610840d06064ae4a5d8d0b1a662e542bd867504526074482938e85a3108c9e742c59a7e072c65181d788420756342886e83972e5445d8d0b1a7e072c62e81d718424ea40bc8d1b0af620ec20281d519de0b14a5d8d330d5e20849c38bee858b34fc0e58c5d03ae308411494bb1a65075e21293ce83ab164c20281791a36342c33a857b08662aec55b834f275204b48c68bef075e0bf41c6835f1212241448591df242a22f44b9938d0bba131425191b72776073c0ea81d70c2625ec376822705a20afe1628737057d4eee0bc8d1b1a1619d40d286851ff2503483e51b782f2346c33a857b0c62074427480c10f421a142aa518d869e2af455c81db061e4e1c69988290f3a46dc2c2858326ca5ccc0938177069659bc105918ca70f08a4370830f03b6342c096834f080a) (ReplayFast.packedGroup 6 0x29346569859186528c65198a3117f128ce5199278949b1d543a182e7055d28ce1f783e7176d28465f7860f1d3a385473782b10eaa1d0c6b582b5052a2c545a18af719b649da4c1cbef1cde0ac430787550e860e7c19d8cad1c2a260c6b582b5052a2c524c1ca6500821d543fb86bb0d7253fc1ec8c3307ce2c5408e80b500690fee74e8ae917f10ac64c183fb15ae0ac43078bef018a1d2c35a87430d761efc3de826b281e437c1d181612ae22fe24c1c2b10866183c06287f70d6a1adc35d87e104de549c392897309ce260ca07834b0fee1f840ca91b30d55260e137922a87f7183c0628bef05620fec21986b50d6e284413795270e4a10e403784e71306399472c812719ea165c0ca8e6894231d2c3a18a1104d61efa508c16108661d543fb83b71cde0f844c18a4d03120f624c1c03f0eaa1fdca7f83d9270e02d408e920a88731ad435b826f249d0fee1fd82b1007e2fbc062874b0fee1ad43a186bb0fc239bc1f583e107da10e41a5940f0f7d10e63a587530fee1d0c5db8a332c422bda1fdc60f0562031413784330e961fdc35a87430d761f84a9389730696503c3e142b18866183c5f786b713060ac41d0929b06760fec21c95e1142110e6219898317de39bc21c8e7a94231d4c3fa86b50e861adc3f0872512e6139c29685c918ca5a641f08aba87f710cc4c1929b17de1adc6338b9f07f639ecaf08a109cf710b473d4a119306319c35d86b50c1e10cc15883a12536086c0628b9f07f61d0c3aa82b307462b5c900833b09ce10b4508529b8c1e10cc4c182b107422fbc3a986b50e861adc73a929b0e4a25cc270852d271e2d0c6338cd507be4e966ad8e590a1639829c7c7530e8614b49c38d5b1cb239842858cd2a70f0f841f68b0aa53735ac70a8e6f052a2d0c1f08b0aa49f138439250df959e47ea73ac7550e860ad255dc8011a5e334c550c7692f9528463fa87e10b9239d4a98969919ed0ac63078bef018a1fa43aa87f70e863a74a938a1105622aec301815b085a0e22508d38713aa39ba507c2492861260e3078bef018a260c03e84330eaa1ad43a186b72a6e0cfc6b58a0f14220ba41594a118eaa2844b994a0f80f61d2c35a87430d760a1410d8e150522536471f49838866183c5f780c513060a14b6d8a0f05962e72507c74b0d6a1d0c35b8e3f04de629a4c1c7550e86260c02182b5141d260e4c184330c1e2fbc3aa87f721be28441ed973306d6549c55050dfaad65a24569961e9543372c0d18dde94ef353c6f282911bc1260e53b82850866183c3aa87f707b205cc0bb90df13065b6c6a78deb052637924c1c2850866183c06287f70fc2242c550918d130646d286fc6bb0d7201c4ba54aa188660a144859527231929de86f860f0fee1d541ec8bef018a1d4c3a1817b030e284415a95571306587c752924f15ae2a843238a76a1bf1fdc3aa83d90c1e2fbc3a18dfb13060ad4508ca11141e587a4c1c6b50d6e010cb0f806f067d183e4c1860f25364e3c86f539584c608fa86fc7f70d6a1f841a28e8f1936437c656538fa536183c4c1954d0eaa1fdc35a87430fc22f941a2938f193632b45308bc91c0203ec90593951c0a080458a80b505694e565e48a610e961d4c3fb874330b20fbc619962116294e3e9298de7088e37aa929c44b24a54e3612f9222a61701d403882eea5371adc35d929b2a024c2a9c3c6b5195a2d0c5fc8c6707be28c4702530ba53603b4307954d0fd21d2c3a987550fee1d0c1c0930b085a0bbcaab9620a6932d0c63383df19594c2e3aa87f700ea10b497bd61f07b14a6e94d80c4955b2ab463352a588b60e02307c1e30c1d4a6e3a1924c966b1adc35d82eb047d185e3a587430f85183e4c1954d17de03143f487f50eaa1fdc35a87e1068a336c2348be505d60b9c176922307020fdc3078b351686283c57b8ae516161da4700827907ca476c0ab94271cde47bc320919509ce170a307c7f7018a11a45f2875519b61f844c18345086655341a7929b1c0201048ed95bb02ae164c2e791ef097e185c30783ef07c6319a307ce051c863994129860ea5371f844c187f7068a2fbc062834f17f22edc1f38e6f1c0a37ac72187bb04a6398406d84609307010caa680c50fd21d2c3a987f70d6a1d0c35d898304ca086c173922307024976b10842ca4a711447214983818a1d2c3a1918d04d2260a915c74b0e86260a86fc7550e860abc7478bc921be2c5290fc5210935480635a86bb0086099490f821aa36f1adc35c85ed097946a62dd8ca2a31b1d2c3a187bea1bf0fbc94d50818cba126a5f7c701018a1d2c3a1925c97cb1adc35d950128712daea908de095771d543a182b105c6488a55ad6b71a612ab65188b4307c63812062c0c52182350a518cd3104022d0a062d08102f21d5435a86b7018a0e7c38f8bef17ee336c737844387ca3192062d081086605e41a786b50d761ae4aa680c516d62aec51890df1c9a36bc0a684432a0e38545f58253072a523c48780f301ee4994456920b1bbe046c0ba8177012602645f28bb71ad6363c18c95f288871d5435a86bb0d72554410e821f1c7e020c737924308860ca424d8bd12ade2faa518c6b50d6e010c5188aad2a122ad25b5c7f711471f841a340c596d62aec020954d018a047c90590810866437c72681e30cc237ec6778ea502a2228c690864719a5228e0438507016e)) (q (ReplayFast.packedGroup 6 0x39c492e8e3301b2033c6f78d83009e02440c29548a657388400b8dbf0286475c01c804b1172293444a932b284e1a4c742532b81ea050c09783591ce2497471980d90d3e37ba526cdbf097e23d44c18e87098e39f429c853d1d0a07146c148f58d6a1adc5264017802e39c499588f51c654cae99580c901aa033c97e532b9c42092c00b8e712402388402580390d6a1adc9958895097e5062995c7550296053c6f78e8108b256142139733075d293619f929891eb115c995401787ee005c47a841d018923d63f4874b10d5005e71088f5149a38cc12580171cfe037422087af05bd005e7108a4d1c66092c3a583f702b6480447a87e90d6a1adc4358441018a21847428541002e360c74380cf09ca54e416f40179a56236c4a285391cfa1b94a448017253757342544a4d87ee1fa43a58a4d10d60312526c3f71c42236c46187550fee1adc4308e85265611746f78e5907a6052c8eb9387149a14e494d8e86a70f39fc06d947ea65709ac0ad920107694a6e73e86e50462103c62d52019c421fa43a5938f06d639c494d92010296053c6f786951d0148061b58e71069e236c01c86b50d76475c9008e871a564e1ca4081eb1c12010c74e826704364d9c72c94311b06033c065932aa863014435b8ab91bae0efca188c5aa903526c1178d8328631b942a48e7ca40348041b58e7102b601441a7804b11b609bca408e0903d6526c1158d830572031c719801b012256c46af84bf28622252a40c26f0d6a1aec021808512e612fc73f889501ae0374995cd5f281e38ca8ebc05d0496093c7198e87149a475a900c15b00a21ad435b807d29020924125824f1c1238cc743920126555206064807d00961ad435b8895283334ac19f8e86a71f0d3c710804b117200e43f487f71b7e0e240a180f5025e4974719824b284e3a14a0c938f1b0606ac6f75419a71e37bc06c88950a8239fc2a49418a84f173c35b86b90baa1764740988b1cf94e3e34a86971d0239fc26797f0a4bb1d2c3a987f70e8609ac22b938f1b06013c0718ae7018e4cbc00d8dd703763a14342925ca71f04343a987f50d6a1d0c35c87e1035607140db8def1d0a375c0c2818721821a5434b8e590a5a3a0cc168e810b320ac44278cb4a70f012c1278894a54b012c0248e2106de36fa8ebc9591cfe1ad435b871f27521e8c2ae4a3782ca28d622e83b486a328d41a78351271e39c400e802308b629942134a35849a0e2c11187e90fee1d0c51a8e0903d628dc952838108b64e1c8eb828525120bc2952ce870d6a1d0c35b8c1f183a4a2470f51d787320ef41014a3784da28dc04088c8946f183c51b8a352a9603b412686b50d6e01dc2728e7f0e3e1e8c8eb8d5f254a0344aac8d82a54b012c91a51d7809650c491a4a3784da12fc4644a3581da09341c5822300961ad435d804308720994a079551277639646af831f02be00dc1cc8913254a111c51b943123ae12fca1380850e5250e41738a34a863035c0658e7f1b06013c8d04a37806e09341c5804b1d0e1b9451b8e7d010a12fc26b86ed01ae39fa952c38b088e1fa43fb86b7193e4a9460f5427897e34ac3078e86a833130c73e53d7812203240634d2b897e34ac26393cfa36e39f29ddc7f70fc20d1caa85387863e55449c38e08a75312fc3079298946f1adc03780552a9a28dc3078e7d0dca3a1a9c7c34f06aa4dd46df5387864e396297ecd832ab2357a694c7530e8634a4a1552f78296044a438c3f710e14a6e742887190e221840624d0b819a03646bd4b358e961d0c59a8d0b0f7d49e64868d2c9c3f1c0c0bc4ca7a4f2068c0d28d70818b329c0628e1f081a105c5b34e439c86113c7184ca7994e03160628c2684831adc35d825f048149e66d881b71ae949de02086bb0d72026407e8034a49f0c0c915c27722c5437e35b86bb04c60902519ca3318ce610c5fc4ca7994e387e5698acf14c9329e65386b70d76031412290df1c3e03142184ca7818a1adc65380c507721adc35d82450862387a86fcc5b04522d9a653cd39184e08a45ce4c5dad5a317465349b38d6a1d0c35c87e113664bf424f4fcd8102020c1da4d339a6637c273dc2912381394e35a86b92a1d34ce6f186e51bf534ae26684d31d012fbe35b86bb29d92dae73e86c11c152c366af8d650b36352257bd5151b292ba62cd8dae95af2dac6fd4aa1900a2a8255dcfcd1c712ab66958b0d17e529963aa87f725ed29862258e52949b1ad435b84e52a7928c6619840b1811284661d97992949283e273860e930709bc4b9460f84da232221cc6b50d762ce21fdce0d1aa2142c70442b19abe143473f40c5a18203141588caa818b183c1fd826f018a1e8c3a587550d6a1d0c35b839f0e4a25cc21c8e9d09b6139caa58a4d19b6260c5198e051cc2399472e804d0f86342c22e8e1d141e37aa4c1c60f073e2fe474e80c50eaa1ad45268cdb15590fee158860f17de260c5088cad073e0fec7374a118c1e2fbc3aa8a1114620e7c7378cdb146528c650882b10c1e2fbc35a8c9b162a28c474e8d3294630ac4532860f14620312508c2b10c1e03143a587530fee1d0c55d8a6514c258845084abb8eaa1d0c1cf82e71d3a0aba508c2b10c1e03145328a1114630e841d1874b0e86437c3de4a11856230cc5f798591cdd260e158860f17de03143aa87f70d6a39bc4c18e9d1c2a28440c483d91462) (q (ReplayFast.packedGroup 6 0x5340048dbf01ea22e408988b10026234c06e8a371c6638845f28240802703d40248e7f002e39140a680390d6e1ae445588b1116e1bb425f9299098639f425e85cf025e0d3c1aa90df1c41002616d8e7f002e39140a6803900a20d4400488b104c2228c6c18047112a234416e8e09065a563c0898dd701e6004c1018a03254a357a501c6bb0d7200fc94b42dd85b639fc1308351002e228c6c1810d0fee1f841a38017021a4eec71980471c8a053401c86b50d760d34a8b821f1c423a1c14282dc914700244588051002e39140a68a031c12010c55c8dd701ee228c0894a03801222c45018e3305b639fc130835100a2005c722814d00720cb4ac781131bae001c0098ab9112a00fc4688d5f0522080a501c0171c8a04349dd8e092b1e58f46eb42618192034406b92fc80130b6c73f88d30012037451b8e33271a3882004c2db1cfe0d4400b8e45029a00e4376804b1c4200240419222801300e416d8e7f06a2005c722814d0dda013473e8009000e001446988a712ba043435b86b9097a46dc2e78e8124f615742cc8e8304c2280ca4c80a91c12357c9dd81931d1d280e21980471b06012c710828505ae1f0471942618096388400380171c8a053435a8a03069a38241968261144e07640f18dee940704343fb86b70fc20c7c1a4948f069e46c21a8c4bf099e130c9e78e8085b70b6c6eb83511bde1c8e0d481a51d0a15046c14351802e39140a686b70d761c8c1a895011c41280614888f88e4738cc16d8dd701ee005c722814d1172044c459888b0e46005c722814d289523e604580d5015122e600b88a31c890b6e00b8e4505b6228e1948e5885b70b6c6f78017021a1d4c3fa87f70e861aec35c87e11172357c4518e0906923964ab58295140628040c381751d06172c2988af115da190c57548a39172005c08687550d6a1d0c35d93bb11460acc10f48a3802e1fdc08688a291730b6c0c28dee85b70b6c06980cd1abe360c01f804f0a822ae474281af1b7d0b6e00b8e4508a20b6a391c6b50d6e091c12d82571d0e38cc3dd84e50e450b6e00b8e45029a076400b8e45029a043446288c706ae23e41308e09277638cc12b82db08bb0c7c1ce42db802e391408693bb1c66095c0a680390d6a1aeca8b821f069a3a1c1428e2128da0b6c73e82bb0a7a360a130c8c506ae0534129832d0739005e130845d1c6622e46f7814b002e31e44628a4d13063a1a63cc43324f9293622e8e3304b222e46f780d90296475c01c8a4d113123d606c9638802f005c932826108ba38cc45c8def01b2329463c88f4994b03ac0728d5f1b0634a404480a898f337bc719845321821d2c3a18c791abe06347418e591306213c74387bf0f56329263cc0d91a523a7245cc45d1c6623d4130801724ca04343f487f50fc206140c38e591abe3a0c2e5829301aa02a40448d830a823a1429e81e30d3e39f42fd8e810ba216642248c7890e31fa43a5869710e23a1222ec8f5002e22b435a86bb08ba357c01f8093281e382472c832f030a37bc0a5811301e603d490580511b7d22264448a5888bb48d400b926508ba360c04480a9050a10e49528e0888bb48d445c88f5002e4804704845d1bde052ca2892a5852a396222ec7f70fc2059422e91b50c0548d645c8261002e22b43f487f500b6034c06581131bde360c07980f502ca15046df81390d3e14f42fd4e9d815202249978d8291eb22e447a8def002e375c07b8261115a044c0a7869f1d0122e618f8e9d117134ae0b2860291eb375c0a588f4949b34ac52651d780964a945f78e2091eb396407b8017115a044c18f832f1d3a382245cce09065e39621dfc1a91d09098647a8e3304c2388401c804b002e234451b824b077e37bc0a58e7f11721ebc91a43bf91ea38cc1308e210eaa1fdc3a187e123ae39c415c81e31cb20f4c968843516b6214c1df81871bad4bde28680b0a5a339c471987550fee1d0c72c83d3086a2d6c5b883bf07ce375c9688adca3af116447a8e33002e23441308e21146e39fc932874b0e86475c6af8d3f0326396474187c308921ebc4278ca4a3af029469495530162375c15881871d0534a635a86bb050a0a44a198e0891eb005c46882611c4228dc93288f51b06475c6af808901520a1421c8d291c11475e35d86b5281e38241308e21002e23444568e59065e504414291d70126375c07b8113029637bc485c45d1215475e3a987432dc214a40c681931bae37bc07b92f691eb005c46882611c4228dc456804f2402382447a8def0296475c01f8091241603cc72c832f0225475e1308e21002e234451b920123ae382292ec0e32db54806027826b002e499435a86bb00863a7410d940f063e0a146af94512aa6050c6eb8ab91b7d23d600b88d104c2388470488f523af357c694ce59052a504247acd2911ea396251bce7f0d6a1aec06e80d101ae036c7198d831abe37bca078d291cb2382447ac285282122e625f88f4802f005c130c2612445005e01c8e210096480400b8dbf0286475c52688951172497473f48b99c42005c6df814323ae00e40258a4d112a480499588b91abe03540698a36a657251427184d709ca3a0473e8e870bae1b94255525d81ba036c51bce331bde09ac51b48b9807e388400b8dbf0286475c01c804b1172293444a810d0fd21fd43fb87ef0d6e1f849958e81256a4b9473e946506b2) (ReplayFast.packedGroup 6 0x11144658009093e07ac65185930562074c74794ee8ae31d0c30b88cb0012127ca8991a911721d4c2978571194a364c2f2c5e5009a130c63c4ca5888a1adc35d8247047e54fa63cc2b103d6052c004849f1946164c6528c791bbe0efc6e54d938ae23664261804d093e05a43a184450c2e232c0049513235222e43a9852f056207ac0a585071946164c26f8045017646f47248ca518f2364c6e883bf1b6d36662b8849f02d21d0c222861711960024a8991a911721d4c29782b103d6052c2838ca30b26137c02286b70bca02ec8de8e171b26185490b8e348bcb002424f84df05623a442f291b71cb1364e01c84d10f5a157c4ad88af2b4115c624f81690e86111430b80092a2646a445c87530a5e328c26f80450d6e38dc74c8259017646f4712804b1b26131c2b88e889b270ac4004849f2a2646a4465874311721d4c29781eb0296328c2c98ca518f237641df8dc28c2f1ad435b871f088a185a50ac8cb056207ac0a584451c6e38cc72348cb888a0ac406d80d91c6d21c645787430012127ca8991a911721d4c29782b103d6052c6518593008a1d2c2f285510122482c079811483d7002424f8ca30d6e07ac2b8c615242d07ae004849f2a2646a445c8507056211146cd80d91b4e07ac6d484c30ae2157c4b088cb0e861d4c297887103b205146c883bf1b260694aad8d6c90e3002424f91a9056211142298d9a8ae31114004849f23521ebc6cd41eb85621114004849f2352366c06c95131172141c35a86bb10e235240f58daf130636740a8844d03b2230c93280b1050a0a449788d9683d7002424f91a92a2622e450a8d9d0ae207aa50ac4c7088a002424f91a91b3609644388d49006e0ac402680d902a237ba0f5c4c7088a002424f91a91b3609644388d490562544c02680d91172141c0e9804502d207ac6b6804f1212099c6cb8291238206640a28ab91b2107ae004849f2352137c0b48045237a36643728d492a2611146cd88b90a0e1adcaf982bb114a285446e80852912099c0f58d96888b1d0c004849f2a2646a445c8753088a15842974e599d4e06bc6e5444581d20024438849f09be01143a58753088a61dc93491f09ca7130c3764da5898e1bb2222c009056203a443884452ab236fa222c009093e328c2c984450562052c35d86b5281e46a4700811b115a230c92981d8888b002424f91a90d761ad4a078da501d221c426f82b1008a36a46d080db1ca601440ae91b723e202146d38d9d048e01342618151088a4742729c2b10012127c8d488711b52036c6d086bb0d6a503c6cb8d911ca62f947008d9d0482094c2228d9906aa1182729c2b10012127c8d49877035635b2724c6b50d7654fca078dfc9c8b57ec44a4ca581ee511224fcca500121ad435c86610cca127a70ac25904a2095c70a95431c9938ce22681d89c4709bc8ca4a038b3249ecac480f31406377a16dc05105b53886267855b247e18326f7c44d23a132960048def09ba1ae435a849b10e23292704c0d901a635526e2c153028a3712446c5d7111937be15881d30d55375e026804b1c4528de51b8e8c9b9305447244dc1848e488c6fe4dbf81b655b26d2c0390076365a661ce9f2aea3a424d9c0910132067a158c0091366330c1584d5f84de4722158c2b109c2228a5f7c7a92a0926ce00489b30d3e328c3a587530d6e1a5430a92170a9526ce00486b50d7226cc270849b17de13846af49b38012360c6d289b30e861d2c3de81e30d0a03140bc887710e632a25f6c6b717da55826afc7530fea1ad43a186b90fc2357a6d2c74b0ea61ad435c86a10a96135484094f09b07330c0044d5fac1a126c33085c7031e14ba694c7f50fc24c82661c6b50d72137424d88711ca632963a196e498f3050cc2f4c3f8d2e35a25f7c6b50d6e15bc38f4aeb8e961d4c2a74a978d6a1adc3dd92ea949b0dbc5f74a379d36175c6e34a2787ce214245cc7f50d6a1ae43f0849f0936137c2e348a98f861c7a451c74b0d6a1d0c35b871f0c1e1f0a438c6b50d72137490f47239b921c8c2e885d51b811c8e74585d91b8918060ac93f0877f01440808a02856337ec6f980138e961d0c4514009801236941df8dd70026060c6f7401380263a1415881b31b05004e1df8dd70562360c00986952b4a37bc0d58dbe877f0ac46c18013077e1a540d28dee877f0ac46c181bf1d090ac61588dbf009e00246d292770e450ac61df8e7f009e00246d280130c023a0c02080fb2416021c0488d5f0562035c05588a912c2522c73e84d9236d0efe02780091b4a49dc6eb80130d3e1a4c1df8dee8e47375c43881a31bdd004e4388def0026375c39188b880273a044388def02a600246d2812f0312360c72c8d5f019a004c04480a924ca230ca3f48b990e2180435548718c023a0c0048da50ea61fd43aa87f70e86063c0c181e3152e14c46eb8e5921820f6443882b1109e22de661816f187d21c63f4874b10e21a5c73888690859228e3de87a902f118060048da5031606446eb8def0c02054c740868d077d18060048da5032237bc0ca8d5f0316375c72c80132aaa499446180d328fd0d463f487f500a2015430042dd809e4bfa16dc0fb241509863a9874330d9080e3a193a2825f013c93b40178d6e1ae4a344013850a0a541498e09087238ca004c009002e3914086825704a638cc9dd8e0880130b6c73f80171c8a)))) (q (q (ReplayFast.packedGroup 6 0xac43fa87f702160b742f287f50fee042c097801b077e034434f8604877f1fdc3aa83d90fea1d4c0c9863d001211f43f085cb05ba1ad435d8d6d077e503c6bd869f2a550efe00482dd0326362c2ce8d811a7e00fc3fb86bb0d721f848d986171aed04be00d803f001211f43a987f50eaa1fdc35a86bb0d721f842e4812f281e135c2b8810b0bfe064c69f91b30c7a0f641df8d891ada362c6c08d770b36185e1978a2917562f4c5ec803507ce191c05a80b7162d0efe3fb801b025e135c2b885ff0fea064c3f086bb0d6a503c8d9800908fa17240688605088a0efc74f8dab1c1e399474d86c1065e5472302c1b71bb10efe35d801b0d6a503c3fa800908fa1f842e492b5002e11141df8dad1b2e54ec6d7859719b10efe004847d0d6a166c1df8e911cba382c5b5954e877f03d41df45ff856217966538dcc8ae31aec35a940f0fea002423e87e10b920ac43fb81851bea36546f08d751bd60d2c2cd8553865e03445ea8df3088a2b5a26bc01b01921fd43fb82dd265e042a097c2b1025e37946fa8d95019e037407a8d751be614f46f883bf8bae0efa097c01b0fea1fdc0c2810b05ba04bc2a98d890bae135a2a9c5cf01a2033c71b8e39002e175c71a44d79af636142a9952a825f017c09780cf1ada03d41df8d8885bb00fc35d86b905b90efe02f80090b3649ea097c00908fa38e46cd8abb01ea49ea00dc3bf01aa032c06b82b1001211f43a987430d6e04bc26b801b0d3e005c34c86931b6237946f88df71bf211149c685d90a1e34cc2988cb88037035406580d7056203243f4874b0ea637cc6c38e370d2a013c9c68e9710d203144308e7308b6031c217801b084a47c4a1c44d7801211f43a987430ae214b426b45718fd21fd434f86931aea14f430244d78c32185400487e90e961ad43a187e11be638dc34a869b0c1e21a442987bd1d321794062412f8fd21fd4aec83bf01aa0ac4004847d0fea1f8426b86170ac215c40978db10d2e1a7439185ff1b8d15c600486b71bea38e434b869d088a4e343918e9b1c4e143c65c412f81aa032c158805b00be002435a86b7025e37946f88445271a11ac2eb8d33095232e46808943090625d4306412f801211f43f4874b0ea61fd43f086970d3a1c8c43486370b8603142b88ea31b160024361863f0b3604bc6d6463f801206ec36185971bb9185e26b83bf01ae0ac4004847d0e961d4c3a1852d1be6370c7448e930bae185c348854a8c2f3a4c004847d0fea1f8474a85ff8b8615c62878597195d135e1df80cb01ae002423e87f50fc2005c6e18d871d26152474b85d50376376409785c91b52166c66e43bf8562353c1df8d610ae2358c06884d71a8d15c634f855289af0efc6b084d70562353c004847d0fd21d2c3a986b50e861adc35c87e10a7a14b46b180dd1aaa15c426c869b097a21a44298615018a183c6b587bd0bcb559493c4571801211f46b48d4b0fd21fd43f08d650bfe17540dd8d4d025e2c342e48cdc89af0ac46a786971ac6034426b4553a56a005a26bc5491a8d0efe6a587e90fea128c1df84d70ce218143388d490562353c004847d0fd21d2c3a987f50fc2154c34d88690c6e172c6b380c50b3a1b0a2a9c5d9001211ac02d805f08fa2c346b2860d2bce25d226bc3bf001211ac6a582b11a9e016c23e8d6909ae358c34886951ace2c346b285090bae533a26bcd6905621a5c6a743bf9a960ac46a783bf0bb2175c26b8d68877f00242358d4b077e358c0688d47025e35342a981bb1ad1154e1588d4f00b600240c88d672c4a135e34a8d64877f0ac46a783bf187e128c3a587530ce215521dfc2b11a9e128c3f487f50fee1f840978d4d0d2e35a4302863f0322002423e87f50fc2359c34f86251aca170c2cb8cd68563034c06683bf2a8e351c1588d4b0a8206bc6b442b181a60efc1589547088a35ac0668d47271a354c29e8d610dca154c0278ab909ad154e00486b50d6e010c55186c11aa1135e06983bf1a9a0efc06980cd1a8e551c2a081a91ad10efe1df93d71b7d129602f805d135e1c3a1dfd3d7077e1d2c3a985550d2600fc9eb86bb05621ad4a0780cd1aee0efc25280511b0a00242228d8f0d82017c064847d0fea1fdc3f08d890aca135c6bc825f149a02146be81570aa635b226bc00908d61b04acd894511a224e4ac08489063e164c2cd91db1ad912960668d850aca03346b8800908d60ac42228d8f0d82017c06486b50d6e135c6c492b50bae12946808a87128a1b9449c8d790912090412f859b17ca02140b08d6c89af03346b880090d820ac402e80c90d6a1adc26b8d792b361b944a58aa511be47c4a1e8d7c89af014c12091f117c90efe06693d70a7215c406682b127ae00242228d8f0d761ad4a078d770d82005c26b8539077e11f43fa87e1236e17940ca85c88bcb36246c780090bca166c0ca8d6c8bcb1ad435b856919da33a21dfcd8d001211f43fa86b50fc2362c3438571077e46dc6b98d890b8618942cb8ce28ae336340d78d70893f207c18183cc888b139454b42b181b2342c70480db1c6e0ac40d785411c790ac66db83bf0a8237440d48e3c83d71d2c3a187ab0f7e05e2004cd83088a002424f9513235222e43a987430a5e232c30b857103d63a6471f85e504ae39320f5c571088a0ac40f5825b04b238b2158c57109a2131c50a8e89118a015443841eb8ae2) (q (ReplayFast.packedGroup 6 0xd0c1a3826503e6086a038c01d0cd6049c0ed834729421fe448840458e2e1ef2020c03d0a16132499c401d803a076c02082fb2ef9010e3a08751056901061ae804300820e2c00e80770f7e1ba402287ff0ed201c45678a1d147609e4205916307ce281c6a696f123ce115c4dc8ab086bb1ba4427801d00ee1efc51d804300820e2c0388acf143a52ec205835d1561010e2a28a42808300740218041068501de3458a5880eb0f9c9d34045803a010c022807511f62a9a03ac595154e00740ed8043008a01d403b86dd0eea52ec393468b8b2a1a2c01f86e88d171a0c2a28433084e1654219801d25221fb490445459ad20072039c80300e50b061f293e10582247c3d597d280e70f94bdd401f859e59f200ec071159e287400e801f05920b3c546401d803a05e200fca2b003a01cc37481d5003e285c5298423084228e452083e5058252ec557401fa45a07541fb8a2b0dd2200c00e8041003e010c022807500ee1f74414882d047e1c9c36e8a1d14762ac455382fd0452479c4c98e1f251901ce3458ac7003a00fe43c8178803b28ac0388acf007e29640218045003a338c01f807500e60edc374801d0a8a2ac400f823f143a1e6455389a5147620b49744545943a0fac4018799003e01d435b89cb10524a2c37b8aa7047a28544f189db11ce4664b3f9593140e290c3bd91bf0a8a1c8200ec03f00ea01cc1db86e9143a0fac40180770e02007455387250db6285458689db2332564c4e98a42803b2874039801d003e010c02280750eea272c36f823f15621f743f292b1119628ea36dca1d07d6200c03a80770d7a1b6c3928a070ef628544ed91992b264a545214a158ed22144320935b257e19fc53792b31531232e1c2922502711ba63458ac68db7010c14282cb04024c2c854459580e22b3a01fc03f00862734345807100e6007400f8075159e28ac5038ac709de0fbc374823d076628ec17e8595154e080409b90a68b2b1a2c5638837143a0104021804518f21dd44e586db14fe2ac438088230452518c86c85951f0d0b0613c82c0911341fc22990e88eef201c9e5468b943a1a2c55398031456199c6538a590cce329cbcf930b140e010c16583e9040242aa038c0710866232c34587770cce600cbcf930b143a28ac5538a0705960804444477780e2232c43b8179194629ba26bc76d142901c626b8ac700e2336431f930b0eee294a651c663257d01c650e80711197135c563407180e2600c46540718f4601c403a863f05e5232e4658a8dade2281a465c2cf0d162a9c515820111124624537488980860114856803f1d7a143c33390ae89af21cc26b8a7f19462222374c8031455135e374890d111228ec3df8a2b09ae232c53744d7943a1e5441c86490ede2a3455886af1a662a9c6a58a0704e60fbc98a89e3134626f427484ed09ae19f454c4d4b807e010c4e64d33951a00fc021807500ee1af46858725140e1dec173928e951b00fc02189cb154e342c6a549cb8eea354239fc41327c11ba6486887514b22a3440080450dd2290c39f8a6f0c921dbc6808d4c8dd32a3450e803f008601144e58d691456281c39f8a6f0c924e7c4f189a30dd234cc55346e9808601143ba86db1aa21c043748ab09ad301040218d6183b6464a6a8c043008a60d2546ca991aa22a3417e8a2a951b35444448a2b0c8a15e44008a8d273e3532546c01f069e207c41c89e1277a4e743398a8d2bfa2ac26a8cd511113211c4444d51900235343b88d511a02191454c4d5183b6010402191931485353601f804302f2352e4e68a069a930bf461f4d478c8a20043b791e1135534ce2418ce89a17120c3248ce89a03103c1f3924e99d34e7c94091788c4f20143134ce38eea1b6a66cc667194d32e643b8178994f010401f8a4c8f7f0c343df4ca58ce64e9a651c041007e19845264c798086011440887750dbd30fe356926a97cf0a4c8584bd98ede4c725e9c1bf036e3f725b5cf2b03763bd258bd059065e41da586ca2b071a28ea55dc7f90b952ae63ee87eb0b952a9681394051fa90f1e1e3862a954720049d34a97a0ba4282526c1e3034128a63b8922a942b1ab490e88e325b9273e40293049197199495f48b998760f8cbd34871890645e2405d72922d2276c9e847bf873e48f2345c80b2e9918fe333979e8c2f57bcaf9460589aa60c22ffd43f2b1d17962e48b7307fa2d9a2e4c41508122d6a2b8d1db0b5a16f43fd45539046518a26bd5910f3615a438089cf0a950efe211868a825f1daca5a401b8562002423e87f50fee1ad435d87e1003604bc6d88193031e06146e38d910b96042c6dd859d05ba35c406783bf1b6e372ca078db323661b04aa743bf825e03440678dc3088a36da0f5d1fd17e904be00d82b1019204bc0c781eb1be60344aac8d7483d70ac400d812f031e07ac0c48dcd194e1aec35a940f001211f40c7844515ae1fdc0c4875507b237ac3a187e1032a214c35b938d05ba14f4699811d18b62f9c1f28d2683d7006c09782b1031e06546f280cf1aea0b7408e83bf2a2e07ac6fd43bf8e86002423e8755055e4354a15412f80360ac402d805f001211f43fa87e1025e06140c68d951bee172c07a859d022a22ac4a183bf1bca033c06e8d751be614f42a08df12b7a37e21dfc2b11bd6365400d800908fa1fdc35a86bb0fc2503c26b8de10696154c6ba412f8036) (ReplayFast.packedGroup 6 0x2b6e20e8ada968f10745a350bd8ade4c5a130c2612e6d3e7e85e90ff065a3e7a861c311043537be12b8dee8b871fec2e1847d00113e9611192288803100417e883b0af604b44e3890527dd264e3818c3a82ff600c0bf429984360ea4c1d417f82fe2fdc8d2829890b73e9419690c2853318fc14c46c589064c0c9fd42998cce0a640bf8b40853305fc697817f04020a640b586c5260e216467a87831aee334a362d1d702fe348214cc85b07ee4ffca48876d0402201c356979b23ae05fc6908179159a2e74613942304e61e3c167899305fa34e4afe8d110af6209409686751b362334476890512da4a14473908f13820b0c1af85dd0d8a0a64af9824f01860e44a3688a4a3af05fc5698e82a39319840f191bd8ad21aaa8dcc26904de0d228dbc4cb09112ebe205807295e32bc41f38baea36b5c9c5594c3f85fe30fa63dd81b0b8d31a68da8c7b0c8e31a28dac6450c9231b28d9c4e108e612728d6c26b04ce0ab28d4c521093146863d780dd0abd464e1ec94910fee0c74743518f8aae4cea398c7350e625e721e4c277303e247c1e451698cee18aa64ec87510e632728a1c30d0689437e01c814b01b2221a86cc43319722462860c413280d42de1328344a16361ec4f650af8f224eba51cc6ad065e0c8cb6686c68d131a24a788a38a15b1d0443450a984ba5c6a75ec095017d08e611c87192ee12ade6fb87c2921332ec55b8263047612ec418879f2e4e3af42fd97f5026a05746f889090aa9429eb44827d061e44643c0821703120ad284bc41f27b1423e41d985ca10302f4b799358a0bb199450e4f9984ce0eb22bac57526893b6601b803d0c8613b43b2934b1db1176e33c812d0bb63e6282cc0e905e51c863ba86810ad24a24926871b0e4252f46fb5019929e49040ef4f998cf2468a7c3c03b007a201c3634ed98af25c62480c33312020a72615c8010c8a15e4b8c896712a600dc01e876f27c52ee65dc83eb07c22ea25dccc2b07ca2ee216dd411065e234c4588040803b007416d4909803a2422532c01d14c933be00e8cee846f007411b4ebd803a4d3a3e3c01d0f8d3aee00e975e9d4700749064e9d803a611274bc01d309d3a3e00e943a9d0f00749e14e85803a5f1257fc01d15fd3a0e00e9352862f007418b4e81803a4b8a73fc01d2e8d163e00e858e9cfb0074b604e73803a46b20bec01d02f939c600e91fa9cb3007492d4e53803a463a723c01d29c9391600e962c9c7b00748f84e39803a568a0bac01d02e938d600e91a09c670074a4f4e2d803a4d92319c01d0c65388600e93b09c2f00749704911803a2442707c01d216d382e00e92de9c13007496b4df9803a49824e2c01d138937de00e91ee9be300749174ddf803a483a32bc01d0cad374600e920a9b8f00748de4dbf803a46e201ac01d0069021600e8084911b05244464db78f2a270a6d9c799085d19ee33d841908262ffa6d3c7f5301a00226cec7ff24e11fce00e87f3063a0c6c13e93c29b371ab440382fd138d36663fa87eb0fe21f8cbd64d9782de1054491884f1385365600e8a6526ce0c3c42281db024e29fcc318d610b8e1fec133836d30a1364e00e84e323ed364604185212b3a084c2504d8f8292175c710430b85ce0c2a395c8370e553636340947a951b01345464d8b907648c26c4c417278934063b88d0080e70bfc0394d87921a33ca1e6c81d07990b463fc82d09b0b00ec7cc428b8e5e0a2a4e1c81d1385360e40197bc9afb2004aeb4ce38eb2338a1dfc82b077d172620e85c8917309dc45c4abd87c62af25f7c55717dd289e3b88a268fb320143ec4d7b8ed661c222fc76b08bd35e633a9388961b0f8c5864d778ed65b2a6bac1db236901060a180409ae7038c06344b58b1212d2344c6632d85197e344865e9ae3076cba94d6d83b640626b4c1db26d135760ed94a09aa3076ca54434583b60d121a5c1db06950d1e0ed8346902f076c40b4d4d8fbe1f843f187dd0b7a0cda6a5c2e72d0913de3bc84f69a6720048b44ce38e924cd266cc83b2dbd329e41794d29947076c8d94c79900e4aaa586c8072a4914163a38504959f1dd4b324ac7aaca0022558c01d09ce09b4930404181ea044a002c50b00162294055800500220102557ca99154f1bd49724a9983b65632546c0db1ca51b7628586dc94ff0074b4481db024e05dc8c9820b0cad29be1c48381020a5a5a52cd35113e1294e0d28f0494871d043a3854e94833aec84b850b211d1df63be8518947706c40d68f0694731584984854d2ab651c2515c9ab296e49fa130c00908fa19941304a1dafe64b2c13685630ef21e6c27a86d30a5203a423e800923860bba1a4c1db0691285e2f493848bef056cac3944d026e04f42fb9496942b00246ae850b1ce5272e18689ca940f1c6495d48f9852623e24e9c01d2b81272e41993da937300dc72249a58d82166c5ea4395829a0cb41ca48fb88d6130424446cf84ce1fec19e94550d9e1ca419f879726dd232e01b80d7112d1f26264803d01b6054444a47bf80fa01ec3934721803a07948f746f790023392374c80324a11b7606995c48db702648b042978ece09cc16782968d17474c0ec45a783b60c4c1a545a18b4e1f242d042f5a482466417a4595803a46b49ac4545803a014492f44fba2863b64285914086bb200432291e12d6107ce01684fb2dd65f2203bc1db08ae))) (q (ReplayFast.packedGroup 6 0x455489a9017109e11240a183f505b20a3a770c7af063e164c09382b90702249c164903301ee0464459892b0d16064c8aa9135109e112477083f49eaf19bc3369337017e00ac10d42d580aa1354042428f8092059416a828f0dda431c25f82672b2e013c0db8f569dc3014415c868b226a003c0b2828f218e099c1aa85850afe04e2493c68b0572049c0c381850f560c7c2c9835907021ebc06a913522aa213c224829307ea249c49488af114e513c08c468b8572049c2c987ab21320c7c34583809da73c54727c1ab1f893696133834a98bb014c62e4b378e062cda058c29101611a2e229868a88ef11dc2e5488d8092223215cc661057132760d981ab203d3176722803503de0d2a5adc1b303563daa28fd68b016a195a15cc1270f46003c15c8b5b033e48e407781650592078c34f949d26fa17143fc85830b0a13741a582670a3e0ed4ad8818127d64b4c59d887318b927fe16b82d313fd2d6e07781650d3e049c9be85c50ff2160c26e85210696126c133923b14bf56c4afb42b9801e48e45a98169024e068407584e30336164cbfe86931c9e32745ad87ab0572112422990868573049c0cd8e4f24720c7c2c9868b2142428c7ef9087109e297c64480850bb2099c84a82b906952d6e0b484e3063e10cc1d4868b010a08dc3d590a121463f7c8438b5b212932760078127033606840758b5309c65ff43499239193a1eac6d24e4f8a8a0e842204da59f6e3e9c224884f195132760b49379075247cc04282370f563edc7dc8f6d1f4e3ebc5adc5d9109e2a425a9c1270342066c049937d0b8a1fe42c184dd0a4257dc88c849a911301346d2468b8296046c8e9927c873b049c1ce81a088c31fe468e4441820204ea1cec12703b634741a1819b0ff2024c9be85cb2bee187c108923b2c690d5e337866d266e596a007c7ab0592003c1ab907f01b222242c981271f3a052c18f845c86af113c230814704ae003c093831f0b260d5c7be844128b10d5e18f8461028e095c93e88c506ae0e72230c44f001e095c18f859308c205343f3811b069e22b4461927d1fbe5ff4330868a88c35ff43308257024e0c7c7b68f7d01b211841a7868b9b324e149be445d8d16046a21ac66103410ae602a812703420ae40cd437b8bea04fa15cc7f9024e076c0c680930b9611bc722400fa7aa0ae400743598f5e3b821aac12703b6064c63d83548573049c15c4355abc64df215cd2ed0685003e9ea837b0572435c2c981271f3a0b24865800f221e078cc318426801f003c88342b9889e164c1bd82b928b222cc44581470592432c22e42b9889e4f540938f8903c60dec1aa8c04801f516445588d906b20ae411581b9001e410c0c28ed30526035464e437b824e0dec7b693d51c9d0e063d78fb286f7078cc31838116a610d41bd4b53889e0e061c0986316a6435c1bd82b9081a2d6a727c1592ffa04f25b9cbfb16e52d4e16490cb063e164c0a6811b088322cc445839c87030b248659863063e164c1c0837b089e1f9a1bdc1db1c9a393c8878ffb02b20dec215813d026e20aca4b437b83b6272c1bd911a87030b24865831f0b260fdc8fb90d70572110421a8b53105a0c341c04435886a441a220d1fb0882105465551fbb0c6110461751f788761f9e0a6948d02351b563f887e709ce136c2fd452d8e861d4c29645bf83b60ce43fd44a18daa16fc25050cf854a5b82865d0cf2196096412590d6a197433c865824f21d1433e126825b04ae433a85ac329065e42d21c3c387017d45760a8915ca3b3057411b4e81862a3a022edc81d0bb5409660d81792e4a2e22233c2ff07c622e42338c788b9b13b42e64fd39e4240940db8fd2a30b3f0c81381ab1e2536766ce81bd034e06e477a4d9d954a06940d18efe97a72dac5e981a303523c1a5b5cd9d17a62daa6cecf0b1f7607148164c9da7f202a2642c69510d10016264800498df122c01a4c6b81d2597a616c8250af6191cb80464fa3b2193c8c2449f82de127a5b6c16501de274a5b4c6770c8a351c5b48b6d111e27944f98d9d215e327c4868c73304e325a5b6c67716d2351c2bc864510024f24314816f0e5a1cd442889db22ce42bc9e08873185a2db464e8c6f20ba316a616cc2d190a41746354b6da77e31ca5b4c67710e610746a38b6d083a172482e8b68a3e34dcc91d931b22be13841d58e08a3df134c12d9602822f05341968116a3cf1b44b15959ea38b1324b8b855a9bbf07bc378805309c21b448e297e11bbe56b288dd49729a9192e2c084ff0c952f4e0d28bd2a04301fcbda4f0d9e1a40840d58fbca11b080496e92a727f504ae09592cd034606ac78b504da11a143c75c504b9e4a418c15d906e9da33b44285911a9d6b412c826850b1d69431626786129f63038c0424eaf9f623abc06a8f8c9f63035c06e8eac9d7f1b44a564eb19d623afc862832d1f6214347da50c5a23e143488d4ebfa18a14348644eb19d623b441968ebea3c3014c1318084a3231814bc284a0a1db20148c8911c9d8b15ac2b2808497d71d1c3a0804f00aa15525f3c80510122faa4cbd0ed132e0a3c14a8ec4932f2f9c75f47778eee265c8bc5053852a1b04599503980fa020c1795033a0661ebc3d59052a06740cc3d49038934b1eac87b498d865e269243fc98d10fd16ce2d99750a3af3f240d58f188b43120c4cc89690b412ea65fe82fd1751) (q (ReplayFast.packedGroup 6 0x49c2c9861d0d2a0e7452f877d051e014402788af06ae06148198c85036e19ba1cec35903c2049c3d18d5105ed0cd609380bd054a0cd21acc095057248ec33681270342147c1ac861f073a1a4c3be8ec5076a1a0c45f477d8cda049c108879d1aa258dc3f688691165147e05a80bd024e4df42e285830b0a317424d806f0a3d0d6609382b9033606841ac804f1b2a187c30e8b530422169c8cd988686b30ae409381a1017202f404a923b0cda003c18f85930c3e18741ac8335010a0a945068adf0db321e45654359824e0ae4336806d04221e746a88d952c6e1fb418693e711650cd60ed834b06861fe40b482f98b9631ecb19808485730ae419a82f9009e049c1ac937d0b8a1fe426e879d051d0d6615c869f06690ae615c81e306690ae615c923906b21a8215cc33505f2038402781670572187404242b985f2013c19a812705721a544d9819f0f3a3914189830f2d1e0602337d2e71fe10be619a81e3066a0be41aac1270d3e51cc91c892685f31e8c19a866f05f20d5404a800f024e0c7c2c9819f1d524df42e287f90afe347430081651d563abc6d288b1116a229c4bf8ead03c20b5436c888921f243cc030877c9d5f032c7c78f8d1f223ba4267850d2bde57d2756cf371e6a053c8624eab9d5a3b1c7608ec31b4a13440a795289d53049c1aa819f0f460cd433782f9012a003c2c997fd0d2a180452f8357115f32144578fe9038a43da065c0cb01ae3cd2457c6d9114a22bca2c87a91fe13696a2c811b029e3faa6c7cfed036e40d2337c33503b6049c6d3879d0fda1fe4187937d0d2a48e433788b29aa309941358342990b3cd43d48f3c9113229c01c80cb0db23fa40a188888db31ea4afa90fa8cdf354443643579d8e1ea47604355866a078c19a80e7024e0ae41ab866f1eae02fc1a580210ff20d521abc2b9066a039c04a812703ba0d5c9be85c50ff21b621abc33503ba039c04a86950c3a02141ab87ed061e0c3443688be8db30d5c24a84912c8e50d21abc0852b62009405f930128690ae619a80e7012a049c0ed808300da1e743f687f905724df42e5965b06ae085436c8741190a22ca19ac127066a0682495cd8f1d523692365c92b0d953aa606b80d11d51369675c80cb1e49363e06980db019a3aaa19ac33500f601b4093879d0572383a444d0f9111243c2495c1ab035e3cea365cef903663fba19ac127066a06821acc68511650cd604a86cb066a24ac91c861f076a0c3430e81db024e369c1ac808501d61a9c45993eb1aa219fc2c293e8925702544954b53809e037c042492b824e066c049892a941b5084a0f8f34866b0254093819b012624ac21986cb001e0c7c2c9861d0c3e283419a8359010a032407480eb15bd283609386cb0c3e076c1a585a71ac21fe42e5809f141a1a9c33f93e8941b1b2c30f812703b60d2c3fc85cb013e187498680950866003c18f8593141a125c04280c915bf297c22e906f0f5241d222ec14b08b9297e7c987a91f192836093819b0b4e0d2c3fc81db261a024c73e8497122124ae09381db068634743fc83110b96086c980848f1256383a1c0cf911f1a3ab428683808693099413583488f3b049c6d28d1c8efb134c30946cb96a61aaa04fc4dd013d1a2e78e8fcf038a41ca1c0cf8f1f1a3abc7b18d8f1f150d66093802500d250d49808e0e851f07740f08084812b1e8c04a866d06b21a2ca3393271d1e179c24b40958f3a025413787a3070248e4147835887eb1a0c4594095941a16142c187f90fe21e8c1c0879d04de076c0938da706b20d2c0d084e728ce4c9c0b486cb041e0fd43be8095117e0212506c7a307021e7413781db024e369c9be946702d21df41da8d5111650e063ce826f03b6049c6d387a307560d642739467264e1df41c087f10ff2160c2c2834b0d96083c0f181a1012a0fd404284979dc22b2a1c0c359264e519c1d5826f024e076c2e5945303c6049c1a581db0b96125c73e83808f3b1e8c345428f89ce1e8c30f81e1051e22ca04ac5e70f3a025401a4927a45a22ca45fc7a321b22972459c7a312311a2e09381db1a3a0d0c3fc868a85a722fc16b82d315bd0b6676280210301027e0758a5e801f003c459826f0f460b6449384e728ce05a42d59373141a07840f1809e941b0b6449385ab0f46003c459946726e616a40b484e70ff209bc91c8127069606841fa828f010a3b8450682cf14453b863d1890d15a5249e330800f0f460d6216cc00f116609bc493816505b20c340f183b4924f003c459826f05921e8cc309467264e05a416c83350cc20e068bf812703b6172c0d0848f07010b6633087a3024e003c0ed82d90b950e063f6892700d20e02493c4e1232a56c4b939637017d22ce23088b2813f249c0424095812a027c0cc4b3b85a62b82509cb3b10f22c44502c2cf16dd27fe7bb8f6703563bb2495c0691c89246686c8919121a32a2459c00f024e1e8c4598342924f27fc50982cf140923e622490e29167049c0ed86610d17514c2e543f580fa01a40599681041e195a1c0c0b31c890d66093937d0b8a1fe416cd45306950ae618987f9016e2442147c7270bce021208cc5212b3d003e16481270b260ae44939033001e1eac18f8359070203dc08c88b1114e23e43d79134801f1eac34581930572249c1649033001e049c18f8593070203dc08c88b1116624ac77087af0072) (ReplayFast.packedGroup 6 0xc441a246db9f463e6c1938f828d1700e48b845818ec21d9c59942a19eda0882109c68504260a840b1862126b61e8421285012ca22b5c7ab80c684271a148fc87dd0f420a84add935b0f4616ec2db8f6b260e084c0c48f8d0db6556c56b8b6b09c615847a68915109e3bdc71f871f16a5084e1508685023e3dac2db858110de4d6c10984210d16067236dc6db1e5206a40d78fc68db740ac7ed81bb213d1a2e3d0988703022b5c27186da8553099caef421385421a147b595bb02c64d6c3d18adf1e5a139c3df871f0552084c9978a130d153cb634282a123f220b47b585bb0fd21fb43d0886f2b764d6c3d18f3115be3dac15085b70d0a56ec79686a71c6f03949974adf85421a148fc8f6b0b761f74add935b0f4638dc273871f05523bdc56f4e379ed60a842dd868523f220b43f487ed0f4221bcadd935b0f4638dc798cf4905e256dc7c54e379ed60a8434295bb1ef92b7e5098ade914f2754a174727aac6331a382c8791621148e668887918e50d5e42b88590fba42b2150c6851ebe0a8479e868526b61a647c942a989ce4962150cf6b0d0a60fc79e852301d23dac342935b108247e43d087dd0fd61fa441686a7235e138cb188915050a0aa4bcf82a1054a02743ae9487114e327427e95ad06ae1c1471f982d1f025f8c0a08c91086638dc7a691d1109e03343938f311e0a0b6c7994e37ac5e213c8424915a856458405f472796b63bba291cf6b1e7a148c34c955b031a38da291cf910ac23cf4aad87a31f221a148fc87a109c63cf47b58f8d26b6458405f8f2d0e4e245430f85231f1e15527c9d55b15ad3e4634286a71ed71a149ad8f6a9f1f485c55c94f29df3083436f48f991f23be27c6c0eb0d4d3e2e6488c9c9f134cbc0cc4f7d95be1eac5a94f778cc21a9a7b5c7a10d3e2b5c07080c7005a1404c464f2d8d161eac64ecc9d1e593d7e9c2882d23f13d26b1e941b2806109a59bcb3716652d4e5a98f6a9e7b3d2434c8f3d03413d267af868526b63d247ab8f739ee64c44c454f73a3f21fa43d088410a961d1c04e4f5f8d0a4d6c56b4f498cc21a143538f3d8d36067c34f868526b6537c56b421396760ab476182130f1261fc76046cb89da0d72345c6cb0d153be677c90e28f5f1ea43d791e91fe2071479e4adf95be5b7275bc50d0a123ada79ccf490356400279bc4df1e4b1814ad6854e9e3b343c0968c248c6b18d4b534f158b766122395c8010e553c063c382b29c9f1d04c114a5394a63c040d28e4e9e033c540d18f009e1b093486e4ef98896111c8344d8f9b1e3ce2648ce3110f238fa634cc69190231d43218c909da73b4c78e4e379df238da769c7af1e4938de5298e371da53be63d78ef89c6f3c3471b4f258f5243ea78ed0f50f564552786c1a503461ebc7804ef99e1a38de71b81a503463be271bcf1d036e3f3a529cfd71e4a06dc814412b9e6e04ac52992cc97df54145f787ab1c6d3ca682a81a320353c267ed81c31e5116062c09888993b32747af8f089ee3024c05f45298e861d4c2944f6f8e861d4c2984f6d868e430c1a1410b8fee1fd40854e459c8a0d1a7b5cfdf214606ec8174f6781f65f1a7afc1af1ebd3cee0418f3a9ec701bc03586209eaf01f403c86208e4f139c3938f3b80fe188279bc12b1f8d3cd6b478da6888305742204adf95be06bc0d190369def1e04a734eed84da0ae2774cfdb211206e48154ee1a1ee3cd40e28fe89d8f0a84154875c9d871d1c9c54b3b8e825e3a502cb3b05ae281259dcb3b16213b06ad995b103013ae66f8854e9d5f05bc5ec4ead87de0fac57c42a385560a8a755cb3f07ca2c1a3bec77d1ede3dc41938f729d530cb43f34b1d8ec61d9c58e4e3fb12e34da6d2c02b1b49245627389149c6354b464b44bd897a623a6ffcdf10a95002e287800a9b4f00b49d94b5396a6068c0d4901e96a73f2c0d7905695af153426c8b5294ef2b5c53b8b329a4b00241568d551c6238fc8298dfe8e0b1c243828d24954b1f846d34095812a2a9255dc7e51575369601781809b3b16142c093e8902b1d2440a410b82163742453c049114d32160d98ef296a71e8458bc5510a9a13f425e4aa5954a367478581c31f752b7e7de81a91fdd297e0d181ad035e4142506cff903523efa4d9c1692b69004605c80848017002c4d9803d1132229428795af00224ce24d9c8a52909249e01684bc9167012c8e048af82ee00d2453c04b008e3bda444c8d1040d204e029825f01091c1e3838fe1065e3fca3becb1706520cb482d470786520cb47f1466f9e8206b477d451f8af65c021cec2d5042a18121c0d2ed0702204a007c661001d0e06188834a86b3132424443578e161c1c69243359b5e1ea46d442b9809e3ec2065d5b1017d02566ce9185036206b4779400f824e025415c923b0196003c28f8a4c801f032c0f1800f024e0ae40658355012a48ec33681db034202f405c861f1d8a0be43f5922d092d003e06581e3024e0ae406583550866025491d800f063e164c0d080b9066a187c30e8b53141a2b7a1aac21107520d0a065c35906aa0d6404a82b924760a140078127063e164c1ab937d0b8a147c3fc85830afe067c3ce834b1a3a1804105816503c20b541ce866f1d560e04b8480cb1b4a126c458806f114e515c32b466f86ae4df43fc879d06b21e8c0f082f6873b013c4d9865686af0d6404a82b9001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37d2878c0090992132c74950edaabe55a2527ca4f10ea2a0a57bc00908fa2bda829c2690689384e6f08deb1a9e414c6fd4e0782aa054c6f348619c2621847034db19bea05246d84db5809601246da4e0d9c4a092470650e584160a7c7434a89854a53221c1c38322860dfc418976e8dcb1b9454450e3873e450a464c06f00da2322051c26307090076051801ca1bb1e6485150dba97e428a863c799218d435e7c094caa1971e6c2a090c7ac361f0a862cc2707f23192861d0a906fd1ece3d998b0a16b1dd43bc94612a1a1f127ecc2ed0ea21d246fb871d0f7a137436b4efb82a23bea7c9c6570b8d087659d82ad1d861e2410e4efb828e05547ec49339f2624cc78f81b71fa124ce0d281a31df5130e26184a71266157279fcf3f20ed42b60408083076516d62da88169e233f040d58f10a1471f14a3c87c29d1713042658e8aa1431f143cb8724954b095c12890b28a372a9428d4b9582f22e54697509f92c246823c1c6630f065b92849d0931955426e29095c891ef439465448dd91ba23da84cc749254542563cd88bb0f853c3612d8f0c84ab096c12a90b28deb1bd49ca5093903e30127cac1612625281650281788f0b1e145eb45e18bd617827bfd6bd19552cae3d6855e85970b2c5954327a16a3dfc1938f9495f32be458a475daaf21d72843c4cf0c211e168438c7e8ebb09f43c28b3b1d861d72844d1370bae401a28dc51b0b89421e1c68c10a10b0e3460a446788ce2842646c2d3191941fe1798464a0073bb42a845d98ba217648014af995f2106456e50759fca1ef25c3c2d3170d41ceb5d8caca0cf436c2259066a0df1abc3c9908ea0a341446475055903a41526a4c8251a9137fe7628dfe847720c4b9c95a9096e08ea68dcd1b10f2323a834cb710832301a82bc56f0ef214ba82ac81f18293cb62768f2c88cf0fdc233505197c20e3460d504f991e21dc690504d90ee31fa821c54d09b63eea71fc81d0ce64c6269ece3f1a7911c6238919089631c5c258503792f2184281ac875191d40ce43a8c2ea05f21d4639502b90ea321a814c87516dd281e0428df7140d405e43c8c869fff44c489785d51ffd15f6358857d139140464f789ed2ee6362a77bd7812cfd0f3617f83cc8b871fa42e144b189625ce24afc8850f851c4e268871312be157a4e8c4131dee274242dc85b22090c6e140831b03f13f763a687570a9515563a580170aa91f1e3cd8f8d1f7610943e34fbb8e8e1d3c3de44f189e2532a23bd88b242e11da637cc6f1fba422a31acfe1204e071c7dd452d860e5f6a150c00908fa14b2084c1090c690886150833d044138c671881788b871f843fb87f50b85403e237959ea0031fdc21c834a9fe30cec1db4f079fe23d4c0dc8f068e3b1c7438d80849ff707c459c4fdf9fbe3c7a7fcc4dd26b92fa65f48be117ae28ac5e74ff1837a3d4a637cfdd18dd3d4e7a99051036e40427f6d055203606e47944fe9861a0d1a7f1cfe3034e531a7f1d05103623c627eecfdd14be3f240da8fc28227053c0894fe1837607047ea4fdfa04606f483c4fdd834e068c8084efd834a068c77e4ef196b63bc27a8cf53202206ac8454f099ea23c24bb14ef98f023be27edc39f23b53f3e1cf820b22853f2e3cd96a09f573eac89f4fc5805e04a2637d02d03723f72298c41324dd09fe3c38ec3248614c413f827b18dd2e6603e985496c32d845cc4f7183b6529a5eac0eb1ee12eae40087ff10062f525a3c1ab1e8508261048344874f0f9c1f78baa874b0e9c1d2808495b72d9420a8b4707de2b6a5b2c415083a2d927dfc6ad107a0bfcb6691789f7b3f6c84985d7213530fe41e8c3e9f7304a470743c3878627227d9c0eb1d793ec679581c31fb93ebe3bd923296c310545b048858f2e221276ed8731db922167c888849ac7002428785091ac53e9e3a5874311461ef27d1c1690c053e7680d972d20a90e1e075838692231de4be489109f273efc78781ab20453ba67c98ee89ea33e740d681ab1ea13e7680781b11e093e4e7c981ad0346413a7c9cfc7034e403a7c8c4e709c61f1264ac009099a13047484c7d98fa32542418c709f1f142c2054f8d809e01542a6423b847600d27c5c57925853e0e17182e901093e063a3874f0f853d763c8881b2631202e400864507fa202a77bd17d21812d8620e8b60990b104c0394b9998c210445cc4bfba242051c80e4b73ac5e3bdc80d81ab1eb92dae0df8f2294632fec5188b7288d711ac26084a894df2f4c5b591d7035e32123f9c0292d7107ce3fb87f2800b035c00240b7816e07ca30bc7f914dd102e26186168583102c1604f4d9e9a4212653c909194d3df606b92f68f7f4dfc3df4f6d88122fea17bc25f05ed02c606a80b097a705ac5e9449f881e127a7b5c64321d90e5612983949ebf0924a1e4f498d0a484279ec26923cd3cce26e91a889fb0924b2144b589fa12d2798c76b2e2139fe0178e7e92231fe448849b981a626e230bc0d70c2d3cb61ff92ce9ca71d6c7294f29a01e413c0dd91489def06bc0d98f048bcb17942e48411080a30ca76fc579139d3b762a685e10ea61d2c2a84ecb8eb607e46f849a5a3d226948ab4adf80aa00d432b846f0b95290656f91531dc6142c8a64a139426290275bcecb0a1a143c8884adf95be3b742848ede95bf1434287914a94273adc8264915acf210ba3dfd2ed048a) (ReplayFast.packedGroup 6 0x1c7c3f7801d0b86002474d8ea51b5a166ca9742b18d6e1ad438f87ef003a170c00482a11b0e165c2058e9e85431adc35a871f003a102c7524293885a3c22120c05100aa23241a88a6919861ad4120401d803a015402887e90fea19943308293060a3d8c70842938cc2199400e88c900aa014403786b50d1a1a3c7d3835114d2330c120cac71551042e01496e081ab03c42718e3c803b042c34e86990d1e03540788293054200742b982e72f6e37dc21c8dc902ae090200ec2a10866042c3a187e110aa0a4c06a84450e961fa43478869018a1a6434e87530eaa1adc35d819503160ac46e495011c260f6c1fd80170a7a007495a43fb9ab6375c5df43db8d6a1adc2058dfa856305841358ec48543042c06a84450e961fa434788690e864a241ed4241888a002401e86b700364ad45f280170482375c3918dfd1a125cbc713429382160354222874325120a8206ac10b0e860ac4926874b0fd21a3c43480c50d321a74004803d08fa1d5435a87430d6e1f8438f819501aa215415983db086611a4aa18d2514ee37ac4868e151a7a3a7c6b584cb02a60a4c50591d08563042c3a1924d05431a643a587e90d1e21a40628667121a1adc35a871f1a5200246c38d3d15d1042e158810b05420fea205c90d1a790cd64868cd085431d2c3a18a0f0f7a0a843f491dd018a002435a86670cc2228a158c19502161d0c3f088550fd21d2c8ee80c50fee1ad435d83fb281e283c1a587bd056238044868bf48563042c3f4874b23ba1d0c3f0885507f61ad435d940f0fee0d2c50787bd123210cc0628deb01d2002423e93a90d1a1a6c135845702d208dc6eb818d018a21843a587430f7a37041588335065e37945f68dfa87f7042c3a1874b0d6a1adca3b8e1887b71d0c3f0885512310ac63aa87f707b62d846f68de51b45042e3f4874b0e86199c32886650cc2042c348819103ba07840f1886914ca03145f789190f7a09b43a587e910d203143fa8dbf0bf610b42e486c282171984332866721e2002435a86b70216102c0c58e1d11660ac443583fb1be6353c6d58dcd1bf6142c21c808b0e4e0a149f943fb950e0ac621990f10e961ad435b871f0c1e1aa43d196a1166a136c21c8dd705623724c418c6b0036378457a42b18c1e136c6eb86b70d6a1d2c38f96a108722cd43d1843321e2115c1fd801b1b62275457a82b11bc10fee7ed82be85630ac4004847d15ea383421b83fb118609249328d531b9e1b7471248b39c3a102c0c5810b0cc2199c8788009142a29846e48adb050a4e347098aeb1be6353c6f180d70a1622ca575c10b0816062c70e8a1514c22a1e1588a8695b71fdc21c83451b752a1e6e490f10d52620c5f289d50482379c7098db515e92986aa181610c0639d408e925d1c152856878860f0d52136c6eb8a151b92620c00d8be513aa09046f38af51b8a2bd453086b70d6a1c7c3d186bb03b231ac46192f124ca0a145434a619aae09346a94a158c1e01f4aa18e752db5102e08586610cca194433387f714ca065c70e8a61081621ac1a393bb1c021d2c3a186a90f7a19c46c2486b80121fa43a586b50e86115c3de886b018a228e48692791b0e120c668440b886643b487887e90e961ad435b871f0c1e1e8cb1e96a1166a136c4959541200210e42058e0d1146115c4358a1515b60312530c6670216065c70e8a610fd21d2c3a187bd245a2462530c60f09b658f4575443783b210dc53048a3886643b487880090d6a1adc451871f09b61e8c59a8dd718d637cc6a78af71bc20012635c00908fa0ac470683fb22ba548a5f4c0090d6a21d46688d2d090633ca085c6610cca19443338195031a29943a587f70d6a1d0c35d86a90ce2042c70e940f069631f46358e011b0a1ef43808be898d71ad435d940f0fee0d2c35486710fd21d2c3a1845710d631ac06287bd0e02002423e86b51b422fa47558adb07c60fbcb988c469b0b1ad46c24c7d8fee1ad435d940f069603a408590f10e961adc05a96a11ba21c7c6e08c7d1c0236165f68be898fb4e3421990ed0fd21d2c22b886b018a0adcaa08bbf15ee361a5dfc009007a0ac48e8410ba1da299487887f70d6a1aec70e940f0696042c4538da082171fdc35a86bb281e0d2c00486b7050a02d408597411c022efc6f395011b092fbe004874b0d6a1d0c35b87c30e3e2fbc65c8c7c9bd71ad470292789bcf111c2258de69b0b37ac1588d849c1b38ac6f081d9118e25742af8e0c9c57002401e806723a225842af8df29c3b1d2c35a87430d6e1f0c70cc71f17de05e2514c3e7145138463918a68931b00243fb86b50d76503c0c78ca31c2226346d6488d8b2e22326c0cd81001138160048e050d8239ba709ce1304b6093c70c4e139c9a093471540cb81d2032a703c7bd05e13796004803d0562052c8e84dd7a71a375a6d5ce7500121ad470940d58562379406a8d4e9b03165c2ce8daa95d32ba474f4a878012554cab38dd894d3002435a8a6914f2120c5434d5b9d160022205c00908fa4e947308d5b1b02102c72e4df583161aaa6ddc7550fee0f648ed88a713a92bd6004803d112a47449328df31b9a57a46a749d59b7637aa453c8a713aa50b457a4de19bc209246f14dbb9baa068c6dd4d859c0a361470e46c3801211f473c97310d8536860048e651b4249d46ea4dc59bc609346f34db19b8a36c26e4ce071b92)) (q (ReplayFast.packedGroup 6 0x185c33a8d0e858330546848c4d17060b045ee4a6185ce11a252fd0351a4128e64868d20946f115c1e940018002431a3d9c0010f65285600090e48bc300042f04221800208821bac00106e916fe00085be941f00047634a0b80023eca501c0011f5d27560008f70870f00041c349cb800256fa151c00105452636000911a930700046ef497380023af22fbc0010bed256e00089ca92b30004bf046cf80021b3a464c001289915c60008570916f0004b2048b380023a1a454c0012385228e0008e7e911b0004b0d486b80025932430c0012c5121560008d68820f000408345438002150a19ec00106790d960008364866f000419b45f9800217e23fdc001292d1fde00093e48feb0004a0d409d800202722efc0010bbd1fbe00091be8fd300043fd47e18f1a468c61247db882e30223aac7710ede2c7a3a9c3a9075639c23a5c3a907563b123a1c6af0fb63622399c87516d11cc65ce8c271a72105cb9042c3859e0b0a393cb7b19ba10746db4723900233d2372d01123451b0e000879b0e921d6c36146dd8e921d443de448f891e086a362c98f2c011b0e865854e8d772cb45f08b89312a4e7a2cac5950d111ae6000933f2b7d185e30b8d1e8d6f06c47fa46b5882a10745b142038ef609f410146899a2619d4691463788362d5231ac6751a21185e6318d0f184a4e045cd460f90e634822e8cc5d2d15170e7788ee68b2b19dcbff455f8abe3c9c0d981af1e05157e7ad909c88232e742088c648aab19e49014529881241a21a8cc6f06a218d452f8fc289e306d431a41bd89e206f40e081b503923c2a0dec4f11fc640b40de8f2a89e313c42948b6b204d14a60d481b31e2513c67f1908a888b0e7c7f4440b8992102a21cd08517b910de2688b2a880313c42a643fb82d63c1a1edc8071f7d0d460d48fe0860b0c0cc1c41f38ef607ca16ec7eb0c2d0a7e14f8ffa85b3201479842b1905a540a157c67d05b10a864038a388533209420042418cc61a22101c8452325045e3998730818b0a6410f401d89b62aba00dc6650b29005e40e8d968027094c08b4009900a1b12000c0010026002434a869f1f190026000801b05b90006009801d0fd21d2c3a181e300021a5434f83fb10d2080c3de89188003000400e82b119de004c0f180090fde1d0c3f085c3002e090406285971b0235940c1850f10a629947328ddb07b631a2062c2b1002600743f4874b0fc232cca978d632f0e1a5c634886917d20312120c7010fde00742e1801303ba078c15887f70d6a1aec69f818f0ba236048c6940f1946180c7008bd6802f1fbc00e85c3000200241208e9f0b2e005c6b5850f055d005e000800904823a7c2cb84cb0fde00742e182b1002634fc0c78daf055e280c28485cf1d32005c34b843884831fbc00e85c300020ac4677801303c6002435a86b70fc21c7cbc38c6905420c141a8818314ca09042cb8ddb1cca0f6e45b83e10c8a30e21a8c00105620074677801303c61fbc2e187e10d6e1ad438f978718d20a841828d81055d0c16004850f1ac611144c18d55089e355a157c2b119650a863f7801d0b860004158801319de1f8435b86b50e3e5e1c0f18c6900121d543fb8743031e06146c08a65048214241508445130625cc721834704d20abc45342a1802606140c780091d2636a493a8dd8848330d465a8cb107c205bc6ea400180020fec1504001803a0ac400980090fde170c74d84cb00023a9412087a3231a0f6c6b383050306377404583510817142c06b95c724ce157a1edc013003a26347344241803a000475287ef0b86004c15881e30d6a1d0c35b87e1158e38c44298e6914ca34f41f08c568003002400e8e9b0996004c35a86b70e3e09043d18e9507b6359c28580d70abe256c4ac893b24ca00021edc009003a3a6c009818f030a36b493a8ddc8563004c00e800908fa1fa43a587430fc214a434f86972a6615bc43482b101890a86009801d0fd21d2c3a186950d3e21a410187bd05420312182c01d1d361fbc2e180091b5a0c142cd8cb30a160d462b48e9480030004ae38dad0116060c6ee42418d6e1ad42b4871e8037007400487ef0d6a1f842e18351003615bc5398a810c92120cbc38aaa80370d443f7801d0b86232402a805300a2002423e87e90e9609047b78e49003654bc2cb8e272369006e64a801b001200f474f8dcb111a3a421a8c351119201540298051003a1adc7528e291d1a28dc37242dd803a002423e85291192015464a80510036014c01e87ef06a2170c5348a3714e6358c2848e491d263a244468dc2848300743f785c30481004e00e82030c1e0f6c21b80130ad20074004847d0e8643543a587e90d2621a406287530fea007400486b50d721f8431b8615305a0cd4287840b0aaa047c16e440b8d6a1adc2058d6a8c6f002435a88a28c1f10dc1fdc6b50e861adc507924d0e3d0f6e3a5843700261fa43498869018a15a415040138c1e004c004874b0d6a1d0c35b87bd07f6142474c83db1cc10fee3a587430f7a002423e801d0a521fa419a83fa8c1f183c21b4013886e00743078ea500263a52307c74b0d6a1d0c35b8a0f115117ee284855e8ba31ad435b8d3d2a5e2b1c3248645197d10e675387530fea007431b8e9f0fde170c3f485fb1d2217446578cd70c8e337a21bc01d0d5615a43f482b107f748b406243db909e34f2182c6b70d6a) (q (ReplayFast.packedGroup 6 0x18dc5fb85690f364cf475186710d022d044d58d1104e621f44c38985111e20940968a8713ee27e44a9896512de3a842ee8d39128622b4c2b94bf094e34bc00a81130fb118de66985690f364cf4b50867105a62d02208c1cf082107463ba95910e2a493438d8e38839f073c0e8841b0e8507460e7866103a218dc0e781d70cca189e3a1881f0f4621d433b8a5714b631cc98c85690e6e1e443138c9f297e325a3a1c87518091aee43a8c732f4a2dba31bc651039e40d20e8c87518fd073e0eb87432fae199433086510c82073cb498ce5164232cc5bd87710cee50243ca827313e227b484792150faa4be20e7c6650cc2075c328864103a2073c2bc88450ad24cf4338868120aa18dc3ca8a7710c64c644f789ed197a2c6c4b789dd025a36dc2ee939f02d6128c5e786c32e6518de3d18a1b14d2287c5bb87370f22189c5c894bf1719074632881d1083a18da0e8c651108a19042b4933d0ce21a0482a8cfb18362e2435d8577025a50244f789f312de22f42ee84a30d86473cb99816b031607446b680c108ae435a3a1c1d72fae075c32886610e8633942b4933d0d023044622849f19b91d0e0eb86510cca19043a1867b0e9615a499e86710d0241543d88d4726320f9c3ca8ae08f6345dc58d474b8ad24cf4340905516c65e9461e474390021c166298c1b1a022cb237bcb5907f22d9a30bd85918660fac5db43a7874e2c041f28aec8c133124b4d8c4922ee2c8a291c7710ede2c62163c7370c4d07ce0f9974285832ce41a241d783ae0b0433386511a3d0b06163868302f2075c16386512572346c32886610c82339437b8763106e1a1491694bb10de1aa41fb84210e96148c67d857717c201cc160452396aa2e045a58b5f07ca5caa0ebc2c70c121a0c0bc92b90ca21994333864103ae148c32086670ca21c140eb8667184a1a14a5d8ca91a1e19d44d58985120e4f1c5fa8d3717361efc114906683af075c30b47058cc2199c6794609858e182438281788e7b0f841f58bb08e0b198433286670c821a0c95c873d0a461a1491694bb10de1fb41fb87050cea405a382c8010af220ec4d58987130a21e4942895323be25945b78c05193e52bca009721192e2f1476687048e7b21e463f460982f20b1c34182c725720b1c332864103ae18243d88763100215e441d8685245a52ec354874b0e7a30dc5fe8ba918b61d0c5ae47b18d0a48b4a5d886f0d5220641fb874b100215e43b1883b058215f40b796fd1afa2d12160cc5b16c60b045ff8bb305fa1d0a304c2c703ae198433286410ec61a1491686a90e9618243748c11188a30b466e474b8fda1d2ca5197e5166a0d1a39ec8010afa2e8c1e08bcc8c1330d45e58c0b175e2dd2163c6670ca20b1c3048d1e8e6305cc4574609921a0b1c208c6511a410c663cf935f29a212ec9b7858b1be10b1e33086650cce19041638319066a243420881790cee26ac4c591ed130e1e343b28c630fae2e6a208c4ed188e33c40b7878d0eca19dc3168987131647b43eb8b7c8633199c48c86671a86104416386610cca0c64669457d82de200417f83e510a20d744ed873d27990c6667a8c6502f21dbc276816f06ba0f941f3831917ee34bc5a0830d23e110463328cd3058e199c330841119ee319c0b78c292eb2262c8f689ad173d1046163866102f2104467a44b79002309c632816f081a5bf45ce441188222004632974f17390b1e3338919108a194433392db0cc219941638cdb2c1e4f7c20f93ff046a09c43a4828105061194231816b02e6223401a826b05e603c499e84b71b0e0cd448689350f1a2c7466c8b9b0f9a5e9225bc6710c82505449a8b1d0c124f2444789e5096e33545e8939f163d12de276857d15ee2a1c69d84b71d71182667b8cb717b62c8c1f78bd8858f19843328667058e0cd46c3867702f226ac439888f13e61f82163c66519a6198416386670cca33d4328860902f233d496d87310ce24cf467a8c270ce250542bc8bf7173a0bf420b85650f6234e435794010452208cb528985120a60f488e47b1905e12eca6895fd197648a4a5c92830fc600acb8192ed238d1cc66a189ab130e254c9428985282a15e496d857d17ee52bc6138d2f280234e43408ca72bfa4cf43f18ff91df11826a0a81790ab34b6c31a85588afb351c5fb83ef168115664d5898512de241c4c389951db21d942bc8bf715a234446138b9d104a04b46bc82fd2802105c3c785dd0c12182c2be89b706be34e425184a70446089c1c5879f12861bec23488870e020b242ac87b0858f199466982c7126a2d82163c6670cc233d41638b6b0e612d8699e830f16c11cc66a189ab130e477c4a99285295e34bc6138b9d214e105c5a087311f4a2702163cb6b058e05e25b5c30f0ce24cf45b0c74b2fca35b41a28b358242099476242c79a860b0e4d5898512de261c8ef8953250a1d942bc8c2b295e34bc5688d11184e2e748538825025a35e420b878f16821774304860b04e60b0c4e09721211e030c11386b1058d2cae20c93188e8720943a14af7973e2d4457282d387de351a165cc8d05a60b2c5c34af59012100c17e8579022e4c62575ccb919e92ba634286a895b70bf49d04ac78f2a2abea04827322dd2a1e357879311391f5e13c93d30fae423a53bcc0d18225e9460d4a69839e2ddc5c4931916f517667ff85d92111299664881788c2f) (ReplayFast.packedGroup 6 0x27244f793c08e4f1e3465e8577107219cc33393372c22331c6a493b48d7731cc43b86ba84775ce402a823a8def24541eb46bbb00210cc42e86ba8deb06740cd955b057e04aa379ce71156d0e9e20a86771eb90e0e1cf8382856728c4a3a83a680233e0c3bd827d2d0a0acc13480108d870d941d746bb98e232e466746278fbe1fc42e3460f8cba158427a879b20ae5a8432e84f50ef21e6c318924d252603a4136960905de187c0f290bc8aab24345ce452383c624621d3cf6d0dee28c2110c569037a088494e83978c32186c6fb42219b1a06f61108683046a211c48c8235037a0e9c32082210cca198432886710d1e0e5c18a8523108a1e6c2aa969910ea0fb4690874b16821dec99491872d3e05cc50a4555995640d463f8c87103a1aea291c6510ce2198433285550a4640d42a8cb6918fd0e5e2a883970ab321d41f08c64872f17946559035206605bc1cb45518aa21556b4c88751a22334c5518d208aa3148c81a903316d205bc39344ef92e230ca25bd03307ce2c421d3c1bd30f90e5e5b78c8f190e36dc65541bd846a088434686990cc219440de8847062a3cec7ab879b072e0d443108169074e0bbc3bd932926da1fbc0b986c308f252fc41888170fed0e9e7c087c50f36196486d90a3113620c41c241bd8cc2194434c868d046a08842168f570f360d44b5581bd1b4a4cbc2a688bb0dea4a221a8c4e71f7610920dec42d09e206f415b96b4846b088411a84ef22d61a340eb42358442198411a81d71eae3cec1a8841f2c1e41fa1a8c221046a075c1a886610d1a0e9cacc8f57265e3d34486844317ed0e9e110823503ae0d4434c868d0cc23d5c1d3839714dd0e9eaad80c70fe6065a1cbcf5729ea5ad415b854c86a3198479d8f570d1a0e7c1848d711aba111417994f3240a1884b5a818b26e6139cb9c8b53121a2e52169ca39121a18d211ac569046a0e5c3544235846a0882161c79b0aa108d633086991eae1a3432886650c820b0c0c59599265e22f42228f4d05ce0b4c20f8cdb046a118c3a495d10f790b4e426884714660e9c3e6867705a50b0e33086990d1a199416181630c42139c3e342c385865bfc53742c38f365a84a1581968443005411086610d1a4d6c160cf570d321552110c097108e246432880150cca025c33086070442334c6908d110fea309a110c875206a301463f841b0c4d025e00a868d00ea025c33091e50cca1944423890d0e4605e43078cf519a634442ac86750585025e03a80150d321a343308651121a19947ab870519a605e430784b719e901d600a86990d1a194403a88450cc23d5c79d8665117a0b9c16095df08c6025c0c58173265e0f3c3cd88bb0a9a08842a84097812e065c0b181290c420c7427386dd07b1025e79d9491047a2114aad96e1005a0a0c04b83d90f661fb4945988b0a990b0617381db061e0d440c5816329220f541ec8fd908ae0b02110d2892baa46ec37984791d9652fc11043519ada05a4ae8920506a122f63e295d108d122bea79854c86a3076c1878d611ada1b5c14f8a3680eb198400a865106a21904303868d0d323d5c33280750e0b4d6c2aacf7315ad01d62188d212f2601d21a8c0150d1a4e1442e867b0862155433d80151eae194434693850c822004beb885d08620d4499787050cee3d4243ecf9121b91556608855519b91d5640e97a48e6b15dc6bc85db12da1cd499146098f2a176a03ac07510fa182420687548c13182433a8ce090fb310462887f58cea4bec98f8d788eab200418183c114522ca203acc011826303c60c8afd100219d403a46c38f361b0c3fa80e30e8e031c49386588d871e6c58b45238a46320a35ac677191513c663784f106a1148e6498d4718ed12fe8608b48872f1a3c00a81d70ca219841cb8ce50d6a19c43308641097e0e7c9ee8a6107ee31148bb8b20897f198433297d70dd219c41d38cb31d5e31121cbc68108661a3c00a834f03ae1e8c291831f073e0c2453082ed1ae23fa48a18df703a2062c0ca95bb018a12fc01580c71256294c499855d1df65e841cb45238c82199c33281d7002a1a3c33885230f365a8416986b5883e1b0a169c7550d6a21f4169879502de45dc4e18b248eab1d545198d47188215f45e842d3976630f41698b0690fb2ddc5a682d315c1148e32086650ca2075c00a868f0f365a84291887d083e1f3243ec6650ca21a3c3cd96a10a4619043e686c3908a336c3a486c32132488494482eb05da36fa3e6cc531a422f846428b888f635b8c59c96c706891cde3ba871d0f7900560eb80150a2f15a45744411a74e2f640b78c42802b199c00a84111a850a6635688070531104600a86610cce33cc00a8667184a199c3328015082219dc6688b9b103e1e5459544118cce194400a8d1e839f106c98c40158cc2073c00a8cab2d32073c00a8cab0822075c33086650c82145c3d887370f7f0c3cba1451799561d543d887bf181e2bf427683ed2cd20d7428b8c008f7f1ec439187551956334c5a084ed07da478c1ae851718c91ec6655874b99a62fdc1f58d470ce261f239bcc2703b615e466984ed19a61dbc3bd8723218a319418183e1275645ec8b189e31032208c1388d392da22b3c69740158cc2073c00a8cf48c6f0b9c1a0401583ae10440e786510cce199400a41138ad21a0499e40158af210cc96d87a319a6309c276876f173a)))) (q (q (ReplayFast.packedGroup 6 0x6140c181870d3e17f436c82950cee2a142b48beb0c9e291214ac18110ba014c012805100da438480d91391dc63ed414a8a9321922a44abd88568db301540288679203645442eb91588cbf290c5654631a47218c45f5885283032b4c3e7818109ff13fc01fca5d007e1b6455f418183c601540118021009e014434281d50cbe10840c04a578c8e19145334a5383c6294a3e7c6670d0a0d5a318c06b00de1a4c3e744ff8ad2125a182c76b0609125e27f8631092e295c52e887715a5295e5618cb914a9125e24b84ff03c6294c55f8631121a2b0a24bc63103c6125c529c06b00d2008c3338a51b006462491c979f1f7106060c08a6e948b2a2c52888791521290e569887514b92886139906e8c631a147c644ff948a13fc7c6868515a513fe0278055299613fc318879b1f1a290c2008a530d022b2c5398a9d151e4bec40e888f2f462882529c05500a601b403791a50e4a620437f4a4580aa013c338854c8f9f1f3c3104a3994ea2a7c4d58a829463076c1b291428b0f161c5394a2d8c922dca3e6c6150f99287e0ce97d90341286e8178cd2941b21d464b49f9ad3231fa484cf61141a06bc0d190408dbf20bc3cf922919765c9c13184e70c361b7c762808521a6152c0718f808dbf242465d922904c620bc3cf97272fee4c2430d8c4b1d8a152c4108747194e4bb43f186de921332ec9148263105e1e7cb93940b1212162c30d8dfe863332ec91482630f9a04cc7628318871b0e341d849f784e647fa4eec0eb017d10e621c8c8693031e549e0461787ca30ba1eec61718ce0f7465648a98c2e2fe239eca990fd1147e15f819e897f2e9c5e388a72cf62ee4323851f17765d6444789f3097e2ef495c873c897f2f1c33a83c717421a0cc2c881d097d147e5e388a72cf62ee43238ba70a3e2ef433a83c717421a0c39ec1eb30b1147e3308ba7178e185421192b90a3e21ccc2c451f97e21cf45e143b180022fd44c09832860b15e4276934c80030c140008be1108626045fb83b112190c1600092f517c100060008bdd108e0c145e281eb10f22fdc1dfd22502f10c161828bf70a3e2432182c00117ba07dc5d983bf169a2e9445482790609147e0008bdd130228b492685690d020e5c99e40178cc2108a000c00117ee07dc5d98b4d0f2a005a000c1f717662604420816f1152147c5e2887907c205e44ee91ab0c8e2f3c2b780011e91147e45481f7176628b428f86470c8a2f3c5eb827f15e609dc34183051749147e45481f717660f1c3418ba4878f05bc2bd8303081a147c42583c693bb07dc5d9970d169922a633a92b917b90c160fb8bb302de28b41a78305123a24844b7888f03c65cd45eb89dd0d0a179a13fc65d03c602f47bd8123023e09fc3c9856d1151277630386151af22f721d8c3b10f36223492649c98abe165c4e1d0911eaa06ac80a46a383ae1a8a4dfc0d91bdd26d60e081bb1ff91f5681d81bb1fe51a2669186891355173613b84ed02de0ff41ef85cd0faa0f22382d22919762e648f04117901215e440f82fd022d17be38285ef270926b62f196b48d971dbc365499582024dd2499c6d1067216fc43591b285b703ec09d965712650a5614a82da9317133c0aa8896901b0cec40649719f7619624b6c1632b760afc07d91db239a178c4ea49358b5a1fa2499c5e3066d24ae27291e08ab714342ad974502292456a2495f491db595c4764905857e03ecadd837306ce3534476c5e30fd122f61378dbe915319840f198151c1121362b390428ff72d1c7fb401b803622a23a7c43327e91236248852a803709f44df848d041a00cc9228265017a1e1c3a7801b0cca07749a1973e891b02f413e848d286d1cc618e817326511236729878904fa26fc9228265017a006c33281dd1c9e067424687308f2719ac704827e8cff3f542288ff483cf1a3400a41e583ce0794042464d8c924eaa28bc9ab130a2594c48832f0fb1116e3b78bab10a1108e2b49806877703a454443638b321832160c4e7010a09bcc234075a5720eec03a864d1a3e0b0432680750a2e0d8c211845b0d0a1f7c3fa94bb0bce2e5c6868d35235e4e14096867527250b0633083630846116c33f868529760b0400a467f86c6108c22d87df0f2519361b1842308b61a1491c94bb0bce0b041ab43bb86c6115c211845b0cfe179c3fd817905da0bac32683bb02c6194474b43bb8cfe39c41dd48058c3e18746fb47fb88b6108c1b1867f0bce5f7c10940a181423f0203ac3630846116c03a87928a3f209428f407586c6108c22d80748fef0f941f38ad88e0b1fec8fa45178fee0bb422d92250d0a15a438285168fef108c610836308b61fd695c86850426179a03ad22500ea1f7e2b486850d4d1e4e34285e70fea05e22f3c0150d490d8e2108a4508ae108c22d83f7147a179c5598a2104f20c0c41182290f261f7c47788ed120e246c1b1926f00a6013cc1b81b71e351fd695c82128fe71fcc57883ef07ca2c123f9cc55165e0f8c5f147f1802a1a8a3f7c1db1d02336a3efc46308d20fdc95e47cd80a24b62393c1e3190d1b9699489b522e9045e08b86e48d77199c65e87270d765e7c42c874919b61f34338867322da33023e6c81d2c222c6c61e83e313a22dda393c727247232ca393cc0d0e4e1d2ec0081788e4f32f4393878d0aee207441c8a7319823a0cb338c3d198e103c18186ad100a) (q (ReplayFast.packedGroup 6 0x1d2c0fb8b2d1712107466084830f1a1e8c1d89179132260cc986916711d61d243f193c119b633ec8128681194d09c633388f083ef1ab48d2858102fe1e340fb8643090619dc4d59891130e223c4a9908f13e609c414591a319b62bea0fbd18916362ddc167817f231219dc58d91a516ee09cc35d870500fa020404185650f3e07dc4d2881d0d0232f23cfc17f16ee10743c687a310721c7c6df879f19c6336c60691a313e2477c9b5961509d22242382d1a523121e8c0bf81f7103e206c40e8c0d199232f420f92210e091aee8c48b77163646943d1817f204240e40fb881b103a33243828cbc83ef09cc0bf841d231250248d389f104464a144d186bb1992593c4c98c0d212e07da35dd18902fe48a435d41178cee045a0f3c69103cd294e137828e8003200c0008a51801e05e2527d5bb270a04fc09e8d990b8e1714018808126f509ee13d96d8948f1e7ca744295805a00a405a8294948b5bbc0ce4a438646362a51fc30d03b656ec4e58373068d28f61d082112285274e41989d48fdf1aec63b46f3a57232f211ac2350d551ae6022879713a601ec37940458f2e15cc022438383b6211466d93ff083e1fbc6b882810d720e0a394c72900350c6625d868114720c642fe4a398d021b7a517c4ff21451b7e25d86de945b1d443a480e50139288e0ae885284ff0f8c4e841e583ca42f2010c02104fd1a8e01086a2858300841604805804220120f3c02103cd1fc601087f08bcf00842f341e58042079200dc02100351e4e01087928feb00843fa47ef80421fba110c021044108d60108234812f008404b473780421cda0e8c02103a1004601080108ea700843a9439780420e5a00ac0210029075e01081d68de7008437941f3804207ca0dec0210379080e010820281ab008406a4a1980423f6250ac02116d928260108a14940f00847c949d38042281a38ec0210e39272601097b6874b00841d24911804224424e2c0211f05270e01096a8917f0084722428f80420a3a459c0211d891c86010872090c300847114859804229fa42bc0211b29214e0108d9280e3008403847d78042578a3e7c02115611f3601089d28ecb00846af430b80420c2a394c0211d751bf60108e9c8db30084747468f80425b2232fc0211165195e0108e848c67008457f431780420c5a282c0210a0918c60108e808b1f00842c74587804239ca2afc02122bd146601094e282fb00840be44ff804239c224bc0211ca50f460108e46875b008471e4175804205d2157c0211c690a560108e32833300847164181804218ca095c021232902160108e2080df008470b406d80423822035c0211bf101a601089c480ab00846fb4053804237c2028c0210cad00d60108034809f0084042402787a22182012c1c31f91008e0d78f228043060401088730046009401084970ac215a402a8181143229b420e86471b6d008e0128021092e15842b4802303c60604027805102d62f4c34788730256191c5364025804206044398021092e15842b4802303c6013c0288a6d152a194433e919b16e6192453e402180d20604511879500a6015440e8023083a218c4f68021148e246c4f884970ad22afc2b08a750eca078c012806b004e013c028806f0fae2a7c328867d23362dcc24c8a830c422722010d215092e15840348a750ad22afc0c08055103a014c01181e310720084027805130de2a7c51c84ed0af65374330800f02d62f4c51793ff033a14fc29a8a3f13ba1e246cd8aaa80ab00940348a910302125c2b4805480d3294c011405590e62a2a029c0250302125c33880530ce615a45f58a8b306621cc5484053830219e4338802303c600940278051150a19445f58b7330661f3201fc64316e50096012805500a21a042fe84970d3218c4565402580aa014434085fd0046125c0278615004a2a040f18699145a161a012c05500a21a042fe86150046125c02781e30d322a0454e864516e5008e0cc8069092e008c34e82948047066401f806900d6008c27f85190252066c24b85690a322fac035805500a60144036806f2a664cdcbcf87dd0fca0edc39483850dfa009214ac04f00a229ba0ccc181092e1a5c34785690ac20abc01f8069092e01ac011802130065e7c09489dd033100fe24b8569052a00fa157c6d914b90a56b0b818119722972012c02500da086403583ad00aa014c51e83b114ba282455990a5155101a6034865f052a190424b806b004601b43e786970abe0aba3e7c2950c82214a034c2950c8201a442987ce8a332fac28c485397d621623e6c641092e15844298857117e19243e68a85233629e23e6c6870f9a29ea45fca6b0b0e32f242bc64714ae1f3465e48538c822a4453a86870f9a605c54f47cf83021f3c24b40698cfa0a5424b86970c820604035806900da01bc760855f0f9f15a436cc87710ea2afa327c8f70f0a1914828455f80d601a401198032f3e48dc91c8fb8852b0a5424b8697052a01ac03480230abe193c528865f8302217424b88bf0ad22952327c04f00a2420c0c0885d00d601b4225844720f6197cc0183b68abf1a3c24b4295809e014414a8b73031601440278b730302015436c85fd0abe193c33c85c3030219e4013804f00a201bc33386650cc2293c24c859b13851b66028804f16e61a6424b464f80a2013c5b9818110ba199c5498a90852b060424b805500a2) (ReplayFast.packedGroup 6 0x1ac435780e1056e535429991cd0b9e178c72d89d50952252c46f822b0463386c1b783771c8215c40a68d9e84571acc357822f069e031c01491f484070dbca4a830683ff3d4c0f6c1ed037e06ec77f41ed9e2607147e141cb9fbe069c0d88f0e82ff4064b1341719a5e4cdc6a140098d7a002400f87790ade199427a96e521aa53c4aad94ca8223158c3cd877920ea4b2a05bc3dd115102a62b790a12591029e05b8a44803f02a45fb80a719ea00240bc8c650036350c5a08b9d0c8a0fbc9cf9677003d02a60538009246e3192053ccf5001202a40538bf323121d841dc86bd17ce28cc5fc864510a2276c8cc84eb16a1029e0bf80a919ea15e435e8be70d5a20ec17f80a7167a2ab4560876d07c609dc0888d410c8a21443a58ce91b0628a40b889e313c2120412d889f11ce23fc1a986530d160cca088d1890011029e0548009231200243b083b90d7a33d45f38a33014e08945a140a785fe141c13b93cd04ee08043b082ff1322238c47e92c51f0e30ec329833315aa1c243858111014d05fe054817902fe0b5c5a0417f97ee02a45a08179298610fc55e40a9acf60022046d1ad08d1002667a800380120234398827d0c7e334c32184ed0af2000c38083b10d7a02a418a932902d605dc88e898702fe5b443bd823b156a3502054c0a9076215e46698003001218fc380883b0c4634e40e58c291976344c6a489850d11072e0548d390762334c321857900061c040bf8cbb03be3442054c57919a6190c1d888070906000c004808d0152169413e863f0ed613b4356883b0e06072c15081ed250a5b449fd877b064a35046c589e1256507b640386bd0d5a278c466845b05fa30a20e5c0030e060024046863f19a6190c2bc83b124da208c0bf8c23223a05ac10140a984fa18fc32184830ed613b42bc82850e02201c356883b12ce258c94289532da249049fd93e30a221d043bd911d03f607fc052808b01ae05ac15680a92652524445282fb0fda0c544a3889f23aa1be40e587031046308a0e5c76b09da190c241851109a234eca578710821f387c69c408d801218fc66984830ed602341428003076229245258c6704ea30cc0878967250a254c9fd93e303f60294a5789cd18c1043e66983b10af2190c004863f011a319c0bf911d02d6000c5248285149609d46198483100e1af42d281cb12a2254c4a089e3021e4fea0e5c64303c60b620bfc483100e1af44c38985111e4a144b289e527f61694087c32f08b5023600480030762201c311817f0d7e043c4ed808d196e18fc66a8cc507ca2142046c10f13b6258c4a7800302fe1b041d881ff0d7e00ec17f8009050a201c35e84ed039633d42bc864327c61f6435d859f0a22035c19784d303da2254932955301520234b3141ed8c7e2b5200cc0192ab905fe0878009076226440bf93fb19e9072e32383e508b505fe65b81710c7e33520b8c2ff07ca4b12087c3b10012043c920975919e9043e3118cb70c7e33543b48cc50af900260048cd2814f09dc1f182ff04021db42bc88071132221c45288d902fe043c053829d11ca238c4a088ff187e466419883cb294a05c41a9868b039608ac36381ed08fe2202115c6e30461029e05380aa82ff09dc1f182ff04021db44038b0d120205c405540a787c6022c2798580801305fc67a857900060ec440384ed0ed6120c3218b410402342c438845f312200244cc8037014e19c4303895512d2144435d918f1466319c56a82ff07b61ddc2e991ee82ff2d04669822b03c605fc1d8828b050e33da145c2010c8621c46bb899902d625544b482d8850f0ec46698d0b19e908ae1d8862304562c8c1458c8319ee191c9cf89e311ce59fc5bf422b995608ac5a042758c86120c3b584ed100e0fac42886cb13c62784942895312ca4fec28a96270d7607fc04584d101ae49ca115c3b11a1608044388d7708be26644cd816b014a25a447487d92cfe04345cf8667033d000e0018cd2844b19142be412f8cea2a6a001ccf5145619d41d8870519ea20ec2bc8d7b1456190c4e7880709da04bc06b84cf24fe2644920911d133225a43ec86bb09062244087808b133623a42ab86711db21ab4308897d12ea25dc4bf89bb12864994054971d038206ec1008225052e000c44f8301064208ac255846d144a2202115d27f133624c44c887612c260a1c22a887a8007080493f899b11d20a5c308897d1376237c4bd8991133a1d843d187d118f20a34413878b2c2609d443d8393000608ac375428d8c0e4ab41c7960314c6078c35142259286240c3b0828d05420c8c1949613104e12ac1ad846d0096220411280669123120c3b08d0b1542554c15088a50ba640da382ccf50e0a334a3a5d355273d1c162bc84ed1af628ac1d888070c8604bc93f8999139e133c4b4870512f61aec3a5479f8cce350a3a5c6750c211c1606b95ca8d7715e432184830fb2053c2cf462f8c861a9435386070aae0c122c0c57904ee0bfc58683cb123e2484942888f22f2167431742cfa4720a2e3a5863f04e30a2c1388cf503ee600c35e8c7f16422dec5eb92a9297633b2138d04d03ef05fc91c874b0f1a07dc67282cf0d5a1d8431f8b210cee16048d18271182116068c48cb313e2423c1398b7a859f48e40fb828ba34a33aa0fbc17f23124694c0183b103ee34546638643022e3074138c41f04e107de0bf91890c7e))) (q (ReplayFast.packedGroup 6 0x398c262804d069e015c35886ad007a55f40338913125e12242cd83991b3e0c7c8ed406184c60dbc72083771a8a0174032814d04a6095c0828e031c5e07bc4c186f11cae05240a189fd0436055c030807d0e360bca0a4c7e3003a398c02b8d450d621abc2e785f10bf204cc7358e5b055e12a472f89432c9658944ab859b1cce15746cf81910f46075a0a1c9590a0a11e2030c6b10d5a0abc0278e5f01d2356428591c4803b0574030801d0286386c1b78e41029a096c2f195cf1cd9050e00e80611a8a0934124824f028639047018e6d1066178c2f6836709ce1b3a0a1c24d049e3904ae88e6c810f06cc735401d8292021c1a786b30d5e050c70d822f11b2236c025801d1b3e00e435895991ba603dc441808b1ab256646f48d9f0072015cb5a80310336149472b86991cbe036c264888682930d3c35986af0286386c11788e1129a1ac42e785ed095a396a043c34f0d661abc0a18e1b045e23844a686b1010e173c2f68e5b2b860a32043c34f0d661abc0a18e1b045e236c025801d1b3e00e435886011ba603dc4418087011e524c6bf414380c200746cf815d06fa050c6f481493092395c3008d45029e1f8c4c6414f9ba61a6c34a8e670c7239ac2ce862519c905260a18de906f239441b78e4106fa0ddc030801d1b3e0d3c6a286b10d5e173c2f185ed0fd2396c0a48e57098212a44a2893900b2167434d8e668293137c0a58e2f0876052473682630d9a4d1c34d87d709ee5d420a5c25f00d5052601c815d0156051c4a580c91116013c1ca825d1c05051e2f68e5b009a015c05584c72bd9050e0ae83791ca2050c0a2c1a727e2374a0a1c5e90289018600e8d9f069e351435986af0b2601846f481430b7216ac46483751c823fa4728814d087a1f9c1968e03029208bc0a38e1b305639b20a4c8db115a569c6e995a5028b06d4735414380c237a42c9801d1b3e05741a786b30d5e1ab472b8143028a0dbc70d814902a5051672b814b028601846f48593003a367c1a786b30d5e1ab4720814d028a20440a78e1b02a708bc46d88ad1272569c47d8dd31cb617b4acc414f869e0de41a68e511c0610f475441459cae052c0a68593003a0d3c6a286b30d5e172c0a286b10d5a236c49c83590d32397a0a6cd45049a096c1298e1b1cda380c1bb837d0e79052e08289ac8293015c35886ad048e0194125824f091238bc736893910a626cc4618e5f08664eb20a1c593003a367c1a780570d661ac435786ad063e3fa41b78e1b023622ac45888d9127a08bc032848880c305746a2806112b628fa030c593003a367c1a780571a8a1acc35681431cda1f3c7178149125e016472b85b90b56018446483751c062a947208e51065a081c1de89fa8293050c7368593003a367c6a286ad116a235c0a48dd30c02178c0a58e570b7201844648e03002639020a5c1010a66396c30085cf0d621abc02c84c12b29050e0a18593003a367c0a38e5700b224dc49788b50292250c6e980ab0c01052602b9446828f0d3c6a286b30d5e16e42d588c91c82096c0a2c22f1c360ddc1be87e88287164c00e8d9f00ae351435688db11c222b44688939129a016472b85b90b56232472080131c06018473680ab0c020506a238dd281571ac435785cf0bda396c26384a880c3137c3e7941d1d7e09a401981f10fae3c04acf405b8496093c71787cf1cd9016635886ad06b20a3200ec05b00b239040ae8d45048e095c126825b04a638bc70d8e6d1c06214c1bb837d00c224cc27385bf1cbe395c02782b90bc603a46bf801d1ab23e3c72d405b81f60d3c6a286b30d5e1ab402d91db0b2616ec72b80611c3608bc46d893911f614cc72d406186ee0df42b8405b9a8a049c4b640599a8a241202bcd450d661abc03080571bd2052c0a98151028a367c7318e411b7201641a7836706de0dcc2b88e1b288208c202cc0571bd205146dc814b1b3e03ec0a88e4102a6398c03181411a8a1ac435786ad1ece0b6ca7b85cf0b2616ec72d95dd1cad015e0aa8057132a36e40a181831b3d015e0aa80571c8205340a38d9f057e36e202bcdd300b6367c0a18db9029e398c0aa8d4500ae076c2f740579ba6016c6cf81431b72053c73180f700b2015c03086b30d6205246ac80e70156269c46c8881011e35fc101822b1c3502ae0aa96731cda018c03086af0d5a02aa0a4c1551ba6016c6cf814f1cc659cc73680f700b2015c03180610d661ac435786ad0116220c4d480ab8e1a08ecaef405b82aa016c02c80570d661ac40c8818f1cce356404582bf1b72052407c8e6311022284055850d051b1a7c72f423b84d6612a118c6b30d5a08ea0aac05b00c21acc357834f0462398c0a7814902aa367c6dc8e41030603ec1b3836f06e6374c70d822f11b64994146423b863e0cec11d428d9a8a06440c78e671ab2022c05595af0a0e143472b8e5f10d63fe419b4231869e016402b80610d661ac435782311b72050c6cf82971c3608bc46d818305190a5e1188db9028e39040a18d9f06d239440c181b91ba50a366e980f91106022c143c18f1ab109d60c18dd28477081c7014231869e016402b80610d661ac4357823b1afe08c4079810101f6374c6cf808f029a220c72088db06de08bc70d4231869e018c03081411a8a1acc35886af29aa14cc8e685cf0bc6396c4ea84a91296237c11782308477018c03081411a8a) (q (ReplayFast.packedGroup 6 0x21c09d8f6701e6367c00c85930c41021e2f480868077057406d800500ae1acc358825b09a200ec7018265009e0ae40748d7f1ab2011c01b94830112051c44080f3027500ee12d80050076051c2208f671ba6367c04fc5ff012500360058e41000a003473184df0f9e01ac0a58e6d1e1a09947019385003b00ec35786ad0156051c252894a801b03b40ac800b1c82397c02b84cf001a204c0278e1b048e09b4132804b1cda380c082803b136226bc03388cb01a23564aac8d7e801b133c0ac80050d621abc27084d51cda396c08289a712864a6a005c00502b609ac005886105aa39b472d800d146a37a2009c2bf1b3d003672f80db0d621abc3d484c28017038c6bf80ed1bd2056c0028d45036639ac0d88e510bee115c0ed9324800b001470d800d02b60dac728800b1cae004c123824f049639b4717812b01da038c08a8de88027004c6cf80390016395c006815b000a386c025801d1cc60d3c02b86b30d621abc11788e111be253404f826701ca38bc0998e5f099e225c06482d5094e396a099c4dd01e21512072c00d013e099c1a786b30d5e001470d822f11b2004c6cf80390016395c1b58e510096007473180572ca6397c26e8e590a8a37a40728115836235fa04fc34f0d661abc0028e1b045e236c468800b1cae00340ad801d1cc61ab470184fd050a045426784d31cbe39b4157826f1c5e027c1488d58822b0d3c35986af000a386c11786ad001a004c47089b111be367c01c800b1cae056c0258057112e0324430870f1cd9004e0058e57001a0dcc1b380051c360d3c6a286b30d5e1ab407d886b23b651f418f8e030492510a005c00d06d639440ad80051c360074731834f0d661ac435786ad0996004c6cf80fb00160924127824b1c0639b4717947d0b26122449f893711be250c11982bd1afe3bb426d8e5b0952173c09c4013803a398c265800d06d639440028e1b069e015c35986af0b36033449f892f11be22d4117823304960af47178d7f01c64cbc0a0400d800a386c00e8e63069e1acc3578e41049a08bc46d89390026367c0068e57015f132c066400d9c82001470d824d069e1acc357822f11b623440098d9f0126380c7f4801d1cc623844d881051cda22b4932805709c23afc368941d050a00cc24e959f0b26141c05e81151ab2003405740938d661ab41968206802700747318e41069e1acc35780051c36093411788e11362041473688d91182236c9328d4502ae002c72b84e10026476c2d885c106ea39440498de90306063c6e98d59006e04cc13682691c5e28047014133869e1acc35780051c36093411788df00960074731804f1cb203244c58e5e8127015c21e927d03b238bc064806184da04aa009c4e1228624cc13486d12bc9002e1a786b30d5e001470d822f11b624e446c804b003a398c02b86b10d5a00f426588870912165c7338191032a37a40698d58800b00747318d450d621ab41b7837706fa390403085930026055c4358e570996122449f89af020a39b40028a990fd215fc4e54005803a398c1b78e4100c2164c35686b106ee0df46a2801310d6395c2658489127e26bc0828e6d127224bc01e815706f2394402b8e0304a600146f4800b0192019c02681b5028a396c2fa8e6a8017098c6df892b1cb6397c02687c8800b015c0c8818f1cce35640058005019224ac72f401380c20de4728836f1c820df41bb801d1cc60d3c02b8d9f1fd2004c48789a90126395c0828e6d04c61384c158e03065a0e544fd843d1c5e37a40ac80ed009d041635786ad04b6134c3874093803a018423e929e8027367c2c98e411cc6351435886ad115a234449c80131c0607bc1a688110fd2014404991b71cad024e2bf8d9f1cc616bc73384851ba6180404981a080c30de4728836f1c820ddc00e8e63069e015c35786ad00c239b412d84d30e1e26a44d889af1272245c1cd8399087a10ec18f8de91c5e476c0ac80ed04be367c027832d1c0627f41528d59019a395c26a84dd1cb6397c02688ca819b1ac4356859b091101861bc8e5106de39041be8377069e351435986ad00c20334717843b020a1fa44ea8a9923b6380c6cf8395065a2224487410586fa0ddc6a287e3020a053c0668e2f00c2098c1bc8e5106de390400e8e63069e015c02684c50266397c06e81431cae11cca2d91431c06476c01d8d9f065a53f2099c01d1cc61314026805709ca39646f480d90286395cb73847328b6141c2908e031cf63562082c0cd1c5e018413183791ca20dbc720801d1cc60d3c02b86b10d5e173c2f98e5b009a1314254894b1286222c4fd831f23b6367c01c90df2ca637a472f84e51cb10336066813502660abc72f81050be6396c0a480d101ae0532082c01d1cc6033409982af1cbe133c2e7806104c60de4728836f1c820df41bb834f1a8a1acc35886af0d5a274c3f491db1532367c701832d040e233c4688943121e12a41ca8e5b087a36fc0768de8819b01841bc8e5106de39041be8377069e351435986ad019a1fa44ea8a9923b6380c6cf832d040e2344487843f072903361be83771a8a1f8c08280cd0292053e72d84db154d03361be8d45019a397c06d898d1bd1033613184e51cb237a406980cd029b3564aad8d7e8293007473184c5009a01841b78e4100ae351435986ad0286395c4c191431c06476c01d8d9f112a0cb44444143803a) (ReplayFast.packedGroup 6 0x1ac435680131cda133424380071bd200c47208047000a36e402480570d5e1ab406a8e2f04b2036403389b10f561c32018c0071bd21ac4356800d002639b4266848702c600f40028db90d5e096c02c8e2f0062397c27180f110a6204c1328e1b1c063d7c38789b111c1001e35686b1001a004c73684cd090e063c6ac850f000d004e0b1803d0026012c72f82af1c5e0134720805900b71a7c6f44059800a36e40248057137d01360258e5f0d621ab40068013090e058c3e6869901d6399c2878d5880971ab4358800d002600c424340479cbe00c628585091ab20654733401382c61acc35680650992130472f8e5b055e38bc00e8de9002603bc46d836111a2380c1028291050d00760028db9035606bc6bf85411cd500360068de9003a13242608e5f0062396a01dc1ab1afd00c60028db9035614f46bf401d801a37a4497803d003300146dc804900ae068c0d581ad1ba635fc728963d1c5e03640338257049609641288e411c3639b470181ef06d24d02006c937007a003400c8e630b36002c6cf4019927e237c009893b114a24bc49b803d000a36e402480570d661ac434f8e5f0032032407680e101ce019c7178d7f1ab2016c12b8251015a022470d8e411c060a14440880d01ea367a00cc69f1cbe059c49f88df002624dc4a1803d000a36e400c8e5b2c0e1a547354019925e24fc0028db90092015c35786ad09b208dc123806701a203746bf8e2f1dda12947364013800a36e435784cb099213342608e631cbe39b472d816701de24ac50a83611c3639047af8e02801b24bc45a80051b720034a2c8d9e801b24dc01e800b800a36e402486b30d62063c0c18d591ba6022c07c8880800f06447334005800a004c002800b132a374c07b80071cae015c357940d0b9e00344a2846b1cb617b4731859b28de02ba006c005001626546e980f7000e395c01e86b30d6224e40578e630bda016472d859d009a399c441808b03263562005cde9000a002c7319585142e374c0d48e6a8017001415f8d9f000e395c02b84cb0b36033449c892f12ee22d430695a70b9e0072003c005057e002c72f80071c5e1abc356801902b250349ba800d131e234c0188e6d04b213443d6870c806300a401780311b3e35140238e41117e095c049941d1c050036002801926ea00a40178031281a05640068dd3057e367c6a288b1007639b40238e41117e5074ac78e02808f162c98985a7067a20bcaf0403b92f6001400c940d0b9e0afc6cf8039000e38bc0058e5f01ba015c12c8147210e398a00cc0071c5e015c6f48019118e23d200cc00b1cbe0014358894900324e142e785ed2b86396a00cc00b1cbe398c4ae800713be38ba006c005057e367c01c80071c5e002c72f80dd00ae2654996958523e637a47208e630b9e095c267803b12fa25ec46a89af151a1bb404981051cb6012c7018e6d1c3607bcaed400b800a35140058e63001a37a44ca84dd23ea17bc15f80310b723ccc24c851d033d00360058e63000a35140e9958523ea17bc15f80310b723ccc0cb400b89ba001c717800500ae00346f480d90016006415f8d9f00ba056c7208257089a017c290807f1cb6426c2c9804729de380c269900f1cd901fe06c804d098a37ba02fc607001a001415f80150341017600282bf009e4adc0758196803300e401b8d9f1ab2055c075804e8017091c03f807b001a37a426e80071c5e001435986b1256e04dc09e82bf1ba600a407981031b3e002c01c8e4110c2371c7368e1b09a6012c06390df1afe023c440400d89ba001c717800500ae1acc35881591cb2265407782471ba650349ba82bf005203cc0818d9f0072002c72088611b8e39b470d84d30096031c6bf80cf011e472a005cd9f0052091c35786ad001639b4134892b1c06386c196945d0576031c6bf400b9b3e00a42e78dd309ba351435886af09a604144d389a9128622b446884a9090a024c72d8e671c06228c28e84a0800f001400584dd001a39040038de902b23964157824704ca39b4701869f1cc604144d488d10126004a003c00b001a390400280071ece367c00c8e631446110412382651ba6027c701401da3e6374a00cc00b000a001c7b38d9f03a6006473385990039011e1298093287e58ea00ec60700ae1ac435786a50a72396c262861312ea250c25340198c0e0052003c00b001a390400c80071cc500660ae8a23055e091c1328e6d003a380a006c26b0265001e00584dd001a367c2e781d3000a001c01d84d31cda0abc09880188077181c02b8363008d006600580051a8a131472d837b08de14ec73586c9036622346bf40078c0e002c26e800d0b9e015c4be897512f223544d78943118a041473682af0f76001c02f874f03b1001e6cf81d300161ac43578007095201740698e5b0126356423781191c0500362e780f100ae055c4e482af009e3904736824704ca380c00e8e6309a61b14082400b8016390400680190076173c6f48e5f1cc6133c06d8005057e001e7318de9000a015c6cf8007008f00547334007807216641b1927b12ee25ec4bc8007115a2314376811b0726076201dc00d1bd200ec6bf8047020206946e94047800a04fa01dc03b1ab202446b9403b800a3d9c006813f014a57aa00cc00d1bd2002c7208e5f000a015c35986b102ba137c01d8e6d04da3bb40958d7f01d2011c6ac80370112))))) (q (q (q (ReplayFast.packedGroup 6 0xd423a82a31b6614ecaad87e503265a240c78adf08de0aac31f93750c660ee414281572ba653e43508f3b097203d40aa817882af62cc37796ae82a721a448c4149830a0222058c0b1011104ce0c283d8816306148ba4097ad7216f449a408984fa5e3409980890a4609f4bc68097026602242348918812f09f4bc68f0101122ceca6682ad108a46b4ad583d307b258140a4960f08b2055c0a9871f016205dc0d085e72bbe082c19e885900de3d5c04b932f1a7a3272058c2ad299a2cec13e8f012f1a04cc8d695ab07a60f640a4960f02ae054c22c9605106a02c430285fd0b660682058c1492c1e04cc15694cd16763b0c13e8f012f1a46b4ad583d307b2055c0a988350fd61f7422c88450e6205dc2f395df0bc2082c0584153a5da11648c1882f02a6179c0b48c4b0df653cc3308ab882af5b5c0b083b282a7514c30286fa829309f4099978d01122462099c27d2f1a3c040448b3b299a0a14b3581490842055c3ee87ed0fd620ac41483d923e6054c09991ad26ed04cea6f83b902f6061c0c181330d3e2b5a099c71f0b8e03d4532813282b30fac1d84133826644f47a781c5201104ce224844721d103d638f8e3118d23edc5fd913b203a448419480f50265055638f88790f5e59b4770415396760524b35842102a646b4c2885e682a709f40ab87ed07b220ac0a98d6d1a3a04840c597e282a72cec0a4815711f259ac13e87ed07b220ac8f9882908425e3476194cd02a64cbc0aa807b006608720abcb3b10d105569978e3700fa12f20a9c71f1c6232720a7c995057e06820a6cee716b63b940d785c282971f548824149aef24db20a3c1612df105161a1834b061a61420a1c1411a3e190c67941418c8e1924672413f85d6058c42982ed046e01542738400827b01d4913413b83ae1aaa099d39707e104c619a8cd28257286c66841198ef60ad208ad42b2c7a0672082c839103e42c48d14103ad9e126426e86a082032714bdf40f9acea246207bc6690cc64cdc12040f3896208e414740f1837a1a9a077c855070620d2075c6990d3a075a072c1cd29b9037e34280d681bb56ec9f8819681af036406b879e81b31a4434081bc81af035c32886670125035e34886670d0206f406b881d1a1d035e3408691037a199c33080d901ae337cbd28b8481af036406b86410ce215ec97c888f13e6101c3408691037a199c5cd40d98d021a440de86670cca334206bc6910cce19943308681037a322463a8c810eaa2dc2068c78d103a248a067d4ab2eba1f12066c1db06ca3fa204ec79b013902c623d8034815f163423d40ad997a190c66f40ab8b424fea001c5930005027e3218304813313242fd4093a06a347a035c31300d5016e408805a801717ac00540918066291a047c6830fe90226422875c810f1d64516407f8c4e146a035c66b1221019e2ef8edc80cb11141c0405f9a620024691405daefe07da02dc4950e3a1b5a02cc7cf055e1a8202bc57f05b901361938f9e8097361c67a40498092401c82481b9225101264da9045038e3f02023c0bd055a42047ac84dd00d900f605e8792807717842a5403982c63c5201bc22d11ba0b7a005c4d90016622a018d5bb057e274c8ed401d83ae1a9200cc3a930760d12009ccc10c8a3342006c26500d5001e019848e800b00c473180130032367c00380051b72015c00e8de90d2e1a747358e67038a16646bf800d0a7a396a018c007003a016a00cc007003209d400380051b72068c6f481bb0d2e39aa006c4c529f60032009c007000a004c6dc4019803a37a2009c5d50bae39ac29c8e5a801720bc3104007803237a40058e63000a36e40d78e6b000e1a3473340078062004c00c8de9000a36e4b1e8e2f0016398c0038e57035e39ac01b8d591cbe015c28680391b3e16ec07e96b911ea076c0058e63000e395c2dd81631cbe00646f480db1a8a230c463926512ba02c421b8e031cda0ce42ef95ce807300646f48d591cbe143406d80071cae00146dc805708a64eb446188c724ca22b44ae8f7d0162010421b82851c060c7c75f8e6c806f004c018809901be031a018c0191bd2001401d8db8802700646f48005002636e200cc00b1cc600646e98695000a36e40dd8e6a803300640028db91cd60714a6f8d7e8033002c34a8e62801700146dc80191bd2002c07a80f904ea367a005ce5f003237a401880371ba6002c6cf8057030a356401c81871ccd00e606b84cf0b32156a01bc00b1b3e133c0028db9037639ac34895891ccd002e01b8057001625d48434037807200dc1438d9e806300646f48e5f000a36e40188d7f036e374c0c38e6700ae060c6cf8599122a06146ac4031800a36e42ea80311cd5006672f84cf000a36e40238d9f007a00146dc80f50072015c00c897f035635fc018927b06c6164c73380071cae00146dc894d001a396c33295c8808f397c26780051b72068c0d58dd31afe062cb1e8e671c5e06246ac80370a1a427c00c4031800a36e42eb85491cb5003635886af0bae12a2003c0071cc61ab4358800d099612242cb8e67015e367c0028db90316374c0c881a31bd1001e0038e5f00b6001c00e8e5e800f1ac4356800d0992121c2858d59000e367c1ac859d1cce00c40c98de8807b06bc73540318d621ab400684c9090e142c6ac80071b3e0d642ce8e67000a36e40c680138346374a003c00d007a) (q (ReplayFast.packedGroup 6 0x23c5c18a0505e207a6a068f64839705f40e58c0510ee309c333835683971b840be87a3082e08a40e5842f0c7e281417890ee839720fc3d187a123f21f749db8a0505e2433412191b1048a07d44d290fd11e600ac1c38997166d05f63d1891903d221e40ff83f5180a4ae4a5d8685011e321c64f940d025a2dbc0be8229039619d47f38243235e407c3d58fee83ff1e8c48c86830f4607bc48c41f78cea209441b83c7109206a20f7c68503db109c43741e999521e8c48c8b9b2cda4ae4a5d86850d0621bc0478d0f1a6e3c746128427281a08a40be81cb0cea3fbc7f380ed05ed05f691687eb0d0a21bc3d0982502fa582ca6f80eb11750766666804283971e8c68d8d1e829f053c28f41c1941a34ba0dfcc270e86309202dc04f0346016a0ddc9952b0a179a0d8c127253d06a6181840d0af61ce4097857b2ded06968898787017a161c13d89c28333122c01a402587f607fc0128f1883033f7c0e5903d034a3d020a8c66f03561ada03cc079256d046e08d8f0f208206cc811411b82363c7c0d48f44823706940df907c81fb06ec0df8f0481f7158409840ef968221cc59f40cd8bc6274a064c0fb11da3d9a062c41d0fb5002659980091661026607e833680cb5e241d84063800634ba02ec05d107a018c8d292390c7e199cc0081e3300658440bc8067018a01946728ceb164213b413b93b901320b2445c87a509ad031631f91a503c6600c033805d0cce584417f98330ebe4c343fe980102f246245388b1b198e09dc9dc820120b602641648e7d258222e4086825b02a21c2458689b912010266100846521560fdc3d58a1080cf4bcca6d846880cb0174333961105fe018c8d2863f00ca2ccc68a8277277205bcb314065a61a1ff4333961103c6600403191a5247218fc8c4848300ca2cb4321862f0ce24cc428b860722565d7409d406589060174333961105fe078c13b93b9211a5ecc3bb405d80c6469491c805d0c7e46246298c45160e30f462b866703c60a2cb0840638cb6601202dc3110411014e0f7825d21525e4410d40418d020c6425d8a392bfa1534a4a87f0806f085402d804e800f15a40058007213200dc66d81a6806f15a40e68007800e049c0294007861e15a400587c523723e441a38169009e032484c91cf07b258141a580530b26535c3d1831f108a001c1a793eb19b603341b485ab0b521a9cbea879b3126428c86d86e12cba086c2a481e9006e01041dc812b00c61174077850900ce3e82031c44b08a6420c28490ea80833ce44ff844b08b900de095804111c200dc4b08f7913fe02647ba4041808208cca14904b20e214248364041a0ca418c2849060806f236c47088ad12c2046c02080630aba3f5a003c56900a63ddc18783470ad2002c3e291b930a2001c0329099239e10cc02986151f2205a402780c906960f64b0285930c0e1e8c0ed831f077219842a384772d42436c3708549018a07a401b845d13fe03bc775806780ce213c1f940ef9ed206ac7774067925224944ae88c30aba018ca3f4037806e41ac0779070806f019c077905f006e3c82077c84f07e621fc4964067901e419401bc24b057600da003c0650ad2002c84c89a100a6185418787c523723e441a381690cc2001c3f5879b0dfe428a003c30f23720d2c0ed80ef0b961ae4185800728c1014e0058f91061e15a484c83d90f8a3e040ed884500a60d1cae885df0bc21962029c163031618842ef86a680170664033830f02b6076c0d8800b031616dc1ec97c31eae489431896b280170c3c0d8884503b615a435385df00ce070407e819900a600cc00585ad03021642005c06703620c3c42281db0ad21a9c2ef81990382014c019815b03b2473c0a481630fd207b4093800b299507b60b18fbb024e573a029c0fd00a60c3c2b4815b03b2473c0a4884503b6177c01c81630f661b5c0f68237299507b60ad82e91eae1ec410d85ad14610766187884503b6177cbe181271ead07060cc830f02b60f64be180e9033906c60d8819980ce04840e0806727be0c3c1a282ed0ad2076c0cc83d9265e04fc0e6c0150d55070617680670ad20c3c4e48a3708ae1b749cd84e71be9019e18781db068e0d2c0338a370756066650c829e80cf0c3c1a580670776065a033c30f06960d1c0ad856903b6019c9b391cf2dc60bbc36e829f00fa52fc36883b5215218c40d396ab03324aba033c569034e0c3c0e0884503b615a4b1e806683830c3c1a3963d0696056c2b481db108a06c40b481c1039a1a9c2d488ae839b037c1dd81a083830d94c2841b18ad2069e35580df0d51068e1d583a9009d05ee0c18d7504ce0d1a0b2c26f20a5056e13590b682af0e841d1804e82ab2714b4f41538d5e1e4440d83c3137902a6c0980a88293484c57395450ef622da049c0931a4103d60f681c70392070477940e79e2e07147e340b193b242e41979102815b02b4b1b9685029209f41ec863f0fda078c0a940ad815a1a7c058808901ce02d442f40ad8112078c0a4968904fa0f643198315108a063c31f9245032603d418e80b105a20aac9ba92470d42150c0aa864f015a33947cb8d9109ba0a3a056cc6920624bbc05684490bb105560aa90511b1e3e7433a844f0e4d055688f9875207d02c60f181492d1209f41ec8315016203d60b28f988163491404481e304fa05241ec831501622114a48831d016a) (ReplayFast.packedGroup 6 0x1746a187a30032012c0008d2101121d8c32384ed10a2278c4a98513014a00040f1819d02d62f6433897f905a5008603385570f46007c02e80190096003c1d88d210112078c6a18763109e0fbc1f280ef18ca0084398960f02621bd40b58e3700da187c09186a50b8a1a0423e817f1a2101b62768557026e2dcc338862d130e254c28980a50aca22cc036808c80cf1e8c00f805d0032012c00783b11a860004690808903c604ec35386150c3a187c3388d1100ce04c432393a707de0f940778c6500da583c23496731da5019e3d1801f00ba0064025800f0042492c1d8801f00ba03bc69782011a860fbc0f18067173a42fc3d489d680333484044801f00ba078c6a187630f4620042bc8645003221444f089db12ca25bc920809f02761a9c30386710d02167c97c862b1a2211f40698130813f155c2b0813101d6351c303985a8033007c02e87a31a4200640988561003e01746a186450af2200404481e30f4604ec06b86070ce2027c08685a312c649044b586810c56344401c80d382de35e440a8c6519b6309a04fc01f00ba035c33881e30f4604ec30380891a86066c7bd816b01de18ac1f383ef130a31941d8896f108a076c9ef830f0bbe309c6bc8d108033007c02e87a31a86348432285791002164c04481e30a0e13b400c85570f5204ec35386810c0e19c46888f57139e4be47c592c71a5e2614086847d12de383c6bc9373184e0ec4b07844280333484276801f00ba350c3228579100202240f187630f46006409d86a70c0e05f200cc507003e01746a18d210c8a15e42c9808903c61d8c00c86070d4a19c497c919f130e0294942895323be06740d094af30ae34bc04f8c651b4e08941f383b12dd203ba04fcd210112007c02e81e30c0e1a942a08d430c8a2b3456884330d0214d429c853f1a2256ec3c4860b1e123ef407783f7083e034c6138b9d23a2089c4e0401989da007c02e8d430c8a15e4400808903c61d8c04f8d2f00321a940bec6711f16467c08680a503410066283801f00ba350c32280890d2605f4632801f00ba1a4c0f18d430ad607a40778e0f07de058c1d888b3061e00620f4c8450e6209f4b07878123ea150c5b9417d89da141c00f805d1a8619142bc88010b2602240f1876307720894bac83e70762261c4c280ef2dd2254c4b28f352e1d03ae27686450af220041ae885102d6278c4f0895312ca144c94385a281131e8c00f805d0cc2012c2bc8d430e46199409880eb03c620dc044817d076207a49ff9491037a2e74613852d2bfa0bf469c94010aa608a44c287a92e3a418a0f4c17d07621e8c00f805d0cc2012c6a18763044a31920bec7a3003e01746a181e303ae05f407581e91a721b7c07841e9803e02243d1805d0cca04c427686af0f1607a463287a3003e0174330804b0cca04c46a187632dea09e42aa41e9803e01740f18d430ec620dc9ef939b2d125ccc6138b9d07ee486c07740898f46007c02e8661009615e46a187230cca04c40f181d70c0e19040b5818d03163dac365911d1a5e26144b2859f08fa02241d8937301de0f9c632817702e635840de820f039712d401a40898f46007c02e81e302fa350c0eb83e507de31940778089037a0b8417286190c36013a0bec68d03ad03de0f1846481af078c68140d183c6179a032c1e3011d007e00f8065209e19f48b6817c80cb007c0be87a32f621a1434192b9245a023ca5d886f281a306c1098cfb103234641fb812d0f1618fc03282cb05e23fba032d7b11a32306c31f82cb204a2e2417888ef04523fac9039722803f007c33b867500ca32ac95c8c8680cb007c33a86770ce2188c0be80d101ee334c0328c650c7e48e41389803234a018a032c17d0f460ff40b780651242223c88e923915d503469ad80d701a20ff40b792b901ee342465e86af0f1613b40e58b2507be0f220e5d7890cda0ec4b898cdc81af5d5c31f935b10764ae407b8c151a122c945c18cbd0ece3cb2068d2b91899007e00f80d110ee035c0978c6481af034400f817d01ae04be342868303d9035e0b783fd10ee1e8c032891f1242239c447863f16820b5c1ef82770ece0a6c052878319a613b4bac85cd025e2bac3c58d112fee34e2032d37127ee01945a040d1803e05f461780d101ee31cc27680d719561e342e4810f190e072cbac92392099072e4478c5f13e6301485781718632327a087c12f232e4f0206bc0f718e613b40b78683257221bc0478c05190e0fdc0e9812d270604ba068c17d0c7e2c4406f86850d024ee465580d1190d007e087801f0d0a188c0be80d70c7e1a04bca933716220ec464b8201246e1fbc91c989104e1007e0be88470f4621dc06f97950d0a05c491c801e821f05f43d1810f0c7e072c9ad9757183e281417892b9011e07a468441cb839621dc0be80f719a613b431f8b410ece0b5c41d87a3173a0bc43c782731c7622744479239135633d20e5c10f107605f43d18c9f26b632ac31f80f70f1a2c44639876709da072c18c8a0505e22dbc6438e3b103a2aba0e5ccab0c46424c0fa8c04821f20ec0be86af0f16072cbab863f021e32ac588881b01ee1d9c63984ed155e2dba087c17d03965d5c370810f0e82224a0fac41b26320b3a087c17d0c4618fc07b887719a61e8c8d292390e3e34bc23882710906043c8a741cb82fa1e8c0e58b5716de21dc5ce92b90c7e))) (q (ReplayFast.packedGroup 6 0x552017d5bb007200bc08f80ff1e761884a7983b709ce0af414882ad04be084c9ad82b110da1f74ae98119823205e2156c4e7005e00e43a886dd28d60ab4ae987dd10d204ea15ec3d90ea21d6c212414b8296060c34d80390d3e14ac34a815f02da1a0c09580931482016c31a425f92e204ea0b6c6551f8a163a0a5c001030600e434d869f0d2a3d9c024814b30d2149c215414b875e052c21c90510cea44b48248ed7226605b420541c584be3ab45d04023838a008a15dc1e303990ade2738169009d029621791ce8133210cba48098811b02340524093811a024a0dfc08d037d050e04681428257023409540f9811a03e202fc08d00bd004e0468012816f023405b42b5811a12fa155c08d282d0a9604687f28547023447b42a1811a14a214fc08d0b290a7604685b4853702348394297811a2d92148c08d114d0a360468eaa83d702340f54287811a339a142c08d25a909e60468ac484eb02345644271811a3262134c08d1a61098e0468b1284bf0234603425d811a305a12dc08d171509660468b9284af02345b84253811a2d3a128c08d1a59093e0468b3e849b0234668424b811a343a124c08d18c5091e0468c4e848b023468f4243811a3152120c08d19f908ee0468cf6846702345be4231811a32a2117c08d194108b60468d36845702346124229811a2e6a113c08d1a8508760468c30843302345cf4215811a3222107c08d1a7508260468cac840f023466a4205811a2d0a101c08d1a4507fe0468bf883fb02345ef41f5811a2de20f6c08d15c507a60468b2e83b3023459341d7811a2c220e7c08d1a2d070e0468b8e8383023468241af811a31620d4c08d1a4d068e0468cf28333023466f417f811a311a0bec08d102d05460a8817d228216647d4417d8b36165c7d641519f56451a09dc08d123104de2b382c282630234a0b8ca881db0bc407681d8806700040bc880100ce04ec0988c27183619ec33c80330c8a45dc1d8863715f504c60338801060604dc09883c11a4104de412880100ce04ec219883707ce0f9409b83b0827702340df83c1012504de0008179026e18dc0d48c8e826f06a459641318cf620740008179100215dc8bd873b0c8a27b48c08981171102c605886da821f1a9442986a6813306740d081090131031620280c48207078c8ce8805259104060de87de81f70e345ab40ef811a13bc9a44021811a0082075c08d21b1034e0bb932881931dcc51040c38f2e013c38c8100814b070469640a38d5e1e4484740a182a23f4478f81c320f1027e19f80a30e490236c00801c81130004036c56902f1019e8c0801c80b31a9c3508f811f76059c02c40659d6e3b3c88a405d881219dc98c405b8cf219dc67d402193f233ca00fc26f30a100760bc8001803e0194000401990124cca000c019003e017433281e3000221cc3c687a30ac24d8406b813b1a3e19c434086071a1e20742bd85db184a0074007924b076234b440386ad2666318c66d93ff083e53ac141881502e6066200ec00110e6007c02e878d03c61e8c00c85610276181c33280d70d02343c9b08d1f0af6176c612801d0efe435424980390c4211141d8802118c6012e20a803382de0f32010c41f2441007600f805d0032158406b868103c61e8c09d8f3b000221cc3c686070cca343c9b08d1f0af6176c612881d0ce259ec69686ad2d06007440a852b19b6318c99983b120b20c2200ec01f00ba00044398d2d2d061ab400c856101ae1a040f187a302763cec6258f570f1a181c68793611a3e15ec2ed8c25103a59ec077883929e200e426f96c52e7211141d280331a6e34f41d88219132608044c88f85296242ea00cc04b0f46007c02e81e30262000443980191a3e008400e813b09da1e3402d85650ad61a041d28d0f315e043c20f8c6280b7007c02e87a30096078c098800110e6006468f8021003a19c40eb813b09da1e3461287e1103e27bc4f69319120e25bc6c3800f07621a0402e8c2505fa485440f86711a3e2b1456488391a1e293c2bd812d136e35e4a6e854106be1774126816b01420e4419584c5173649244e380c31add012e0008873003e01740254021803e017400088730042012e20e8b9a80430084276801f00ba0004439878d0096343c339881d10c627b490a94dd02d64ffc0878c6280971e8c00f805d0c2a012c00088730f1a19dc98c881b147234da010c00110e61e3400f805d0f46309440f80211a1e18540258677039d00860008873003e017461286070f1a15ec2ed4019803e078cbf6801f00ba0004439986f18c6006401083b10ca21a1c00f805d0d26163c01782ff0002105432881e310e61e3468796b5278227b448d8b9b0a6205ac5e985370c75008600f865103c6008200cc01f0ca2078c00c80218cfa1a9200cc01f001e078cbf686510d26138cb47858f00325f7c7ab40198056016c0d18163117d000600f805d0f46350c0f1800110861944c348c650032213c1f283e7076203bc0ed800f0042012c0988067003a1a9cb47858f0206138cb74802b005e5a2c10583111f9e34bc62e9347152e0324241915b035e404a033c67d00010066000867d003100863289869108613e428c9113068225640234019803e00043d1864b00ba6064098865130d231946a1804b0c9a276cb8a919902d607f42aa4001803e01743d1806701f600840338557003e) (q (ReplayFast.packedGroup 6 0x74081800503c6002c03a8b6305d6115cbef8397233a10c401c8d7100aa13fc259828704420864119825b03ea0e9c12c4103820601d4002801d03c6002c218839705d6085a081c103000a078c00e800b05d6115c1fb81091fd201dc6b884ff050e190432881010f2a4f0433c89ed242a246c124917304890a1e00e81e304ff1aac09f963d2ab606720bfc17f1c7e090a081c00503c6007400582eb00ea040c1cb8431042f35c427f929c80ef001400e8d7103a201da081c103003a00140848d7103a1042600281e3003a002c03a8430820700140f1801d001601d4081843100ef0074175800503c60b9c03b812109fe0bb487182351672560c09f410380ea089a01ccfe91ada10c2013c81d04b9001600281e3003a009c11091bc804f0ec400e800503c661f403a82270ce200741738005004e08a4127824904fe20743408100804f107c2b482ba800b00040bc82e70c0e01d41cb8805000a009c218986f02020ec401c83ef15f62d0459082170e6a2cb201cc227045208ac1438608804f0014173841f0033040c146400587620014402839705ce0bb403a845703c60404013841f003206f450f955b027e3a5c0cd97cd2b32042415796593156369200cc2270452068c12487950031009e1cb8101100a01d41fb843130de009c01c8665044e09340d182451c7e1e54114402780ea10c44228397270a2014176845703c6287caad813f0426009c74b414d829a3d32157c77d1e7e3bac196870703563cba001cce119fe000c683414da1ce0ca40a6410382060ec2146c28d07610aae1579002826304c4155942484bf15a4c5041fd83aa2e720ecc433037d059e92383468277052c071909881f3076458183e515dd01a612381d907c607f2017ced1222d007e0f1802f003e01a407c828f2f5e04ea07ccf91027501a60f0802f0d2a1a7c3e783ad09b2097a017c1d5257200bc420801f0d2a01a413582672c6e21a43ee87ed0fd60d2c36140698d064dda00fc69f003e1864034828f04de1f1495c813a803f03e41d781671f9a188434f96c7003e294207cc2db06da1a548fc813b121603e47c88a5285b7242c0ea82db04de03e216dc2db1f220a3a16dc1d50275007e00f87c483e32be40f88afa842f19e410b415982b2081216cc2d900ff01fc12442d9843a40cc61942d784ce3fc201bc1dd03c200da16ad535249a15a403482d39f46069a168c4ff0d5502a67c0930f01510a0666d93ff083e1d6c141828102e662bc910803510c222f435c847b2f16162416e42cd83c6001a158d19d002a39f2156cb0f17820fbc11742139fa63bf478841f187fe100c572415982b221d45a0415982b24ae4916868301fe2bec08081f7160d056659682cd042503ae43a80eb03e20fb40af8b4081d707c439482ad08660b4418a966b0dca024c0b581590562429c0759699143602340038d7703f635d2168c1f108660b443df815885a3057c0f842cf8ad2052a165c567095d0b0617492548563198442b42adb0de07c214ac12703b631ec7e6846080a3198409381dd0c3e10d49be80b500a109863bd86610db2049c0ed89c526c65c2414a8051140e60b413080b905f20b04108970684c319846d3819e814f0f443c380bd014d07c6109855880ff21d4632406b824e15bc035834b0f3a1de43cd924b0da64354a1a80bb092207c4027861f00fd014609385830b0a17440284213886604ba07dc0fb16dd03f68678ca281cf3e7407e80e6803315dc40e8679003105b62b48040802f185400b410387de0f8c1244101820234445c1879504263134209824b10ea321c486821704ee05b400291810f3633ec1308cbd020634cc66e426184ee1dc48478647123e278c1e287cb144d085e0808d11042e092a0b6c213189a092c1f283e707c20ec40b68c86820304040ea82130d06109a080c24b086600040bc87270201084e0af8d110496084c43a890d0e4e001a109cb830762057c688824b0426085e592887302f215a47e5902a842761bc67d815f1a2210743ca8213049620dc3b883ef121a21d42b4879b190e1c9c11a80f1000a085c60a905505fa1cac5578cdd09da183c65e4217908a4ffc20f8cdb2b4a03dc3a4888d1e8d084ec37805a82db05b400e41cd8ce203c20b6cb2505ce05b43a997e482db2c94173877b08661e9c3e18211042e221439383090399057e91680ff905620b40ea886701fe179c109817903aa20b4415886701fe179c9c284211052001c08083af05462424873963d1c6e4cbc03d887c81ff00740ea84210fda03fc99481e101120f640a5d0991fca1b7207fc1d529be007441588671052061c2b48ad70d4103b6422868104c100f60f180bd1ef6048c08f803d0ada123205bc5690f8a201435540ad94be080a052c30f2e8602942b49099000e056c02cc1e105dd00e60f18220805f078c0c78039005e057c09394f30d361a7c34a988f00b2007201cc02f0d3e1a540af81270c4253cc273825e805f060c01c869f0d2a057c0a5816d005e04a42de85ad0c3a02dc15882ad059602b499480ff01da1fb443442cb83064ff4109869f245a1fb443283d905961d243e78e068597060c34f83d9057b42640bc42b1908a0ebc361831507a90ab634d869f0d2a14ac09580931482019422386b4816f1a6c34f852b0d2a0ab405b805b148204aa156c2910d3e084c0bc80ff8f32) (ReplayFast.packedGroup 6 0x524154861b0c320b9a154c0f12b3205340ff42a38c3a187c1734267800207660f682368393099ca8f40d185b6583c03a82a901a106d6422809c82930c54994816b0cee45a48cb814882f3078c03a8335052e577a0b0c1870dc90526000960f0292042ca049029045105260a4960f062a4db41fb90af02da327a0a4c31526da0fdc8578875027f05b411640cd94763ec2061c1db019a17ba022c1ed008a030a08bc2b501f60ba45ea40ff804606d40e48ef4818b04dca7580c5063a195a062c77f2f9253ac1ea81730cad01560058234802f005c06240338ede4a8200bc0550002005c0194055887204fc02a816101fe3dfc84982d903d619cc4e88b6e81ff04fc02a816103dd01561c6814903b100ce000803300aa03fc342823280ab0cdc3c282a30762015406240338f0a0a8c7bf8875022e05e416c803320a25f7c21c411785463dfc3c281170e66031208bc2a31efe06fc0f58785109e045cc379050866f30bc1c68bfe82f31e1415183b100aa30ba062c0c520a104f609e817881ef03dc0bc425f84be05e209dc13b02f10b5616a817882db05b40bc4037806e05e219ad1c902f10b3616681788017002c0bc40a9815205e20a5c14b02f10b3e167817881db03b40bc40b7816e05e200bc01702f10cceafc817885970b2c0bc406b80d605e2160c2c102f10296052817884c309840bc40c3818605e2029c05302f1001e003817881e703cc0bc415582aa05e2198d7d702f1033e0678178813b02740bc432f8dba05e2022c04502f10cb6b428178822304440bc432b945e05e2091c12302f10ca62118178864f25c40bc43258fbe05e2110c22102f10c8e39b8178802300440bc43218ea605e2189c65902f10b0e1618178825f04bc0bc41f383e605e2185d05702f10c2685a8178860f1ecc0bc4305a14605e2042c08502f10c064af817885ff42540bc42fbaf1a05e217cc4b102f10bde200817885e73eec0bc42f18e3a05e2176cf8102f10bae501817885d35efc0bc42e7938a05e2172cf9102f10b8e82e817885c315d40bc42df8e4205e211cc23902f10b6e6a5817885af5dc40bc42d18dae05e2164d0d302f10a261448178858b5fcc0bc42b7b09a05e215ad16502f10ac69648178855f1bf40bc42a78d1e05e2152c65f02f10a5ebd78178851b5f3c0bc428baf2205e2143c6d302f10a06bb0817884ff4a4c0bc426f89fe05e212dd6a102f10966ac8817884a7542c0bc4247a97e05e211dd28902f108de9268178846b4b2c0bc4233a4ae05e2112c71502f1086638c8178842f1c5c0bc420f8f7205e2103c7b702f1080e3da817883fb1e6c0bc41f58f3205e20f6c77b02f107963bc817883bf1dd40bc41d185d205e20e1c56f02f105fe171817882cf15cc0bc41258f8605e2082c7bd02f103ee3e28178818b5f7c21c80fb233619f43c281250aee3dfc21780c50f2a19e40f58e77020a06fa0b0c16702be00040bc84390cea0a8c40193a718e63dfc39980210cba287209fc13f087205840b3c1eb02be3dfa0b0c6750546212c09f80eb0af6058400d8c7303be05247bf8adb037d058615183ef01d62c420a4c15f03dd04fe15180eb0c2e0ad209ec56903ba07843cd8737027a181486b413d8f361cdc0308605080104e67929311093503de00580f6803b002c00e413782ee4e62068d60f01a104be3cd83508047071c011412582be04ba091c84d026d04560b082d6822700140a4410f883a2602084c00515cd037613782b6815f140c05740d79a8e1042063c64315e902161538a0880ef0014216403d824e0d5436c81db0cc2078c01e80510342367405c82f880eb62bc002846880bf03ac405405582de08941f282ff0e5e1cb41e589e92d6100e60b5808480170424005877900720bb40f1856f01ae199435597c9018e1de43cd97f3058a43544f5846f0e2a5b12005c2eb00160374089400b80160014c5782eb05da0aec03b8169046e3eec02a81e70cb1015617381e31cfa017c09f400b80aa0bac002922109fe043c0058795313e217401c82e705da078c16481230c820884084810b00ea0a7c08a829710c627c44f691df242a246c092824702fe30f2092d41322e603041528f46822b336c3a482810db9043e32881228017045434082eb000a488427f989f315e015401c82e703c604940878b63001608d2092c25303ea08cc12d81ed051607440e1411585d6001491084ff03c61aa403b87c6821f1ba43fb810e80ab015400281fc80ab5fbc02a8671027a00e400281e3022a62bcbf481bd053d045617581e3072e1aa4089c11309fd017e17381e302290156002805f2c4600e417382eb03c60e5c089805509fe12cc35586510442508c103823b040a080c10784ed0ee627dc4d5405f80720bb400281e30f3615a4c0798af0246017c35483510759048e17381e304fe39f202fd8af03aa06f40f3839f2442074402f4113800a62bc17381e324420584158410f82022ddc6528b88821720740804109872e044a081c15d2b4a043a01cc8050071037600281e301aa118a03bc2eb05da001415b98ae8073198401c40758272042c06e403985ce0bac17681e30072048c16840399c1e171424881e480170bac17695df056e035436e8cda800b078c22b8005003a0bac005880526ae13fc330812502cd002e01c801d020600140f1800b00ea10c403b82288073)))) (q (q (ReplayFast.packedGroup 6 0x75404cc0f100360082048c081000201b47ab8f3b02ba56648ec95bb0c42139c19380df0335020601f98ae80370004303802300ce024c04c80050036094400993308037006c04c800500ce0004011809300da3d5c79d81fd007e077c12c823709ce004c048884500220294be18973002e0c1cb5f80650d1a00ba00dc099000a019c0008023012601b47ab8f3b03fa181c009933104a2077c12c8247064608dc27387cf02ba02043468b170226006c2784081800207f40368f570046019c049860701320014009933104a20c8c0ef823701020044b71408180ce000401180930c0e026400280132662190c0368f5703fa0b64057808105f20c8c0d483a704d102be00080231e761884147816302ba0684aad8292813300047ab866505020442048c2d9037e092c24f8226807f00040b4801f2ba200fc34c832f01f6002c1358f570c423e8c1da8665240a194434681db000e0c34168809101325b6c0cb81150231026606a80fb015e369c04c40d58e8a1d3408240af86da0dcc00d40998fd2041c2c8403f800205a401f82e50c4100fe0008169003e5744303800b01aa0cbc179809b029200143108fa300461a9c26f81db004219c4168803f01264cc4046403f82d2188426f8001001653cc135801f108602bc04c87eb007e05d431e40dd85e60cbc175942b05ed026e00095d1013602de0f6823a813703a400596da81230654b248144811f07f4a15981105fd004e033829e800b09340098005086604aa009c02310f2001600281e30026023c01140138026334a002c01318ee00143418c02800b001461e806718da004c63b81f70de50016009800502be31da002c0ff03c603dc0028001044201d416690ad2fce00447078765010f01b407d40138122004c00880870026078c07f824d0136037411080752fce383c0a38f95016d037600980870599026e126808703c6088400981e301fe09340ce819b0dea50ac15f884f0425004e009809103c6026c1cf807481370ec404d80670cee330204dc01316ee30f4126873f23da27d41f2841313a242bc08583191991021e439824c802709344398013187a21741d8812b181a01b40058331081e08dc07d8b1b03be1c045088cc68027303442e812b000230f42078303049a002cbf2838b06420aec15e80fb01ba0b0458d83e72ce224748f6890713ce021c659931500ce004a043d7fd010d025e77b810e812321740954087a7da32f203ec17705061bda020c0eb0082093c1f481ea808303ac0ff83e9040900d60928087265e54dc03d807d1c6e58f4148817302ee556c0bc809b176a069c47c8035085e0f3c02080010121010602088311eae025c21a409183fa0c1201ac159052253ac1e994c1006a1fb400b823d038a024486882ac824b021c71b80010275021e1488179176a1bdc3a48751010e223400081248137537ca49809b0ded063600a81e723ea24220bcc15f0521058683d910b035a3fda0accb4904ae0fbc56e414983ca14ba081c06d05850096214802481ff107c07b40c98192278a018c86b006103de00080f681eb056458a40e1862207b41058ca304f5034e1a491b901f50346217801bac7a006a066c0010047057c0114085a00a411c0db8f4a804702140f186850045027610c8217009d021634280850bce02740b183bf03aa109c00582e50c421984192409d877e02142f3935b051a07d4011800b05ca01d40b486210656198403d82971c1d008e04281ee8037008c00d40499cfa283c0d0402589e2078c27880490049022e0f6809c809302240458001019a556c34d9715003e012479481d501260a1c09586470c86008430a829f1db64512024c0e1038e06e48208fed087e0754abf804905b2213c20a8208819b075407080cd0002075407086a10326194433286612afe024c09582d902de3ad4ae481fd10420c9a045c1d501c2000406880d3032655fc2f28dbd201a3acc045840b2016038404e874703be0794302831281a703440ea80e101a605bcabf82d881a75c5404940d183aa03847e180cdaafe1792042c82d046500fec2886032fba517c4ea837103f1008e07f80231dfe06cc7ea402581ea009200dc0cd1ea100460089689061e1cc44228001000e07b46ba808525a5004613e801b000207b4160815f0022078c0b081b50dca4b4c0c1803f054604f42e2403f800209f4008815f03c62114372818502321cc40f6986f003604ac0b582a5041a07ec04980211aee0232008c15f000200fc068801101a605e40f940d3807e0344008800103da08dcb0782a30391034606f960f03cd0046000803f30de057c0f6801b01a2583c18a809302560084069864303b2040c00881c88207068486782d501620ec2068c00104fa0b040da803f0ce261bc0af801b0662024c0958021002e0ebc32189ab2206392c7a1907b130a06ac2258ff71956424c15f81eb14863e6a008c7310d265ae40b1861d0546004407d403f84fa00041608845036a00fc9948a6f0fca0c542f785e6807f000413e82c1036a006c0af80d1025661bc04982a902920cb408c817f054606340108103007d0aa600080d1039301b40d34149839205240dd41c9800209f416081b501a207248738149002d06d60f681b48293000406881c902ee006c0af812b30de024c13e82c103da1cc4422809d04ce433c1518021143e5ae432185790d32) (q (ReplayFast.packedGroup 6 0xbc06f81bb01a100ee095802f8002009e001800b010d00262bd86288007000c2e78009000a006600080a70176015427a866500da07f402b82a7010207740d340098012019c0498009000600644018675274e03ac1f283ef0366004458840198002000c07b8009003219cc03681fd0e02009c01784090096092401d8011034e093c0ee81e101e60c8c116825114b242ba01dc0010006002400c80f70b9e2074339802f09da019c0a3806d03fa139c040861f02aa093c3b9803b04a2025c114403b800203dc112822d050a08a43578aae805f000c07b8009003200bc025821c805f00040018009003200bc4c880f70ce613b440e87010022098c3b98c3b04e2089411786af0f22019c07b8147155e095a017c0f722ce043c1144027801208c4000800301ee002400c86730456100c9e38299120e09444f78225215e08b200cc06701250026000800300ce01b40fe87010016096c0f1823703be00bc07f80090032073c0f484670485006600080030e0201b403381fd04b6002c11b875f03be00bc004814709da03dc339881d01fe012c0d781d716c61ab4563400981fe0c7c00c80ff0012345440181e30b9e07349d340099006078c18f802708ce2cb465293a7001219c47bb402f8002078c036831f00d20aea013c803004e2c14652813a804f1d2c3238c5280070004036831f0006016c07b8075000a00bc013825d00e6019c12080f7007608540cc8013018d00be18f800300b601d40028701005e0004033806d0576078c16f86070c2a097c32081a3048a3b7c128402f80021a0418f800300b601d400280f700da07f41d7801700760a84410803d005e4434011808e807b00f407b40758002079402a82d5002e01d4125405b8002000c18f805b000a01541d78017020201d600080552cf604ac076829102be43fa02dc001000601b418f805b00e70aec0f18069ace601d202dc0010ede019c18f8017012606b4323810102da01a400881b302e6016c039811280d30004080816d035a0bf403380931006051c03481790076008464f8b110af21abc9c8939e80d30bf40338093100621d4075885101f2278435788231b1600ec010405b85fa019c0498803028e00ec43a802116de327c2bc84192da9000e0008067028e01b40fe8701063e000c005820704da00ec080868102da20cc16a82af000a208425a805b034e1a9c273861b0c820aac15c82e70eae13a4280854d062e128ca7a85e1070a088c03487fd0042024c2bc876f013e03d405780f90226032498a409f90ea2dbc5888c9f04e61e5440d87d3133d01a607b8285045a08a412786af10361b9c139877323d5016e000800b040e1a04136828f0daa22dc165403b80021984036803a8007000403680030cc200eec0481008063047c01881cb2b75000e0018001062a03fc033806d03fa1c041718237057a0bb400281df0076016c340816d02fa027c2a5405b8356050a01dc00101fe0c54036803b034e332c1948100807700040ef831500da07f401d869501e6152c0be809f010100ee00088450076097c040403b800201b40fe80d9037a0a7401d40038002099c03681fd056208dc176800103be00140338701063e0384034800300b6050c5d580d719ca2a8467c414383320704515824081c300040ef94ab0e8a01b40fe831f0d0205b40be854b09b6226c19f809f0ff203841bf811503c601d2070c00100da1a0404780050bda0dd499e829102be448a04fc00109b620cc0ef87450bf2027a057c3e507de044400880ae817b000417281b109ba138407d40a78002199414340a58002029202bc0010cc20a22023c00104720a2c123800b2989009e40f8026807b19dc0338244801f1904007803d2226015c023811d0422069201ec00f007a019c0a18004807b004401e4057817a2932007c00100ce190405381dd03c20384022800f00ae00141e882b680af19040338001014e077407081e1008a06dc007c0110002076c093800f04c20454041829518f608fc02b40a780ce190402880a7000a06de04986430041029e00880a680a300440008051001e1aac30e8260801f0144093800f02ce09bc17382112c6e094c1a14175991e191c11840cd854205d2009c0cd002501f6066807c808303340204025819a009207ac0cd01e9034606680d0836b033437b4003819a000a0d9c0cd05b101fe066807e815b033405640a5819a0292077c0cd01dd0236066808c812703340494009819a00220d6c0cd037d008606680208357033414f4063819a018a0d4c0cd17ed0676066872282f303348494177819a07c20bac0cd053501de066807682e70334159415f819a17920acc0cd068105260669698828f0334a11413b819a2c2a095c0cd085d0496066842a822b03342164113819a2e72088c0cd18c9041e0668caa81f3033469c40f7819a089a078c0cd179102be0668b408133033464d4091819a33d2034c06901f20fbc1f38bac810300fc040809100e902060408f3b000201b404c80df004603dc05780f081ef07f427384d905ca0bcc084854e81e30204011809901be02447ab862102c6383a011c0010046004421640af80020a2204cc001004601b404c80919e761a7c34a828f000204ba040cf3b000201b40408695025e0a3a040c0af0102037c04881d500ce3d5c049802100361914784932f1dd102be040800100da) (ReplayFast.packedGroup 6 0x401881d1001600ec01e81670d3a1a640138014807b000401d8651006200ac0e8800b001e004401e81a7032e05ac01f82e7004e186c0838c8f020205cc6db8b6e807f000401d803d034e037c097403d8002037c018817f03a207b4000828f03ba07f411d8123111a36fc7ee403b800200c40bf802b0016003c0088019000a067c0d094df03ba008c0af826f027a13ea018c00100da000400b802b057a0bec0058031061e03bc25b82308063000407d800b02ca00ac15e82fb00620b94000800b051e00d60038231284a005a018c00101f6002c0b2870105da069c0ee81e1051e36fc17880bd00621a4418940318032019c00286a1004219c40498a2b005f026450682508057000400c800b00120c346b8802b03da004451e80b9009e09bc017855f060202f406781a7031e064c0af811502a20082017c001001600246b8802b017228f4027826f016a0c3400c80fd219e069cc3591430c32026a015c00b001235c418680190056056cb2280ca805700040368001005e02cc015800b001235c418680fb05e202740b2821b2a36328c0d3402f8002006400580bf03c2001c08a801913ba02fc0f081a7001650ac004802f023a06540c486a72b160252017c00101f6002c186801903b63fa41a58f3d00a600bc4198389018617a4931402f807e0b7495740098016041c05282312066002c0528067191e041c0bc8019000a05d400481012ffa31fc2bc89890359002600c800509da19cc0048c2f111e27cc8608b6e803300040f28235047600641368681055d00a600082cf2e65009e0ab8fe8802f000400b86650511005e000800b000a019c1188017061a009c008800700da0784049814b2e6605ac0bd86cb051e0bbc05e8020804f00a400b800504621dbc0058067020e323c6178673194a351c97d87ff011a00844c386d9008e2c440138c9e8053005c00282310ede019c0a3800b020e04046478c2f2ffa13b463f88010c9a1b2c2bc89e313c2054c0b8402784ee028a00bc0170202002c03380a5191e08c40d681f7185d005e033800b191e041c11897fd0aa1002e00181eb01e1000e001800b109e00bc118831f005e000c02a80408007000400b81ed000608ea00bc001004e00040058017005200c4002815f022a3b54286806d224900c6000800b0c82000c0e1947104fd00a6000800b002e019c04981b30c82000c0af811502de395482281fd00da0b140c2811703120bcc024401780ce0004014800b0c8200c401a803b061601b4000800b0126001432380f700760c7cb7186030c82000c33b801726ae187412c803d1d6e284c2288230807b00040fe813901c63cda00bc001002e000c197831f2dc6180c18a81e100ae0bbc041803d03060f6201ec00100060ccc002800b0c823ac434a85c5093600b46b9813c8077000400b8315108a000c074803b24320bbc19782d7010604cc000803b00064d5c30a82c501ba249cb70403b8002016a01ac00100061d1c11d40318002000c01882c5000900c60db800b800201b4000803d0002000c01d804d008a00d402581e10016005c18f8063108a0c54177921904ca0c6c03e80b12b76476c419806f0061018e00080030076013402280350096002c18f829102be045489340358002002c00180df0d3a0bcc081800100061a7406a81910016037c33286610ca2078418f808b00ae00d442d80930042096433b8062809b0134000800b00cb02240d3405b8386083c1018a0a809b00ec00b831f02ba013409a86150252016c03280e32ab63e22032c001007601342f485ed0591016e00085ed000617a434c8326809b01343308080809b00ec0ae93f12b76066a022c00100160c7cba0403b80020c7c01d8029001602241698001001634aa01ec00301f500ee00080270002000c043800100da000400b803b2c7a038c001832f01aa022c3e0837f036a045201dc0010052002c01e803b01be013201dc001007a00a40058f090076008c841844704620fbc588403d807a0112011c0010016008a01ec00103ba00a434b869d04de039c132803c808b000400182f302060004014804500060cbc00580df000200a40058017063e02c40c1818f010a0464b3c8290808b00040f081dd002e015c008804500ee430a02bc00103ba0784132804f00165912026ca6f0316053201dc7fb20f500a60008003010d005e18f802f005200ec02b8011026e01a402680650a0e005c1d78073285602fc02d8079014101ce00b83af029e02840b080350a1a3b22032c001009a141c02b803b026e00a40088089063e00bc00b83af03c2524c05f813d00c901360008057007653ac0148089005e000c0028497061601340c2832f036901360008029000a015c01d94eb092e0c2c008831f0112031410f802f002e0ebc03990ff009a00d40c4818080e7000402b8011063e00eca75808900520014062821f00d200bc00b83af000605dc06683ef220e42cc83b82550402036c38940698076015c0088089063e00bc00b83af221244040bb83ef0199016eaad818080af00ec18f802f002e0ebc0b98055052243fa02ac0030097000405b403d830602c2014c00101120c7c0178017075e000c07d832f05e603540148187032204ac1eb815f21fe013414881fd12b100a6000831f005e0ebc00b80df0006022407d803d031a046c0148d72807b0004044800301f6))) (q (ReplayFast.packedGroup 4 0x50407580ad033a00cc4ed82f50122044401c86ca8023003c00480030042024c43a80a500be0442007c00f00320012007c001001203dc204800d0042024c33b89ab111e27cc857813e801b002400681490012003443a80ad01d600640028d470cea0402006c019000a00840498001001203dc00581fd00da006c00981a703c20c8c085827504f20174163808c8017000c6b8800a8007000c1d8400b83ba0194001800b03d606a2005c1dd0c3605740b181691ada002403f81ad07f20404092812d0cfd0026006800b0062056c1868008801b0004007800d0016004434d80348023002c018800d0022003c02c81a68023000434e8699002a0c346b8815b04dd0036000806d0002003c0188019002e002c0088023001a069c1708183005204c2006c00b003200c40078011001a008e6a8828f1cf900360008011001e00c400581270242188401181e112161f3c34a8183001a0354014914301860092011c001001e005c00580070261004600796450061003e000803100160044007817f004e0484137803b0056069c03381830046057c0499775036500ae000803102fe074400580270242013c1378127021a003c0f6802b0032001430384e724760414010804303f602ac017403b800200c40bf81d10016009c090804f04de037c0979864804f) (q (ReplayFast.packedGroup 3 0xd24030826f009e0cbc17981a70d4262140e98671000a024c09e82eb09da030408491cf0366057c0b780e50201003e000800d0cc200249be858303620c2411b400980020034093806703b6198430e80110026002400f800700a2462c21a8e0f17aa003c03d81451e7a36742e540098002003430e80110026049c330800b0012347447c83431576078434a80370d3e0e74ad683128027000433081e503865f24054807080230004006861d024e198400582e700d6008a007c001001603ec006812703b61984b7080cb077600b406983330ff260b2006c0670012003c43a801100060c340ed8009001a003c00c80051066) (ReplayFast.packedGroup 1 0x48001000a002c001800702b1002e0f1800480130074002c0030002019c006866100165ff4093800905c206c49238627001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38577 : (runProg 6 (evenMask 217) (s38577,get4 s38577 0) p38577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h60 h64 h78 h87 h94 h103 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38577 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z2952 57),(R Z7251 u94 94),(R u1 Z4 1)⟩,⟨Z882,Z4126,Z882,Z882⟩,⟨(R u15 Z1559 15),Z5430,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2239,Z6358,Z2239,Z2239⟩⟩,⟨⟨(R u68 Z172 68),Z3317,(R Z7444 u94 94),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R (R Z4580 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1726,Z5615,Z1726,Z1726⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6610,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩⟩,⟨⟨(R u65 Z424 65),Z3568,(R Z7691 u94 94),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5105,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5802,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2666,Z6911,Z2666,Z2666⟩⟩,⟨⟨(R Z651 u79 79),Z3733,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1389,(R Z5277 u87 87),Z1389,Z1389⟩,⟨(R u121 Z2115 121),(R Z6062 u94 94),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2786 117),Z7087,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u57 Z3013 57),Z7295,(R u65 Z24 65)⟩,⟨Z916,(R (R (R Z4244 u60 60) u87 87) u124 124),Z916,Z916⟩,⟨Z1583,(R (R Z5503 u60 60) u124 124),Z1583,Z1583⟩,⟨(R Z2292 u124 124),Z6418,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3372,Z7484,(R u65 Z219 65)⟩,⟨Z1105,Z4648,Z1105,Z1105⟩,⟨Z1764,Z5645,Z1764,Z1764⟩,⟨(R (R u112 Z2501 112) u128 128),Z6689,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u78 Z478 78),Z3595,Z7728,(R u78 Z478 78)⟩,⟨Z1291,(R (R Z5154 u60 60) u124 124),Z1291,Z1291⟩,⟨Z1963,(R (R Z5836 u60 60) u124 124),Z1963,Z1963⟩,⟨(R Z2714 u124 124),(R Z6936 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z3787,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1422,Z5314,Z1422,Z1422⟩,⟨Z2158,(R Z6130 u94 94),Z2158,Z2158⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7129 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 (R u117 Z3142 117) 121),Z7350,(R u68 (R u65 Z63 65) 68)⟩,⟨Z967,Z4406,Z967,Z967⟩,⟨(R u64 Z1615 64),Z5531,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2348,(R Z6493 u94 94),Z2348,Z2348⟩⟩,⟨⟨Z281,Z3469,(R Z7527 u94 94),Z281⟩,⟨Z1151,Z4719,Z1151,Z1151⟩,⟨(R u4 Z1822 4),(R (R Z5684 u60 60) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6823,Z2576,Z2576⟩⟩,⟨⟨Z546,Z3641,Z7772,Z546⟩,⟨Z1334,(R (R Z5191 u60 60) u124 124),Z1334,Z1334⟩,⟨(R u103 Z2012 103),Z5871,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2737 117),Z6983,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z721 15),Z3829,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1455,Z5347,Z1455,Z1455⟩,⟨Z2182,Z6206,Z2182,Z2182⟩,⟨Z2908,(R Z7178 u94 94),Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u64 Z3221 64),Z7415,(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),Z4466,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5583,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z6546 u94 94),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3506,Z7627,(R u68 Z365 68)⟩,⟨Z1219,(R (R (R Z5070 u60 60) u87 87) u124 124),Z1219,Z1219⟩,⟨(R u68 Z1860 68),Z5760,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,Z6872,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z586 68),Z3696,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1366,(R Z5231 u87 87),Z1366,Z1366⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6002,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u53 Z2754 53),Z7038,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z3876,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1504,(R (R Z5394 u60 60) u124 124),Z1504,Z1504⟩,⟨Z2217,Z6294,Z2217,Z2217⟩,⟨(R u121 Z2932 121),Z7204,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2956 57),(R Z7255 u94 94),(R u1 Z10 1)⟩,⟨Z892,(R (R Z4180 u60 60) u124 124),Z892,Z892⟩,⟨(R u15 Z1563 15),Z5442,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨Z2244,Z6370,Z2244,Z2244⟩⟩,⟨⟨(R u1 Z176 1),Z3331,Z7457,(R u1 Z176 1)⟩,⟨Z1081,Z4604,Z1081,Z1081⟩,⟨Z1736,Z5623,Z1736,Z1736⟩,⟨(R u103 Z2441 103),Z6630,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u65 Z431 65),Z3577,Z7699,(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),Z5113,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1935,(R (R Z5808 u60 60) u124 124),Z1935,Z1935⟩,⟨Z2678,Z6915,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z683 78),Z3739,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1393,(R (R (R Z5289 u60 60) u87 87) u124 124),Z1393,Z1393⟩,⟨(R u121 Z2123 121),Z6082,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,Z7105,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z3036 121),Z7301,(R u65 Z28 65)⟩,⟨Z935,Z4276,Z935,Z935⟩,⟨(R Z1601 u87 87),Z5508,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2316,Z6434,Z2316,Z2316⟩⟩,⟨⟨(R Z249 u14 14),Z3380,Z7501,(R Z249 u14 14)⟩,⟨Z1118,(R (R Z4684 u60 60) u124 124),Z1118,Z1118⟩,⟨Z1789,(R (R Z5650 u60 60) u124 124),Z1789,Z1789⟩,⟨(R (R u112 Z2505 112) u128 128),Z6716,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩⟩,⟨⟨Z490,Z3602,(R Z7738 u94 94),Z490⟩,⟨Z1300,Z5164,Z1300,Z1300⟩,⟨Z1971,(R (R Z5857 u60 60) u124 124),Z1971,Z1971⟩,⟨(R Z2718 u124 124),Z6942,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u15 Z709 15),Z3794,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1431,Z5328,Z1431,Z1431⟩,⟨Z2163,Z6146,Z2163,Z2163⟩,⟨(R u64 Z2876 64),Z7137,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3170 64),(R Z7359 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z4417,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 Z1621 64),Z5550,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2365,Z6514,Z2365,Z2365⟩⟩,⟨⟨Z334,Z3473,Z7561,Z334⟩,⟨Z1182,(R (R Z4723 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u4 Z1831 4),(R (R Z5699 u60 60) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2598,(R Z6829 u94 94),Z2598,Z2598⟩⟩,⟨⟨(R u4 Z555 4),Z3647,Z7791,(R u4 Z555 4)⟩,⟨Z1338,(R Z5195 u87 87),Z1338,Z1338⟩,⟨(R u103 Z2021 103),Z5958,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2741 117),(R Z6995 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z725 15),Z3837,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1471,Z5351,Z1471,Z1471⟩,⟨Z2186,Z6222,Z2186,Z2186⟩,⟨(R u57 Z2917 57),Z7185,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3258 u128 128),Z7423,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z4480,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5588,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2391,(R Z6554 u94 94),Z2391,Z2391⟩⟩,⟨⟨(R u68 Z372 68),Z3534,Z7641,(R u68 Z372 68)⟩,⟨Z1224,Z5075,Z1224,Z1224⟩,⟨Z1871,Z5775,Z1871,Z1871⟩,⟨Z2635,Z6889,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z592 68),Z3713,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1372,(R Z5235 u87 87),Z1372,Z1372⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6018,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u53 Z2758 53),Z7049,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z811,Z3880,Z811,Z811⟩,⟨Z1511,(R (R Z5405 u60 60) u124 124),Z1511,Z1511⟩,⟨Z2222,(R Z6309 u94 94),Z2222,Z2222⟩,⟨(R u121 Z2936 121),Z7232,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z2980 121),Z7262,(R u1 Z14 1)⟩,⟨Z901,Z4188,Z901,Z901⟩,⟨(R u15 Z1567 15),(R (R Z5470 u60 60) u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6386,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3339,Z7465,(R u65 Z202 65)⟩,⟨Z1088,Z4616,Z1088,Z1088⟩,⟨Z1749,Z5630,Z1749,Z1749⟩,⟨(R u112 Z2484 112),Z6646,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z456,Z3583,Z7706,Z456⟩,⟨(R u121 Z1270 121),(R (R Z5124 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1945,(R (R Z5815 u60 60) u124 124),Z1945,Z1945⟩,⟨(R Z2691 u60 60),(R Z6922 u94 94),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z691 78),Z3775,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1397,(R (R (R Z5304 u60 60) u87 87) u124 124),Z1397,Z1397⟩,⟨Z2131,Z6102,Z2131,Z2131⟩,⟨(R u53 Z2817 53),Z7114,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3040 121),Z7332,(R u65 Z32 65)⟩,⟨Z942,Z4310,Z942,Z942⟩,⟨(R (R Z1605 u79 79) u87 87),Z5519,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2321,(R Z6454 u94 94),Z2321,Z2321⟩⟩,⟨⟨(R Z254 u14 14),Z3417,Z7509,(R Z254 u14 14)⟩,⟨Z1125,(R (R Z4698 u60 60) u124 124),Z1125,Z1125⟩,⟨(R u103 Z1797 103),Z5664,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6745,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z523,Z3619,(R Z7751 u94 94),Z523⟩,⟨Z1310,Z5171,Z1310,Z1310⟩,⟨Z1975,Z5862,Z1975,Z1975⟩,⟨(R u53 Z2726 53),Z6955,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z713 15),Z3800,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1443 u124 124),Z5336,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2171,Z6174,Z2171,Z2171⟩,⟨Z2882,Z7160,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3183,Z7367,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z4436,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 Z1625 64),Z5558,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6533 u94 94),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3489,Z7579,(R u4 Z341 4)⟩,⟨Z1187,(R (R Z4727 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u4 Z1837 4),(R (R Z5705 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,Z6836,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z563 4),Z3674,Z7827,(R u4 Z563 4)⟩,⟨Z1346,(R Z5207 u87 87),Z1346,Z1346⟩,⟨(R u103 Z2027 103),Z5974,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2745 117),Z7005,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z731 15),Z3854,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1487,Z5362,Z1487,Z1487⟩,⟨Z2194,Z6246,Z2194,Z2194⟩,⟨(R u57 Z2922 57),Z7191,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3263,Z7430,(R u68 Z164 68)⟩,⟨Z1023,(R (R Z4503 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u65 Z1692 65),Z5594,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6570,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z379 68),Z3540,Z7667,(R u68 Z379 68)⟩,⟨(R Z1230 u87 87),Z5080,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u53 Z1888 53),Z5784,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2646,Z6898,Z2646,Z2646⟩⟩,⟨⟨Z619,Z3721,Z619,Z619⟩,⟨Z1376,(R Z5245 u87 87),Z1376,Z1376⟩,⟨(R u112 Z2071 112),Z6034,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u53 Z2762 53),Z7071,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z843 65),Z3884,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1521 u14 14),Z5413,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2228,Z6322,Z2228,Z2228⟩,⟨(R u121 Z2940 121),Z7236,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2999,Z7284,(R u1 Z18 1)⟩,⟨Z911,(R Z4240 u87 87),Z911,Z911⟩,⟨Z1571,Z5480,Z1571,Z1571⟩,⟨(R u112 Z2273 112),Z6406,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3353,Z7477,(R u65 Z212 65)⟩,⟨Z1099,(R (R Z4638 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1760,Z5641,Z1760,Z1760⟩,⟨(R u112 Z2491 112),Z6666,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R Z465 u14 14),Z3589,Z7719,(R Z465 u14 14)⟩,⟨(R u121 Z1277 121),Z5130,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1954,(R (R Z5829 u60 60) u124 124),Z1954,Z1954⟩,⟨Z2699,Z6929,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z700 78),Z3782,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1418 u60 60),(R Z5309 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2149,Z6118,Z2149,Z2149⟩,⟨(R u117 Z2834 117),Z7123,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 (R u53 Z3116 53) 57),Z7341,(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,Z4354,Z952,Z952⟩,⟨(R u64 Z1610 64),Z5524,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2344,Z6474,Z2344,Z2344⟩⟩,⟨⟨(R u78 Z268 78),Z3424,Z7518,(R u78 Z268 78)⟩,⟨Z1134,(R (R Z4710 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1805,Z5675,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6787,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z541 u79 79),Z3633,(R Z7763 u94 94),(R Z541 u79 79)⟩,⟨Z1322,(R (R Z5187 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u103 Z2008 103),(R (R Z5867 u60 60) u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2731 53),Z6978,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z717 15),Z3806,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1447,Z5340,Z1447,Z1447⟩,⟨Z2176,(R Z6193 u94 94),Z2176,Z2176⟩,⟨Z2901,Z7170,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3208 u94 94) u128 128),Z7400,(R u4 Z149 4)⟩,⟨(R u4 Z989 4),(R (R Z4458 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1638,Z5575,Z1638,Z1638⟩,⟨(R u78 Z2383 78),(R Z6538 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u4 Z351 4),Z3498,(R Z7589 u94 94),(R u4 Z351 4)⟩,⟨Z1198,(R Z5057 u87 87),Z1198,Z1198⟩,⟨(R u68 Z1853 68),Z5755,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,Z6852,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z577 68),Z3690,Z7843,(R u68 Z577 68)⟩,⟨Z1358,(R Z5221 u87 87),Z1358,Z1358⟩,⟨Z2046,(R Z5989 u94 94),Z2046,Z2046⟩,⟨(R u117 Z2750 117),Z7027,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z3868,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1498 u94 94),Z5380,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2207,Z6270,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z7197,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u64 Z3279 64),Z7435,(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),Z4556,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u65 Z1703 65),Z5608,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u15 Z2420 15),Z6590,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u1 Z398 1),Z3548,Z7676,(R u1 Z398 1)⟩,⟨Z1234,Z5089,Z1234,Z1234⟩,⟨(R u117 Z1905 117),Z5790,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,Z6905,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z634 78),Z3727,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1384,(R Z5256 u87 87),Z1384,Z1384⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2782 117),Z7078,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z859,Z3888,Z859,Z859⟩,⟨Z1554,Z5417,Z1554,Z1554⟩,⟨Z2235,Z6338,Z2235,Z2235⟩,⟨(R u121 Z2944 121),Z7245,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2953 57),(R Z7252 u94 94),(R u1 Z7 1)⟩,⟨Z885,Z4128,Z885,Z885⟩,⟨Z1560,Z5431,Z1560,Z1560⟩,⟨Z2240,(R Z6361 u94 94),Z2240,Z2240⟩⟩,⟨⟨(R u68 Z173 68),Z3319,(R Z7449 u94 94),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z4584,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1729,Z5616,Z1729,Z1729⟩,⟨(R u112 Z2433 112),Z6614,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u65 Z427 65),Z3572,(R Z7693 u94 94),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5106,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u117 Z1914 117),(R (R Z5804 u60 60) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,Z6912,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z679 78),Z3735,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1390,(R (R (R Z5282 u60 60) u87 87) u124 124),Z1390,Z1390⟩,⟨(R u121 Z2117 121),Z6070,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2787 117),Z7091,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z3014 57),Z7296,(R u65 Z25 65)⟩,⟨Z917,(R Z4248 u87 87),Z917,Z917⟩,⟨Z1586,Z5505,Z1586,Z1586⟩,⟨Z2295,Z6422,Z2295,Z2295⟩⟩,⟨⟨Z225,Z3373,Z7486,Z225⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨Z1765,(R (R Z5647 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u112 Z2502 112),Z6690,(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨(R u78 Z479 78),Z3596,(R Z7733 u94 94),(R u78 Z479 78)⟩,⟨Z1294,Z5156,Z1294,Z1294⟩,⟨Z1966,Z5837,Z1966,Z1966⟩,⟨Z2715,Z6937,Z2715,Z2715⟩⟩,⟨⟨(R u15 Z706 15),Z3789,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1423,Z5315,Z1423,Z1423⟩,⟨Z2159,Z6134,Z2159,Z2159⟩,⟨Z2859,(R Z7133 u94 94),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 (R u117 Z3148 117) 121),Z7351,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u87 87),(R (R Z4410 u60 60) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1617,Z5542,Z1617,Z1617⟩,⟨Z2353,(R Z6494 u94 94),Z2353,Z2353⟩⟩,⟨⟨(R u15 Z289 15),Z3470,(R Z7528 u94 94),(R u15 Z289 15)⟩,⟨Z1153,Z4720,Z1153,Z1153⟩,⟨(R u4 Z1825 4),Z5685,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z6824,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z548 4),Z3642,Z7783,(R u4 Z548 4)⟩,⟨(R Z1335 u94 94),Z5192,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u103 Z2013 103),(R (R Z5872 u60 60) u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2738 117),Z6988,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z722 15),Z3830,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1464,Z5348,Z1464,Z1464⟩,⟨Z2183,Z6210,Z2183,Z2183⟩,⟨(R Z2909 u128 128),Z7179,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3237,Z7417,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4467,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5584 u60 60) u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u112 Z2388 112),(R Z6549 u94 94),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3527,(R Z7633 u94 94),(R u68 Z366 68)⟩,⟨Z1221,(R Z5071 u87 87),Z1221,Z1221⟩,⟨(R u68 Z1862 68),Z5762,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2622,Z6878,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z587 68),Z3707,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1367,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1367,Z1367⟩,⟨(R u103 Z2059 103),Z6006,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2755 53),Z7041,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u112 (R u78 Z800 78) 112),Z3877,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1505,Z5395,Z1505,Z1505⟩,⟨Z2219,Z6298,Z2219,Z2219⟩,⟨(R u121 Z2933 121),(R Z7205 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2977 121),Z7257,(R u1 Z11 1)⟩,⟨Z895,Z4183,Z895,Z895⟩,⟨Z1564,Z5444,Z1564,Z1564⟩,⟨Z2246,Z6374,Z2246,Z2246⟩⟩,⟨⟨(R u1 Z180 1),Z3333,Z7458,(R u1 Z180 1)⟩,⟨Z1082,Z4608,Z1082,Z1082⟩,⟨Z1743,Z5624,Z1743,Z1743⟩,⟨(R u103 Z2444 103),Z6634,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨Z436,Z3578,Z7701,Z436⟩,⟨(R u57 Z1254 57),Z5114,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1937,(R (R Z5811 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2679,Z6917,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z685 78),Z3741,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1394,(R Z5290 u87 87),Z1394,Z1394⟩,⟨(R u121 Z2125 121),Z6086,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),Z7111,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z3037 121),Z7303,(R u65 Z29 65)⟩,⟨Z938,(R (R Z4302 u60 60) u124 124),Z938,Z938⟩,⟨(R Z1602 u79 79),Z5509,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2318,Z6442,Z2318,Z2318⟩⟩,⟨⟨(R Z250 u14 14),Z3412,(R Z7502 u94 94),(R Z250 u14 14)⟩,⟨Z1121,Z4688,Z1121,Z1121⟩,⟨(R Z1790 u39 39),(R (R Z5651 u60 60) u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6725,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩⟩,⟨⟨Z493,Z3603,(R Z7744 u94 94),Z493⟩,⟨Z1301,Z5168,Z1301,Z1301⟩,⟨Z1972,Z5859,Z1972,Z1972⟩,⟨(R u53 Z2722 53),Z6943,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u15 Z710 15),Z3795,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1432,Z5330,Z1432,Z1432⟩,⟨Z2164,Z6150,Z2164,Z2164⟩,⟨(R u64 Z2877 64),Z7140,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3171 64),Z7362,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z4419,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 Z1622 64),Z5555,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u112 Z2375 112),Z6517,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3475,Z7567,(R u4 Z335 4)⟩,⟨Z1184,(R (R Z4724 u60 60) u124 124),Z1184,Z1184⟩,⟨(R u4 Z1833 4),(R (R Z5702 u60 60) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2599,Z6831,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z557 4),Z3649,Z7805,(R u4 Z557 4)⟩,⟨(R Z1339 u94 94),(R Z5200 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u103 Z2024 103),Z5962,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2742 117),(R Z6997 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z728 15),Z3839,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1472,Z5353,Z1472,Z1472⟩,⟨Z2187,Z6226,Z2187,Z2187⟩,⟨(R u57 Z2918 57),Z7186,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3259 u128 128),(R Z7424 u94 94),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),Z4484,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u1 Z1663 1),Z5589,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2392 78),(R Z6557 u94 94),(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u68 Z373 68),Z3536,(R Z7644 u94 94),(R u68 Z373 68)⟩,⟨Z1226,Z5076,Z1226,Z1226⟩,⟨(R u53 Z1877 53),(R (R Z5776 u60 60) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2636,(R Z6891 u94 94),Z2636,Z2636⟩⟩,⟨⟨Z599,Z3716,Z599,Z599⟩,⟨Z1373,(R Z5239 u87 87),Z1373,Z1373⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6022,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u53 Z2759 53),Z7050,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z814 1),Z3881,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1513,Z5407,Z1513,Z1513⟩,⟨Z2223,(R Z6310 u94 94),Z2223,Z2223⟩,⟨(R u121 Z2937 121),Z7233,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2981 121),Z7268,(R u1 Z15 1)⟩,⟨Z903,(R Z4204 u87 87),Z903,Z903⟩,⟨Z1568,Z5472,Z1568,Z1568⟩,⟨(R (R Z2268 u48 48) u60 60),Z6390,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨(R u65 Z206 65),Z3341,Z7470,(R u65 Z206 65)⟩,⟨Z1090,Z4620,Z1090,Z1090⟩,⟨Z1750,Z5631,Z1750,Z1750⟩,⟨(R u112 Z2485 112),Z6654,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3585,Z7707,(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),Z5125,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1948,Z5816,Z1948,Z1948⟩,⟨(R Z2692 u60 60),Z6923,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z693 78),Z3776,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1405,(R Z5305 u87 87),Z1405,Z1405⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨(R u53 Z2819 53),Z7116,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3041 121),Z7337,(R u65 Z33 65)⟩,⟨Z943,Z4312,Z943,Z943⟩,⟨Z1606,Z5520,Z1606,Z1606⟩,⟨Z2322,Z6462,Z2322,Z2322⟩⟩,⟨⟨(R u78 Z256 78),Z3418,(R Z7512 u94 94),(R u78 Z256 78)⟩,⟨(R Z1126 u94 94),(R (R Z4700 u60 60) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1799,(R (R Z5669 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6755,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z529,Z3620,(R Z7756 u94 94),Z529⟩,⟨Z1313,(R (R Z5180 u60 60) u124 124),Z1313,Z1313⟩,⟨Z1976,(R (R Z5863 u60 60) u124 124),Z1976,Z1976⟩,⟨(R u53 Z2727 53),Z6967,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z714 15),Z3801,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1444 u124 124),(R (R Z5337 u60 60) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2173,Z6178,Z2173,Z2173⟩,⟨Z2892,Z7161,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3205 u128 128),Z7386,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4454,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u64 Z1626 64),(R (R Z5563 u60 60) u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2380,(R Z6534 u94 94),Z2380,Z2380⟩⟩,⟨⟨(R u4 Z345 4),Z3493,Z7580,(R u4 Z345 4)⟩,⟨Z1191,(R (R Z4728 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u4 Z1838 4),(R (R Z5706 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2605,Z6837,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z564 4),Z3675,Z7837,(R u4 Z564 4)⟩,⟨Z1348,(R Z5209 u87 87),Z1348,Z1348⟩,⟨(R u103 Z2028 103),Z5978,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2747 117),Z7006,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z758,Z3856,Z758,Z758⟩,⟨(R Z1495 u94 94),Z5374,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2195,(R Z6253 u94 94),Z2195,Z2195⟩,⟨(R u57 Z2925 57),(R Z7192 u94 94),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 Z3266 64),Z7431,(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R (R Z4504 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1694 65),(R (R Z5595 u60 60) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z6578,Z2413,Z2413⟩⟩,⟨⟨Z387,Z3543,Z7673,Z387⟩,⟨(R Z1231 u87 87),(R (R Z5085 u60 60) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u53 Z1891 53),(R (R Z5786 u60 60) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2647,Z6901,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z631 78),Z3722,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1377,(R Z5246 u87 87),Z1377,Z1377⟩,⟨(R u112 Z2073 112),Z6038,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2763 53),(R Z7072 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z845 65),Z3885,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1523 u14 14),Z5414,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2230,Z6326,Z2230,Z2230⟩,⟨(R u121 Z2941 121),(R Z7238 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3010 57),Z7287,(R u65 Z20 65)⟩,⟨Z913,(R (R (R Z4241 u60 60) u87 87) u124 124),Z913,Z913⟩,⟨(R u15 Z1572 15),(R (R Z5485 u60 60) u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u112 Z2275 112),(R Z6409 u94 94),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3355,Z7479,(R u65 Z213 65)⟩,⟨Z1100,(R (R Z4639 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1761,Z5642,Z1761,Z1761⟩,⟨(R u112 Z2493 112),Z6674,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R Z466 u14 14),Z3591,Z7720,(R Z466 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5135 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1957,(R (R Z5832 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2704,Z6933,Z2704,Z2704⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z3783,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1419 u60 60),(R (R (R Z5310 u60 60) u87 87) u124 124),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2151,Z6122,Z2151,Z2151⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7124,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 (R u53 Z3122 53) 57),(R Z7343 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,(R (R Z4358 u60 60) u124 124),Z958,Z958⟩,⟨Z1611,Z5528,Z1611,Z1611⟩,⟨Z2345,Z6481,Z2345,Z2345⟩⟩,⟨⟨(R u78 Z269 78),Z3462,Z7520,(R u78 Z269 78)⟩,⟨Z1135,(R (R Z4711 u60 60) u124 124),Z1135,Z1135⟩,⟨(R u103 Z1808 103),Z5676,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6789,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z543,Z3635,(R Z7764 u94 94),Z543⟩,⟨Z1328,Z5188,Z1328,Z1328⟩,⟨(R u103 Z2009 103),Z5868,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2732 53),Z6979,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z718 15),Z3808,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1448,Z5342,Z1448,Z1448⟩,⟨Z2177,(R Z6194 u94 94),Z2177,Z2177⟩,⟨Z2904,Z7173,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3209 u94 94),(R Z7401 u94 94),(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R (R Z4459 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1640,(R (R Z5578 u60 60) u124 124),Z1640,Z1640⟩,⟨(R u78 Z2384 78),(R Z6541 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u4 Z352 4),Z3500,(R Z7594 u94 94),(R u4 Z352 4)⟩,⟨Z1203,(R Z5059 u87 87),Z1203,Z1203⟩,⟨(R u68 Z1854 68),Z5757,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2609,Z6853,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z580 68),Z3691,Z7849,(R u68 Z580 68)⟩,⟨Z1362,(R Z5222 u87 87),Z1362,Z1362⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z5990 u94 94),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u117 Z2751 117),Z7028,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z796 78),Z3873,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1499,Z5381,Z1499,Z1499⟩,⟨Z2212,Z6274,Z2212,Z2212⟩,⟨(R u57 Z2929 57),Z7198,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u64 (R (R Z3287 u48 48) u60 60) 64),Z7440,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z4560,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1706,Z5609,Z1706,Z1706⟩,⟨(R u112 Z2428 112),Z6594,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3550,Z7683,(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5099 u60 60) u124 124),Z1235,Z1235⟩,⟨(R u117 Z1907 117),(R (R Z5793 u60 60) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2662,Z6906,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z635 78),Z3729,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1386,(R (R (R Z5274 u60 60) u87 87) u124 124),Z1386,Z1386⟩,⟨(R u57 Z2095 57),Z6054,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2783 117),Z7079,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z864,Z3891,Z864,Z864⟩,⟨Z1555,Z5418,Z1555,Z1555⟩,⟨Z2236,Z6342,Z2236,Z2236⟩,⟨(R u121 Z2945 121),Z7246,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z2954 57),(R Z7253 u94 94),(R u1 Z8 1)⟩,⟨Z887,Z4140,Z887,Z887⟩,⟨(R u15 Z1561 15),(R (R Z5440 u60 60) u124 124),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2241,(R Z6362 u94 94),Z2241,Z2241⟩⟩,⟨⟨(R u68 Z174 68),Z3321,(R Z7450 u94 94),(R u68 Z174 68)⟩,⟨Z1076,Z4592,Z1076,Z1076⟩,⟨Z1734,Z5621,Z1734,Z1734⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6618,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3574,(R Z7694 u94 94),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),Z5107,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u117 Z1917 117),Z5805,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2672,Z6913,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z680 78),Z3737,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1391,(R Z5283 u87 87),Z1391,Z1391⟩,⟨(R u121 Z2119 121),Z6074,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2788 117),Z7093,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z3015 57),(R Z7297 u94 94),(R u65 Z26 65)⟩,⟨Z919,(R Z4251 u87 87),Z919,Z919⟩,⟨Z1592,(R (R Z5506 u60 60) u124 124),Z1592,Z1592⟩,⟨Z2299,Z6426,Z2299,Z2299⟩⟩,⟨⟨Z228,Z3375,Z7490,Z228⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨(R Z1787 u39 39),Z5648,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R u112 Z2503 112) u128 128),Z6694,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩⟩,⟨⟨Z482,Z3599,(R Z7735 u94 94),Z482⟩,⟨Z1296,(R (R Z5162 u60 60) u124 124),Z1296,Z1296⟩,⟨Z1968,(R (R Z5854 u60 60) u124 124),Z1968,Z1968⟩,⟨(R Z2716 u124 124),Z6940,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u15 Z707 15),Z3792,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1425,(R (R Z5324 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2161,Z6138,Z2161,Z2161⟩,⟨(R u64 Z2864 64),(R Z7134 u94 94),(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 (R u117 Z3149 117) 121),(R Z7353 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u87 87),(R (R Z4412 u60 60) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1618,(R (R Z5548 u60 60) u124 124),Z1618,Z1618⟩,⟨Z2354,Z6502,Z2354,Z2354⟩⟩,⟨⟨(R u15 Z295 15),Z3471,Z7554,(R u15 Z295 15)⟩,⟨Z1154,(R (R Z4721 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u4 Z1827 4),Z5686,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,Z6826,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z551 4),Z3644,Z7784,(R u4 Z551 4)⟩,⟨(R Z1336 u94 94),(R Z5193 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u103 Z2014 103),(R Z5914 u94 94),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2739 117),Z6989,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z723 15),Z3833,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1469,(R (R Z5349 u60 60) u124 124),Z1469,Z1469⟩,⟨Z2184,Z6214,Z2184,Z2184⟩,⟨(R Z2910 u128 128),Z7182,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3255,Z7419,(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4468,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5585 u60 60) u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z6550 u94 94),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3530,Z7639,(R u68 Z367 68)⟩,⟨Z1222,(R Z5072 u87 87),Z1222,Z1222⟩,⟨(R u68 Z1863 68),(R (R Z5765 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,Z6884,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z589 68),Z3710,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1368,(R Z5233 u87 87),Z1368,Z1368⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6010,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u53 Z2756 53),(R Z7043 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u112 Z803 112),Z3878,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1507,Z5396,Z1507,Z1507⟩,⟨Z2220,Z6302,Z2220,Z2220⟩,⟨(R u121 Z2934 121),Z7218,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2978 121),Z7259,(R u1 Z12 1)⟩,⟨Z897,Z4184,Z897,Z897⟩,⟨(R u15 Z1565 15),(R (R Z5451 u60 60) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2264 u48 48),Z6378,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3335,Z7462,(R u1 Z181 1)⟩,⟨Z1084,(R (R Z4610 u60 60) u124 124),Z1084,Z1084⟩,⟨Z1744,Z5628,Z1744,Z1744⟩,⟨(R u112 Z2481 112),Z6638,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z440,Z3579,Z7702,Z440⟩,⟨(R u121 Z1265 121),Z5119,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1939,Z5812,Z1939,Z1939⟩,⟨Z2689,Z6920,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z687 78),Z3756,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1395,(R (R (R Z5300 u60 60) u87 87) u124 124),Z1395,Z1395⟩,⟨(R u121 Z2126 121),Z6090,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2808 53),Z7112,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z3038 121),Z7304,(R u65 Z30 65)⟩,⟨Z940,(R (R Z4304 u60 60) u124 124),Z940,Z940⟩,⟨(R (R Z1603 u79 79) u87 87),Z5512,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2319,Z6450,Z2319,Z2319⟩⟩,⟨⟨Z251,Z3413,Z7504,Z251⟩,⟨(R Z1123 u94 94),Z4690,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1791 u39 39),Z5652,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6736,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u15 Z512 15),Z3604,(R Z7745 u94 94),(R u15 Z512 15)⟩,⟨Z1302,(R (R Z5169 u60 60) u124 124),Z1302,Z1302⟩,⟨Z1973,(R (R Z5860 u60 60) u124 124),Z1973,Z1973⟩,⟨(R u53 Z2724 53),Z6944,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z711 15),Z3797,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1441,Z5331,Z1441,Z1441⟩,⟨Z2166,Z6154,Z2166,Z2166⟩,⟨Z2878,Z7141,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 Z3173 64),Z7364,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z4420,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1623,(R (R Z5556 u60 60) u124 124),Z1623,Z1623⟩,⟨(R u112 Z2376 112),Z6526,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3481,Z7575,(R u4 Z339 4)⟩,⟨Z1185,(R (R Z4725 u60 60) u124 124),Z1185,Z1185⟩,⟨(R u4 Z1834 4),Z5703,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2600,Z6833,Z2600,Z2600⟩⟩,⟨⟨(R u4 Z560 4),Z3651,Z7812,(R u4 Z560 4)⟩,⟨(R Z1340 u94 94),(R (R (R Z5205 u60 60) u87 87) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u103 Z2025 103),Z5966,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2743 117),(R Z6998 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z729 15),Z3840,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1473,Z5354,Z1473,Z1473⟩,⟨Z2188,Z6234,Z2188,Z2188⟩,⟨(R u57 Z2920 57),Z7189,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3260 u128 128),Z7426,(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),Z4500,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1680,Z5590,Z1680,Z1680⟩,⟨(R u78 Z2393 78),(R Z6561 u94 94),(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u68 Z377 68),Z3538,(R Z7649 u94 94),(R u68 Z377 68)⟩,⟨Z1228,Z5078,Z1228,Z1228⟩,⟨(R u53 Z1879 53),(R (R Z5780 u60 60) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6895,Z2639,Z2639⟩⟩,⟨⟨(R u15 Z614 15),Z3718,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1374,(R Z5243 u87 87),Z1374,Z1374⟩,⟨(R u112 Z2067 112),Z6030,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2760 53),Z7051,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z833,Z3882,Z833,Z833⟩,⟨Z1515,(R (R Z5409 u60 60) u124 124),Z1515,Z1515⟩,⟨Z2224,Z6314,Z2224,Z2224⟩,⟨(R u121 Z2938 121),Z7234,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2982 121),Z7269,(R u1 Z16 1)⟩,⟨Z905,(R Z4236 u87 87),Z905,Z905⟩,⟨(R u15 Z1569 15),(R (R Z5478 u60 60) u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 Z2269 112),Z6394,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3351,Z7472,(R u65 Z207 65)⟩,⟨Z1093,Z4636,Z1093,Z1093⟩,⟨Z1752,Z5639,Z1752,Z1752⟩,⟨(R u112 Z2487 112),Z6658,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z462 u14 14),Z3586,Z7708,(R Z462 u14 14)⟩,⟨(R u121 Z1274 121),Z5126,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1949,(R (R Z5825 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2693,Z6926,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z696 78),Z3778,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1415,(R (R (R Z5307 u60 60) u87 87) u124 124),Z1415,Z1415⟩,⟨Z2145,Z6110,Z2145,Z2145⟩,⟨(R u53 Z2821 53),Z7119,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3050 u124 124),Z7339,(R u65 Z34 65)⟩,⟨Z945,Z4320,Z945,Z945⟩,⟨Z1608,Z5522,Z1608,Z1608⟩,⟨Z2334,Z6466,Z2334,Z2334⟩⟩,⟨⟨(R u78 Z262 78),Z3420,Z7513,(R u78 Z262 78)⟩,⟨(R Z1127 u94 94),Z4706,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z1802 103),Z5670,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6770,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z535,Z3629,(R Z7757 u94 94),Z535⟩,⟨Z1316,Z5182,Z1316,Z1316⟩,⟨(R u103 Z2005 103),Z5864,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z715 15),Z3803,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1445 u124 124),Z5338,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2174,Z6182,Z2174,Z2174⟩,⟨Z2895,Z7167,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3206 u94 94) u128 128),Z7392,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),Z4456,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1627,Z5564,Z1627,Z1627⟩,⟨(R u78 Z2381 78),(R Z6536 u94 94),(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u4 Z346 4),Z3495,Z7585,(R u4 Z346 4)⟩,⟨Z1195,Z4731,Z1195,Z1195⟩,⟨(R u68 Z1848 68),Z5707,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2606,(R Z6839 u94 94),Z2606,Z2606⟩⟩,⟨⟨(R u4 Z566 4),Z3677,Z7838,(R u4 Z566 4)⟩,⟨Z1349,(R Z5214 u87 87),Z1349,Z1349⟩,⟨(R u103 Z2029 103),Z5982,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2748 117),Z7013,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z764 15),Z3861,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1496 u94 94),Z5376,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2196,(R Z6254 u94 94),Z2196,Z2196⟩,⟨(R u57 Z2926 57),Z7193,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u64 Z3268 64),Z7432,(R u68 Z166 68)⟩,⟨(R u53 Z1030 53),Z4508,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u65 Z1698 65),Z5596,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u15 Z2414 15),Z6582,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u1 Z389 1),Z3546,Z7674,(R u1 Z389 1)⟩,⟨(R Z1232 u87 87),Z5086,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5787 u60 60) u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2649,Z6902,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z632 78),Z3725,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1379,(R Z5248 u87 87),Z1379,Z1379⟩,⟨(R u112 Z2076 112),Z6042,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2780 117),Z7074,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z849 65),Z3886,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1526 u14 14),(R (R Z5415 u60 60) u124 124),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2233,Z6330,Z2233,Z2233⟩,⟨(R u121 Z2942 121),Z7239,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3011 57),Z7288,(R u65 Z21 65)⟩,⟨Z914,(R (R (R Z4242 u60 60) u87 87) u124 124),Z914,Z914⟩,⟨(R u15 Z1573 15),(R (R Z5496 u60 60) u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u112 Z2279 112),(R Z6410 u94 94),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3357,Z7480,(R u65 Z214 65)⟩,⟨Z1101,(R (R Z4640 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1762,Z5643,Z1762,Z1762⟩,⟨(R u112 Z2495 112),Z6678,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u78 Z472 78),Z3593,Z7723,(R u78 Z472 78)⟩,⟨(R u121 Z1280 121),Z5136,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1961,Z5833,Z1961,Z1961⟩,⟨Z2705,Z6934,Z2705,Z2705⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z3784,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1420 u60 60),(R (R (R Z5311 u60 60) u87 87) u124 124),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2154,Z6126,Z2154,Z2154⟩,⟨(R u117 Z2843 117),Z7126,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 (R u53 Z3123 53) 57),Z7344,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z4360 u60 60) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1612,(R (R Z5529 u60 60) u124 124),Z1612,Z1612⟩,⟨Z2346,Z6482,Z2346,Z2346⟩⟩,⟨⟨(R u78 Z274 78),Z3465,(R Z7522 u94 94),(R u78 Z274 78)⟩,⟨Z1146,(R (R Z4712 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1815,(R (R Z5677 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2560,Z6794,Z2560,Z2560⟩⟩,⟨⟨(R Z544 u79 79),Z3637,(R Z7766 u94 94),(R Z544 u79 79)⟩,⟨Z1329,Z5189,Z1329,Z1329⟩,⟨(R u103 Z2010 103),(R (R Z5869 u60 60) u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2735 53),Z6980,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z719 15),Z3809,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1449,Z5343,Z1449,Z1449⟩,⟨Z2178,Z6200,Z2178,Z2178⟩,⟨(R Z2906 u128 128),Z7176,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3211,Z7407,(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R (R Z4460 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1649,(R (R Z5581 u60 60) u124 124),Z1649,Z1649⟩,⟨(R u112 Z2385 112),(R Z6542 u94 94),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3501,(R Z7595 u94 94),(R u4 Z353 4)⟩,⟨Z1205,(R Z5060 u87 87),Z1205,Z1205⟩,⟨(R u68 Z1857 68),(R (R Z5758 u60 60) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2610,Z6860,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z581 68),Z3692,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,(R Z5223 u87 87),Z1363,Z1363⟩,⟨(R (R Z2055 u39 39) u48 48),Z5994,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 Z2752 117),Z7031,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z3874,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1501,(R (R Z5387 u60 60) u124 124),Z1501,Z1501⟩,⟨Z2215,Z6278,Z2215,Z2215⟩,⟨(R u121 Z2930 121),Z7199,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u64 (R (R Z3289 u48 48) u60 60) 64),Z7441,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z4576,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1712,Z5613,Z1712,Z1712⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6602,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩⟩,⟨⟨(R u65 Z418 65),Z3563,Z7685,(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5101,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5794,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2663,(R Z6907 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z644,Z3730,Z644,Z644⟩,⟨Z1387,(R Z5275 u87 87),Z1387,Z1387⟩,⟨(R u57 Z2097 57),Z6058,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2784 117),Z7080,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z877,Z3892,Z877,Z877⟩,⟨(R u15 Z1556 15),Z5419,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2237,Z6350,Z2237,Z2237⟩,⟨Z2946,(R Z7248 u94 94),Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2955 57),(R Z7254 u94 94),(R u1 Z9 1)⟩,⟨Z888,(R (R Z4178 u60 60) u124 124),Z888,Z888⟩,⟨Z1562,Z5441,Z1562,Z1562⟩,⟨Z2242,Z6366,Z2242,Z2242⟩⟩,⟨⟨Z175,Z3323,(R Z7451 u94 94),Z175⟩,⟨Z1079,Z4600,Z1079,Z1079⟩,⟨Z1735,(R (R Z5622 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u103 Z2438 103),Z6622,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u65 Z430 65),Z3575,(R Z7695 u94 94),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),(R (R Z5112 u60 60) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨Z2673,Z6914,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z682 78),Z3738,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1392,(R Z5288 u87 87),Z1392,Z1392⟩,⟨(R u121 Z2121 121),Z6078,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2789 117),(R Z7097 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3024 u60 60),Z7298,(R u65 Z27 65)⟩,⟨Z922,Z4263,Z922,Z922⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z5507 u60 60) u124 124),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2310,Z6430,Z2310,Z2310⟩⟩,⟨⟨Z244,Z3376,(R Z7491 u94 94),Z244⟩,⟨Z1115,(R (R Z4682 u60 60) u124 124),Z1115,Z1115⟩,⟨(R Z1788 u39 39),Z5649,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6702,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R u78 Z485 78),Z3601,(R Z7737 u94 94),(R u78 Z485 78)⟩,⟨Z1299,Z5163,Z1299,Z1299⟩,⟨Z1969,Z5855,Z1969,Z1969⟩,⟨(R Z2717 u124 124),Z6941,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u15 Z708 15),Z3793,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1426,Z5327,Z1426,Z1426⟩,⟨Z2162,Z6142,Z2162,Z2162⟩,⟨Z2865,(R Z7135 u94 94),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3158,(R Z7358 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4416,Z970,Z970⟩,⟨(R u64 Z1619 64),Z5549,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2356,Z6510,Z2356,Z2356⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3472,Z7555,(R (R Z328 u79 79) u87 87)⟩,⟨Z1155,(R (R Z4722 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u4 Z1828 4),(R (R Z5695 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z6827,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z554 4),Z3645,Z7787,(R u4 Z554 4)⟩,⟨(R Z1337 u94 94),(R Z5194 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u103 Z2020 103),Z5954,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2740 117),(R Z6992 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z724 15),Z3835,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1470,Z5350,Z1470,Z1470⟩,⟨Z2185,Z6218,Z2185,Z2185⟩,⟨(R Z2911 u128 128),Z7184,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3256,Z7420,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4476,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1657 u128 128),Z5586,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z6553 u94 94),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨(R u68 Z371 68),Z3531,Z7640,(R u68 Z371 68)⟩,⟨Z1223,Z5074,Z1223,Z1223⟩,⟨(R u68 Z1864 68),Z5766,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2634,Z6886,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z590 68),Z3712,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1370,(R Z5234 u87 87),Z1370,Z1370⟩,⟨(R u103 Z2062 103),Z6014,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2757 53),Z7047,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u112 Z804 112),Z3879,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1509,Z5403,Z1509,Z1509⟩,⟨Z2221,Z6306,Z2221,Z2221⟩,⟨(R u121 Z2935 121),Z7224,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z2979 121),Z7261,(R u1 Z13 1)⟩,⟨Z899,Z4186,Z899,Z899⟩,⟨Z1566,Z5453,Z1566,Z1566⟩,⟨(R Z2266 u60 60),Z6382,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3337,Z7464,(R u1 Z186 1)⟩,⟨Z1087,(R (R Z4612 u60 60) u124 124),Z1087,Z1087⟩,⟨Z1746,(R (R Z5629 u60 60) u124 124),Z1746,Z1746⟩,⟨(R u112 Z2482 112),Z6642,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z450,Z3582,Z7703,Z450⟩,⟨(R u121 Z1268 121),Z5122,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1942,(R (R Z5814 u60 60) u124 124),Z1942,Z1942⟩,⟨(R Z2690 u60 60),Z6921,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z689 78),Z3763,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1396,(R Z5301 u87 87),Z1396,Z1396⟩,⟨(R u121 Z2128 121),Z6094,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2810 53),Z7113,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3039 121),Z7305,(R u65 Z31 65)⟩,⟨Z941,Z4308,Z941,Z941⟩,⟨(R (R Z1604 u79 79) u87 87),(R (R Z5518 u60 60) u124 124),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨Z2320,(R Z6453 u94 94),Z2320,Z2320⟩⟩,⟨⟨(R Z253 u14 14),Z3415,Z7508,(R Z253 u14 14)⟩,⟨(R Z1124 u94 94),Z4694,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z1796 103),Z5663,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6742,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z517,Z3613,(R Z7749 u94 94),Z517⟩,⟨Z1305,Z5170,Z1305,Z1305⟩,⟨Z1974,(R (R Z5861 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u53 Z2725 53),(R Z6949 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z712 15),Z3799,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1442 u124 124),Z5332,(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2167,Z6162,Z2167,Z2167⟩,⟨(R u64 Z2879 64),Z7156,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 Z3174 64),Z7366,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z4432,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 Z1624 64),Z5557,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2377 112),Z6528,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3488,Z7576,(R u4 Z340 4)⟩,⟨Z1186,(R (R Z4726 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u4 Z1836 4),Z5704,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2601,Z6835,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z561 4),Z3671,Z7815,(R u4 Z561 4)⟩,⟨Z1341,(R Z5206 u87 87),Z1341,Z1341⟩,⟨(R u103 Z2026 103),Z5970,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2744 117),(R Z6999 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z730 15),Z3841,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1485,(R (R Z5360 u60 60) u124 124),Z1485,Z1485⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u57 Z2921 57),Z7190,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3261 u128 128),Z7428,(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R (R Z4502 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1689 65),Z5593,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2394 78),(R Z6562 u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u68 Z378 68),Z3539,Z7657,(R u68 Z378 68)⟩,⟨(R Z1229 u87 87),Z5079,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u53 Z1881 53),(R (R Z5783 u60 60) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2645,Z6897,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z615 15),Z3719,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1375,(R (R (R Z5244 u60 60) u87 87) u124 124),Z1375,Z1375⟩,⟨(R u112 Z2070 112),Z6033,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u53 Z2761 53),Z7068,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z840 65),Z3883,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1518,(R (R Z5412 u60 60) u124 124),Z1518,Z1518⟩,⟨Z2225,Z6318,Z2225,Z2225⟩,⟨(R u121 Z2939 121),Z7235,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2998 u124 124),Z7281,(R u1 Z17 1)⟩,⟨Z908,(R Z4238 u87 87),Z908,Z908⟩,⟨(R u15 Z1570 15),Z5479,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2270,Z6402,Z2270,Z2270⟩⟩,⟨⟨(R u65 Z208 65),Z3352,Z7475,(R u65 Z208 65)⟩,⟨Z1098,(R (R Z4637 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1755,(R (R Z5640 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u112 Z2489 112),Z6662,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨Z464,Z3587,Z7709,Z464⟩,⟨(R u121 Z1276 121),Z5128,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1950,Z5826,Z1950,Z1950⟩,⟨Z2698,Z6928,Z2698,Z2698⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z3780,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1417 u60 60),(R Z5308 u87 87),(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2147,Z6114,Z2147,Z2147⟩,⟨(R u117 Z2833 117),Z7120,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 (R u53 Z3110 53) 57),Z7340,(R u4 (R u1 Z36 1) 4)⟩,⟨Z947,Z4352,Z947,Z947⟩,⟨Z1609,Z5523,Z1609,Z1609⟩,⟨Z2342,Z6470,Z2342,Z2342⟩⟩,⟨⟨(R u78 Z263 78),Z3422,Z7515,(R u78 Z263 78)⟩,⟨(R Z1128 u94 94),(R (R Z4709 u60 60) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z1803 103),Z5671,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6785,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z540 u79 79),Z3632,(R Z7760 u94 94),(R Z540 u79 79)⟩,⟨Z1317,(R (R Z5184 u60 60) u124 124),Z1317,Z1317⟩,⟨(R u103 Z2007 103),(R (R Z5866 u60 60) u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2729 53),Z6977,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z716 15),Z3805,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1446 u124 124),Z5339,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2175,Z6186,Z2175,Z2175⟩,⟨Z2898,Z7168,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3207 u94 94) u128 128),Z7395,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),(R (R Z4457 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1637,(R (R Z5574 u60 60) u124 124),Z1637,Z1637⟩,⟨Z2382,(R Z6537 u94 94),Z2382,Z2382⟩⟩,⟨⟨(R u4 Z347 4),Z3496,Z7586,(R u4 Z347 4)⟩,⟨Z1197,Z4732,Z1197,Z1197⟩,⟨(R u68 Z1851 68),Z5753,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2607,(R Z6845 u94 94),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z574 68),Z3689,Z7840,(R u68 Z574 68)⟩,⟨Z1355,(R (R (R Z5219 u60 60) u87 87) u124 124),Z1355,Z1355⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u117 Z2749 117),Z7025,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z766 15),Z3866,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1497 u94 94),(R (R Z5379 u60 60) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2198,Z6262,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z7196,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R u64 Z3273 64),(R Z7434 u94 94),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),Z4512,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1700 65),Z5597,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2417 15),Z6589,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R u1 Z392 1),Z3547,Z7675,(R u1 Z392 1)⟩,⟨(R Z1233 u87 87),Z5087,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u117 Z1903 117),Z5788,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z6904,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z633 78),Z3726,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1381,(R (R (R Z5255 u60 60) u87 87) u124 124),Z1381,Z1381⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2781 117),Z7076,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z851 65),Z3887,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1553,(R (R Z5416 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2234,Z6334,Z2234,Z2234⟩,⟨(R u121 Z2943 121),Z7244,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3012 57),Z7290,(R u65 Z22 65)⟩,⟨Z915,(R (R (R Z4243 u60 60) u87 87) u124 124),Z915,Z915⟩,⟨Z1580,(R (R Z5500 u60 60) u124 124),Z1580,Z1580⟩,⟨(R u112 Z2281 112),Z6414,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3359,Z7483,(R u65 Z218 65)⟩,⟨Z1103,Z4644,Z1103,Z1103⟩,⟨Z1763,(R (R Z5644 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u112 Z2498 112),Z6682,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u78 Z473 78),Z3594,Z7727,(R u78 Z473 78)⟩,⟨Z1288,Z5137,Z1288,Z1288⟩,⟨Z1962,(R (R Z5835 u60 60) u124 124),Z1962,Z1962⟩,⟨(R Z2713 u124 124),Z6935,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z3786,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1421,(R Z5312 u87 87),Z1421,Z1421⟩,⟨Z2157,(R Z6129 u94 94),Z2157,Z2157⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7128 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 (R u117 Z3136 117) 121),Z7349,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),Z4364,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u64 Z1613 64),Z5530,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2347,Z6486,Z2347,Z2347⟩⟩,⟨⟨Z277,Z3467,(R Z7525 u94 94),Z277⟩,⟨Z1150,Z4716,Z1150,Z1150⟩,⟨Z1818,Z5681,Z1818,Z1818⟩,⟨Z2573,Z6803,Z2573,Z2573⟩⟩,⟨⟨(R Z545 u79 79),Z3639,Z7771,(R Z545 u79 79)⟩,⟨Z1330,(R (R Z5190 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u103 Z2011 103),(R (R Z5870 u60 60) u124 124),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2736 53),(R Z6982 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z720 15),Z3823,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1450,Z5346,Z1450,Z1450⟩,⟨Z2179,Z6202,Z2179,Z2179⟩,⟨(R Z2907 u128 128),Z7177,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u64 Z3219 64),(R Z7413 u94 94),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),Z4464,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1653 u94 94),Z5582,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u112 Z2386 112),(R Z6545 u94 94),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3505,Z7602,(R u68 Z361 68)⟩,⟨Z1207,(R Z5065 u87 87),Z1207,Z1207⟩,⟨(R u68 Z1859 68),Z5759,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2611,Z6871,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z583 68),Z3694,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1364,(R Z5227 u87 87),Z1364,Z1364⟩,⟨(R Z2056 u48 48),Z5998,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2753,Z7034,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z798 78),Z3875,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1502,Z5388,Z1502,Z1502⟩,⟨Z2216,Z6286,Z2216,Z2216⟩,⟨(R u121 Z2931 121),Z7200,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u64 (R (R Z3290 u48 48) u60 60) 64),Z7442,(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R (R Z4578 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1720,(R (R Z5614 u60 60) u124 124),Z1720,Z1720⟩,⟨(R u112 Z2430 112),Z6606,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3566,(R Z7688 u94 94),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5102,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5795,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2665,Z6908,Z2665,Z2665⟩⟩,⟨⟨Z645,Z3732,Z645,Z645⟩,⟨Z1388,(R Z5276 u87 87),Z1388,Z1388⟩,⟨(R u121 Z2112 121),(R Z6061 u94 94),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2785 117),Z7086,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z879,(R Z4124 u87 87),Z879,Z879⟩,⟨Z1558,(R (R Z5428 u60 60) u124 124),Z1558,Z1558⟩,⟨Z2238,Z6354,Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R Z7250 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38577 ok38577)
