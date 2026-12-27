import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s30843 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375485) (lf 855768595756744730) (lf 548869)) (node (lf 12416524455) (lf 14362001452) (lf 12416524455) (lf 12416524455)) (node (lf 9003002018649834406036) (lf 9372062999808240975958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056437) (lf 792710503452639244) (lf 2056437) (lf 2056437))) (node (node (lf 1253521) (lf 131948911951877) (lf 972881979022753824) (lf 1253521)) (node (lf 135802505322647) (lf 1144039658134208564) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398294605) (lf 1130504671069667342) (lf 51133398294605) (lf 51133398294605)) (node (lf 1121531563521933496) (lf 7010456380421731205134) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013723795) (lf 17046683655) (lf 8117450189224807006246) (lf 12013723795)) (node (lf 98531217821735768226848774) (lf 126458065109076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 124806381305888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326241) (lf 8191327224318187470862) (lf 3326241) (lf 3326241))) (node (node (lf 4228128791) (lf 1026938369496236037) (lf 4228128791) (lf 4228128791)) (node (lf 8707854109071898132620) (lf 1117004866096398412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 1022439173552586808) (lf 2056431) (lf 2056431)) (node (lf 3473749) (lf 6493947550754970746902) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 3342721) (lf 7010591495007622332442) (lf 1597575)) (node (lf 11068532857727317475340) (lf 1144031961552699436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610110881943) (lf 8855473108646722584676) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 7231916387398939181068) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403045515) (lf 963870384875814966) (lf 990906273405468704) (lf 10403045515)) (node (lf 12416639129) (lf 136351656640566) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 1022408384810631188) (lf 52232909938767) (lf 52232909938767)) (node (lf 115457101795695841518534718) (lf 990869989521358862) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5838921751) (lf 1080976069815566412) (lf 8117540266714912718896) (lf 5838921751)) (node (lf 7047159881) (lf 14630748250) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 1130507971080994852) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 6789095454835348815892) (lf 3457327) (lf 3457327))) (node (node (lf 10551960982613441822734) (lf 1035947770123173978) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12396576851988690042896) (lf 1035947767908483150) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389501005) (lf 1044959921408114758) (lf 8389501005) (lf 8389501005)) (node (lf 3440987) (lf 972859988789952534) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1613957) (lf 116553870049285) (lf 792723697592205344) (lf 1613957)) (node (lf 131953274978448) (lf 14630469684) (lf 131953274978448) (lf 131953274978448)) (node (lf 103972048106303450790821912) (lf 124807724097604) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147479) (lf 8560280119092047478796) (lf 8121147479) (lf 8121147479))) (node (node (lf 647183) (lf 13691297868) (lf 7674638258362913259556) (lf 647183)) (node (lf 12819308721) (lf 9150566945342316298294) (lf 12819308721) (lf 12819308721)) (node (lf 14967087313) (lf 1130494776001740822) (lf 14967087313) (lf 14967087313)) (node (lf 3227907) (lf 8560036925811680657422) (lf 3227907) (lf 3227907))) (node (node (lf 5972893717) (lf 126452897726542) (lf 8117504242315940200504) (lf 5972893717)) (node (lf 6107521035) (lf 17046683772) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404841) (lf 1022425978204897318) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211577) (lf 6493992585651732906004) (lf 3211577) (lf 3211577))) (node (node (lf 88255274414894044026257412) (lf 125353252061284) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698586323) (lf 963886876812034132) (lf 14698586323) (lf 14698586323)) (node (lf 1040495) (lf 5534662810227242549260) (lf 1040495) (lf 1040495)) (node (lf 3359079) (lf 7674638250666331865110) (lf 3359079) (lf 3359079)))) (node (node (node (lf 204817) (lf 139646903238700) (lf 855780690384781344) (lf 204817)) (node (lf 31339772796967) (lf 963886874261880884) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 1022439170599796748) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 6051207674188580175886) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456911) (lf 15301927012) (lf 8117459195324550135844) (lf 11879456911)) (node (lf 125907840344261) (lf 131955086458956) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 137999044313114) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 7674701296663068655630) (lf 3326221) (lf 3326221))) (node (node (lf 119857170497674) (lf 1026937272333533268) (lf 8560181070686570725444) (lf 119857170497674)) (node (lf 59928551661581) (lf 963882478765523020) (lf 59928551661581) (lf 59928551661581)) (node (lf 893003) (lf 1022438073504071728) (lf 893003) (lf 893003)) (node (lf 3440973) (lf 8117396136133673811988) (lf 3440973) (lf 3440973))) (node (node (lf 8486322021408760414342) (lf 136347764326405) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102762974726246480931749908) (lf 1080980467123880020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856689) (lf 7305577262904345001996) (lf 132507057856689) (lf 132507057856689)) (node (lf 3408241) (lf 8560145016600784257046) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 155659) (lf 3473789) (lf 972862187813208090) (lf 155659)) (node (lf 15637749925) (lf 16107044908) (lf 15637749925) (lf 15637749925)) (node (lf 1761367) (lf 9150612001129799385178) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 936825693675978764) (lf 2056439) (lf 2056439))) (node (node (lf 1646745) (lf 8926494772) (lf 891820483057057824) (lf 1646745)) (node (lf 9076626847213796245654) (lf 1117024657037197364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1567303803656110156) (lf 1130512367651176462) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1121530463204868280) (lf 7969687072256372719630) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7748434236364146507923) (lf 954875280114745420) (lf 8117396151526836600880) (lf 7748434236364146507923)) (node (lf 1035945575462789254) (lf 139652204838996) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563847118798886) (lf 124807857881120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326245) (lf 8560289127390813863950) (lf 3326245) (lf 3326245))) (node (node (lf 6375858209) (lf 1080981565829988357) (lf 6375858209) (lf 6375858209)) (node (lf 44535523106831) (lf 981901273039798350) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 1130524465500487742) (lf 1859755) (lf 1859755)) (node (lf 3424599) (lf 7305604289999667413014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 9060335621) (lf 8117396139432208695322) (lf 1335443)) (node (lf 4228210727) (lf 1080989262411497516) (lf 4228210727) (lf 4228210727)) (node (lf 135804653068487) (lf 1080989263216902244) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566565) (lf 8560081960708442816524) (lf 8389566565) (lf 8389566565))) (node (node (lf 7453250302387237781643) (lf 1035927978913873974) (lf 999920069864292384) (lf 7453250302387237781643)) (node (lf 16711622825) (lf 7822338321638029361206) (lf 16711622825) (lf 16711622825)) (node (lf 6376087631) (lf 1130507970007253012) (lf 6376087631) (lf 6376087631)) (node (lf 1148555360443678910) (lf 6789140487533087719438) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 819738705199775878) (lf 112159246745676) (lf 8560289146082511536176) (lf 819738705199775878)) (node (lf 15638012103) (lf 136354743648356) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 1022431475628900388) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260721) (lf 738671705165398036) (lf 3260721) (lf 3260721))) (node (node (lf 2885984291) (lf 1117012563281772634) (lf 2885984291) (lf 2885984291)) (node (lf 14027432137) (lf 1144034160575987790) (lf 14027432137) (lf 14027432137)) (node (lf 16175177933) (lf 1044959922079203408) (lf 16175177933) (lf 16175177933)) (node (lf 3195229) (lf 6125057705276382412822) (lf 3195229) (lf 3195229)))) (node (node (node (lf 319495) (lf 117656670355500) (lf 891802890870751264) (lf 319495)) (node (lf 12282388643) (lf 16643981364) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 1022398488668962828) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523800631) (lf 666610812324053006) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 1089614) (lf 7231952429390097743908) (lf 1187857)) (node (lf 13356277955) (lf 9371972910223507357750) (lf 13356277955) (lf 13356277955)) (node (lf 122060556402896) (lf 1130504671606538262) (lf 122060556402896) (lf 122060556402896)) (node (lf 3547567) (lf 7674638246268285353998) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 136348368306254) (lf 8560280143281303289912) (lf 10268893333)) (node (lf 14698504387) (lf 112158508171340) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388457) (lf 1022435873809694758) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 8117306064141126238228) (lf 3350935) (lf 3350935))) (node (node (lf 1026913085091496068) (lf 1144039658738401380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698569923) (lf 8855419056655101018196) (lf 14698569923) (lf 14698569923)) (node (lf 17114718439) (lf 6789041407241773760524) (lf 17114718439) (lf 17114718439)) (node (lf 3506535) (lf 7010591492808599076886) (lf 3506535) (lf 3506535)))) (node (node (node (lf 598041) (lf 1089588) (lf 999895880608120864) (lf 598041)) (node (lf 34638307581975) (lf 116556554731572) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 1022399588314824718) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121032793) (lf 7010438366023221690382) (lf 8121032793) (lf 8121032793))) (node (node (lf 14027202705) (lf 16107217008) (lf 6789194543922755797030) (lf 14027202705)) (node (lf 8412670170696942895236) (lf 14227767374) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598382910851810972958756) (lf 1022418280818081818) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277077) (lf 8560145012202737745934) (lf 3277077) (lf 3277077))) (node (node (lf 1269901) (lf 1080980467862077524) (lf 8560262135479863541828) (lf 1269901)) (node (lf 100344827885064449117683724) (lf 9150566957436944203852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909387) (lf 1130525564072607792) (lf 909387) (lf 909387)) (node (lf 3408207) (lf 8117423157731438084116) (lf 3408207) (lf 3408207))) (node (node (lf 2751782949) (lf 139646433460229) (lf 2751782949) (lf 2751782949)) (node (lf 119311307530389) (lf 1144030862041382996) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587504) (lf 6789077436038792790028) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3424627) (lf 8191237156723686408214) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 7010501423015074758682) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 981896874993221676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 103367511432038939215151174) (lf 9150621008329054142554) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 6125057699778824273932) (lf 2056419) (lf 2056419))) (node (node (lf 1006739467) (lf 12214902838) (lf 999906875724562464) (lf 1006739467)) (node (lf 31339772813353) (lf 112162400469046) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810651) (lf 1022438071222370318) (lf 1810651) (lf 1810651)) (node (lf 1007707) (lf 747675606019473422) (lf 1007707) (lf 1007707))) (node (node (lf 83418980840614172431630340) (lf 963882479503720524) (lf 7674728336952530599984) (lf 83418980840614172431630340)) (node (lf 5436416071) (lf 131955757547606) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 138003473989664) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375405) (lf 6789077440436839301140) (lf 3375405) (lf 3375405))) (node (node (lf 4228079631) (lf 117656066375685) (lf 4228079631) (lf 4228079631)) (node (lf 100949364644900102929465414) (lf 1144030862041055310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 1022435875822960708) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 8559982887014198624278) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 8925904940) (lf 8191210137324945391642) (lf 1089541)) (node (lf 11142328850567661928462) (lf 1144050653250650156) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8191327264458147414166) (lf 1144039658134405220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 8117396131735627300876) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000834017446539126980612) (lf 1116992772206690358) (lf 6789149506826970382372) (lf 81000834017446539126980612)) (node (lf 516151) (lf 1144014369366589494) (lf 516151) (lf 516151)) (node (lf 8523604055) (lf 1022435872601735188) (lf 8523604055) (lf 8523604055)) (node (lf 8523849841) (lf 7969732108252646506510) (lf 8523849841) (lf 8523849841))) (node (node (lf 963870385950048390) (lf 116553870327813) (lf 8560145035292481929272) (lf 963870385950048390)) (node (lf 14564335817) (lf 136354877866086) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 1022439172210409508) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 855765297221861396) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 1144034161180262490) (lf 11476983971) (lf 11476983971)) (node (lf 16174948553) (lf 131949717749838) (lf 16174948553) (lf 16174948553)) (node (lf 7584211047) (lf 1130524467245318232) (lf 7584211047) (lf 7584211047)) (node (lf 3318163) (lf 8117306065240637866006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 126452897726508) (lf 999889283538255904) (lf 1368199)) (node (lf 29140480991253) (lf 1035940071326974004) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384921) (lf 1022407284762116108) (lf 14564384921) (lf 14564384921)) (node (lf 17114800375) (lf 7010429358823966933006) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957263) (lf 14228185172) (lf 7231979450987862016036) (lf 5435957263)) (node (lf 14161600707) (lf 9372062982216054931510) (lf 14161600707) (lf 14161600707)) (node (lf 14765719760) (lf 1022431474689376278) (lf 14765719760) (lf 14765719760)) (node (lf 3260681) (lf 7010591488410552565774) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 9060712526) (lf 8191246185913173721150) (lf 14563877013)) (node (lf 51132458688581) (lf 8486457149184428113996) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 1044959919260631078) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 8117315071340380995604) (lf 3260741) (lf 3260741))) (node (node (lf 56628540153895) (lf 1117019160485757030) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132995624981) (lf 8486529211176512684116) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584161841) (lf 7674485122781442850828) (lf 7584161841) (lf 7584161841)) (node (lf 3342697) (lf 8191183113528157863958) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1187975) (lf 116557158711348) (lf 891813885987192864) (lf 1187975)) (node (lf 93696104730988573316399126) (lf 1080983764853276724) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066907) (lf 124804099473422) (lf 122610245066907) (lf 122610245066907)) (node (lf 113643491687329514818043960) (lf 7969669057857863204878) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1812111379) (lf 16644087928) (lf 7010591501604692099110) (lf 1812111379)) (node (lf 47834058006599) (lf 15435874382) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644037) (lf 1022431474957811738) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211543) (lf 8191237152325639897102) (lf 3211543) (lf 3211543))) (node (node (lf 1810581) (lf 116556554731525) (lf 8117540278809540624454) (lf 1810581)) (node (lf 114912724082829) (lf 9150611993433217990732) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 1022424879901212728) (lf 614443) (lf 614443)) (node (lf 3539279) (lf 7674737328758622568468) (lf 3539279) (lf 3539279))) (node (node (lf 3288670245) (lf 8321925164) (lf 3288670245) (lf 3288670245)) (node (lf 134705007239381) (lf 9371927891819419615318) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085497268139327664) (lf 7674521151578461880332) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 3252619) (lf 8117504223624242528278) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 7010555466210603302938) (lf 1597573)) (node (lf 24741897609229) (lf 8322138156) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110882003) (lf 9372026973210245202010) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 7969732107153134878732) (lf 1859763) (lf 1859763))) (node (node (lf 9597722763) (lf 100060793061381) (lf 990900775847247904) (lf 9597722763)) (node (lf 94300641405253634983526424) (lf 119858981978166) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832804045) (lf 1022399588717477908) (lf 14832804045) (lf 14832804045)) (node (lf 8389501021) (lf 882783596853854222) (lf 8389501021) (lf 8389501021))) (node (node (lf 14295441557) (lf 1026932874287022156) (lf 7674737344151785357360) (lf 14295441557)) (node (lf 5973286981) (lf 125358956118106) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 1022408385884373028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 8117243013746342936596) (lf 3522861) (lf 3522861))) (node (node (lf 6375530511) (lf 1144031962157006934) (lf 6375530511) (lf 6375530511)) (node (lf 1712209) (lf 1117010363385823310) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 1022431477910601798) (lf 7584194605) (lf 7584194605)) (node (lf 3293529) (lf 855766396733489174) (lf 3293529) (lf 3293529)))) (node (node (node (lf 565253) (lf 112159112134700) (lf 8560262112390119358490) (lf 565253)) (node (lf 7583703085) (lf 13690830900) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 9372063008604333998182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 8117459182130410602508) (lf 16443547861) (lf 16443547861))) (node (node (lf 13758505101) (lf 1144014369366392837) (lf 8117315080136474017828) (lf 13758505101)) (node (lf 17114325175) (lf 963870384137617462) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1022401787874983958) (lf 17114587351) (lf 17114587351)) (node (lf 211114689265776) (lf 6789149494732342476814) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 3825410071) (lf 119852807864325) (lf 8117450199120411656248) (lf 3825410071)) (node (lf 5302231115) (lf 16107143280) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404901) (lf 1022418281623388198) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408183) (lf 972858889278324756) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 1080989263955099748) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 139646433460302) (lf 5839167571) (lf 5839167571)) (node (lf 8523735143) (lf 1022439175968505948) (lf 8523735143) (lf 8523735143)) (node (lf 3424613) (lf 7305658333195195957270) (lf 3424613) (lf 3424613)))) (node (node (node (lf 139269) (lf 136348502523948) (lf 891803990382395424) (lf 139269)) (node (lf 11363716797751741530148) (lf 116553870327860) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564368537) (lf 1022425976460066828) (lf 14564368537) (lf 14564368537)) (node (lf 17114783975) (lf 8191020979543525720078) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 14630821978) (lf 8117423166527531106340) (lf 3288604689)) (node (lf 55531042054213) (lf 117661435084876) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 999881587292880918) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 8191183109130111352846) (lf 3195149) (lf 3195149))) (node (node (lf 6107127827) (lf 963886877550231636) (lf 8560262132181328658494) (lf 6107127827)) (node (lf 44535388872717) (lf 9371900864724097204300) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1130512369932877872) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227975) (lf 8560081965106489327636) (lf 3227975) (lf 3227975))) (node (node (lf 127005875314855) (lf 1144040758250029158) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995510293) (lf 8855473099850629562452) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 666609712812425228) (lf 132507192074449) (lf 132507192074449)) (node (lf 3457387) (lf 7674701301061115166742) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1187973) (lf 119852807651333) (lf 999900278654697504) (lf 1187973)) (node (lf 135802102669463) (lf 1035953265466703924) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 1130494775464869902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 693632410088325134) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 1015815) (lf 7305766428382346068006) (lf 10403094675)) (node (lf 56630151012419) (lf 17046683726) (lf 56630151012419) (lf 56630151012419)) (node (lf 9003074085041039229124) (lf 1044959918455324698) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 8191246159524894654478) (lf 3211553) (lf 3211553))) (node (node (lf 2214813711) (lf 1144030862511161428) (lf 8560289163674697580624) (lf 2214813711)) (node (lf 121509793800333) (lf 1035940072803582028) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 1130517868027969592) (lf 2056429) (lf 2056429)) (node (lf 3342673) (lf 8560262109091584475156) (lf 3342673) (lf 3342673))) (node (node (lf 7046832169) (lf 1144014369366392876) (lf 7046832169) (lf 7046832169)) (node (lf 134704738771093) (lf 8855473100950141190230) (lf 134704738771093) (lf 134704738771093)) (node (lf 811091) (lf 7674539165976971395084) (lf 811091) (lf 811091)) (node (lf 3449251) (lf 8560289131788860375062) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 882790193923620890) (lf 90119)) (node (lf 15637749927) (lf 14630469676) (lf 15637749927) (lf 15637749927)) (node (lf 9002984002601856041108) (lf 1144031961553010774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007267) (lf 828739301008474124) (lf 2007267) (lf 2007267))) (node (node (lf 1384593) (lf 131950321729588) (lf 990896377800671264) (lf 1384593)) (node (lf 7010591510958326464662) (lf 1080990361923141684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 855762001170251790) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521802424) (lf 7231817309306648477710) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 17046757502) (lf 7231952435987167510576) (lf 14161207443)) (node (lf 963880284776317062) (lf 131955623329876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 124806918242336) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8560262105793049591822) (lf 3195173) (lf 3195173))) (node (node (lf 6375612439) (lf 1026938371710943318) (lf 6375612439) (lf 6375612439)) (node (lf 8707854107422429315212) (lf 9372062994310682837068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 1044959920468590648) (lf 1958091) (lf 1958091)) (node (lf 3490133) (lf 6789095455934860443670) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 9060122629) (lf 7305739400187512029210) (lf 1204363)) (node (lf 4228259879) (lf 1080983764853276716) (lf 4228259879) (lf 4228259879)) (node (lf 119311441649815) (lf 9150621013826612281444) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 7674638245168773726220) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624270987) (lf 981884780365135877) (lf 999913472794427424) (lf 13624270987)) (node (lf 16711622839) (lf 12214829110) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 1022413882368851988) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204310257855) (lf 999877188910317582) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517546404981246148614) (lf 1117004866700378188) (lf 8191327243009885143088) (lf 84023517546404981246148614)) (node (lf 13490512069) (lf 139652607492186) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 1022424878559035428) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522863) (lf 7305604288900155785236) (lf 3522863) (lf 3522863))) (node (node (lf 158331889188880) (lf 1080983764853276677) (lf 158331889188880) (lf 158331889188880)) (node (lf 101553901283135817486237712) (lf 1080983764853276750) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389500973) (lf 1022435876628267088) (lf 8389500973) (lf 8389500973)) (node (lf 3473755) (lf 990874387567869974) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 116557158711340) (lf 828752495148040224) (lf 1105927)) (node (lf 1466419) (lf 15301640244) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 124808529403984) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147447) (lf 8560289126291302236172) (lf 8121147447) (lf 8121147447))) (node (node (lf 79174434898054) (lf 13690830855) (lf 8117360116132747804708) (lf 79174434898054)) (node (lf 1515697) (lf 981884782647132214) (lf 1515697) (lf 1515697)) (node (lf 14967054545) (lf 1022413882503069718) (lf 14967054545) (lf 14967054545)) (node (lf 3293443) (lf 6789194530728616263694) (lf 3293443) (lf 3293443))) (node (node (lf 3825475609) (lf 131948912164869) (lf 8191291218610912624696) (lf 3825475609)) (node (lf 13758980291) (lf 954875276826361932) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915977) (lf 1130512369261789222) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227961) (lf 7010501419716539875348) (lf 3227961) (lf 3227961))) (node (node (lf 125905424130211) (lf 125353386279012) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698602707) (lf 9371909876321398472788) (lf 14698602707) (lf 14698602707)) (node (lf 909391) (lf 639588115048153100) (lf 909391) (lf 909391)) (node (lf 3408231) (lf 8117360108436166410262) (lf 3408231) (lf 3408231)))) (node (node (node (lf 335889) (lf 139646432804871) (lf 936845484885409824) (lf 335889)) (node (lf 34638441930791) (lf 1026937269984591924) (lf 34638441930791) (lf 34638441930791)) (node (lf 9150562459341049888920) (lf 1044959917515800588) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16577650871) (lf 6124994650483552600078) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940559) (lf 15436128358) (lf 8117504231320823922724) (lf 14026940559)) (node (lf 125908377247941) (lf 136353133035596) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1022407285701640218) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 7969849201842958352398) (lf 3178773) (lf 3178773))) (node (node (lf 10403094669) (lf 1035944471588290644) (lf 8191291225207982391364) (lf 10403094669)) (node (lf 59929625468941) (lf 8412697194487219961932) (lf 59929625468941) (lf 59929625468941)) (node (lf 892971) (lf 1130524464560963632) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 8560117993903508357140) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981128999046) (lf 136347764326407) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102762974726248130400518164) (lf 9372026969911710318676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057660081) (lf 8191020978444014092300) (lf 132507057660081) (lf 132507057660081)) (node (lf 3482023) (lf 7305793441184017317910) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 990876586591125530) (lf 548875)) (node (lf 12416589993) (lf 16643981356) (lf 12416589993) (lf 12416589993)) (node (lf 48934106488855) (lf 1026940570130219098) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 972854491231813644) (lf 2023651) (lf 2023651))) (node (node (lf 1646761) (lf 139646432870405) (lf 936856480001851424) (lf 1646761)) (node (lf 9076653869361651826838) (lf 1144046255204073524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287667276) (lf 1022431474152505358) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 2056315) (lf 8117261024846317568014) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 954875276826345479) (lf 8191183127821809025072) (lf 1220629)) (node (lf 1035945575395639430) (lf 119861129461846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563297027211302) (lf 124808529051680) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 5682272796012252938260) (lf 3162407) (lf 3162407))) (node (node (lf 1812127759) (lf 1080981567239487574) (lf 1812127759) (lf 1812127759)) (node (lf 61029271347279) (lf 1080980466318344270) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056395) (lf 1044959920871243838) (lf 2056395) (lf 2056395)) (node (lf 3473751) (lf 7674539171474529533974) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597587) (lf 116557292929029) (lf 8191183115727181119514) (lf 1597587)) (node (lf 4228177935) (lf 1080990361923141676) (lf 4228177935) (lf 4228177935)) (node (lf 122609976533143) (lf 9372026978707803340900) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 7231952416195958210572) (lf 8389566549) (lf 8389566549))) (node (node (lf 1155085) (lf 1080963973643681797) (lf 1044956066809085984) (lf 1155085)) (node (lf 16711622809) (lf 918834387863830582) (lf 16711622809) (lf 16711622809)) (node (lf 8523604059) (lf 1022424877485293588) (lf 8523604059) (lf 8523604059)) (node (lf 1148555360443547838) (lf 7010501416418004992014) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 963853893275631750) (lf 1144026463994478597) (lf 7231979461982978293816) (lf 963853893275631750)) (node (lf 14027399365) (lf 15301836900) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 936838890701586468) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 747678904554356756) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 119855089664005) (lf 11208532131) (lf 11208532131)) (node (lf 16174948557) (lf 1035953265466703950) (lf 16174948557) (lf 16174948557)) (node (lf 15906676941) (lf 1130531063778312272) (lf 15906676941) (lf 15906676941)) (node (lf 3244381) (lf 6789140491931134230550) (lf 3244381) (lf 3244381)))) (node (node (node (lf 581639) (lf 117656804573228) (lf 936838887815544864) (lf 581639)) (node (lf 12282388627) (lf 1015860) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764505) (lf 1022399588180606988) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986798679) (lf 6051198666989325418510) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973581) (lf 1105998) (lf 7305739405685070168100) (lf 1140973581)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 14899970264) (lf 1130507970141470742) (lf 14899970264) (lf 14899970264)) (node (lf 3383707) (lf 8117360104038119899150) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 136348502523982) (lf 8560289150480558047288) (lf 12416393367)) (node (lf 14698504331) (lf 1144026463994495052) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899593) (lf 1022438072832983078) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 6789149498030877360148) (lf 3547567) (lf 3547567))) (node (node (lf 125355399856260) (lf 1080990363332509798) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569875) (lf 9150566961834990714964) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 7010402336126691033100) (lf 1974385) (lf 1974385)) (node (lf 3228009) (lf 7674674279463350894614) (lf 3228009) (lf 3228009)))) (node (node (node (lf 598057) (lf 112159112134708) (lf 1044931877552914464) (lf 598057)) (node (lf 93696104730989123407855654) (lf 1144030862041055284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 1130485979371716622) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121032761) (lf 7231799294908138962958) (lf 8121032761) (lf 8121032761))) (node (node (lf 936845489248256140) (lf 16107044871) (lf 8117360117232259432486) (lf 936845489248256140)) (node (lf 8412670172895966150788) (lf 14362001486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 1022421579353014298) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 7305793436785970806798) (lf 3293461) (lf 3293461))) (node (node (lf 14832328845) (lf 1117009264746889300) (lf 8560280149878373056580) (lf 14832328845)) (node (lf 100344827939109294114947084) (lf 981896877275037772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 1044959919931719728) (lf 909355) (lf 909355)) (node (lf 3440975) (lf 8560145015501272629268) (lf 3440975) (lf 3440975))) (node (node (lf 3288670247) (lf 139646903238780) (lf 3288670247) (lf 3288670247)) (node (lf 121510330785989) (lf 8855419057754612645974) (lf 121510330785989) (lf 121510330785989)) (node (lf 8892402629997261095088) (lf 7010438364923710062604) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3473779) (lf 7674737329858134196246) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 7305649328194964455450) (lf 1138821)) (node (lf 1400875) (lf 1035940071326973996) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 1035947769384976474) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 7010501415318493364236) (lf 2056403) (lf 2056403))) (node (node (lf 1812045835) (lf 12214919222) (lf 1044942872669356064) (lf 1812045835)) (node (lf 66524279136309) (lf 12214452278) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733455565) (lf 1022439170734014478) (lf 121510733455565) (lf 121510733455565)) (node (lf 2089211) (lf 792711602964267022) (lf 2089211) (lf 2089211))) (node (node (lf 10182981059645083369476) (lf 981896877879017548) (lf 8117450194722365145136) (lf 10182981059645083369476)) (node (lf 5973286983) (lf 136353804124246) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 124809468690464) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391789) (lf 7010438369321756573716) (lf 3391789) (lf 3391789))) (node (node (lf 6375563279) (lf 117656670666838) (lf 6375563279) (lf 6375563279)) (node (lf 100949364644900102929465358) (lf 981902372551442510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194661) (lf 1022438074846249028) (lf 7584194661) (lf 7584194661)) (node (lf 3211609) (lf 747680004065984534) (lf 3211609) (lf 3211609)))) (node (node (node (lf 106501) (lf 100059182366725) (lf 8560145018799807512602) (lf 106501)) (node (lf 11142328850567259275278) (lf 139646433460268) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 9076798002144061571222) (lf 1080990362728530022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 8191183108030599725068) (lf 7852433461) (lf 7852433461))) (node (node (lf 9887797121270128132100) (lf 100063880069125) (lf 7010510435711887654948) (lf 9887797121270128132100)) (node (lf 8523341879) (lf 954863184882860086) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 1022438071625023508) (lf 8523604047) (lf 8523604047)) (node (lf 8523817073) (lf 8117306060842591354894) (lf 8523817073) (lf 8523817073))) (node (node (lf 1253401) (lf 116557292929102) (lf 7305793459875714990136) (lf 1253401)) (node (lf 15638077641) (lf 15436054630) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 1044959919126413348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473717) (lf 882786895388737556) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 1035953267547095140) (lf 12013854883) (lf 12013854883)) (node (lf 16174948497) (lf 1144046255204073550) (lf 16174948497) (lf 16174948497)) (node (lf 8523751535) (lf 1022439175700070488) (lf 8523751535) (lf 8523751535)) (node (lf 3514795) (lf 8191093041535610290198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 131950321729580) (lf 828753594659684384) (lf 1630343)) (node (lf 31339638464533) (lf 1117004865827602484) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 1022413881831981068) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 7305577264003856629774) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 14362001413) (lf 7305766427282834440228) (lf 2214731789)) (node (lf 8338874188302428700867) (lf 1144014369366966326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1022435872735952918) (lf 1859683) (lf 1859683)) (node (lf 3293449) (lf 7305739393590442262542) (lf 3293449) (lf 3293449))) (node (node (lf 14564139161) (lf 139646433083397) (lf 8191291221909447508030) (lf 14564139161)) (node (lf 42336231399437) (lf 8855392030659290234956) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 1022418282294476848) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293509) (lf 7674638249566820237332) (lf 3293509) (lf 3293509))) (node (node (lf 6912663591) (lf 126452763689062) (lf 6912663591) (lf 6912663591)) (node (lf 51133264076869) (lf 8855464092651374805076) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129454063665) (lf 7969633027961332547596) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359083) (lf 8560117995003019984918) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1253511) (lf 116553870114823) (lf 936849882931986464) (lf 1253511)) (node (lf 101717107957911) (lf 1117012562409111604) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 137998239006734) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456473) (lf 8117243010447808053262) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422724115) (lf 16644104312) (lf 7674674288259443916838) (lf 3422724115)) (node (lf 56630151028807) (lf 16107044942) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644005) (lf 1022435873004388378) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490079) (lf 8560172033800502018062) (lf 3490079) (lf 3490079))) (node (node (lf 1810573) (lf 116556554731527) (lf 8191345269503022563398) (lf 1810573)) (node (lf 121510062301381) (lf 9371972922318135263308) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 1022425979412856888) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211601) (lf 8117459186528457113620) (lf 3211601) (lf 3211601))) (node (node (lf 3825541157) (lf 139646432870444) (lf 3825541157) (lf 3825541157)) (node (lf 121510599237781) (lf 8486529212276024311894) (lf 121510599237781) (lf 121510599237781)) (node (lf 958547) (lf 8117243009348296425484) (lf 958547) (lf 958547)) (node (lf 3375481) (lf 8191291199919214952470) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 3211649) (lf 7674638252865355120666) (lf 1138823)) (node (lf 26941055082509) (lf 139646433083436) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748119) (lf 1117012562677792858) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 8191093036038052151308) (lf 1728691) (lf 1728691))) (node (node (lf 10403029131) (lf 100064618463286) (lf 999907975236206624) (lf 10403029131)) (node (lf 11511308765289750265880) (lf 125356540198966) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810645) (lf 1022401787740766228) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347548) (lf 891790796242812942) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 954846693886673028) (lf 1035940073407561804) (lf 8191246178216592326704) (lf 954846693886673028)) (node (lf 7047028805) (lf 126458467762266) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1022413883442593828) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 8191029990041315360788) (lf 3359023) (lf 3359023))) (node (node (lf 6375858199) (lf 1026940568519524357) (lf 6375858199) (lf 6375858199)) (node (lf 44535523156041) (lf 117656066375758) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501029) (lf 1022435875957178438) (lf 8389501029) (lf 8389501029)) (node (lf 3342681) (lf 882787994900365334) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1155205) (lf 112159246352428) (lf 8191345245313766752282) (lf 1155205)) (node (lf 11216124826914660876304) (lf 639028) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777753) (lf 1144040757646032998) (lf 1777753) (lf 1777753)) (node (lf 136355885383892) (lf 8191246158425383026700) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 918813498284261508) (lf 1144014369836744758) (lf 8560036937906308562980) (lf 918813498284261508)) (node (lf 17047216310) (lf 9371909859828724056118) (lf 17047216310) (lf 17047216310)) (node (lf 140202699612375) (lf 124804636344342) (lf 140202699612375) (lf 140202699612375)) (node (lf 211114689233008) (lf 7010510423617259749390) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 5972893719) (lf 119855827861582) (lf 8191237175415384080440) (lf 5972893719)) (node (lf 6107537483) (lf 139654083887216) (lf 6107537483) (lf 6107537483)) (node (lf 136904835916005) (lf 1022421580158320678) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424567) (lf 990873288056242196) (lf 3424567) (lf 3424567))) (node (node (lf 88253503491431971867082756) (lf 1117018060839911524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107603027) (lf 8043744303011894837332) (lf 6107603027) (lf 6107603027)) (node (lf 7449927759) (lf 1130525567025397852) (lf 7449927759) (lf 7449927759)) (node (lf 3457381) (lf 8191102048734865047574) (lf 3457381) (lf 3457381)))) (node (node (node (lf 204805) (lf 8926494764) (lf 936839987327189024) (lf 204805)) (node (lf 93091568007182266614972436) (lf 126450682937396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136903762026697) (lf 1022431474018287628) (lf 136903762026697) (lf 136903762026697)) (node (lf 17114783959) (lf 8559955861018387841038) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436088337) (lf 14630838362) (lf 8560145024297365651492) (lf 5436088337)) (node (lf 55531042086981) (lf 119860458373196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 1130525562327777302) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 8560117990604973473806) (lf 3244301) (lf 3244301))) (node (node (lf 6107127819) (lf 981901273039798277) (lf 7674737355146901635140) (lf 6107127819)) (node (lf 59929625501773) (lf 8043744298613848326220) (lf 59929625501773) (lf 59929625501773)) (node (lf 9150666052579047833768) (lf 1022431476434206768) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260743) (lf 7010591491709087449108) (lf 3260743) (lf 3260743))) (node (node (lf 127005875298467) (lf 131950321827952) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632900) (lf 9150621005030519259220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 6051198665889813790732) (lf 132507192074417) (lf 132507192074417)) (node (lf 3506539) (lf 7969849206241004863510) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1253509) (lf 119855693643828) (lf 882809985133166624) (lf 1253509)) (node (lf 105015642841255) (lf 1080989262411497524) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 1022413881966198798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641107641) (lf 6125012664882062114830) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 1106044) (lf 7674701309857208188966) (lf 12013707411)) (node (lf 56630687948871) (lf 117661971955796) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 124805575901216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 8560181040999756775438) (lf 3244321) (lf 3244321))) (node (node (lf 4228128795) (lf 1144030862645379156) (lf 8560280160873489334360) (lf 4228128795)) (node (lf 8707854109071898132676) (lf 9150666036628746534988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 1022435875017654328) (lf 1941707) (lf 1941707)) (node (lf 3375445) (lf 8560280123490093989908) (lf 3375445) (lf 3375445))) (node (node (lf 7046897705) (lf 13690830892) (lf 7046897705) (lf 7046897705)) (node (lf 134704470204565) (lf 1035945570361720918) (lf 134704470204565) (lf 134704470204565)) (node (lf 679987) (lf 8117261023746805940236) (lf 679987) (lf 679987)) (node (lf 3473785) (lf 747682203089240090) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 891797393312579610) (lf 155655)) (node (lf 11879653541) (lf 15301640236) (lf 11879653541) (lf 11879653541)) (node (lf 9003002017000365523092) (lf 8486529214475047567450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007251) (lf 855760899175350284) (lf 2007251) (lf 2007251))) (node (node (lf 1646737) (lf 136348368306228) (lf 999903577189629984) (lf 1646737)) (node (lf 9076653869361651925158) (lf 1117019159478976564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 1022424877082640398) (lf 68725718605901) (lf 68725718605901)) (node (lf 9187586568371679461560) (lf 7305604285601620901902) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013756563) (lf 112155421147141) (lf 7305739412282139934768) (lf 12013756563)) (node (lf 1035937878814244998) (lf 136353669906516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273252903) (lf 124807320944672) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 8191345238716696985614) (lf 3227941) (lf 3227941))) (node (node (lf 4228128783) (lf 1026938371845161046) (lf 4228128783) (lf 4228128783)) (node (lf 8707854109071898083468) (lf 1144026463994871884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 1022424880303865918) (lf 1958059) (lf 1958059)) (node (lf 3359063) (lf 7010456384819777716246) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 100064618266629) (lf 7674674281662374150170) (lf 1335435)) (node (lf 3288653839) (lf 119855089664044) (lf 3288653839) (lf 3288653839)) (node (lf 122609976631495) (lf 1035953266943115364) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 8117360102938608271372) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476885643) (lf 981884783385329718) (lf 1044949469739221024) (lf 11476885643)) (node (lf 136901614297257) (lf 139650191573046) (lf 136901614297257) (lf 136901614297257)) (node (lf 6376087639) (lf 1022418280415428628) (lf 6376087639) (lf 6376087639)) (node (lf 140203773386943) (lf 1044913185855111182) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118209782161559) (lf 1117004866834595916) (lf 8191345257408394657840) (lf 118209782161559)) (node (lf 14027399367) (lf 126459138850916) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243881) (lf 1022425978070679588) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178801) (lf 7674539170375017906196) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 1080983766262743130) (lf 1335331) (lf 1335331)) (node (lf 12396716465226540187664) (lf 1117012562409111630) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7315497005) (lf 1022438075651555408) (lf 7315497005) (lf 7315497005)) (node (lf 3490139) (lf 999881586956828694) (lf 3490139) (lf 3490139)))) (node (node (node (lf 122887) (lf 116557292929068) (lf 855774093314916384) (lf 122887)) (node (lf 3691421747) (lf 15435874356) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601361141784) (lf 138003474047068) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8523800679) (lf 5534689832924518449166) (lf 8523800679) (lf 8523800679))) (node (node (lf 9664848006) (lf 13691314252) (lf 8560081973902582349860) (lf 9664848006)) (node (lf 12752191664) (lf 9371927874227233570870) (lf 12752191664) (lf 12752191664)) (node (lf 14832836817) (lf 1130500273559961622) (lf 14832836817) (lf 14832836817)) (node (lf 3416479) (lf 7010555459613533536270) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 131950321729614) (lf 8117540271112959230008) (lf 5972959257)) (node (lf 14698520779) (lf 981896874993238092) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803301) (lf 1022431475763118118) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277113) (lf 7231862348601457147924) (lf 3277113) (lf 3277113))) (node (node (lf 92370051022980) (lf 1144039658134208517) (lf 92370051022980) (lf 92370051022980)) (node (lf 14430134467) (lf 8412697198885266473044) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 6051171644292049518604) (lf 16175194343) (lf 16175194343)) (node (lf 3424615) (lf 8191147084731138834454) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598033) (lf 139647037456428) (lf 972874282441244704) (lf 598033)) (node (lf 34638441930775) (lf 1035944469373550644) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1022398488803180558) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 6493929531958414721038) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 15436144742) (lf 8191291207615796346916) (lf 11879456909)) (node (lf 7822338331541218279556) (lf 13691224140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280644) (lf 1022408385213284378) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 8117423154432903200782) (lf 3195157) (lf 3195157))) (node (node (lf 1269909) (lf 1080980466318344197) (lf 8560226106682844512324) (lf 1269909)) (node (lf 100344827939109294114947140) (lf 8486484170782192386124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909411) (lf 999895880944042032) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 7231979442191768993812) (lf 3490125) (lf 3490125))) (node (node (lf 1035927981061849222) (lf 136348502556792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510599237843) (lf 1117009264142909524) (lf 121510599237843) (lf 121510599237843)) (node (lf 132506789224625) (lf 675616912067182604) (lf 132506789224625) (lf 132506789224625)) (node (lf 3359091) (lf 7674728322658879438870) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 999883785980084250) (lf 286739)) (node (lf 15637815465) (lf 1015852) (lf 15637815465) (lf 15637815465)) (node (lf 52232641470487) (lf 9371972930014716657754) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023635) (lf 990868890009731084) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793767374980) (lf 139646903238708) (lf 972885277557686304) (lf 7379454317793767374980)) (node (lf 9076653868811560468630) (lf 1144050653250650164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1022435872199081998) (lf 14832853205) (lf 14832853205)) (node (lf 1024123) (lf 8191048001141289992206) (lf 1024123) (lf 1024123))) (node (node (lf 10182836929063844724740) (lf 954875280248963148) (lf 8560118009296671146032) (lf 10182836929063844724740)) (node (lf 1646665) (lf 125358687682646) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 124809065988128) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227943) (lf 675621310113693716) (lf 3227943) (lf 3227943))) (node (node (lf 4228079639) (lf 1080981567373705302) (lf 4228079639) (lf 4228079639)) (node (lf 52232238784527) (lf 1117009263874179150) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 1022425980218163268) (lf 1663147) (lf 1663147)) (node (lf 3490135) (lf 8117261029244364079126) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 131950455947269) (lf 7969849208440028119066) (lf 1597603)) (node (lf 11142328850567661961254) (lf 1144046255204073516) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 135804653068439) (lf 1117018060235931748) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566517) (lf 7674674273965792755724) (lf 8389566517) (lf 8389566517))) (node (node (lf 9887652990688889487364) (lf 1080963975053443126) (lf 1044957166320730144) (lf 9887652990688889487364)) (node (lf 1116994424628641944) (lf 9371864823832450269238) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 69825364418639) (lf 1022425976996937748) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555359906676926) (lf 7305649321597894688782) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7896026202252887867526) (lf 1144026464464650316) (lf 7969849224932702535736) (lf 7896026202252887867526)) (node (lf 14564270277) (lf 139653278580836) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 1022435873675477028) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 792714901499150356) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 119855089664007) (lf 11476967587) (lf 11476967587)) (node (lf 14027432081) (lf 125352647884878) (lf 14027432081) (lf 14027432081)) (node (lf 131957302001868) (lf 990910671921840216) (lf 131957302001868) (lf 131957302001868)) (node (lf 3277149) (lf 7010501420816051503126) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1171591) (lf 119855693643820) (lf 972867685371379744) (lf 1171591)) (node (lf 100067571941522) (lf 17046683700) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564384969) (lf 1022401787203895308) (lf 14564384969) (lf 14564384969)) (node (lf 7986798647) (lf 6493920524759159963662) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731791) (lf 14227767301) (lf 7674674287159932289060) (lf 2214731791)) (node (lf 14161584323) (lf 9372026953419035902006) (lf 14161584323) (lf 14161584323)) (node (lf 14899970256) (lf 1022424877619511318) (lf 14899970256) (lf 14899970256)) (node (lf 3211529) (lf 8191147080333092323342) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 8322138117) (lf 7969876249829001691198) (lf 14563877015)) (node (lf 981896882577490058) (lf 7896161338824648720460) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835899561) (lf 1022439172344627238) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 7010510426915794632724) (lf 3195205) (lf 3195205))) (node (node (lf 125355601207428) (lf 1080990363466727526) (lf 125355601207428) (lf 125355601207428)) (node (lf 8043744303020015894674) (lf 981901275321548884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 7231763265011608305676) (lf 62129856913489) (lf 62129856913489)) (node (lf 3260777) (lf 7969822184643240591382) (lf 3260777) (lf 3260777)))) (node (node (node (lf 79791760605869320014184452) (lf 5234917381) (lf 855785088431357984) (lf 79791760605869320014184452)) (node (lf 93696104730989123407855638) (lf 117656066375732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584816600607743361050) (lf 1022401787338113038) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8120901689) (lf 7305586271203111387150) (lf 8120901689) (lf 8120901689))) (node (node (lf 1204243) (lf 16107233392) (lf 8191147093527231856678) (lf 1204243)) (node (lf 8412670172896167501956) (lf 14630469710) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132933) (lf 1022424877887946778) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 7674728318260832927758) (lf 3326229) (lf 3326229))) (node (node (lf 1810587) (lf 1117009263874179079) (lf 8117504250012521594950) (lf 1810587)) (node (lf 100344827939107644646129676) (lf 8486529206778466173004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811083) (lf 1022421581366280248) (lf 811083) (lf 811083)) (node (lf 3457359) (lf 7305793440084505690132) (lf 3457359) (lf 3457359))) (node (node (lf 3825541159) (lf 139647037456508) (lf 3825541159) (lf 3825541159)) (node (lf 117112149942421) (lf 9150566962934502342742) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919390896) (lf 7231799293808627335180) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3506547) (lf 8117459187627968741398) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 7674584209669826576410) (lf 1204357)) (node (lf 368683) (lf 112158508154924) (lf 368683) (lf 368683)) (node (lf 103367511432038939215052822) (lf 9371981937213971415130) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056371) (lf 7231862344203410636812) (lf 2056371) (lf 2056371))) (node (node (lf 2885787659) (lf 918834388467810358) (lf 936857579513495584) (lf 2885787659)) (node (lf 66524279119897) (lf 116560447045686) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853205) (lf 1130525561790906382) (lf 14832853205) (lf 14832853205)) (node (lf 2056411) (lf 828740400520101902) (lf 2056411) (lf 2056411))) (node (node (lf 10182981059645284720644) (lf 981896878013235276) (lf 8191237171017337569328) (lf 10182981059645284720644)) (node (lf 7047028807) (lf 14362312790) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 138003608223776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440941) (lf 7674521155976508391444) (lf 3440941) (lf 3440941))) (node (node (lf 6375858203) (lf 117656804884566) (lf 6375858203) (lf 6375858203)) (node (lf 100949364644900102929432590) (lf 1026938369496236110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533805) (lf 1022439174357893188) (lf 8389533805) (lf 8389533805)) (node (lf 3227993) (lf 792716001010778134) (lf 3227993) (lf 3227993)))) (node (node (node (lf 172037) (lf 100064484048940) (lf 8191246166121964421146) (lf 172037)) (node (lf 1450033) (lf 12214255668) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 9372026979807314968678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 8560117989505461846028) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887797121270329483268) (lf 100064484622390) (lf 7231871364596804927524) (lf 9887797121270329483268)) (node (lf 8523341879) (lf 9371900852629469298742) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 1022439171136667668) (lf 14967070935) (lf 14967070935)) (node (lf 8389599345) (lf 8191093037137563779086) (lf 8389599345) (lf 8389599345))) (node (node (lf 1677910037) (lf 117653516173317) (lf 7674728341350577111096) (lf 1677910037)) (node (lf 15638143177) (lf 139653412798566) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487591464) (lf 1022413883576811558) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522869) (lf 891794094777696276) (lf 3522869) (lf 3522869))) (node (node (lf 8338730055520019054755) (lf 1035953267681312868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1080978823225868432) (lf 136347764326478) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584211023) (lf 1044959922616074328) (lf 7584211023) (lf 7584211023)) (node (lf 3375461) (lf 8560027923010472411158) (lf 3375461) (lf 3375461)))) (node (node (node (lf 335879) (lf 136347495268357) (lf 855775192826560544) (lf 335879)) (node (lf 64325255864341) (lf 112158508154932) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368585) (lf 1022418279878557708) (lf 14564368585) (lf 14564368585)) (node (lf 16712130775) (lf 7674512145478718750734) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 14362386518) (lf 7674701308757696561188) (lf 3288473613)) (node (lf 1613893) (lf 13690847308) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 990874388038123542) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 7674674275065304383502) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667668) (lf 139647037456462) (lf 8560226103384309628990) (lf 972878684850667668)) (node (lf 51132458688525) (lf 9150539935839179931724) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579048063144) (lf 1022424879364341808) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 8117360107336654782484) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120682653817520134) (lf 126452897906790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133264076821) (lf 9150611997831264501844) (lf 51133264076821) (lf 51133264076821)) (node (lf 7583965233) (lf 8117206980551277395980) (lf 7583965233) (lf 7583965233)) (node (lf 3391851) (lf 7231979443291280621590) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384583) (lf 117653515960325) (lf 972878680487821344) (lf 1384583)) (node (lf 105015777091735) (lf 119855089664052) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 1022407284896333838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775325369) (lf 8191029986742780477454) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570207763) (lf 1015813) (lf 7969822193439333613606) (lf 5570207763)) (node (lf 56630687899719) (lf 16643981390) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 1130524463084568602) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522847) (lf 7969885230639977381902) (lf 3522847) (lf 3522847))) (node (node (lf 120956615032972) (lf 116557293256788) (lf 8191345275000580702288) (lf 120956615032972)) (node (lf 114912724033677) (lf 8855473095452583051340) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 1130512370469748792) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 8117504222524730900500) (lf 3244369) (lf 3244369))) (node (node (lf 7046766629) (lf 12214255660) (lf 7046766629) (lf 7046766629)) (node (lf 134704738771141) (lf 1026938371106963542) (lf 134704738771141) (lf 134704738771141)) (node (lf 974947) (lf 8191029985643268849676) (lf 974947) (lf 974947)) (node (lf 3408249) (lf 8560226081394077073430) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 3244417) (lf 8191147086930162090010) (lf 1204359)) (node (lf 11068532859376786292772) (lf 1035944469373550636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122610110881991) (lf 9372063002007264231514) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 8117315066942334484492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476770955) (lf 954863182198259717) (lf 1044943972181000224) (lf 11476770955)) (node (lf 11511308765289616048152) (lf 126456051843126) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810637) (lf 124804502126612) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 936826793187606542) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1035940073541779532) (lf 8117504237917893689392) (lf 1237015)) (node (lf 5973352521) (lf 131956025983066) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 1022418281489170468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 693635708623208468) (lf 3408175) (lf 3408175))) (node (node (lf 6375858191) (lf 1026940570734198874) (lf 6375858191) (lf 6375858191)) (node (lf 62127843434573) (lf 1144031961552699470) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 1022438074980466758) (lf 7315693645) (lf 7315693645)) (node (lf 3359067) (lf 891795194289324054) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1220741) (lf 5234851845) (lf 8560289133987883630618) (lf 1220741)) (node (lf 16174686377) (lf 14227767348) (lf 16174686377) (lf 16174686377)) (node (lf 66526426882133) (lf 1117024657305698416) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 8560226075896518934540) (lf 8523817079) (lf 8523817079))) (node (node (lf 1171471) (lf 1144014369970962486) (lf 7231916400593078714404) (lf 1171471)) (node (lf 1564857) (lf 8486484158687564480566) (lf 1564857) (lf 1564857)) (node (lf 139652943790294) (lf 1022407285433204758) (lf 139652943790294) (lf 139652943790294)) (node (lf 211114555015280) (lf 7305658328797149446158) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 2214797333) (lf 125351037091845) (lf 8117459206319666413624) (lf 2214797333)) (node (lf 6107553867) (lf 16644014200) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 1130507971215212582) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473719) (lf 999880487445200916) (lf 3473719) (lf 3473719))) (node (node (lf 88255274378863047984037892) (lf 1117018060974129252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107619411) (lf 8855401042256591503444) (lf 6107619411) (lf 6107619411)) (node (lf 909415) (lf 1044959922884509788) (lf 909415) (lf 909415)) (node (lf 3506533) (lf 6789194535126662774806) (lf 3506533) (lf 3506533)))) (node (node (node (lf 335877) (lf 9060712492) (lf 972868784883023904) (lf 335877)) (node (lf 11363716796102272647188) (lf 131948912164916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762026649) (lf 1022435872064864268) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114783927) (lf 5682272792713718054926) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 15301640197) (lf 7674728330355460833316) (lf 5436219409)) (node (lf 97926090784102505085681668) (lf 125358016593996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 1044959918186889238) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 7231979438893234110478) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 981901276059746388) (lf 8117459212916736180292) (lf 14698111123)) (node (lf 51132727140365) (lf 8486466156383682871372) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052578913616040) (lf 1130517867491098672) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293511) (lf 7231952420594004721684) (lf 3293511) (lf 3293511))) (node (node (lf 819747502366670982) (lf 131950456045680) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 102762974726248130400632852) (lf 1035944470850093140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 6789068428839538032652) (lf 132507191877809) (lf 132507191877809)) (node (lf 3539307) (lf 8117423158830949711894) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1384581) (lf 125353251864628) (lf 891817184522125344) (lf 1384581)) (node (lf 105015642841239) (lf 1117018059967332404) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956382669815962) (lf 828740403405979662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 6493947546356924235790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161191059) (lf 17046683653) (lf 7969849215037097885734) (lf 14161191059)) (node (lf 98530627489893313900199942) (lf 119860995244116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8707908163813707907236) (lf 124805710135328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277089) (lf 8117504219226196017166) (lf 3277089) (lf 3277089))) (node (node (lf 6375612443) (lf 981902372551442437) (lf 8560289168072744091736) (lf 6375612443)) (node (lf 8117504253868195217548) (lf 1080976069077368908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 1022438074040942648) (lf 1941675) (lf 1941675)) (node (lf 3391829) (lf 693636808134836246) (lf 3391829) (lf 3391829))) (node (node (lf 11342766245) (lf 639020) (lf 11342766245) (lf 11342766245)) (node (lf 9003002018649834406084) (lf 1080981566635507798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111830139851395718072385586) (lf 738667307118886924) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3187075) (lf 792718200034033690) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 936833390257373210) (lf 548871)) (node (lf 12416524453) (lf 15435874348) (lf 12416524453) (lf 12416524453)) (node (lf 9003002018649834291348) (lf 8855464095949909688410) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007219) (lf 882782497342226444) (lf 2007219) (lf 2007219))) (node (node (lf 1384601) (lf 8321925125) (lf 1044939574134423584) (lf 1384601)) (node (lf 9076653869361651925142) (lf 126452159529012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556749) (lf 1022425976594284558) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121531562716496056) (lf 7674539167076483022862) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161240211) (lf 112159246368844) (lf 7674674293757002055728) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 14228095060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 124807723647008) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 8560280120191559106574) (lf 3309861) (lf 3309861))) (node (node (lf 6375612431) (lf 1035945571099918422) (lf 6375612431) (lf 6375612431)) (node (lf 52232238784583) (lf 963886874261880910) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859787) (lf 1022435875420307518) (lf 1859787) (lf 1859787)) (node (lf 3408215) (lf 7231817313704694988822) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 1089543) (lf 7969822186842263846938) (lf 1597579)) (node (lf 4228259855) (lf 1144034160575987756) (lf 4228259855) (lf 4228259855)) (node (lf 122609976631447) (lf 9371981942711529554020) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 8191147079233580695564) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624369291) (lf 1026920779524898870) (lf 990910671452045344) (lf 13624369291)) (node (lf 136901614297241) (lf 918834384776822838) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451407) (lf 1022421578950361108) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678942) (lf 6493992582353198022670) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118209782145171) (lf 112159112527948) (lf 8560280138883256778800) (lf 118209782145171)) (node (lf 14564270279) (lf 131956697071716) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 936838889090973732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211569) (lf 8191048004439824875540) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 1080983766396960858) (lf 2617548835) (lf 2617548835)) (node (lf 12396716465226405969936) (lf 119855089664078) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177957) (lf 1022439175163199568) (lf 16175177957) (lf 16175177957)) (node (lf 3539291) (lf 1044917583901622294) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 117653515894789) (lf 882795691481792544) (lf 188423)) (node (lf 3557187619) (lf 16107044916) (lf 3557187619) (lf 3557187619)) (node (lf 14564384981) (lf 1022395190134030348) (lf 14564384981) (lf 14564384981)) (node (lf 8523800663) (lf 5682263785514463297550) (lf 8523800663) (lf 8523800663))) (node (node (lf 9597698182) (lf 638981) (lf 7010591500505180471332) (lf 9597698182)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 122060556402896) (lf 1022418280549646358) (lf 122060556402896) (lf 122060556402896)) (node (lf 3514795) (lf 7305703364793423233038) (lf 3514795) (lf 3514795))) (node (node (lf 5973155865) (lf 131950455947342) (lf 8191327247407931654200) (lf 5973155865)) (node (lf 13758980235) (lf 1080976068271784012) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1130517866820010022) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309881) (lf 7305649324896429572116) (lf 3309881) (lf 3309881))) (node (node (lf 1026913085091496068) (lf 1144039658604183652) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14430134419) (lf 8486484175180238897236) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 6493893502061884063756) (lf 17114734831) (lf 17114734831)) (node (lf 3457383) (lf 8560081966206000955414) (lf 3457383) (lf 3457383)))) (node (node (node (lf 335897) (lf 100064484048948) (lf 990888681219162144) (lf 335897)) (node (lf 31339772698647) (lf 1117009263874179124) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 675618016075104270) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147449) (lf 6789077437138304417806) (lf 8121147449) (lf 8121147449))) (node (node (lf 14026940557) (lf 16107044869) (lf 8560280132286187012132) (lf 14026940557)) (node (lf 8412634141899923931268) (lf 139651667968076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1022413882771505178) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 8191210130727875624974) (lf 3227925) (lf 3227925))) (node (node (lf 14832328853) (lf 1080980467727859796) (lf 8117540277710028996676) (lf 14832328853)) (node (lf 100344237589254090412032012) (lf 8855419052257054507084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1007727) (lf 1022439173015715888) (lf 1007727) (lf 1007727)) (node (lf 3359055) (lf 7969849205141493235732) (lf 3359055) (lf 3359055))) (node (node (lf 1384489) (lf 1144050653854679160) (lf 1384489) (lf 1384489)) (node (lf 119311307530437) (lf 9372062998708729348180) (lf 119311307530437) (lf 119311307530437)) (node (lf 1085498367919587536) (lf 6051207673089068548108) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3391859) (lf 8117450180428713984022) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 1044919782924877850) (lf 548883)) (node (lf 15637881001) (lf 17046683692) (lf 15637881001) (lf 15637881001)) (node (lf 52232641372183) (lf 8855473103149164445786) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 999876089398689804) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 139646432870407) (lf 990899676335603744) (lf 1138699)) (node (lf 1515577) (lf 139646433460276) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 990869989991612430) (lf 14832853197) (lf 14832853197)) (node (lf 1040507) (lf 738668406630514702) (lf 1040507) (lf 1040507))) (node (node (lf 10182981044251920580612) (lf 963882479369502796) (lf 8117423173124600873008) (lf 10182981044251920580612)) (node (lf 4899528773) (lf 126458199326806) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 124809334456352) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309863) (lf 6124994653782087483412) (lf 3309863) (lf 3309863))) (node (node (lf 6375563287) (lf 1117010364392734806) (lf 6375563287) (lf 6375563287)) (node (lf 52232104501263) (lf 116556554731598) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 1022431477776384068) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539287) (lf 8191048005539336503318) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7158066364012550996100) (lf 139647037456389) (lf 8117423161029972967450) (lf 7158066364012550996100)) (node (lf 11142328850567661961230) (lf 136347764326444) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 9076798002144061571270) (lf 9372063007504822370404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564565) (lf 7969822179145682452492) (lf 7852564565) (lf 7852564565))) (node (node (lf 9887797105876965343236) (lf 1080963975187660854) (lf 6494001601647080685604) (lf 9887797105876965343236)) (node (lf 1564735) (lf 981884780365332534) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 1022431474555158548) (lf 6376054863) (lf 6376054863)) (node (lf 8523849849) (lf 7674584203072756809742) (lf 8523849849) (lf 8523849849))) (node (node (lf 963870386017198214) (lf 1144026464598868044) (lf 8117423177522647384120) (lf 963870386017198214)) (node (lf 15638012101) (lf 131956831289446) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 1022438072698765348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 828743699054985236) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 119855828140122) (lf 12013838499) (lf 12013838499)) (node (lf 132505178579089) (lf 1144039658134208590) (lf 132505178579089) (lf 132505178579089)) (node (lf 1957999) (lf 1022438076188426328) (lf 1957999) (lf 1957999)) (node (lf 3342685) (lf 7674584207470803320854) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1237127) (lf 119855827861548) (lf 990882084149297184) (lf 1237127)) (node (lf 31339638579221) (lf 112155421147188) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885015) (lf 124803965255692) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 6789068429939049660430) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473615) (lf 14228168788) (lf 8117396144929766834212) (lf 3288473615)) (node (lf 13624729795) (lf 1116992771468492854) (lf 13624729795) (lf 13624729795)) (node (lf 14899937488) (lf 1022425977131155478) (lf 14899937488) (lf 14899937488)) (node (lf 3227913) (lf 8560081961807954444302) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 8926494798) (lf 8117450202418946539582) (lf 12416393365)) (node (lf 1679437) (lf 8412670172889455689804) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1130525563401519142) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227973) (lf 7305658332095684329492) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 1117019160351539302) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 9371927890719907987540) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 7305550241306580729868) (lf 7584161873) (lf 7584161873)) (node (lf 3309929) (lf 8117396137233185439766) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1106053) (lf 8926117940) (lf 882806686598234144) (lf 1106053)) (node (lf 93696104730989123407757334) (lf 1144031961552699444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825607806998102042) (lf 1130488178395004942) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66527500640313) (lf 7674521152677973508110) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1543675923) (lf 16643981317) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 1630279) (lf 15301640270) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 1022425977399590938) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 8117450176030667472910) (lf 3162391) (lf 3162391))) (node (node (lf 1220749) (lf 1117009264881107028) (lf 8191291226307494019142) (lf 1220749)) (node (lf 100344827939109294114897932) (lf 8855464088253328293964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811051) (lf 1130507972423172152) (lf 811051) (lf 811051)) (node (lf 3490127) (lf 8560172037099036901396) (lf 3490127) (lf 3490127))) (node (node (lf 7046766631) (lf 426028) (lf 7046766631) (lf 7046766631)) (node (lf 121510599237829) (lf 981902374833176662) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367650955440) (lf 7305586270103599759372) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3539315) (lf 8191246163922941165590) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 8191093043734633545754) (lf 1335429)) (node (lf 11476942986) (lf 1144026463994478636) (lf 11476942986) (lf 11476942986)) (node (lf 103367511432038389123694614) (lf 1080983765658763354) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 7305649320498383061004) (lf 1859795) (lf 1859795))) (node (node (lf 5033271307) (lf 918834388602028086) (lf 972886377069330464) (lf 5033271307)) (node (lf 11511025036863824265240) (lf 117659958689846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853197) (lf 1044959917650018318) (lf 14832853197) (lf 14832853197)) (node (lf 8389566557) (lf 855761998686978062) (lf 8389566557) (lf 8389566557))) (node (node (lf 14295408787) (lf 1026932874152804428) (lf 8560172052492199690288) (lf 14295408787)) (node (lf 5436416069) (lf 139652339056726) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 127558583386144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457325) (lf 7969669061156398088212) (lf 3457325) (lf 3457325))) (node (node (lf 4228046863) (lf 1144031961552699397) (lf 4228046863) (lf 4228046863)) (node (lf 100949364644899552838074382) (lf 1080981565829988430) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 1044959921273897028) (lf 7584194637) (lf 7584194637)) (node (lf 3277145) (lf 828744798566613014) (lf 3277145) (lf 3277145)))) (node (node (node (lf 303109) (lf 1089580) (lf 8560226083593100328986) (lf 303109)) (node (lf 3288703017) (lf 1144014369366392884) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061472918) (lf 1117019159747559526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114389) (lf 7305793435686459179020) (lf 16712114389) (lf 16712114389))) (node (node (lf 13758472331) (lf 100064618840118) (lf 7305658340891777351716) (lf 13758472331)) (node (lf 1040447) (lf 8043744286519220420662) (lf 1040447) (lf 1040447)) (node (lf 17114587355) (lf 1044959918052671508) (lf 17114587355) (lf 17114587355)) (node (lf 211114689265784) (lf 8560027918612425900046) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 2214797335) (lf 117656804573262) (lf 7969876246530466807864) (lf 2214797335)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 1130500274633703462) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359031) (lf 936830091722489876) (lf 3359031) (lf 3359031))) (node (node (lf 55528894308389) (lf 1080989262411497477) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728595) (lf 1144050653250650190) (lf 1728595) (lf 1728595)) (node (lf 925807) (lf 999920070199853148) (lf 925807) (lf 925807)) (node (lf 3391845) (lf 7010510428015306260502) (lf 3391845) (lf 3391845)))) (node (node (node (lf 598023) (lf 136348368306220) (lf 882796790993436704) (lf 598023)) (node (lf 64324987297813) (lf 1144026463994478644) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885013) (lf 1022424876948422668) (lf 16711885013) (lf 16711885013)) (node (lf 16712130743) (lf 8117234003248553295886) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 14362402902) (lf 7969849213937586257956) (lf 5435957261)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 843875) (lf 1022438071759241238) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 8117396132835138928654) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 963886874261880837) (lf 8117540274411494113342) (lf 1269787)) (node (lf 51132727140421) (lf 954875279510765644) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 1022425978875985968) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 8191147083631627206676) (lf 3162439) (lf 3162439))) (node (node (lf 100616656707747) (lf 1144040758115811430) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933972254741) (lf 1026937271595335764) (lf 48933972254741) (lf 48933972254741)) (node (lf 111225344864161882050265136) (lf 8190993956846249820172) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3441003) (lf 7305766419586253045782) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1646727) (lf 117656670355508) (lf 990893079265738784) (lf 1646727)) (node (lf 101717107859607) (lf 1144034160575987764) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 1022408384407977998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238745) (lf 8559964868217642598414) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10134659219) (lf 1089660) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 47834057990211) (lf 1015886) (lf 47834057990211) (lf 47834057990211)) (node (lf 130307497435301) (lf 1130525562596212762) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178785) (lf 8117459183229922230286) (lf 3178785) (lf 3178785))) (node (node (lf 2214813719) (lf 1144030862041055237) (lf 8560280156475442823248) (lf 2214813719)) (node (lf 130306155323533) (lf 9150621000632472748108) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941731) (lf 1022431476971077688) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 8560226080294565445652) (lf 3260753) (lf 3260753))) (node (node (lf 3825606697) (lf 954863182198259756) (lf 3825606697) (lf 3825606697)) (node (lf 119311307415701) (lf 9371972927815693402198) (lf 119311307415701) (lf 119311307415701)) (node (lf 974931) (lf 8559964867118130970636) (lf 974931) (lf 974931)) (node (lf 3424633) (lf 8191345243114743496726) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335431) (lf 3309953) (lf 8560081968405024210970) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 1144030862041055276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 135804653084887) (lf 1144034160576266330) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 8191102043237306908684) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 963870381587218437) (lf 972891874627551264) (lf 13624254603)) (node (lf 12416639145) (lf 131953610063926) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 1022407285298987028) (lf 1826911) (lf 1826911)) (node (lf 8523604031) (lf 972855590743441422) (lf 8523604031) (lf 8523604031))) (node (node (lf 5838675991) (lf 1080976069681348684) (lf 8191291214212866113584) (lf 5838675991)) (node (lf 7047094345) (lf 136354072559706) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1022421580024102948) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 6493947549655459119124) (lf 3440943) (lf 3440943))) (node (node (lf 10551960982613844508686) (lf 1026940570868416602) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 62127843418185) (lf 1026940568519524430) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315693613) (lf 1022439174492110918) (lf 7315693613) (lf 7315693613)) (node (lf 3391835) (lf 936831191234117654) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1351813) (lf 9060335660) (lf 747687700647411744) (lf 1351813)) (node (lf 16174686353) (lf 14362001460) (lf 16174686353) (lf 16174686353)) (node (lf 12691760790363645214744) (lf 1144050653250683000) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8121147495) (lf 8560262104693537964044) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301739535) (lf 13690830853) (lf 7305703376888051138596) (lf 5301739535)) (node (lf 1564849) (lf 8855419040162426601526) (lf 1564849) (lf 1564849)) (node (lf 14967087321) (lf 1022408384944848918) (lf 14967087321) (lf 14967087321)) (node (lf 3162371) (lf 8117315068041846112270) (lf 3162371) (lf 3162371))) (node (node (lf 3825410069) (lf 125353386082382) (lf 8560181064089500958776) (lf 3825410069)) (node (lf 6107521091) (lf 139654620758136) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404873) (lf 1022424878693253158) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522871) (lf 6125057704176870785044) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414891845003001860) (lf 125352647884805) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 8523735119) (lf 1044959923018727518) (lf 8523735119) (lf 8523735119)) (node (lf 3539301) (lf 7010555464011580047382) (lf 3539301) (lf 3539301)))) (node (node (node (lf 598021) (lf 139646432804869) (lf 828759092217905184) (lf 598021)) (node (lf 1499191) (lf 139646433083444) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1022438071088152588) (lf 16711885001) (lf 16711885001)) (node (lf 16577781975) (lf 675618011578810382) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 15301910628) (lf 8191237164420267802660) (lf 9731956877)) (node (lf 97926681079912863791333380) (lf 126457528238156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 124804904779802) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 7305766415188206534670) (lf 3293453) (lf 3293453))) (node (node (lf 14698111115) (lf 1026937272199315540) (lf 8191246189211708604484) (lf 14698111115)) (node (lf 51132458639373) (lf 8855401037858544992332) (lf 51132458639373) (lf 51132458639373)) (node (lf 893027) (lf 1022435874480783408) (lf 893027) (lf 893027)) (node (lf 3375437) (lf 7969822183543728963604) (lf 3375437) (lf 3375437))) (node (node (lf 1035920284480454790) (lf 1144046255204073477) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102762974708232082422267924) (lf 9150666041026793046100) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057856721) (lf 7231790286609372577804) (lf 132507057856721) (lf 132507057856721)) (node (lf 3285391) (lf 8191210135125922136086) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646725) (lf 126452763508788) (lf 936853181466918944) (lf 1646725)) (node (lf 105015642742935) (lf 125352647884852) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 1022418280012775438) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 6789095451536813932558) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403111059) (lf 17046741118) (lf 8117423167627042734118) (lf 10403111059)) (node (lf 98531217821732469624815622) (lf 125358553464916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 96763667415072) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293473) (lf 8560226076996030562318) (lf 3293473) (lf 3293473))) (node (node (lf 2214780943) (lf 981902375571374166) (lf 8560289170271767347292) (lf 2214780943)) (node (lf 8707800064226900869260) (lf 9372026965513663807564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 1130524465097834552) (lf 1958115) (lf 1958115)) (node (lf 3424597) (lf 6125012669280108625942) (lf 3424597) (lf 3424597))) (node (node (lf 11879653543) (lf 14227767340) (lf 11879653543) (lf 11879653543)) (node (lf 8117540287063797563540) (lf 9372026971011221946454) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023669) (lf 747674506507845644) (lf 2023669) (lf 2023669)) (node (lf 3219847) (lf 828746997589868570) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p30843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c34152518c52166c26a868d0f6a1cb440084eb04ba0f6434d524389b6490a927c6512455493612c821d0e66492e3f18716a493115c1ff5247807601041d58384a48b0cf48c14fb982420bec7dc52438a7a194c91452418b8a17a291fc3bd094611aa3b6c7e30ed948f6126861ca477096491cc7bb0fc61cca91bc7b90ff21c5291ac5850bd9473674a82531c9144ae7b28253225508c62de864d03a64734118523384a641ba38dc80f0e3548c60f48d50998b3314036522f80da331405a522d8756179a915c5c70d5148a62e28514a41b0f0424a8404a4171954227867e9af30a8c32b868098d7136463547c58f8a1fe43b54c6b8c6a151427c49c798d6482c4e3920d075623046bc88f6a40b11242174d79807a010428d86130c0248146bc521b8fc61eea906cc6b007a00ec020920b0a36271c309858b0c020dfc47b920d1af335e4467520d91824816314859b09aa1a2c16d848709ca1ee43fc88070d3535e622b84029aeb16e42834d478fe21b3c0364d43874a34f6906806c99971ee43fc880698f3052c0464c6b938e482c6358c790b0217b490286090c0208fc203919d1a79332690d84429983113c26746ef8ffa1bba640c461011931e62c085ed0a7a146c26a82c318f11f9e40287e70bf931e6028804f0d2a1a4c30a86090c021a0c144922918f233246608263057e332a63cc8cb1a8601440268c8104ce351c1c48c78990335e41c48c809a87014c0288d7504ce350a914c43b117a2294454889b0b72129c22788a1077a0bec8e24d37881624da635d20b0a7a481430486010bca31ac34183b324520a8c15e88e500a2013469b81d3112548a63048601233a1a0a913c0d9034535a601c83d71ab2043c3c986e58ffe1b923cac4450e4f1e543f88c888db31b64393823a9ab30c642224d4f80da02b4662d2150d99322637d81a298d70ecc2f2855108c2130c22792232346013c0268d4f191233141128c6a991301346ac8c89244e32526accd4f1ab2489c1128d68a44f103c9134d59844a3562913c6950d2624dc4cc84a712fd353e028804d009e31e46608d431a9e4896207838f126d488e23091fea44309b4409873b8ff21cea90fc6310fd31fe43f485fc8e5f2014397521d8fe21e5290dc7950fe21bea90cc6450b7210d4219849f05de1a848e78506a38b192c20891c50a0d485e3b992158ffe1b625cdd21509462e6a90acbef095a2e9a905c5810bd218043049202a40b18242c086010a9e179c6ddc3310cfd34f62308682978b0abc16249c78c02182469e86810a9e1544341920516562f1434989c9138e16042309207080e0ecc2f64bc58c021824340854f0aa21a0c34a8581241617b4230844f08ae130c26283b3133a2e546dd8483178926764cf899d01192e5625184a71729482e23088e111be101a69ed2052416153c2c082c30bda0ecc46f92149a6f31e469b82271a794856470919ca4271114368c06d0da21e5a5e2cbc5090a0eac5a7520da41a1b3a908c31d028a1114907c3a70f2a48363f88774a4171604904c2c30bd11c163f88704a40f271c4e4808ca40b18242c086010a8a17a4901c2c30d014806071808ca3ff0ecc04651fd82a602328fdc54f08c2101a5cdc4a71735101e11f823d01190ffe1ff8605080d47e634986590b921aa28f5c64f23d51e263fc8788a3ef1ecc3b751f582a6082c8f9c0e9011947c639e87c78fc61f1a3b3c80f0ecd471e26b91c6a3df038406151ed8b0e185c23d51eb824209c28f4c2fb0a0d479e197808ca3cb1b4403647438fe21d0a8f1c45909951f563ea88050ed11e663cc87478f621d1a8f0c3bd0825476622391d8a3bf16a42f351dd8fb215ca8edc5c70d4d200e3158a668d8b1b1440151d5a3aa1e228ecc3bf08651e76407879ca3af171c356443781fe04c2218c4370c1a10c28eac7f91025142e26b850aa3a7196c35351d1840607f427d47d389b6137c0ef46cb8d961f4c2b947a58ae6200440787d28d8f1b1c3d2479f900a1e7a8c8d1910f3d473e8e58812a36f137426f802e8ec71f8c3b1480d877612042344723a36e2032364c6c90e454736284871f8e3e472e3fc87c4a393085411c822ca30b46142b951c785f6142a8e2c7c70fc61e2a8e1c5730f461f8c3ec51c181820e4a8dfc14d025146f61dc8410a25317542e79128a377031c06280a101c241847df8177203146e63ce91b7901e2002390c7e30e4146d639087e3102946ce06380c50046020409551b181ee046a8d7c05103b927ce4f986b113e11d1614d806d0e8a1b463ef86d0a35b0b24182450d80a214340ef41c7807e07f40e3509f878611da84bc0fd01f6187220cc419083e187284ad095212e0c4484f509586260c7484a509d807a053c04641c78356071a849cd090622342a844d089213a0c3c8495089862a0c6c84451ab8362085a8d4c323064a0dea8d3c051040202328d2c4730b1d1c9e3ff8726a347014c194808ca14b17442ea90a48e071ffc38151a180a207fc0f147578ffa1d5a8cfc3a90119467615482ab0119466e3478649056a1a828ccc3330119465e246919588ae132a8c9c7650ae61b1c3ed51918d8a20428c4c4d50c62167c8c4518f89b213e28c6c32d0cfd462e26c82e30a0146260dc84eaa30f15cc4089185900a1f528c1c6910776120c2345181901e20322aac6c7102d154e2a9808b0aa9) (ReplayFast.packedGroup 6 0x1ef294cc5ab0c724a5e171918ea52b038c0625289867a4a248c152938eda1e8a8bec66b22f94a461de8485251f0cec234528d891e11d2945c5830d4d4a263d1876d07254a1e2488474a50b07dc3a25283840a0732940c20d0aad49fe1dd927d867a11a293bc3db0efe1e82939c79d2305499e0158128a4a703fc094523f8d9a1cac11d522f886210bc1e38128a44712d41e18474a4330834908c6350aad47a616d84e4a3bb08342ad51c98ed61e2420851c581c203128dac2150fc546ce16483069aeb12fc35347cd86761f32206c647081920863479218903f012c939480f806648ba406c4d7238920161d892228fff0ac48da44f989b213e2118c4d704611ff606d92108ff3192c8f447f78d1e49da3b7c4d70edd1fc634792668fdb183492947eb89ae35d23f2c68f247d1f7e2db91c88faf013c8d947cd8d222032272c4d509c9043601a810c8a0f135c28341c1806e07020dec037037906fe01b81be837700dc0dd42df80720b7a16ec03905b902c601980b0816700cc05940ad806602b2057c033015d02d601980b48247011c0914111806a04420eac04903a9045601a8114822700d4089410f806a043a17fc04b05fd0bf602582fc8603012c180450989ae1422389c8050e251df6402877c8f6f20143db47cb901e1f5a3e0c80f0f811e1640787848ea31f7c3a846dd8fbe1b723d9c7df0f991ca63ef87288eef1f7c3bb475b8fbe1d6a360c7f10d811d663f887ca8e9f1fc43a7470d8fe21c32373c7f10dcd1d2e3f887588e7f1d2c39f47358e961cd238cc74b0e311bd63a586f48f1b1ecc3c647838f661e0a3b2c7b30ec91bce3d986f28fc71f8c8ee47b98ff21fda398c7f90e611dfe3fc877e8f5f1fe43dc47498e921eba3aac7490ea91f463a487d08f371d243cd47798e921de23e7c74910411ec63d887ce8e571ec4395470f8f621c3a383c7b10e0d1f763d8881e8f531ffc3d4474d8ffe1d3235fc7fd0d7d1c2e3fe870a8bfb1fb42fe47db8fd617f23ebc7e50bf915ce3ee85728dab1f6c2b946d38fae15ca036c6d500d91b36369806c8d871b3403640118d860042360c6c100211a6e346869a8d431a3c350446f8d2211ba234c69108d111ae348846a88db1a4423644e789aa139a274c4d509d113ae26a84ea859f014c16740a3809a028a8dfc04f237d493e349924ea4571a4c91551ef809a47ba914c4db2451491e2d49246a3af1a4c8eb51db8d26476a8e9c69323a549ee0fe91aea3a313648e851b1807a46c28d6c053235910de0278436a13f1a5484f5279814a46aa0efc05103bd078602881e083cb01440f2430780a60c1a185c05306150c1602983048607014c181430980a60c22355c6930d551aa634986a88d5b1a4c35646a78d261a9a0f1c05103c511e634a847888ef1a5423b447d8d2a11f223ac69508e911ee34a847a836b137c0da42d389ba0b4a063c04d018d146626d85188257013c095412d809e04b2098c04f026104be027812e818b013406240c3809a030a05dc03b0175046e01e811a8253013c09444fb89b213ea27fc4d909fd145e26d85168a2b136c28a451389b6144a0e2c03f0389073601f81cc839300fc0e441cb807e072a173c04105cd0b9602082e485d7010417542e980820ba2176c04105d913f626c84fc8a03136428052718d1a49c2935c68d24d5454601f915098d7169c63551ed8d2a47b23e9c0510fa51f563ea8572a4ef0adc2589266a4eb0aec16246bf8d7e0042939c0dd0622350a6b4cd6924e6173c8318ec902f2406a939d01f20d605e47674d69a14a17442ea8eff02f240da168c30709ba0b4430e47ef8b121fba40cc1411ad11fbe2c380a9236d1dbe2dc85088aab1a3c2df83930d4215543b742cf859e0c1239bc6030c1619fa051c0a301851036122868f0c6206e412c87350e5a1d2c40788190fde1cdc35085fd081a09b2938c691164146d62e084b30182466c8da8232a4df18d42a2867ea4db167c0dc821ca4d71a443478c1ea4d3014c21852678b7a1914350526589aa135c61252638c6e11743414bfb8c8a191c5fd42a5854e0a9227cc635231a13e292cc12524b1498632a84330c0a1a0a344c6550c6e112434146878d0e17fc344525f8cf219dc0aa525d89a2320622f8c80a4b705340a5868287d718dc1f5861ca4b3114c21842a5854a023292bd0511e7a094c83c51539e6e39241c48f34a2a301d400f81c8a15f3b9c8a9838922a141f683e8e97071241fa413c04f00a20a323ddce991f36062c8014717a0163e8c0c58ea083bb46043da406f89ae16f43269258806321a40208c6b11be271c0188837249e01bc00b807d0e2e097c0ee87bb248606e401f90b303a6238a38bc031106e23dc0dc82150b4618b434688910546495c34d82c5101208d43f1871704391eee15988fe8d9f0a8c162403190d2010463588df11ee1eec41b801700de01f412f81dd0372490c47b803d007600c401f8041104e238c0e98f3f216a384415f903f215e04f406982370346495c37d90b90fe2126c36788cf05b201b292cc1d30a113ee60e98fb88f7720dc43487bb11211f6609f87448f77010463588df0372135415c88ff0c5a168c34685c1042a495c34d88090fc61eec38b87d909ce13ac10e82210ae6146c1a988c1075608d42f8525788fe491c92492559182121c4675249807a010492452538c0a)) (q (ReplayFast.packedGroup 6 0x50ce06c923ea863012c0238ccea85f182c30b84db09ba0c1421a542da85a19a43358d7aa85b360c3368db4a857136426f94298412072294dc59d05b64a6aa13cd0707ae3432a12c4d909ba0fbc17454238f621b32a10c4db09ba1074183541f86e6507619582e6a83734cc65b82531b05506626c84db00ee01d42ab54179b5217546b54dbb8c16180c1998dbaa82b340c67d82531939504e0ff81de903f0e2440f541189b2136ca07c089010e155a0aec15f02ba00ba368c6d1087d110614d8799088150360a68423064e118aa05c20103c146c60a491b0a81306ac0e254078a324b4428954058a0208248c754038bc617742c75401868a123c23c53ff877a11ba9fed19d011a154434353fb85b64f629fcc12908614c56948848526294cd631b9334a7ef4fdc343845f08c217c620385ef8be215d42f753f78766130c1d8919d0d0d48b62d4922c8ff3135c3fc53f58b9e0e429f9c2450c9e1f2a9f8c14b025d4fbe25b9324a7db0f0c2174c899a8e3222966d2cd08254fae29e8d78a31718e48c5509f896a427a3fac7f509cd4fa625a928ca7cf14e42e285e6a7cb171c8e953e38cd20f6a9f0c7e30fb54f7e2278682a7bb4bb417282c9085d4f6e90d87a2a7b313941b293d78eca1ef28c6c2ed065e46329eac4b70d4d4f4e10481cca7a30cbc17653cf8eda0e429e6c2fb10194f2e28d9298a79312d421747f58f6e1fd29e3c2e308094f0e26e93c2a78b1544018808ca7870c3426c8d9f05d20c3c6ca53c18202040c9dfc6770ce618729dec12d2643040c080861c8abb15d42c1837e870b155c990855c86fb0e142bd837ca77704349dcc297276f1d1c375539d861e0b1c087939d05b94ed600180aea767034c019804701de4ec69c186c2a75f177c2ec858e8e4f01ac03380630e4e10fa9c9c32f0b524e4a9d6c5a70ab14eae26285eca7530b1c16e53a785ba1d5437053a58c6e194434053a386520c22249c34509254e862ff860d08014e7e2ba8583070102ce90a80b2a73b1d54376539b8cfa156a1bbc3151a8d0dc632e86aa85170dc41bb858e85070a2c30782828533069c03080630e1e1d1c38381d50532147c0df539987ce0fd430e5397804202329cac7c70fb54e4e27682e6a6e3037c9b8539189ea0ba29c7c1050c394e3607180c2a71703bc087427984f209cc30e53898e0a1b6c056538781e2043a9c2c42b06054e0e372810ea7030024057537f84ce069c0ea537d89e20fd4174537b8132037c06153798c32182c1445377840a07229bac20703914dce32b8284a3cf01048f35371813202ea9b7c3c308654db61e6861ca6d718bc318862314cd4da61de83b917992ae6321864115714d9e06780cd20c54d9606d80d11d254d8e01a8039006e3d121d1c1e907454d866cd8d490a0a36d29afc275025d4d7636687b10a6d4d6e1de83b9179d4d669ac8a8d0c662f9a9acc6250c4e29aa8d9c32323654d5e28d86868fff074c3ff5355856e4d4e2e086a0a6a3062c74b534f848a4c329a6c2531c054d2e0fa91e4a63718ac98d534987724c62908c62b24214cce2ce9332a68f1b74374534586760db29a1c0ff02554d06122826ca67f0854984533d837218c4273533b8492077a99cc2a30d114cde31b82a30d0511ae1dd846aa66b194422b867ea6670b6c27553318d8a1a6a997c33d0b860e5a996c0c1067208cc3648572a64f048499351d18c6a47422b6c56d08d14cae3169210a653146c037532783a63eea992c6510d554c8e04c802ea643194c28c531f848a18b4986531d8b7e466a98dc5a10d354c660909317887a104a98ac5a125552fe6326864f17f14c4e0a48128a62319243d086c70fd2205c2b2919aa61f473c03751f18c9a074c03791f104d54c3626b864d0fd146d62e191b4a6170cf419d8b46a61303042e1822ea60f0914523530582424782981c3bd07762ef2980c1210c9e478297fc33d0182170c1c952fd829a04ba97dc20103c54be631c832305cd4bde20083ff25eb18e417352f38dca1b0a978c3b907b534f61a2849708f50e8e69e83a2a51b0d1494651d18ca64742977c4570936132a8f4c53b23d14bb616682e4a5d719642e486a6a5d318cc3f451d5a3aa104a208c2db0b3a18bc1dc83db0f021dec90d878509ca104428d82ef0a25474629d91d0a5c7126c26851d18a26145c2ba91d125c54b9e1e083fca5cb06bc0e252e3a35e06ac27d52e185920c0a96fc3db06ca1d8c3c045fd8f1a17f296ec5c90cb2146428992db840615722a1c45f0a8619fa96cc3bf07f94b5e17383fca5ab04a401180c6a5a7120c95552d1840646ba967c2dd0eaa01b2966c6c50f0d13e62a584f8a59716ac170918ea5931b1c2fe527785b649da963c3350d05116e31b845b0d054b1607f92c3829604a2960c02b06094afe1078556a57b083c2ad52bb867a0ef43e187c90f3e47dc3c6846f072e062c20b52b98bfe183495bc49b08014ad620892b38f121e82958c2b70d414a5e05080c6a3d316ac94b517d8b3a47a28a5c66d0cd2452a8a3d17d228d49de24092770f994abe40892ad8f3e1f32955d1b90d3548462d1869aa07312742685027a04e19ac81c44538caa021c229868724221a0a954c49905c60efc223863907f94a9e05091eea54b028406152a38ca21a9a950c4570d0d4a7e21d86868927124c94ec3c108e94a6e27283db0f06) (ReplayFast.packedGroup 6 0x41e683c8f9703323a5276cced91fa2061c7334f3d9e1a3cf40cc8e48aaa7383c6e181991bc955460bb8fc8aa9f12a43e65125a24a060c7e14c3d987a30a428f8c32aa9b149c61b4f6787b23d9aaa5c73904d9541626b864d03a65412236c3bb08d9552612292c888db0cec23655478aea55162c1837a9acb0cb41744cff8e4216642db82150fc608bc67f81871ac954c6a95953105c9550e16582e4aa83124484f553f8c6a14ec8e884ff89f613fc19182c90b560b92a9ec151023554ee10081deaa73053409555378a42309aa9ac0a701360e02a99d1451ec20f5c89c4c01877611b25dbcc1d176e12846005405a80a156c8c75531aa56022c19781c509f5142e2dd82fb2576142aa97c027079954b63c68416aa571404a0281c4aa531f1c2855121a2423d541eb9112aa4f074c135822d2a4b1c8439e5523846a17ba273c59b0c52139a1e5c4910792057423b8479079654861a5802e87930f241a48474aa3f136c4b191b6a33f0eb48cf551d842a49b2a8dc6510d51067e2e084b30182067c35053e987864fa2a30c5930a3a5184a7c51ff876247faa7cc51d00dd2f462938bd0a65b170c996440d89aa1032a3ec4d728f951de09e94768f33051c3cc4441828e11029e2c54f2789208626b8820a72f01049cb52f9877e4be2a3dc30f28f500060258000a77704fc9dd52bb89524aea98cc64f26314c46347931085a3014c16851bb809a46ea9d9c32129f14bc631592f0a69304dc9d952778c9e4d228a5c62f24ed451e8a5914688a7022422955138b92544aa5ac321296953ce09f94f2a8d704fca35450d84061432a32c0e128c9546609e810ea737083c9cd45438ca6150a99bc657266d522e0a4948aaa2f053c08d47f98b761fe29f3c5a727cd4e161929384a6fb0cbc9be536781a24d9a9b2c0dd26c94d7e0a5935ea3d318d48f4531d89664c723b7c6450edd1fae32287eaa84b0cb4a125515864a0b3a4e3c579138d49ee0d5927aa35b0c8c8d655138cb2501a76cc17f03063b6297fc4a925fd544632891daa597151c965550fa3221a82a86c5450c6a35e2a85c6610a3147f610591fcaa130b9c01380baaa0f08140e255058fce1ce413554bb85ca52ec17455038662118a1fdc32506110fb61f683fb0c395406023813b1a8d06f60f784e3034e06f2a7fc63509f553f607192a4a9f7113c218539787560ecc9cb82e4a9f307eca7bc1471a8d53d61e98d58a96b051ca5a400780721d3c6a3800705b953ce1298114a9e34b742a954ef80420ba2a76d215291953ae39486fca983039ca605199841a4662a74c0a7014a163aa73c63929855396074820d0bca090297cd3a108020ffc97c8434a9c7168419d848506c9538632d922a8ad715c42b5876d0f8e0e442e78506a5e3121c97854df86720d92a6ec6050c1a1a0a3f6c4310caa1fb421754db89ba136c30b860b085e53661928304973b53645ce84a917e1536625784a5175108be2db822ea99b195ca6654d78a7a1a1aa68c4dd09b20ba20cfd4d1033d5356081934308f5534e1e184bb08e953463798816a99f181c14354cd85460a1aa65c2fb0a3a2032a64c2fb0a3e20329c5c1352715531e215812aa98b052c13a8128a987169c27d54c186ea02ea9c7c107271d52fe1ae94bd812252f28c5c5530b56462aa5ec0cb015d52ee2d584faa97300e418b91e4a96f19d433d9096a96b19bc22254b38cd2110aa58c253053952be1d782e6a95b008c06154ab864a0c0aa54c3290609529e19782e8a94b0ca418354a382a619f419a8462a9430ca41814cc99992068a9c1d3830f25527e06b8359015d527604980aea9371254a4cc3c108f5525e32e86a8a92b15142d385e8a9274c84095549182a6469aa47c3270605523637c81a2a91703dc0955489878211daa43c04b06ed521600a801d0119520e0d7824ca903004c00d808ca76f0c441c383a0a74f4edc08a400f801e00241af93a7015d51fe1af80aea8fb1f9c3e1850aa8f7012c16392cea70f083c2ac409f827a4e1a04ec09d013e163aa3cc42128e151de01a81a30df21bec37294759a8e00140874799888a1e6414e5391865e4e420fec1fd281151ce041808b0176009c17253b1806a4ec2a38c14d268551be078946d87b24e72a35c0f104a60432a34c14d084204aaa33c0490e8f1b343a38296a37f021c04583fb05d2109e015811a8207109c081812a8eb703fc8df440383d2069c0df42fd877e112431b840280031d6c8f2800105f94b8619192e0a33303a48cc546583be0094061546388163372a30c4e728bf1edc3e1545d814246daa2dc04f00a24de2a28c0cd191550ee64e81411a192f462908bd094b7141452d4b7b89b65144a1d82db16f6516628e8b76a8a3149c28f8b7505b62f6253dc4d909b629e453e852114f55136a268d97062e36a2918d451246234caa2bc145027a32c2a2ac0d328a7024c0564a8989b2137c9bb4a8595122a12a28c1f503de3462a27c039006e348aa26c31f0636363aa24d4490d85512e06980db18b551263728114a88f02640615445a88635ac0f58d50a88707e40f78d34a8430c9ca1054418bca4afa40cc0f1103150fe1eb8cb4a87b329c1eb8d84a877136426d8bdf17b72f5428e8bdaa8732d545a8851f169d2a2628e8a88a86f136426f937499d335dc6b8835918a9338e6748ce304a6326aa1ac4e31a0d))) (q (q (ReplayFast.packedGroup 6 0x193c09092ff04da1cfc3b8564fa32a4ff459a84b7163612e4587849b093e2ccc47188e52b76171c54e864f0242593c598965b09a210ec22a845923c2101c3c385ed0f3e16a49488adeacb72ccc310919527fa2cd425c8b0f096e2c6c24f83ab262a2b7ab27c4570c6e4cd432884d10aa2593c34153fd89362ccc47188e50d621abc5978b3108ae18dc26883b1076646749fe94dd02321002b2cc5a3140d52261d5837ca32b596c59a8b33093659748ca8b310d6a2cbc9f295bb161e2a7409084cb08b204bc7fb965916362bc4b2d8b3509365974a6983c129122c3c23a858327aa197454e843702424a5c0608e74acbb2bc425484af1636534c587565b89362ccc35791951661596624295e915bd595e16a82db18d62c9296fc4cd09960e6421d92deacab0f042468474aca70a8c32b8682aca3115c268564f855647fab26c51b2679592612286330fcd591e2278b312c925844b238b34ac9718f4ae65649889e2cc459786b51665591e3578b32ac1f113cb0756458eda0e5ab21c12f025219549905641865a010402680e123f94bce0a080f125e558fe01380252a6158f68be82db27ad096699581b904b2201ab1dc3bd094249f2b1cccc528a958de2509314ac3f16a4b0f563581de4ec2b19c33b0fc556f62cf95bc85bf0c6c16f55ab8b4e56aaaf9c6472be54cce3179332a6df12d49b7517d8c5e45f299ec59f26794e6e19a939aa8cf00dca33523b8b3e4cf40dc923aac63147c615562f85b64bc2b16c4b70aea15ecb15d3d50c1a11d2b14c483090e2d9a5fbcbaf09422fdab13c3c30976474c24896258b0611d2b11c4af1019157e1dd84830ada1a6c2af85610fd21e848c155a78cb2569ab10c3ab07020df49cf8343294e48b2b0fc3ab0bd91c7638e8232ac3b0cb42314dad896e476c306928c99ab36b497e8cd4ac3712dc94656178112585a27fd27b09fd586629c84fca3270ce48c9561781020ed2b0ad08102fe3b8ab09c399099d584625c93e4ac1f133c32d8431064a56b2b06c2c905cd28562cb8a14ac1716fcaaa55ab8b8a56aa24ac49529115826200840508aa0b9aac7c5a12b1d581e25a95f8ac0b160c1c155458b520eac19a832d2a8a48b2b01c0c10aa94abe95786a0ab6357d425395b0ac031f342e0950eabff04845f755f9893657e2afec2d5080957ee1908d468cbf10cc32f91acabf3111c26552f3a5e60442afbd31d174d57d62df84a70d4157ce2df84ad0d4157c62bd85830bd157be2659503099957b61d585eeabd7135c9ca806eabd31274af3c3ab09994cfe11c933e868f02dc1a38380abcb197c21955e3818212cc77355e181824cba9a0c29326814ab698284a5255a1e1aaefc2150472087a9f1c62527c5577632f853924514c16321843d094a4c12aedc01d2bb5571e2e295c684b31cc412c55db80e6046a996c2b109ae4cb2aecc0810481575e28f859f04b9575604095d3855a0b122b6c80710021fa43ce856caba34c840985529aa521e2a3ffc2150ffd571e2d395c6a65b074c996555586725552ae7c20303c5164e2c98239267a48dc936523981b2322212ec1b9267a48e412e55238732548aae6c4ab255e4d52ae5c7e92b931e8423453e385b64f8c8be4cff847233faae3c5390bd157162e183390d95570e0dc9250ab830a84162556d8b4e463a1a4c61b2ada0d2423e55218792548423a55bf82be0d2c23e559584865652adec51f267956ee32e82b9245555b6124956ca517196c30e447788ee11e4306928aab73135c2dd87a4a9a7534c2c191d2ab6f41847df817f1d8956d6253927eab671e7c2b646618cc248a2ad8d19124f90ebe1d791a6ab5f181421c55ad886610c41e28304a3a712ec8e955ab8a7217aa780c0c1095e3c02ad4cee51fba05fc8414a2b86560bb2514ca290a3e28aaad3c5c90a25569619682eca327464ca6f55a3808200fc280442f8cb610ba8a5c3bb229551f617d947cab430b6c58c531787724c5aacfc48f2b3b0d141c0559b89ae16ec19e87e2ab33049c1e38108aacb0e04ab28382ab2f042c0ba55698c561a341dc9568a6df113c32a936eab2b04740e7828cab27128492242df89c60b7a235c48308d530062418c00aa5718d4a95543da87a361aac8c6530a25563e19c87e28e1b1c340ea558d80a2014c28c558b89065626254927eab0f074c3ef5585a42e0e82ac1c1ab05114b361dc8641087a4b32ac0c5b10a4218fc284557f81e20432abec03500720f82a96c64b09ae0cf425082fb2a5a1b52ab4c4d72ad148f6015802d247955ee1ce94de8b9b0b6c31784d5067612042cb921b0ec61f8c8be85cd06c955e61eb90a6aaef167c27253d7a7ae4d123dcc7b90da555d626b85bb0fc555ce1e1861caae312d49f6534589024d12ab7c12508a20552ab6c24b005d55ae174837c9c5b38b41ab8e2aaad3192c3f4422d845a1c7c28455678b92196428a5533a36205d295dc32d05c911b6240846ca26f0bec95d87f89ebb44dc7ae9532aac742b475281991f4d54bea978160859b0b34ab153178c824c5aab2c3a905d1558e19782e4aac300ac0b0555fa71e0582718d14106b238c2aaec65f24513f0e8338ecb02fe3f0aaadc33906d9556607280baaaaf41a47fe818f1f2955562d287e29d333a640cc8f9aa26f54cc1ea83d9226d41e67508fa3033242a276cced920f13d767ae83d31ebd) (ReplayFast.packedGroup 6 0x4ba21b7c0b707050d9e1b7856106cd59b626d84d90ab159ae4049669a4364cf2b33d1f903bd59862ce86292cbf121434d565b89aa167419c86d4acaf086c7d656498b76471ab23c09b005d55ce34a9572a7eb16ec17d84d70da646148e5876927ea1fe227fc6590b92569c27f8514a9930ae41b851df9d3e065c7d0452d8b76532216cc2d90a5a13923d3c5c723bd1bd6574963b15f511be23787a70dea0682580c0c12b1212a4580560f86f605cc1bf4497868a125a916c51b2459562e1a285a90756125aaa4c4a9183d54a62489222aa1f0abc1435495857247e210ec22101aa087254aca91090e2a529f1c7cd22961e8c33493d7a43645f29e4c2c10bdd4c6657093e916214b4e30285ff27914b061cc84d0a4ff12d45ed52778d662f82930c4a91fa108662b88218a32b08548c2519385b6464a89bc483090a2d5281cc311074d3f4696992449b5b0eac81c4cd98ab217ba66ac3bb05b612041f04497892e0dea614c2db27ae4cca5efd529082d2f6e24884cc97a714743fc4bd18c9644da54eca9d2a9d2cd607483b4966712949484b3188da1e8c90d876316492cbe243966122f92c9616d917d0b9e538a58dc49d09992c3e13f851896031e8c3b6932e87c700d401c83e295e3074c5644adf8b8e4f5254ed29325fd29163598c288fcb128ca8787e4940f2f4c5ef851f17b123965e88bda8fdb148428e8c2c8efb115c229c6370d0509665998cd50ec22cbc35a86b116622cd4328826104b22a7415182b90f0a4c9430384b9097e0a1414382c50d0e080c0ef928100520224095425984c22c9426a8b330ec22cbc35a8b310d622cd457880c119aa11fc8ca8b010c561a3412f825908a62c3c1dc84af0c9e04843be87ed096e2c6c522954924f91fb673a9295238a3fcc2ea8fc48efb04bc0a68089010e155c343445384b2097c5998761165e1ac459a86b51662591c25c926108a61fb4343812906524b0212cc261164a2ccc66a847f232a2c04315828f148a091412c8a0684c32ccc3b08b2f0d622cd434986b51662335426c86350f0a2a7413082ab0efa590c58788e38972583a130ccd516661d8459786b516621ac459a86350f0a2a7432886830d02113c2a68261161d1e1632882a305721a0c25f932484c32ccc3b08b2f0d622cd435a8b310ca22bc4257919516020ee42048cd50c561a3412f864f0242078c3be8683087612fc2308413025e1e1c7e88cd91f7609843f3477d96661d8459786b516621ac459a82b10242193c12f8af1095e465458083b908121a3414782ab025e2914122826d0e721e7cb24958b19b212dc58d4761a6321d8459285a719aa11fc8ca8b01166618ac47188e515be2c3c1dc927f166a13e45988641087a56ec54e92770f0e1e143cf877d0fe636b41ed85ff05aa463c28d86710526291293fd19516022b7c58783b90ec22c9466a847f16661abc3238b312a1a2a7457882b52b6249fa56fc761164a2b7c59953198ec22c945999657161e2b7eb239611166a1abc598865524dd1d86599919516021d8459886af166a5844add8b0f153a0ee456f965726312b7e66a847f232a2c043c5878724361df49f1849d15bd1d86b2d8b35292a2ccc2cd8cd508fe4654580862b0d36596c59a8761153a1924b32527f89222c6a3b0cb330b36335423f9195160218ac47188e50546597c3b093f70a3649fcb30c7af29bf201c34d527f99aa11fc8ca8b0122fa2b7c2478b1b24fe2bc23b0cb332cb62cd4151859b19aa11fc8ca8b012cce133c34383ab29be146c56f96610ec1599e5998cd508fe4654580862b089e2c3c323869b2ccb2004b31d18126a9597e599859b19aa11fc8ca8b010c564aaab2dd65916361944578833d2a22127c6d687a31666166c26a868d236a281ab2cc5c725bf19449ea4dad8b8e335423f9195160258449ea8b0f16362bc41dc927c89f318d427c4cd59666465458092df16621ad43578b2f166a5844add8b0f153a0ee4320843d024236b466a9657082536b65998b310d5e2cd435a8b2f232a2c04243848315be36b458d4cd58f0e2ccc96f8b310d6a2cbc3578b352b762a74b088b0f02424654580843d0c820ee43468cd52c92291296fd2df161e113c26584d12cb22bc296fcaf125be127c8ca8b0107722ccc315965909a2596c59785950d622cd425b8b1b09064aac93e565b88c2117c47188e50be2101c28d85450cfa0b1459282af148a281cb2d933d166a1ed48c095f2acb32ccc8ca8b0111c623941cc965f165e59641d583b307622b7c8ce848727ee537c28d85450ec22c94b30c7af22f9597e24f8b33232a2c0435885b7166a12dc58d80c125114b7e8ca8b0107722ccc26684cb08c24b7c59786b1166a597cb2bc4af15e14b7e8ca8b01166618acb2c95e915be2bc4243965706724b7ab2fc409264a4a5415c8af101822a7409781211ce9537e8ca8b0107320eac5788adf2cae537ab2cd659166559762a285eeacb746545808b330c561a3432885c72a225844add93d5093e2c3c54e8b1b048a193c2af421984320db227cc5c70ca213e2a11d4230a69593e3e693db266552562598af0a3eb0c9c18344f98b4e1514a4a926f09f2179c8fa8680aabf53a4aaf53fd82320ffa8cad19527fa2cd457884b7163612e4587849b1666593c59786b51662115c31b8651266e13443418a45153a0e64158828f048a)) (q (ReplayFast.packedGroup 6 0x328c40c8ce6a88330acb468a8aa3db47b4a2096baa3db5af42a7867d09b602dc26f820f03c247b4b6380b709b6013c45e89d9285e074c4cc8d49197e102c6a056c7ad7a0aac2bf85770bda0ecc9e2544189b2136c1999440ad7b136c26c8553041e5af2b62c71904415b0e19a96bead83083c9e556bf841a59b2b5ccd2918a20d64691527798ae0d746c740b7a4ee5ae410780b705465af69e596bb8afe15dc16185ecad7349dc05b92098afe15dc90456b789b2136c107832f0ab15ad62cd8b2e854f0a9c9e256b3989e340410d8cfaad63089467e56af997231b40bf8cdea9b7080c0ef53e583fe1f4a93bd3e5141e293405b92770afe13642bb82c51ace17b4b4f827f165a06e468d8d19044a4a5463a52d78afe185c26c857709ba180cb0f85ed29b60ccc26092d6ad5b3584697821b18bd5a9e0f981f71a355a9626d84df047a077ab51c57f0aee17b29f2c4d909be4ddcb5180b70afe15dc6b3820927c948e60a29238ad47182c301942b0d015a860fb94af81b208eaa33cd1b09c63552a1ac37505cd506e26d84dd08460c1a9e1c50528454de668c84e31a7d4ce61fb9694a4ef182c30c823d0fa60afc1424d678afe15dc2f44d4d8082136426e832b295e0a92699c49905cd30be26d84df28264de2518d43519f502de3018b3b016e146cb5140b7946202dc59d84d91466164c6184a31816e2a3a342c6b5167d02de59d80b7054649dc26d84d90aa630e4a1b8d330d0a06e435a8a30816f02dc6178d4d1ace506c5264d6789b2137c0e54d4d96765a94617c0b728565a7cb4b941109b613642a9825f0c1613743018683258e0cd42ab928103ce30bc6b3844f294a04aca388023017605d425f8491173a35326b3c4d9016e136c30585530c061a0c19a855703ce50acb4f941104be113c99c4d4da78632d46c08d311ace3534630813f04a60354a3353398c2e04aca3880ed1a7a12f45ce8cb51b0234c412993ba985f182c26d84d90efa154a342cb3b09b2180c6bc8c2e816f5a8405b969f09b613642a99339291502de01e945b2d42045c8db8b3b2d4e360c342849b1a2e05746de8143016e1ad460e8485170502de047834f016e318c06996aba9da02bab54c03703e632221b7c5870aee0dbab53cb3b2d4b180cb51cd7918715a8659d84db09be180c8d893792d3e077c043811b01f235e461c8cdd19f205dc68b4385866a0e120aec4df09ba0572617c6b5185d5a7eb4c9378ad3b328c1eb8d54ad3706e4699569984061f4ab4bc4d909b652a604280830aad47b626d84dd295130e626d8c3882bb05748f65695865a5342a9bc165022e05bc3f74c39aa6e149c28e8c38aa6f136426d9537185d2e465e18b9109422f3a342c60b0c06115c342552d877a54b2b1ccd0718ae33b4069813d2c715a4e0049518ad23129498a568f8d060cd4940568d837228b2b45d42d166d517607f945cad0707fc16252c78c16136426d86030aa6080c9635681866a155a963d2c70aad164e10a8592a7cb17b49e5c3332cd94c9e2be85850bd149de35a8a8ca4031abc3588b36a2e749dc5f2516f866248027ddc4490cfd27f64fe84af095212cc5008a0329a6283a470c54f0aa20232468c7f904b114b629688fb11a2113c7dd88f291a3238446d88fb0a5a3eec479968311a13eee35786b512063eec47648d18a5a234446588e111b6235c25088fb00a245bc17d825925d6490c9e58902a2df14b4029849d22e52386470852d11a2123c26648e191c223441d588ed119623ec35a88f3089e12bc46b48e191a20eac47688fb0a5a014402786b10d6a240c4799685264a0ae4227825911264c9c46b48d191f6234447688c50a5a01c402980770d621ad448188f32d0a113c12c88d711960ed417d839d095e45ba468c8c50a5a014c028802100ee232c7dd89030d5e23cc22b844f2486234417288d704b231ac25682fb11c20b6c8af4fbb9196014402791db2d0a4f9432e825911ae224c0e984af02423eea84cc65b078659fa296c49f2132232c29688db096e12d4481968108ae5a2647986af11f55a0646b807300a6014403b843b08c623441dc88fb090e2314b4085ab2d120964329853b0a2d5a262df801f00ea0bec406851b2d0f0714a7f5681804201dc174958b27971ac4476452d9196426424f852d088e5a02296d68311e601cc03b843b11ae118c47d83bd090a231435789032d0a096417d85bb0a5a20349e588e0ad0b172432c958cad07115cb40c8d1090623ea84cc8cb098612fcb42805300a2007400d804d21323bdc75081771d16058425b84b51206235c09082fb11260964b40950b11a25a0c22b88f2a13305fc84c838921415a16029804d009e3fb47f883891ce55a0e2e286b311d95a0646b807300a60144010807708760f3c1dc84630ca6145c28c851b0a7615d447094a7092e18bc94d88c4ab2314f4ac851958b464652088c111001a06fab3fc04f00a610e24a3c947128a00ba9efc65527bd59f60378258ac4f589c59d84b315e513fe31a853b09fd589e57984af2c4e2c420cfc2b7033d4c4e07b9312aa4b47aca928232a38f170c0e991c6acf7052c9a156798b4646d2b3bc79d0bf249f2b3ac20b048159ce25c86aaa52712dc1e54397867a58ec9498396ab2f05e477340ab8156565a9ebd3d7102959c61928306acdf191c25886a0ac93192cb2452e98776) (q (ReplayFast.packedGroup 6 0xd426d84dd0dc61ba437791e5061a51341888d8d060e1024091825f04ce30d469f400d837e363c1608d71027e00d402786250de21ba46b3800d190a011436192151856348c129946b021a33b40768c4118ae52f493b91fa9883137c26e803b2c8d30ae0068c851512355426c81c7044a34fa006c4d909be0034613c1cb1a45003637886e9184e35540df8d8f1ace189402782c11ae204fc01a825328d604346768005001a5174361803b0e06315c10d81ba984f0b046b88a891a4651ac9538cec8de306fc6c281bf1b1e18941608d71027e00d48f280491a7e1bc404587d28de300d40df8d8f0c4a0b046b8813f23ca012cb4e8d8c8c4b0c3418e8311184e36420dfc1bf05b333b468382d182f24a5464242978126035405641bf9a0e06fc06694fd190906fe1608d71027e068c1608d711882134c37d80f31a460b046b88a891aaa07dc09f803509b2136c26f84dd285607246cb808b290e513a079c6fb0e861be438186e5027e00d40f9825329e6043414e8297000a003407a80f30c8618946a381bb037e1f2c2cf87b505b10b0601a86f123da0b041618d551a0e04f406c92270df630ac6cb820f27960a8c1558a3724a634fc16881eb19114f662618474a6f316749ec4c2b858635540fc8d0701b204f48f680351856351a9bac1f9290d0b066838ced26f2315c160921528aa4dd41618d54985730ac16851ed809247b4b5a8d3ea6f3341c676937b02f23212378cd3b1a7e0b0c6aa8225190a4dec9bc8d3b1a7e0b0c6aa81eb00921bc401a8c5726ea58e29bcc2c31aaa34ec69f8225252e32129bac4d909be086c9ba8d22a3f705b46c94d859b1e359e06d8d068de30c3437842c1858234ee10087d285a3136c26e830d0de20b445788d97062a513a578c20f0cfa4f2a168c30d0c16186430884db0c062bc46c842c19a7e0b0466681351ace012401a8d3b05a12bc6189942f15e134ee04280c90d861bc40718d3a8de3136426d86f11b1d0b4616091fb19990b060a582d11a7e012401a84d909b60b046aa81eb044a321409480230186021406480e31a0e363c09e86c30de30c74a268d910cfa4e1a160c6f105823612378c2af0de24b5e15b80b68de3182c2bf86a885a334fc16886f1027a341a378c2751b0a00d4378822b018a32126b3c0631acd1bc637881e903d635b66918a891aa91bc6064808504ea361402484d909b61b0c6158d97270e19f46c8831d0456363c0718c8485a3097c69f80490de200d4666813501de048c2048d6d1aaa07ac8fd82d1044a32128fdd2d71a7747ec64242d18c16186430884db0c06021406480e305a234ec36152d79a0e05dc9528cec9adb35b48fdc17f1a0d47b602480471a7e09dc6664d6da38a32126b3c6f90346341a69dcd8f0622363263dc0990192030a615c30d2d7a0c54613d41b1b192bc61688d8c95a3033406c8c7a959b15fc2bb96a52d3217a2565c03d2d7529169008a4518592b2626d84d90aa62cdc61b8a2f0fda5a6a558c203279528de15196b493f3182c30192c70d0122f628f851d166d22ee0bf8c6c8e2b34ec273c17702f231a205bc8bb056202dc51b80b7117a2b4c4fc8215046a136c56584d915922bc43058603037249b438a87af09ce56f428d868115a122f645d82af15e20b1245dcc27016e2b4c05b84d9184e2b24314859b1176182c3018af10d021a0c28d85870aee137445e877d156a529c597960f155922f605b84db15962bc430585870c2e13743be844f0986131455a8abb294a11d456284831b3a0bec55848bb816e309c45d8acd15a522ee05b84d9184e2b24568862309b62b2c28f88bb0afe185c2bb84dd0c06359c2f68333117a2b4c2cd83ab155a0b9c5588b2f156a4b5c1fe848d157658dc56248bd8afe15dc45d85ed016e13646138ac90c46136c565851f0b0e185c569859b07564eac2618aad156211d45978ac5156a58dc2238aba9177309c57880b7057e22ec6158ad09177309c05b88bb117a2bc430586030d021a0c8fd8d8a959b02dc56886b5159930ae6b6866b1855362e30584d909b6180cb47868083c3136c26f81ff03c134ee65d818b18e11a163428b3a987300f426f84dd014203e40174c3589b6137c10181e0984f136c26f80b703ca309c69d80b7057530ae6b68d8b0cda5afc19a8d86984f074c12c4af1ad8e02dcb5a91ed09b2136c26f9209058630d4b4a937918720aa40e48c2b0ba2519c69a8af1184d30ae05b84d909b630aa9bcc0b72d6a0af416191ed26f130d605b96b5057a0b0c8f68c3526f35b346a84c35a3da4824b638457187130ae61a8c2b159a074c9bc56c7816e5ad48f6860b0c0619fcb638c392d9e35425f1cbe917c61ad45f356cf85860af4b66cd6b0446362ab63d1ed241158c6b638d08987330e426c84db166e58c461a56cb8416161c30b85770c060e0420080e521395b2618a83131b69507e26c84dd283d5b1e67e85051a2d5af618d83211b215aeea9b91b0ad6b136c26f940aad3b136c26e8304a89f0c146c65427a84e3272a20c3d7196d28c65188d16a82318bcb5a5239ad3a357a8f6c4db016e137c10781e128560b0c15e91ed1a3634641118d1ea3db5af433e84d909b647b495f833305865064b4b820f2822479ca15944f061a199405b84df03c25104268816d02e25aec0f885d51b463514685804924715aee6af8d552d1b) (ReplayFast.packedGroup 6 0x5145418c5d286e09dc8d680af1a5a35249b086db034e1c32091c00d0082134461386170c060caca688401022e1b4456584dd09be013c017808f09b20b9c1a783cf0fde048c64b8c8d188e522c19080af0812117421f47ef801a01040278c27252a1fba565c00d09a20caca6886170c061004368804f017a2b2a368c4d109b2137c62681cb0166033426d800d065650bc8d98d711ada50c4a6883cf184e29ec6768c6318ba312c62c8c51081607d43684ced801a309c53d80b3019a136426e832b05ce0d3ca5e86db0fa6351a626c00d09a20caca6886170c06100408b811902ca02cc0068c27065653441e786170c06100426d942f236635c4626804109b2350467691510fdd350605980d30066136c006832b285e46cca1884d909ba0b9c1a78c270082137c02680e3005e023404781e71a8131366238c4b024631326c2c0d901a6314a6a0cd6d1a8135c6b648d9b064236826b6c145026e334a6a0c6c3242a02bc6258c4d82ee3132676ca7b2862325c6468c75188e31a46438321028a07d40698cab88161b42616c04b00923502564ccab1b392a16045807503912a0e0a281431af529ee01b803318a11f4e0f387d3246128a606d94508f2736d4a318da08393010430b84d90aee137430194d105ce10041a38117236d06fe26c8ac91859044e66e8315199d03de26d8a7b150a22f42938a82816703dc0068c71022606fc0e480b288bb1b743cb41c99a2e182c2bf84d90aee137c30181c91512081c68085e91a061a042e88a288167044c0718c27283e33ec0599339254a05d2059c113037e345c26c84dd06560b9c1a794d1079e309c627941f01c60134020861709b6180c68684010e6e19a40918cdf0756024c8d68b3702321744542808d1a0207fc10596311a06308ca5a81b901661e4a0dfcc27189e00cc19594d1283e038c026861709b6180c3a58d0101aa06fc22e8d0d0802048c66f94530db646b4684804b285633ec0f88ced1a063086107909c88bb309c195874b037e313c68080d509b21374173834f29a20f3c99c8af1193a340c09f80b50db61b9c08a942b282906fe26c84df28525aca089c04d0082161c26c857709b6137c26e8d0b02260cbca538c2b1ada0b9c1e7844908ba19f499c94252366340c64e83811a12424c09f80df0132012c9e2808d005e4a040f380ed1a0203749d841139a160134020860b0afe161c2bb84df09ba180c68b81bf0bce173c99c832d284a5a5464e8c8507020f3c06f8099005e03b40898d012c82340c3408a298cd62cda089c34f1a16345c18f84d909b603740fc83a70eea1b9c3ac8113021e4e2c099813f19760234681941b0402081cb188cfb184214d40dc8a289adb136426e832f05ce0d3c6158665294e0f3c685804d0c1615fc2bb84db0c063434341831d257e172c2f680e12d964f141bc8133189e111406b920e9acf173ca0b4a8589b62a1453d4d5589b2136c5229201173636cc6df8669117a30da180c669166d03de00680f7060134fe6d483891b4103de26d91ad1a120e241c78d0b1a26136426e832b05ce0d3c6138c4f297a1b6c37394d1079e507c30b860301ee32742008175271651e465d40f7984e0caca68941f2672343462780cb006603dc68b874b2d325ac46804301801a136c18091ad1a1134ce26d91ac874346b46cc4301801a0e841804d238c2e180c95b4d07826a58d23a5c4d909b61d2a676c31329ed0c0626c84db09ba342c195941f184e53441738c4f069e00cc04880cb015e1b6c180969919fa0894680874b8bca4a02180c6e70e960f3c0228d17062a03dc6869339193a4e2c65d83011a0604fc0fd8d4686030c04666c2772d690c0668b831505de58c467e8301045610249af8d0481ef0c5402286170c0610ec9d984011a0650dc67d81f52a0232ec07b9313298a09dc682822b19f90e8600683990742343ca1281bf09b213741978d33294d32ae6d7840b19ad1dce1dc83e087430c4400683a10ee5321630b84d909ba180c17582e7065a10023b9ccdf02d21dca3d4c5cb0aad1dce0688c4f01220d74ac280ae874302f41d0847f0c2e137426c834f05d6180c173832d080201dc020953687430c440c880d107421dcc3d487750dce321499c9695079e12240ac8d05193a0af4087813f1a0532161cc860b0afe13642bb84db0c06341415e82bf037e1a0c62bc5ed0aa5310690080b6987348045cd4c2b8afe13642bb84db0aa65afc2f64c2789b21374195943485b336e46ce840f19ad0b4602780ff188106fe68b8d0d1a16182c2bf85770c0630aa006cd07037e36540068187190906fe0df8ced001a321416894791a0e05fc66641bf801a32140bc8d06801b06fc666804d001a32ac61c8d22837f0b646c7804d001a32ac1688c271b2600f407b81bf236e3654047809918ae49dc06b80af0dc21de49db8d8d064e506a16cc04d001a32ac61c82d89a4733b40bb8d0685a3341c69f8ced05a2348a69fc00d02ca32aa691cc2709a130ae33f85e70cd2173c59b4c27801a05c465546f1a8aa485437c80d303451bbe30586170dc7013c02984348c4b013499142c181ee46da0dfc0f728d1048e0268c38821b136c26e9670801b00341608d7103ee07cc6b6400d837e0b046b8813f001a33340778625021a36140914625858235c426c84df04a6309a091c0ef008e363c1608d71027e))))) (q (q (q (ReplayFast.packedGroup 6 0x1be418886e506ed0b06089804309a6310c6bb8d2901e60b02233c0092d450dde021800d00ce5a541e78d2529e635ca160c11301660a66021813d0345044e00480b301b603646ad4043801a019cb4a84db008602d622391b2808700340339425267232141a780b30012328c06c8cad008632bc18880b5074e1de438085770b0e0e040d1813719320b4427340b58012003403393390baa328a021c0b300120034033933919460364a128c85069e136426f8c271892010c65b8af1194a050c0d186f9242a02d410d9429193d010e0068067267250946428113194a0eb40214113862a002400680672672328c0fc8c27189200cc059804b01b20b02021c315001200340339339194607e46138c490166509402580d9190a0d3c020815300863194026916f040e327c10d880f02ea04dca2e8c98808700340339339065a054c02091a7194200241128ca28013003403394252672321419680410b0e15dc14c838101d21d2c0048cb708ba32b402181fb03de3294a488ca0808702cc004800d00ce4ce40218ca502860a6462480d300660cb42bb9425190a161c1c0874b196e03a41a794870db652f4a4e8c65254a326a021c0b3053200340339339001231240698033065a15dca128c850b0e0e043a58cb701d20d3c020964123fa3194027804300a652f464c8cad0db604dc1bb4009801a019c1968577284a4ce4642858705320e043a596950166002406980cd18c6311cb208a8918aa314412983ab08ae03da004c00d00ce5a541e7800908ce509499c8c85069e1b843a4848b0aee161c14c8381075615dc0068067284a4ce4642858705320e04b4a860b0afe130c22b86a718810026006829909b61c3436f8009235a3162004c70d0dbe1b44059813d001a019c1968577284a4ce4642858705320e043a5834f2d2a0f3c020809f297a02bc047800300124ec439581830226013ca0d91b701fe33ba089c4db235a044a395c067001a136c39591ad29fa33ba395cc872842324a386c00d00ce0cb42bb9425267232142c3829907021d2c1a79695079e02cc631809f297a33e4a7e8c968dd736fc0c18cdc8dbf012c059813d006a15dc0068067284a4ce4642858705320e04074834f2d2a0f3c1968041062a1b4468386c327621b9400480af18962a240278c5123fa53cc62a46d1801a019c1968577284a4ce4642858705320e043a58a8927ca48c2233c00d00ce0cb42bb9425267232142c3829907021d2c1a79695079e02cc6598c5f1b7a117409e80d31b3a012c18a8467015e00249f293b1151248c2233c00d00ce509499c82990166317c0698cb3027a53b222ecd330019027e069809f268e527214cc16901ca137c26c9377001a309c0339425267232141a79695079e0cb405980410c2e186422e80db145236946578d2919e2013404c93e52c82027c8db8d451aee1bac376810904a61d240a68489011a119c1068da71b52108414c825f025d11760b4800d00ce4ce4059845d09cf326c9bd817918c91176072944702d2039426f84d926ee00346138067065a02cc020845d23fa139c36881791972137c26c9377001a019c99c80e500820cb48fe816919c6309c67884db029a506c046820d03fe33946778cf90712296a368c0b3027a00340339695079e0cb463f8c6d191631d463481f32836321c02583110391139e059811d09cd1176059804f08ba139e27388ba88bb02cc634817919710ebe645817f19a10e8e18891e485d70454372948c8583050c644427789b2137ca229377246109766168ccd2861072607893b080cf019c00684d909ba126c24e82ea82c7136426d85270a4226d2091c04f0581045e318825c80cf02cc00680410c2e136426d84dd0c06019c19794a705ce0f3c2008119069e50ac08b8c2702c602e454281c92cda155c8d1804f009a010c02886650b9635b451481231b4634b46cd8c8d1a920c4401b83890745048e3fe8cf102ee334208bc0670c2e137400684d9294e50ac3018401022e046419782e70166161c2bb838114f61d2c6c28123075e357c68d814508ba30d413b81e91a691176006832f0aee136426e82e70b0e0e0426d845d07564afa13bc32f0e96357c26e84d9294e0f3c26d8c35025234d4a178cc3009246cc13b8d5688bb0034197857709b21374173858707021d2c0598d85294e045c1a7804109be516c017808f2d550ebe09180b300ce0034197857709b21374173858707021d2c6c28617294e180c2008117069e046402084df075e013c094802f011e02bc90a86f908ba2a0c0d1445d865e136426d92bf1a9a5ada1d7c00d0082019c19784d909ba0b9c30b8603294e100408c942b0aee161c1c083af024602cc3a58d8514f60d3c1e784db285e35b48d9845d19a634b410d80b50dbe1cac3688d7b2d42172c0bf81772d2e32349528cf28da3136426d92bf0b9608ea1d7c74b09b2136c0f396a703e207ac2ab8d1d075e346222ed43108ba086c65e82771a491176a7680b48247019c006832f0aee136426e82e70b0e0e040918c5c84ef0c4c6554123801a0cbc3a58c53285631440f88a7b01660514006832f0e96361426d91ad18b2012c1898c8880cf02cc00684d1184e2b2c03380d3252a311a033c00d0082134461386170c060caca6884010232045c368812904be137426f804f005e023c26c82e7069e02cc26d812300ce) (ReplayFast.packedGroup 6 0x16a4484886b122e246c17e82b30b8206e40e9812d121e0c1c7088fa91e7e103485b829105ea4d2481f47558d5e18922b6c2ff0ada1abc900862592d61894491475390e217f443e456d85fe15b401885a912121c2444a456d92ce1c2445642ff91d215b417f804118d6237c17f804118d61d4c3aa82db0546121c01885910c561a6c59788070a361dfc343843b089e4bc446a4755914e20d438688668ea70bfc01885a911811d2e31584a71fa10bfe35788850e960bfc491474b8d1e121c3a589cf09ae215c10a92111012582c4a4474b8e9226ec38688568e93169c3a4456d91d215b4357807d002e097c8d783cf008223c463592432b16237c3b088c124aa0b6c0e9849122011d2601f80412c311cde2d488388adb01ec03c804100fa01fc357856d134a21ec4d48c6b006226742d489130e1a21322b6c6af0c9215b41228883110a00c42d495cd10d515b61dd86af0c9218ac34780410ada220c44285c118d600c443e85910b5213544358831067608549f0456d89060eec35786490c5615b439b8749056656c44a24749890618ac01885910d351cde32482b32b6225222b6c07d002e097c8d786490d1e201c2b6930d0a66129c4a28949008231ac92189b28e570914299470f890618ac2d092ab0f991c3616d84872656332c8c4470988ae4cda382c0471a0d1bae336866b22f51b7e01e804124191b4625193148cdf14844d946258932491a2fec03f008218e42d385008a67135490f44e7877a17f4980448f8326062c7d2448b9d46063c72f44058bfe18342024467a0024d447cc445da11e55e479d444182863d7a21fc2fb2379103e22b86370cfd100e24d924887431354365871124d90dde317929a86470c1421c42df807e01042d582de85ff127492342dfab4613f431a855a85a312c42598936837b52f41c495848163035410d81bd0e121c143aa86db05be002c05840e381c60ed2160c3232c190a6632695ea83ab0ae4b3941c98b3a4fea0d3c1a722c60e248af41a7871e0e348ad410d8cde110205ac6af14d10196305857f0d4e02dc00482d5287a1a7ca1f8db280c301840b7806102d2018400686170c320424031871519bd018e01d84df09ba1892030c06301aa035c006800905aa161c2bb84db00c201940d3810d098a130c65d8d011a12343c689806727ca103c1af963107062d72032cd0b0c16185c26180b30871018603180d7001a182c30b8061086a02cc685406180c6035400680b50392019468680611975019600482d50c1615fc2c3857707060eac260848f1a021a9c03380b70e6e3552030c0d5001a0184032800909b2136c6808d0900ce4f94163840b2c620bfc5ae8bf30eae0b6c3c8843e8393018c0d3c0d7001a342a05ac4db09ba0c2a031cc4f001b003406980cd188e4a54a25400d801a31ec514400d89be003426d9413019a31ec0318c8d0166321c004800d00ce325c26f84d926ee31d4271860b09b6180c63b8505016a19fc61140b580ce19a464b4063819a31ec0598c87001200340338c9709be13649bb8c7509c600ec06484db0662018c63480b518ee14144da91fd185e31fc1338ac680c70cc400480cd18f602cc64382c7001a019c64b84df09b24ddc63a84e300760194064860b09b6013c0a691fd011a31fc0ff8c770a0a2eac031875305be0d3c1da84c323b61d7464980b7095a0bfa031c1a700ca018c38787070f62075420182930a6502d602881e123fa30ba059c4db09ba5362033c3330e95010e00582dc801b2b449bd8d84801302cc021813d006a00240068067284a4ce4642834f2d2a0f3c05a8c271b0a072422e82990df21bec0898c5326ea316214cc0b3001a02d461380091b0a0a620e4c0b3001a02d461380091b0a010c09e82c103925234059800d00ce4ce4a1280091b0a010c09e8c85069e5a541e786e50226045462a8253285631420e4c0b3001a019c99c9425016a309c0048d85008604f4642834f2d2a0f3c0e442c1816600340339339284a02d461380091b0a010c09e8c85069e5a541e78af10393318ca468113a42a1b94b4980ae816b00240068067284a4ce464285870aee0e0408982c1016a0b446d48d6b039207dc6c142d1816a00241bb82d103f607e46a94377801a136c18f831507410b46089800d00ce010cb4a83cf28ee02ca05ac5770582044c0068067284a4ce46428587070202d416883770393119c025831103910b4600484db09be079c0ef9444839302cc021813d001a019cb4a83cf0392341c67c82d119b90dde05a848b0622012c03381530aee00241608113001a509499c8c850b0e0e040598043027a0d3cb4a83cf065a010405c91a704ee0724683837719ce0b44661448b816a019c0a9857700120b04089800d284a4ce46428587070202cc021813d069e5a541e7832d0082136c23380b9234e510c1bb84472366355a233c00d00ce0cb40598da12842506c3754377806a0c7c2e983a70eea1b9ca3a40b580ce054c2bb800905820034a129339190a161c1c09695065a010426d8d5b1b5207e405c91a71a8a01241bb8315016a36621bbc0b3001a019ca129339022615dc64285870702010c09e9695079e07246838cf105a23342160c067001a0b0433e96b68583044c00680672d2a0cb426c84db08ce154c2ab844903ce08248d982c10166010c09e800d00ce5a541e781a328ee)) (q (ReplayFast.packedGroup 6 0xd32464c6172bfa0022460c693251522eeb2491cf2be522d694a8848915b135431882450fcd229e30b860d0c261814ae8489580260cc48f9455f8d1a157a448c5bb2a590e8e02583a2911b1a44974411381a6044a1a9c68d06a522269009172872f12841cb48858d1a4652441c1430345158e31592608433158c10c47e58c8e1f9243fc62b1fa1045e2cf81168bfb012c2fe412d873a04b20eac65b03a921f61cc8d6690f718bc66a48778b762f42438c59d2c7921be2ce8c2890d71294980475383121d4a434c65b2ce5219e12595988f230efc3c844bb89764262430c5a92c41216e31395d690af1a34ac748538d1e582a426c6312475212615b95e28b9b1a442e6484387624e5a41cc03928f520de5bd8008802b165cabd400386b2001c36d80af0006002c00a43a381b60e8a41ac3bd082e4cbc3b6878a906359a440a456f8ae215bc34883bb25d25722407c1791ce5200e1df844904ad1ff60c281971f3d1fbe1ec80ef026a4e723e2c5ff0c0a10d23d8ce0d21420d64847476180a6013c1e187608f23014c02784490ec3195421a475d86ba37323abcded06ba3f923aacfef07123fca3a9c04d009e1d260c281811ce91cde029804d21463a8c1c4909a8dbf1f349ed917c8d97108497e42798296040c13c8129025e10b4990466f8a8249022fec31500f115ce18b803901b6050c361455d87ee54f2206c3bf0caa4812201c0850106156a1d0c6410b6a0bec29083618a0e1f141c842ff85064cec14342df8c4218b440142578c6e1002113c0d32939088e18b831f22c1069e01a80331bb104b619c85b5072101fe113822521fd01f67658ebf04463b9203dc6550c6e3eea03cc0372695010674a9053044a417a01fc013011a47f41068680807b169c2a294fe8077504c14440318026013c63c40198c56120c9558c00802f14fc2f3401580720d6418b92ce8027095c00c807f0d9600548fc807d034e00c400b8557007a004c35a803f0076230201fc0c1129100f6365801523f2095c0d38031081a00f401d89cf0a3a26ea01dc01500761b2a01ec91b0a3a245a00bc6cb002a47e40d3803100fa01fc16f88c080270054009807901863ba400b807d0d9600548fc81df002601e4061812d007a00fc7608eb71cb6088c1298ecf05863b6a00cc07f0d9600548fc807d04ae069c0968031124e274c16f89c10aae14742b9885a802b23dc00a82570d6a23c200ac0410d960ae403d80150252095c17f83a1080601fc00c830504b2004c03c80c306c2253c4c980c105f60484736436183a619342db812d048a1a3431688c9119e23541dc947c80831b2c15c8890807700ec02093252a3615d42c1855d09820e0a12bc03111d1069e464807900fe00c41a783b50d96004c061807b002a095c0d3885310b60e7435a8857264a0e8415c812b109220d406081211cdd069e12b8079006201f4120807f069e0ed4365801301860064020821525d60c140d38361018217f21c7c38f223117f601d803f1ba23abc10d8ec886c3169419c812d00620e741ab89db13961a3431695b90d35095e12b86cb025a00c41ce89db0c5a12e425b898b2c6e269212bc49f018201e4018807d0482170c19c807f069e0ed400980c3025a00f401d803f00823bb46e88eaf1caa17f4764839306c2086c12b87692662216a2fec03b00823bb41af8dd089fb06140cb8f9484c3094c820412d8062220c2db8889025a223403c8013003201fc35a8885018621bc06082ff10fe0c14130933510e20e8443b84af05f63bec77c85cf096e4a2443d43a18ca201fc00c82ff060a01ec00a81d50972113c9fc42ff802e006403f94950742544a130c031110621bc060801300f2030c03e807f0aae0b7c12082ff10d60ed41ce8ec8806304b403d8079008201f403f886904c231ac01885a909fa56ec4f58861240e24b434682150e1a0d4c4bc85bd0c6e4fac4eb44fd84c2100c1308869106e233c03e8017235e490c01885a9008231ac01f84fd116a27044e989270372074c16d90b489fb00c42d4804118d6237c38688c084c304b413095bb11fd0986337886904c2237c09685a72b4623fc2ff8ade84c3224412288f10c4e098446785fd11bd09863219271007e010446f88d90b4e1d2427e82610776146caf5466f8cde1b2cadd88908d9704b447f466f90d223c409688ff052601f400b825f235e091431888372476146c28f95670ec1189634682150b7a0d4a206c40d0cdd15ce03c803f00fa08e40dc8241218915b60e99648834f069c7768ef1070e3baa24cc39d15391036293851f13950e8697584b906050c1e2cf83a0825b04b447b42ff910608e441842fd86ba4442096c6b105fe04b44b38403240104b609682ff060e10342fe86af05fa100c44242fd8d5e0bf4201885685fb1704357868f00f601e401e804100fa01fc10a8353137618dc17e86df13061b444ce43538b4213541a9440d8d5e04b42d082ff0d1e0104438896b0b8231ac4af84d5108608541a9c1b9081a462424c932b1012492c1a987e289330d441af96c50ae510362d087b50f7e1ebc3658719100e08841aa932a86a70d4c11043078c5218b43a942918b8a5642096c12d05fe1abc148873700621892096c2ff0ada04b4148c967123e480424c9248825b01f400b825f235e01ec01e803b002a006401f804100fe1d549218c6b0062) (ReplayFast.packedGroup 6 0x146c39a868305460a3c28387f910ee1f0c451872f00b9141e44f82b10a0d1cd625b849f0a3610ec22b88d305f621dc40683b912b5147632886930c6a146c28e84570072002401b80350e32234c46382fb1e8e13d47b64719a12e54f228ed32505720abc3288683051e133c94a851d0a6f2264275886c8a3b030428382fb095e3be2283c89f10ea13ae12291f086d31944349851c843f096426b80390012087c349865106d2146c27586350a9615144a180c10a0e147622781d5097256b492d96428a0f250c12c80330612262417d84af10ee268c25b8e3b26f63be2275c93d136e584456f898110ee266a1b4c8dd266a194412c86351af219fc340846108be113c97e82a925f60c241b48c6b0b4e171c42185e686d3250c54f8fb91311087e3468033006e00e44e2882f13be1514283885f12a624ac2d1821506725714388875f043e548c1b4405991de000402c893d09d614dc25889350caa49bc28e4537889e12c449a44eb84b200044778059127a16e4322882909d62414283851d8d62250a283c6350a8a57b4965840708c2259a275c033006e168435889432a1a226441e82b3042a1a8440a924b0441017601b8035051e017443c40598002016446e43678d1a0eec964924480bb18b44c940598d6209644778367095a0bec31a864500b2146c2a287f90f921e3402e88ab0546195c341877d087646f44b2405d8ff2472c409931c80b70a3c343405991de18d46bc86b104b20d9c00084ad0c8a4d5425682fb0b72191426b805900be017440a88130eda1f1c3c485070a6e1d643d987750f2e016c0908833042a030442983a70729016e02d805f082e10541dc844487c70acc45d436786ce1ac44c4950d113e1ffc42343678c6a113c32a868324de0a3c15186b1006e00d445588810c5a091412d872d23024c72000c8ef0e3216741a784e104b200cc01c84eb0c52257c3de87bf0eca1cd441288410ee6000422b863706ce123497382c107c224d419c92c106d10f8632a957086cf00dc01a897d11461a2443c828f1325000638c825909d620943b9859d12be1ef43b288410f061ed43e08629006600e4415836d06ce25e419b85690002255ca94895a8003016402d805f00ba00e401a83e307c2110c2fb87970eee00041d2851d0a0d20ae23f848712ae256c2278655244612d49f69515098d1dce2ce895f0f7a1e0c3b287b50f8218a412c803300721dcc416833912f22f4c3fc836908fe146c1cc84d108ae118422f882b0be2259242ac4b1233521060198039067612141b6482d8b3a257c12c882d0f6a46044204773807200d43b948418fee254a416c59d12be1ef43b287b50f821e7431480370ca220b444c8b3328c224e456f8942905b25e43fc9649090e146c99a81d31139209627586290b3a257c3de87650f061ed43e08039006a20944168773890e1dca416c65705461df44664825904a195c151877d119a016402d805f00ba00cc01c848706da25e41f185690876110c34387970a36000428348258cae0a8c3be85f70c8a192c4128977090e55f2412c65705461df401c95bb03aa24d44c48957090e0052275c825116613ac318888690471ed43e0806e89d7167401b803909d61ef43c1882d08ae208c4b8482d8b3a00e401b84eb0f7e1cd441687b50f824ca4343482d806e00d41478993110d209601980370546195c3be897110de4ccc31789ab0f6a1ef48c087c10f06208c41289e9096e0ae4992482585461a1c28d86570d061fac17787f725a62642411c039006a10ec22783df0772264238cc85511ea096401c80350b3618a44af87b50f7a46043c188bf0e3225ac411843b089e0f7c1db83b912fa4a3425b849f1049208e2cd862912be1ef43c1849d12d60f3c3da87c11082208a412c9970c8a4d52411c4e104b2267441188610d0e4a042ab820304121a1c28d806f104a22ac45193e9113e2f4c44c4825806600dc01a86570d06181c14491b11bb63cfc7a0937b044a392a411c4e104b201d4416855729f21a1c15188248e33127438c8457104626761d584d09047166c314895f0f6a12744ce87bf0e6a1f042708822933b115c420c3a909a1208e22b9337006e00d44208687051e218441188251327091412d486185560aa449384d09083096428d92bf00de1df445586510d6222e238cc59b12be12743df871909c221844b283d1108121864158861075602e46d6890908c2117c2a885f092d7120c4c9485593c2166c4af87bf0e322154019803712d5264e1dd957c93170ef432395b0930712dc2494979806600e4aad496b842a08824b3c2ab0d0d257e01b80390c5213aa1e8c033006e577a07ac0f507a2043a14bc0d503d6331414b494f8c960bec2dd84a1067a0ef48e48390824745b41ac8e388027004c0914949802645ba0aec01302b9238600988e0928b004c94944f9802613e22f8c0130be124b600995208693004c1a443cb80260f2a493c013233d248e009951e923f004c8ff491b802647f248bc0132331244e00993f6921f004c92e42a580260a92484c013190120160098804880f004c203402f802600ba046c013011923fe009919c91ef04ec65542fd91ee0bf488e835922250bf61af82fc91ef389471183571c4123c61ac8df291d3183c34148df935e26544a8887713a922ee0e988ba91b307ac0fb90f291ab0acc55048cf814e))) (q (q (ReplayFast.packedGroup 6 0x52fc7ec4ad182fe060c7664acb9cca061c7e24ac7828604dc7884a85a6ce4d947644a83a0c6173c83549a99eb2173c7a949979352265c722499b8656266a2fece611cee17f47364a7b9d263e540cc906893db13f40bf8fbe93cf034c0668dc693cb279c4f286b313d9266e073899a94b70cbc16482c10a760c124f3c5cb24021ad44f3458b8af2162c1c04a299e6e3c540bf8e5493d73cdc79281791ca927a67888f2f02fe393a4d9c13d1365278609f93a70539277e7238f1d02fe3c2a4edc0cf1d39275e2ad968501192626133898893a73a1c4e7c17f1f15272e0228e6c938b033c06a8dc29383403c7d3818b1d4923de02388f6937f061c0bf8ff89377061c0bf8f1a936f05fc6fa49b3828204d47d049ab826e051478b49a982fe061478949a5830239da4d1c17f030a3f824cdd4812981265e0c08e5085d704f417549938baa38f24c8c5d51eed262609f93b90229260631a918e92fb00e496749798aee161c1bf49778092011474849718096012482c496b92d644240f890ce92d707cc0fb90c292cf259c4b581f903d643da4b5c96721d207bc886496783da07ec0fb90ee92cb37fc0f68e028ae701146f58fd51fc23f6404881fb293e48542b9495f82865aa24adc1f32961255e14981d3108d254e7c2900102fe3a024a6c94d032205ec0c68e5e929b119c0bc81771cd1123e245848f02ee05f473a448b929a123c245494d9cf23df40cc900c92930e241d2412387322524091915c92930d741ab8e3687d718741f582cc80070c5c00149438522096239ec1d3095e0bec39e493d83a604847db49398b764f3249ac3bd256a58ea3e5c7cb07620ecc40288ff047a0b12235c48308d646e490845858b1a161425b962a8e7b03042e191eb2a4a1cf42b89644926301344a441ad835a0712495c141028a051c7974111827e094c0884917826a51b2482c451122d123e0bc848e91df021caec41af89b21404a958029035e4db246ec721267d234e73e8ffd02fe3e02466c1b924da48dc99948c7a1b244bc1298f6891770bec3f38787237915ae2b593f4849b009412648b9823a1c5c0bb817f1d1522ce845835f1c1122ae71983592285228e8158f2704a6405a27ac4f527a5227e6f18e3304a6386a126c0230499227628d8d7891330cf48e1420380a2080c0464299848a0a62421c82f2a620b9442148878c925732440c1cd27a60aa43434879835e072a317c62f0c662a0243ac08501160902437c86f0baa174481b486fa036173c80f486d8ba2447a42ac039006e00cc70a4853856e2a92423c64904d5210e0d785009083146c02d483da0da41141298f30906700b410b482f805600b4126482d9f1e05fc74644e39056138c895482b9ed6094c898482989c60c6c9ae48259522091451c48219482091454c47f5954a091452647cb87660ec447f86870bca0b123e4c0c7018a009404191ae8f8307dc64443fd8c3a0ff416a80088f7f4f3c3d147b3ab1a27423bdd36b14fa18cc5ea4773a93211ec07e811a8a23144410194648ecb0b941738639080115a62ea80dd074d15962b485652b951d6626c86350c391cd6329853b0e6718d434047319652292499e8a0a813b027405d41d983b21504330472f841a07fc914472d880e17b2311c6230fea19c22a5c5a70bd914de34896328a3b19d4b0e4379806600dc01c80351e92376c1bc8f448a0f38e470e85051c8113ae2a285e687bf1954227926e86d318dc22b86510d05096e07383b4843f00cc01b8e171c32102c6f3412dac2e132202ec3b309a10166a2f87ea8003096400088ef00b226fc31a805d13d219444a6812d0cfe1a0c443851b051e0a8c45982b109d504b62dd843b08ae113c4b889910772192c17d84af101a46f428d878b1af21f1c8e388b280bb23bc12c800100b226fc32285b900ba2644096821f0a3610ec22b8971077225342dc82fb095a203210fc45712e20ee421d86351af222cc258812123aa2152096c25900b223bc00089bf00ba26442dc86450c6a087c6bc868711660a3c0968886843f01744c886350a36087c3418657116616e49878854843f16e4322828f0546221c459812d848a0ad4090922110a9017631a844f0caa482c34188870a360a3c15188b3056a0174409931d129901761228645006e00d4398873b04b609b4319811d12e20efc410405991de000402c821f04b2017428389c50c6a04b49058996825b18d46bc88b90a3a193426b83df12ee115c94c868712560da4399876d12a60bec257812c87bf0ee41ef451d848a222a1efc62b0d1a00e401a87cb0e5a1dec1b4929f07bd141e12c803900121a4c328933511ba18d46bc867f0d0210ec22f844f25f60c2438c88d3006a141c498889d05f6074c7a745078c961a3426b8039001200d431583b907be1e043bd87c70f96090c30e8507113209144364507806600e401a82fb0ff23db46f092ed0b9e0dd47b8405d843e017446e43d1896e4b7c118c5832ca9017628d82590b6218d402e895307a225dc11882a30cae1a0c21d844f132e0bec1dc962287a3017422b9337046322e44a9851b04b2030415882310472217a1b4c037006a0a3c445862d04b501762a586350a36165412c85b1007200241b483090a3a12dc02e89390a0e115c498862b12d61e0492583d11079141e3288683051e0a8c44c82b10a6d017625b86510c6a) (ReplayFast.packedGroup 6 0x1d1a07ec0fd15051d1e07d85cb08aa05d49bd8db925fa0ae43a38991a3f24af4162474790de2a0c0bd8ca302f23642292c9a90ba2264207ec5250ba22b1a07dc74701f6522c15f815108ae046c01191ef08cd03ee261874729161a4c22b8d8f02a2046c01180fd01f61d444e985d10186020c6d993bf04562a0a6c7d48b02a2046c01180c71b2d36362ea82fc99db363c6c64c5f8baa419a3ddc7bb18be05e40bb8e6a99a72a0c33e93d30baa09824e9ccd319da274a3a3c4bf0e8e33c60ba93712ab2008ca9c82bf08cd1d1e23084bf09861944349817526f636e4a3492fd020600ac0808759291e1d1c65193c11916342c0bc8cf099472a0c43781791b291d1e26186931b8e1a9413f85d51b9a328c2e58747027a376c9e083850012079c5424ddb90de05e45e94dcd95064f042ea8d009b8f1a4ca8d857f27822a0c437817902f636426dcc17526f6364e6cb8d929b1f17546c7422b845621ba6d9c5cb09b61364b40887c9b271c5c6c989d29b2f17544694d959d92174477f4d9399da22e26c8c5d51d890fae8c6884307d5363e2e791269b1b44742e891769997438c6658f749ab708249724ced82f205dc2ea8e6e99a7175438b48d391a622e645c817902ee399245cce9303163e52407c0e1007d1c5e7cf8e9d0316401a115c1771fe901fe67688b9101e1c5a03ec07f00fa08ac887487da82e21f42e88d5a9507429454143efa07605dc7fb43e599a60fc41f283ef12f21872669c8c919a536167d181971d412b1e563903302ee3f8269ac9bf1a6a39da6bdd03503063e226bbc09b017535c6b4a8d669adb09240d893729ad7011c7f642e3a5c20b8c96e438f871e3b226b3c5770b0e0dea1c1c5770b0e0e0a115c22b21d5355e7d390ad031e403a6aad37b08cd35368ba81831fe11c161888705297205fc77549cb808e272a6a0c32d2a8534d60c18f0899e7022c6794d3380ee01cc2314d1b810a02042314d07866a156c679c08708c533b645c8f8c99cf0f246404c5598aa060c0bb901c99cb054c156412b829a04aa671cffd20063ffc80281f710712db67d19083031a402a563c17b03023e4203fc07f00f904ae349812b25fa197499045278a4e14845b64135958e04d266ac3270611334e9cc837c90f35214a408160905720ac86d43e790f2520c3ac42e787ce31941734cd186360c548ad4ccd8cba0a12058c35f0161332e1299140995f32bc79b42619e5a098482f4cc59ea6441c12990c0942b16542cc8a14997320f492b819d239a3a3a3f6c7ed2a9a3092657d07304a6412a655c259162a2bdc4a78b209947012c02480451d7931de0128c769847308c7fa4c99806a00e40198dde95a32b4464c4ca1830205fc7704c9f826e050c7e949cb8096272a382c311062e3f8a09ac1351e1a04e479745258a4a05ec0bb8fbe8a4b40640c08f8088831494291870508823f2c3728c9a8ba731b409b81431f7a174c7e94c4786be311a64dd38b29e63eba568c0d915a1326656880dd01aa3822649cc81069932363728113271637da642c035006e00cc6ed4c81804e558263fcc7f02ee05f47fc4c7f9f22060c81e4c7b94625acc5024c238df21b9437d80352716521c7f545299d4a14a47d3452f9fea06048aa4529832e421a111c3110445148e294852f0a46308a600cc0103e607ec87344418d861c1422048c98c0623224a9c26504d2414a233c95308cd31e610b8c778052058263acc65060931b609b81431f9531a632e82fe98cb137491e40f1826a03c2613c047184d317e741817f1f0d31767c78c2f830e3972078d3b10e0a03c47be47fd9cde1ff47ec4a858072036c617494d81b22a12233c467129a39e40cb8f7c98b3098c7c949db93b62a1262acf8102fa3f12629c1770302060c8184ac7827a2b1a628c1f103ee410a4edc0dd13b5313610689d6988f001c623800a8db707140168302801700e46a386db06be51fc00592ce988f1b6c9da4c43a9d200ba43cc8790396137c30e4c4183ce50244b34c2f862e3222614c1f304a6278248bc24d02c103be077835f122d309e02480451cc5300686781f5229116c62d894ca8a63011c29849df80a207fc0464079a69a37f202ac055063e30041298fd302fe3b6a02ac9df00aa309c03c8fd303ea3eaa03cd38b0dd205fc76d80791d51309e0f981fb18033ed40bf8eb693bf00d438289df04a63f3c7338de9297e011466249df8e0a00d46f38e611f620d7402281130d85262676881811ccd25960228e728ea3418c80d81771f811d1e7968f1f02f239322b9cc0113bd069e38281a70a63011472f4441808a39ba0d3c035289104564958440808703440d3897700863c3479b8f2f1e663cac09c8267062e07b43a34043826a045437485310086416c7cf907303da2622298cf9b20de415c077826703da4eea021c7510dba0c5ca5c804312c904d609f813d026a3e5a295c17f030a15cc7e445258a6214ac2928c2280870d64021949e980330040bc81771c893006786818b1c91254e4a68953030a060472e4bf38b9e3f1a5e9cec90b9e3b3a5e8ce290b9e388a568cad101a6036c7114ad19c02035c83149e793ce3a4c0658e0081a32f440688bd295972b445654b5d96ba3a72068c0d701a2370a5e9ce0901963a725e8c0d301b603346e84bab8106030a5bdc48f13bd2d763fe907e965f06140bf8fdd1bd6)) (q (ReplayFast.packedGroup 6 0x20c0d18c890df61bfc1cf87430fba19dc2ab829d05361adc42182450d1a18b43ac869b076e201c986825881df088c0219325252e1a74975865119aa4a8c2ba845728e20ae415e8ce725763b6409a8c991396199434985cb08be13341da8083019203bc0d186fb0dfe1d0c3ee86b70d1a1a5c56581f70ba2322414e829b073e19dc2ab88430eb20edc1f2848704720a6450e43e584720a64509439f937e3bec1878ef281df554c79e80ef1d320d7c1ec8b4d095e2d0a077d091213603bc7d24385959629ea111c043264a0afc02182230cee05d42628385044e1f5c651438590de2a0c0be91288447010c99282bf02ea131402192eb08c2117c22b92a30afe15d499286510d26172c15c82bd277a1a041f58223018a364a174c48b0e2e173c63f422381d652a406380252a5506be62a955681f70c3c4af405586ba0d5c703404381f6059407d816901f64a5c02181af01f6172c24e805509862f4432c85c909b61a4c1be82e925c2088a174c37d0b5613c4ace955e80ab010c24e84c301f6010c276869306fa0b5400484b700aa1a8c6408d6507ea0f949c782e880ab010c1be92e1096e0cb49cf80fb035e51e4354865d00aa054c28e83cf19ca082c1cf405581f651e40d78043069e13b41be92e1096e04d41f4899700aa32046b2405587d213bc1c280352b4e03441e781a305d64a0c37c805508823232276c043069e06bc94c84c3097e0df419684630266054c27682bf0a4914ae6f8817f1ba114960688a831326068c37c9215297a35a46ca44ed8b9623bc1624223866a53c20e3c9d31f81010e07d84b718ee3204a4785cb035e130ca3c929701a2272c0218cf31a364aec64c81c70d461a9415e82b9057e04d4a0381df1a0e259c5418c8904463654668817f1fe9071e2e5852b04822a0c2778384808712fc464845508b20f3c07d84b718ee3204a4785cb035e130ca3c869301a2272c29294f10a5618e435186a5057a0ae415f955f038e04d4a0394db09da32142ad81e70086068c64486f90dfa1b94382840594524e2c64d8fca80871014021452581a231dc1cf82bf0586541c09a83e903461be437e92150dca265c597938b0bf913de0d684f70b1d0e7e0688a83132603ac43c81e70a4a04f4a3b81a30df21b94089938b073e308a295d1f9066a47744c844ef8baa1744297438587d227b45e941af81f605a407d81af0cf6115c15e84b70ca21a4ca8d857f271e0b8c30e82a3122d06be22f8457097e130c25b865101f651e434985cb070a15d42e486a5273e335494b8c8125760b142778677035e4a02277c0d10cca04d44c0928307d2265c0d1852b0df61bf44c485fd0e86256c0c08eaa87d314a42e78b5c870b0e1431a860308ae12fc26184b701f61a4c2e58c811aca0df446785ad29d231e42c743858ca21a0407d9479026a118422f8457097e130c25b86930b963204a4781c7190a0fa426c80092d2a50c403096971b1627e41c292a503ce109c4d48d0b193a334c1ec8042884f00246448a85061e36621f4d51b01f619443408457096e1a4c9c782e3277e0ba615c8916838f082443c96972abe13bc0e3838485c711c4a9741ff85621cf207dc5cb01f6130c25f81ff02a2522c4ed86a305d2109c19a8bd108c60b8c1be937b07d2364a213d48b02a2172c2138cf31a36118c196837d26f609046c94427a91605442e5845507ee0df49bd80b90e2e364c3dd8d9101b6277c1208039062e309c0f3820b193e3222174c69308ae117c6b8842726f6363c6b88ccd05d1109e2138cd508ae1a4c6b8948b1b1e364c38b89cb08ae1a4c6b8845f0b96333417480b919e2090434081e7237e1eec6c88c9f150936462e789c0884f115c3498d7108be05446c795a7084e0c0a6c7c6770e31327e64f85cf18d90ba61be82e9005654f2678c457296e545a666c635212e545c34049db83fe522c0a884bf098603ec4ed8bf326f60df462fc3f72c392fcea45846697a30cd4683855b0412462a4edc4bf0986546c6aa939e83ff130c5f9937b03fe0ae497e8c5e880b09842ea8cae83ff2fcc07d80b9097e33c49bd84c3080a0b0c0ff4405a3f2172c162939b10fa276c20283f50256119a4edc15319e6118c156832d0cba2f420ffc9db08ce07fca3492fd020233326c6c02328d1276e4ed84669ad317545e949dba8d2053497e94850cba0cb44ed4cf197e603ec22f8461017233c4027946925fa23fc08082b9058a277c9b94cf197e64dec2618c5e87cf0f9ca5d4c5f88ce313615f8d9297e712fc0ba4bd1aa8e0af435449dbaa8e1aa22afc62b0abd1c5638a96ae939f5ac463849c581b22712202d547080a1aa24a6c3f702de0df23a8c5752c091d1e4a689da8e2f1c5c3a38179139d1d1e74381771cdd174e15182b918d10fa60728c4c807f039401f4227950621bc0bb8227045717545f9422795061d442e8822a81f71d1ca4580fb01fb0afc8e2846681f71d1c0a885cb01f6130c34984bf291603f419a8463132230ac1fc83e90d460ae430e824d018e364a07ed48b02a2089c231832d01f9089ea4583f701fb05bc541886f15a2089c90a86f9034603f415e85d2844f264c0498ced28fe089c17e8d8d0ba245924ebc0830189264e5e885d11325274e2e88ff48e8f12fc67880fb09861d1c68d8cf30b9605d49bd8d69066a275c0a68d929353317c85047478986) (q (ReplayFast.packedGroup 6 0x40c40c28e8c98ff31fc6298f8f03123e120c7c18f032a3e6264acfff032241b2646c10104fa04c2621c5dd188531fe0bd81771fbd31ce639902d02f23b8a639c17b030a3a22637c9bb1cb126de70789b71bad31a67738fdf02fe421250eca1d1b0a56a262ecf672299051e09d814698ab07eca434147828e3e5a628c143026e3f3230ad00d031a3e92304c6090c2a0a1a621c5e316f5310675a8fb302fe4142617cc2f1675095e1e08256985f0ad454f4c238c5a18ac53542ff8cae0bfa600c2b71675025e04b80950fc52fde0c081851ce1141e019850704b12fb60738d7697a704e47d04a638c5618a43168a6297a30a8c34349918b4626425dbc2b515452e66150829f01192e5631b92e6905307d44144b7b81ce02724c0c54f13012dc675181971f492db615c91f918d25a0c1414b4d83f207c40f590ba966b17144ed8cd8965f00241af835718b52bfe16095ab23592b2e63b8c8101fe310a542c3150636457253dcf831cfe05fc7ff4a15942a2db241cc7bb19c620e474d818b1f39287650e818102fe3b9250ecfdd030a39ca50aca15030205dc8174a159f1a05ec7ee4a1386220c5c8ae49ed93da419c06a8e0c93db03640698e2493cf310460049db866a0cc42f749d380120c6c1878da0813f0d6404f49bf85120aea4d5cf0502f240ea4d4c57b0b0617b2312cad7147a27fc57f862504b1269656d8a0316321c34520487f8b3621fa4c8c59b140926062a294ef11c10d0e1a18380901f013440743238a2a0c8a1a1c3432ad518e683c86391fee05fc782496783263a5a4adce5f044a3e4a48bc82d1d3622ce7ce818b200920b64168e8502fe3e22416c17902ee39b2245c48f091620b40c18c2e845708ac68a8ce1032631ca115c22b19ee061c637422b82f205f464a41c78456071a1a4d5bf0691224611c8a0e8007035c00141bd862206f2437c6911121045609e8114891f055c247486d8d22566a421c4a92bc1142e325850a8fdf07a49bf47d9827a26aa1f0c44f07c11ec610381c48ea300d497943618b760d820dec0d703791cf685581871e0d13f6adb84fd1cca06047494733acae37aa31cc183030e39ca2fec17d030e3a2a2d6c1d7051114a629489a31349155e02580451ded1536884825321850f9e63283e68a5f012c6b54527841206d2292c5ff2b5d148e702821b208913b631b8680819f033c75044419c9a3b0c1298ea6880744a4436917887e7033406c8eca87e318e49e343ef8dca4e2c0898dee86ff314482081f320bd03be29380ee86e72edc1b984a709462e621b9cba5095a2fb2174c2e9172a2c62174cbf71819015602a87b0848338b41ae835f2269089e0fe92e50509015602a88b2841b04f47b041a7806a1f620b5c16b07de05f40c18f8c82d7402c7d1818f215104aea7e84cc81df51645b84043808603bc0a892eb0b9605ac0d3812b041a540caf7816729164714174420d81de05bc07783f307ee172c02181a708821d4415f86ac834f05ac0778151034e540c2e5804325d6341caf781672916089a0d3c16b00864bac07785cb041a522c9bd85ad034d083607783f307ee05ac02192eb0b96522c10681a7808603bca4583f302d64bac2e5824101c6069c28e4241808603bc1f984cc841b2f441be83ad0a99069e19a84030a5d038e19880e282d7069c077817100864a8c2bf80ef0d26194422b8d8f008603bca4584cd252a1472077c0ef0086155a095c33523b903be2e580ef06e61314021812b238a03940b582e9041a09021b9c04325d60dfc1a780ef025633548e2837306ea05a403f8b7b091e122c3dd8d7b0fde31721bfc12b0086172c27684cc834f010c15f9324825703bc09584c526f605ac6c9412b86e60cc402180ef034e04ac97585cb26f616b41da41a781de010c97585cb264a4dec66a81a70662039c1da84c5069e0dd41c2816909160af406c8ed903ee01fc5bd848f09161eec09e8d7b07b220e20d3c04301de4dec6c9816b099904ae07384cc81df010c34980ef0a4a069c0a692fd2a72197408086a70afe04ac1f88463065a0dfa1f8c57f27320fc43a841a78a4a127402185cb01de4bac2928bd1034e33cc68d8523048214720d3c043034e148e94a84cc834f14942e580ef00864bac5e8929909260f3c2fe84cd08aa11641d689df184e05d415f82c310f231dca8381e7190a13bc76c85230cd6069c3998997019a034c6148dc48e673b6479e8cb913c1069e09a8c891e7a32e40d345fd8a4a172c077804325d616b65e8851c8a4b010c2928557a9924bf2292c0ef0b9614942ab849b19e6346c12045578b96149427683728a4b010c97580ef0b96149468d8d070a9b031428e452581de010c97585cb0a4a0cd4201849b0a5f0ed426645258936010c0ba92970a3b0e142e884ef9a6a558a276c33116691106266845516690fae63f8d5687cb445c2ea916486e7010c26640ef8086115c07792a306fe4c9415e85830aea19441f2837302ea1184673956507d618d427d854d0a5a249a1f5cd6527221cca1bfc5830aea1d44262837e87d327144f343e5808603bc951849d273d088e19d801881df010c99282bf044605b4077439f892221e2077c043264a088ca3892eb19aa4a5c4e582b908ae4a8c2ba86510cca1a4c34e85cb19ce4aec64c82bd026a285476c80ef20f244944e281f70baa17446a68331076a) (ReplayFast.packedGroup 6 0x516c93a40eda856347426d84dd23ea002416a84df28325a5c9638c2d076a0dbc017938d01da273c006847d001200e464481a3061e1be465686e507b25462366c60b0afe180c366868110e60af4a8d487381ba00c422b857f0aee17b400482d51ace1b3443e887302ba133422784bc90e7002426c896912420b6c4dc46cd81ba13342bf85770bda00c426d84dd089e47d4332867d28565064b4b8d1d02ba12f434e951b00860ae497e80c50d991e5e2698d0f1afa32cc697820d001a03cc0d140dd82e200c426287970c16180c06e868088fb04f40a18ca481bb00c423e816d01b911f62bf84d90aee136c54482090bda5a0206ec0dd0f2e00c46c583350c16180c230880f080e013c38a40dd8f2e15fc2bb85ed1a3a03743cb89f90062182c2bf85870c2e136c26e844f097e35d48fa847d016e30b443980090072344c6c08cb5027e109a3cbc16d00621314018867d0afe15dc2f394370cca182c2c3861709b6137422784bf1aea47d423e80b704ba1e5c439c4a30d622e6a3cbc0090072344c6d38dbf196a34c400685cf19a91d469f28c2c854f348c6868c9d19be33ac439875081ab003468080d5189d07ae1e983d91961059ea208db481bb003468580dd1a0100c630586030d0600c4153814f02cd00c66948c8700120b5430584d909b6180c33f8dbb00ce083c95f83b3016600c412e8c7100c250ac51b879703d607a491c8d2c9223002426c891112b20b6c4c242a78c16180c3418c87054e053c30584d909b6180c33f8dbb041e4afc1d9891f0062354a67dc33906c10a9e30586030d06321c332860b09b215dc26d84df0c0650dc33f8dbb00ce083c95f83b3016600c412e8c7100c21c5402682a72816347c3cb4c719b3600220dec00905aa342c62780551a1206f4638416781f2184408d816707f907a667d81e919f934b633280090072068c64486fb243a356469681e91a91354e02687148f2f34a433280090072479464487971a1a33ac6ac4d1f801207acb468d5e9a3b347cb5381f11a39351600483170632368a694d457287533ae00482d5284d329e5e68b8f17ba21dc5e04c878c06182c341857f09a205b40b882bd2a364b5c33280091b0e329c40c8cea8d9b32eca188061001200e469486cd061e321c667817f1a1134a63ee86ba9a3f5a9c6a9469f9a621a7c68f4d199a8a07a469445698eea15a20f5c1f103d6346270bc505130d38562bf85771c2a17a2663c07700ea59b265dccc71a0604e465d4cc7826e050c6634e15ad8217b2708c5c71be9383e9f38df48a97171c2a54e0985622a7a703c5a70b524e4ca0e85ee9b8b0c746e24a7b8d2a46920c6ca7b031a06047ff4a7b9f2e05ec7c1428d94f60a3474a818b1f2d0a360bc81771ccd0a1e14682869bcb065c6f24e01a0da099c82a43018ba20c026ffc07f0f760d5c38b49a39dd2268c8434dfd8112022c1564df78cd219b48984df58bde4eb42f64d9b861e0c646cd4c518bda2f4e2f785c50ab1051e0a38c5117a641d26f6c2092ada072a0efc2bb03be198c1444de7a3520c125f5cde70cda2faa6f4cb7d24022dfa6f3cf5f0cd23d8a221c66d0885273e4e78d009bc71ad43598b409bc32cec6efd2011671377685386692155376e32a94dd08692fae3358f788afb15f491a442984a64122212c429084a2faa106cddb028608326edd077027e3cea6ecc035006637726ebcf111e9609a47ad4dd1877e10d26e6c1f103ee07ac8584dc7843648fa3ecc1eb03ee43d209dc7d9027531e62ff860508652eae7bd917b07ae45aa4d9c30f0626459a067c3f3019d24ae01a80371e5104ee4d98c7902763c3208ac1151256371a0f1c1e503c600945d54147828a051a6e3cdc720e90e361c683871d8d371e09f81431e713716189831922b5316662c8f969b6708240e2407980f2376263ac049008a3ae25f5c32918e906ce32e8283050e06ccb33443f8c9610fa4a1c2ef05f6250a5d1c51b1b652e5e11c8a1e89d7169c27544a39746129c2518b9697472e8c2568bea9b73135c2de85368e57193c3954db3a5321fb26cccb7d0d662e022b5c2fb0ad517de10a833d0d2236642fb85f9230e57d26ccc33d0d2249f4ad887a30bea46d26cbc21510ad2a363108a8d0c5a30fa61ec5c1187915b632582fb094258ec49a87a3087a1f1c2b68aa091a3146c4684d91867a0cec56a4d8f89aa464a61ec64709464aba3f6c7ed187936160a593bc9af71a1ca7282c49ad71abc58f4ba58d5e2e926b4c6af15c5355e04684070cdd307660c86b5183935361de864109420bec93e89350f461f1c33487f89a6b0cf48e1963a911b204c40895b311190a36a9d828c9a0f0c849094cf185f60d82671c8412a093386334866b22590ff630583fc99b30ee49ca4cd5827a20a2669c02d291d33462bd85830bcd3336307868098ff181430686808c2b185463f9084992b063c800819b1ef931e63ec89b31e7125e600482d512f10b8e83b8f3b04a6413a083c10705c50ff630186190c2e0ff2052c0a518f131ce2a48547011929f664a8e9491b307c40fb88d903fa4332539cc73210231cc80481911d3d299e027814b054a04ba529ca7d14e6299c36f8a528c2b31fc30a4cb987fe0cac97b4ca38a7a536a2d6c60d0c3616b264fc32f0405214e158885297ef2fdc8ef428b8036007c10b828a9937326c0bd95969937)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c02585cb1a1e00c401c96c315e24f2c5588d611afa079c104814328665ab49bd80b0801f002c26d84dd001e0c9c182400f813e03dc001800905aa359c2bf8577001e345c68583570bce03b601884db09b203bc5b788bd16e9003e00184cd001a027c07b800300120b546b3800b0c2e136426e8603001e0f3c223960902ba03b40b78b2e81db15fc2bb85e700120b54a2680031ace10ec01884db037a02dc0218b4703de2d9c5ba894f16bd003e04f857f0aee002c2f380f70006002416a8d67006205740078da906ae03b40de80b70972010a0f7c0310012136426d835700c62dbc5ba8775117a1d3c9d48da082bb000c0ae409f813e002a07bc00b01ab000c04f8dbd1b4a00c4305857f0aee179c12e85cf016e2cdc354866b057a35f204fc0310afe13642bb84db2d86315a033c03109b2136ca1c406386ae0e9a007c03109b2136c3f681eb106e121c2418b628017000c26584d1013e12e407b8003013e13440ae800f01660354308800307fa134400783ab00c634a4305857f0d52132c25c80b318e200c426c857709b6137c03385e90ea2471454494132462002c9af942d0ef62efc5e58b8d16aa58dc5f2400b801200e4030871523ca002c0b486e918924e2c62540d5800636bc0048cb307ae36740258d0f001a34a42e580390afe15dc03385e91b7a2a2433488291a5d027e00184d102ba132c059861107fa182c30b809f097a46c421a409f816e000c268815d001e132c05984bd081203540318d290afe15dc03385e915122b3415f9231056e027c68240d5800600246878daf01aa32ca033cd2918e200c403396c1156250ac68e8c2d03de343464e8d03282a19b44f0400f8006132c26880b30732127c15380b70972003c25c80f7a916059494a8714801f00c426d84d90aa631c4308800307fa002469480f7001a0c6403181eb194e368465b8329273a51bc0078cf902d2318a194c0310012136c1a8848517122eec5e38bc907422f2a18cc03109b613642a9861100060ff40048daf1b7a32cc1eb81ea854f00c426d84d90aa6184400183fd0012097414b83d3037e36d214bc0311111097601884db09b2154c00181bf1b7903561eb872701a907b602780530062331c37789110f2613640f48163106e26f20f4c6ef0062331c029804f09b2136c4c689b9139a22f43c9416781d20cc448d40f79a4633ac0f58d1681ab00241eb8319001a51da04fcc710ea207ba032c03109b2136c0df8d16800705c400184c50982027c03380b318e21d445448d291a4600c400482d509b20afc1618065285a1f4c5ea81ef1461027e0b88003098a00c400480390afe15dc694809f076217a470a966d156202cc0f3820918e230b40b980d51a8e1bec00184c5016631c4694816d0346097204fc4c50afe182c26086a7016e00c490084db09b2154c691800911121fb40b3400382e6000c04f80f6837f48043f641bda402366204fc57f0aee00c4b6185e712f2182c6ba80b70012136424d809e81ef182c2bf80031aea15dc9d5803109b613642a9887d1bbe02da001c1710005027e9008a4511120b6c6cc400382e6126c24e84910062182c2bf8577013e2a2415f82c30d52133c05b849f0006179ca1680f7240206fa001cd291a8a00c400484d909b630ac2a983290b962b343a881bd1a16313c67581e9000506f600482d5001a07b4b5c895f19d1027e0b681730936127426c84df039600c400482d50c1615fc26c857709b617b40de8553057a21f463d86a9013e37a405b82db14890976a0a82a6813f00240f58da9196e318c04f8cf883d700c426c84db11ca07aa07bc03109b2136c2a9942d01ee294a0f7c0090072003464441ed83da07a40d186fd0eee0e9c68c41ed801200e40368c890ef20e9c68541eb8062136426d8a06837b00c42bf84d90aee136c2f6855310fa5a2a084ca6914aa0b6c53f40dd87a623da058cd611a960894648406383d6002201fc03f03f607bc69c403f9b0607b46a8403180120b5406e810901620424018816502a2182c301806308be203c2c4803f0b0e02a400987148213018c06e80310c16180c46481091ae2019c90141098c16180c08481bd24121a020dec1090b9600c4031803f01ba1184305860308be203c26d84dd089e47d43a88a890cca002401c867d00ce06f4068847d0346109c37c86fd0dfe01ac90a87770fba1af43468797165e0e9c62d94bd1915042603182c31b1500fe22f84610c16180c01f801b2ab102c60b7838280c7037426d84dd0062113c8fa800900720b5430584d90c06115c031810913a61a0412e816f1a7650dc8d880d5288a31ec644813719ae312c66e8cc3197a02c465f41098062115c031816509b6137422791f5001200e433e942b1a3a05bc06a91b1197650c4b4f8c35021234046848cdf189e5acc67e830f052d0426a188009007232241878ccf02ee33ba076cb532c522df2031c03108ae037426e844f0b0e13642bb86cd098603b434f83ad2aca05a430586030d0200c422f8a670c2e1864084806309151a7e26d84dd0062113c8fa80ed0c16180c340825d08c21b3422f85770afe17a4a1b84c3254602dc332800900720b5426c8d7905520af4498869f25fa096c1c2806109de31ec2e88829027a265a076c57f00621b3426192a301ba161c30b847524d6117c227867d28561e5c0768551100a) (ReplayFast.packedGroup 6 0x1e8490d8763164a16262c4865109fe18d433f851b0c560eec34882590daa2a5c9a78a3e8dab21dcab48a3b048a2a4a354c6a90ed21e7c37a46a986762ba41ce85b523811876248861d0d522c82366d17d18151aa630e84910d522c72359c3392c051aa6358861d09222c8a34fc24519c60a6233cc6432681187624d849d08fe187434f8ae50d3e1aa45838b390d662cf432b82a317a2292c341851b0c6618d433c8b2a8d532ce458385b3176e12ac957864915451a7e34f86a78d622b8234fc6a70d3e18ac35892010cae0a8c34386830a3618d433c8b268d4f1a7c31583bb09561ac43e68a9f260e4c4234fc6b116051a065c28be90cae0a8c54786870d0618cc28d8635186219e619d82db0dbe4de424f96128c3b12745738b4109362c2430cc70f09522be230bc6df186107be5c281ef16fd184624884bc8c172fa4301cb5914d62f0c31696908bd716742d28a048b1f1ee4338458989322bba076caf501da2a722c3d355042a461a2bfc4d70b7a1b522bbc2451119159e45393f1025e32343438759281d016602c917c8acb192c6784553856e580a0bec4b302f9147e9008c1c8007000c53d450980064eba27bc0031b090a2e001828a89cf000c62144df80062dea26ec0031595136e001949289b3000c27b44d380064ef204ec003013912c6001871888fb000c4604475800655ca213c0032c851066001955e87fb000ca7443ed80060fb21d7c003271d0e9e00194b68743000ca01438380064f021b7c003277d0d9e001841886a3000c2c7434980061872194caf515c6282c2e08327894e16842fb43198b46168450b42e784b22c4416cc2fb10850ace17d8b0080b701bc0e9851b00b6211a153c2b12b0d0a5e446919a802b0ce400a839d0ebe1d9c1c942799736063a13bc0030caa1a2403d827904bb296c21a425b983212945ff41ef8d6a2e0a0f6c5fb002507ae0c28fc883d33b4475d82671cd10786b2685ee83a3169c2f541bfaaaa20220cac96d2425063e60184a5183d05f62588b9282cf37dc670915882c72f748be8c2482bb2d845558b4916f22954088c24503fd03ee6a6825881ef192c2b540f383a21422077cc6f1e79027e30a809f192a314c7c240ed95ea0e7457140dd8312325206ac0d501ba06540c4819d1cf1037606a8c9b201a064475140d581aa03744b3900081bb05f40c38e8081ab326c84240b78c0e23a205acb2d28222c22059c0030cf209e2004c317001102c66f681c4814f186c1a4403f848a00fa04fc17d031d019e035870480cb0cb417340618c9e139a01fc2b312ad00ee2b38564807318ac1b34031894220d2009c64b17bd003e0538c92801b128449a400b83e60442004c35901ae527c90b83a6800700c4305857f0c2e136c005800d001e130cb3f86a71a6602dc01d8003075603da001c00b001a003c261803b007215fc30586a7016e161c30b967f000611d4018800900260d7c01f80ef18c100fe0058071003602ea01dc053009a185c305967f0062331c0278cdd192e36849128dbe8073185c305967f0062331c0298051009e000c26d8dbd1a96367416c8e16801f00c46638053009e000c004861109b21bbc1fe803b00720eac00789110f2600fc24382db138500fe00e801b00621364491896f0a3e258201cc03b0c22000c1fe8031198e014c028804f0012182c2bf81e904ee00e40f5816307a64d843d9403993a6018400480391b6a337406e8da080771bbc0188cc700a60144027800309b636f46a58d9d1592385a006c0310016331c2bf85770bce0032009c03109b2136c492891d0a3e2462007c053009e00c4663861100060ff437789110f26014426d8925123a019c21e9360801b002c001800905aa359c006804f009a035400780ed06ae0ebc685400f809a014c001800905aa359c0188cc71b52325c1ab8d3f120d0036001861107fa07b2005c0030062182c2bf85870c2e15dc26d84df0016003c26184750d4e02dc04f80b1001a345c03283ab0bd202cc0b394132c62340c3358c3716ee1214608400d8162003c005809f002602cc4e985770afe17a43a881670662101c00680090072182c30c84db09be04cc0a6803b03c200fc64440138006161c2bb84db09ba02d46f380b50afe182c26186a7016e00c426d8013088e03cc07bd201174503ce2bf860b0d4e02dc2c38617000611d40188c391b7d004e2bf860b0d4e02dc001803100120b5430b829707b203cc0a8950308720dbc00940f38062136426d81bf196d02d62bf860b09861a9c05b8331001202d41af825b0062136426d81bf18c502d601881bc8163027c2bf800b001e182c26186a7016e161c30b800308ea00c457893cb010e079c10480b30162344c05a844701dd02d6681857f0c16130c35380b70c2e00c40049503087246c464e941507b202d44f040b1801e00c4558800b016630b49e582090afe2bc430584c30d4e02dc2c38617000611d4058844701de00340048d9f1a6203ec6c040ef97361abc1b940b1801a00c45588c2d279608240f3808715e2161c30b800308ea15fc30586a724d6002401c84d32a0610e48d8847d1912068c1878d251ae603cc656409f8afe002c007860b09861a9c05b8003001200e42bb84db09be343c12e800d0b9602cc6ce804b061e027c6de85e902ce504c6be8d4b007e050c33593c2813f002400180b31b3a)) (q (ReplayFast.packedGroup 6 0x5f415980fb0d5e0b7c0ae84f8856705f407d85670c15027e04f8039097e14cc24d8491240211fc1598684813f126c29980390922027c21d84bf098a33cc24e856d0b8e4bac35682bf094515b62bb8b22813f14cc15b80391a36124425f92fd0d3a0aec04f86af254a2c7c2558c688947276c708425b8946096a299c329002a14cc25f94c908ae113c24e84910b1215b43018bce8adb0ca400a84bf089e115c29994c9093a12442c48b1715ce15b459145898d6230045818b11163a30f4570453389220ca400a8457089e12fc23f853305674bac0218b1d1606096458882b315e515de2bb8ae7162e129494892b310d515de55a8aad157615b631596908a670ca400a844f25fa12fc15d816d01b913fe0b6848a86530a6429e832917a20a6429e832909fe117c23085f089ff13141d983b1054a1a1a194c29924860a4429e86530072131422785ef0e5e334c8d742858c0e0a1206ec61501ba027a006c2fb001905f65ce84ff02f90a6619484bf08c2117c22b844f098a101c2f8851b0cfa0b14157965d08fe1274248829889ff12ac5ce4299aa2218944c88a6305322e742b3869b10121f1c27f9411163113fe5a28b650ff22d6a194c0390cae49bc248849b093a56ec19482a317a2133c341851b0a9e15441d987cb011a05c4157925f024a02d414cc6250532123e255817c85330a644d24329802a124424d849d0652123c24d8b050d5e2c2227ccbe716aa1b445df448f89fe1892208c5bf0bed0ca600a803908fe1274248805b093e057424880fa80b7127c27f82a317a202dc4c889a50ace016c157829984b236443f891912305016e15182c50bb6016a0aec5670d5e1c3c57140fb963e1abc591405b8546271c3159373058a328c2f0869b1ada0d44400833724e500e600a803f0936127423f803900b603ec97584c127ce4bac24f85c72c222c5459e8b0715721964595843d08222b9207dd61109222c8423f8b15167a03ec57b405b8072005401f9511249e130402d853d091d016ea8884c10922126c24e951109f2493cb08848f0a36329c590849f02ba1b7c5954039802a00fc02d849b05be584424e803905321bbc56b82e7a62a2bea14cc49109362bf201cd611093a11fc14c803909824bac2c482e680735844267849f065200e43878a9080731c3c56e8ad515b2209426a864f00710ca69f382e78e1e15b214cd6110922127414c84c107660ec497580c506122c2c57684af1e02030421e8ef905f6304214cd611134a171c2d3854b27ce179c8e293a305322adc5608aaf157a10f417d80c11de90a664108b0b15da07fc12c405b802a00fc248849b093a5444260805a84d7158c56a405b89f2298c9279511093e123c28d853d0c4a1a344d283bb0e1e096451c8299152100fe02d803f09362fa42488c1f07762b4c935801508fe2a3c3198245065230fc14982b12a0a30ec13587a105cd09ae1498643048a0eec39d87890a6609ac9828c31039e5774601432980b600fc24d8be90922307c00a847f05ce126c5f48491183e18cc1dd8ad324d61e8c3d0876d269e30ec14882ef10862ee2173d589177100fe02d849b160e11fc24e8491002a016c173803f15862aacb258ace807f192401f83bb0956221c2bb403f8c922dac53a8c1b056a0a4c12295f7102a204c90d873b0cf200fc13595ff1826073caae851b0a721b32173c05b1546005402d849d06520b9a2bbca550aee4d52194cae50c920aec5db87cb099e127cb0042e785ce016e02d849b16120ca402d849d0bab1864573432989222c8c02dc05b0922127423f8d6b06521abc46a43298d5e0ca205ac0b515cd016e00a84910936127402d856f85761f2c2678afd09fe2692192c3bb14c61c3c192405b802a0aec02d87cb099d016e248849b093a11fc260805b29ae14f416185ee80b7127c935856f00b60eec315870f056e0c96192825880b70adc12c805b15ad15be58485678e1e2b9a27fc3df097912662d185a11421123e9e48912864b19143f895b110262a9c9a78a4e80b7170419d84d70fe2205440988110f8e1cec3cf8885251e27dc2fd805a81db1ac4573401581da0054173c49116410056076861d002a0c94248856705cd00560768015064b124458e401581da187424e83250922126c24e847f002a1244173c6b5163d005657e8aed15b6208406085b515322c2c0ff84af04b2005427f95a081db03b459c82e7093a2b9424c8af685cf126c58340ed8c3a126c24e847f091e03b42b781d5299252549859303093e11a43d1876d05ce2bca2b7c49d153e0c9424d8b37093a2c0c5708b1116664acc98243258972196c97584cf2c2e48bc19294d924ce56b2076c48f093a15bc07686b515c515b656c8ad50ada09622c4c4a509522baa076c6b501d915be247849b0d6a2c12247c61d0936127423f85670ade123c5708e0926062a7c581862b0d222bcc523954f16021a7c3d082ef04b247445238b110e562c9a2b7c65109724bac26788e32c2e04a4917802b29b1159e1518bd1292a0ae43c282c50c6a21d4940448f8936127423f848f15ae159c2528ad88acf364456a8ad9152228e441291830c9e0ac42b787a301821c843b692ff0baa08ba247c61d0ca21a4c24d847f0daa4bac2679325252a159c354848f166211b42c487a08d531aa4377c4a509522e1a36ac49b08fe127c35487cd0f46) (ReplayFast.packedGroup 6 0x213a2a7c54f130e262c4d046cd80a60a4401e80570042013403b8bdb0992124424f82e509a231ac21d8681136a24744b180c1090e0b6c77746818b7e135c3f8881510261e24340821510ae2b6421f890c8d03212c21f88448c2f166c47d84eb00a60a444ec85bb09ae00f402b892f13320ce415f85ef0a361fe43e1888510c9166e47d88f30d5e240a275c9510b360abc30b865f12aa171c275893f0d9a241c34096590f2224dc314931512751a0649996590e1e24ea32fc0530522250401080770fe2204c408877f0f3e254401e8057120e24dc948893b0992124449982e509a231ac21d962f127d192624d96508b3725444a5807500ee166a30bc07500ee15bc4a589510b371abc4aa82bf2d0a38422b7c49f2a22255402b82d08a9f2684242891c89931244b2844779d7643e41c490fa852f14b414b4427884e446a224c5c52a15110e029804d009e245a21ace99030e060c735443389665522213cecd0712447a073c0e70175103625b847687c31704b3743df8c8a15521e2cc8f23090d660638848868711649fe4329a1223bc40bf8fe8864b10c463c83bf0cbe4b6217cc01509910bce0a182ed81b21f0216bcb5d19421ff20c7cc1f031e1f32160cac7210d0ad68308ec502f24062152cd5502e900ee31983bb0c92091401d42998892010a009c2fb0025088e2d0822284e70514afd420b8666080a0efc3bf1971058e04e85a72a1103ce8378e0306b241ca05fc7551ce902de25f803881671794268405b890e4c6a02cd5110b8e194493784c309d5015e227865500ae482c30286e30d0e01642f783b1076623fa02cc44f00ae1a1c1058655241618143718bd1055600e448f84d080af14f42a7805900ae016c01e8ada80b715441a1854f0166015c160853d0a360f7c227803d0956016c5ab8b4316a22d3c4858629065216fc19e86450b360174268808d073204cc1b082ef05e60be405b8aa9263a0ad440a855524361f1c05f84e501e625f205bc2a5024a376a02dc05b00ae00f4572405b816612ac1a18691058214f41ef9611089e00f4241832904e6134402d87cb055e0c92059c05705820f7cb08803d16e62d645c2859b0ac62d2a02bc0b305820d0c29e854f0aa25844227803d138e015c02e84d111fe177c2ec87cb016e02741768ddb060a00b40ef4057868602cc02b82c10a7a146c1ef9611089e00f423f8299007e1a0425582b702c61f3458341638f46486c0b186c7102e0b5a176d1b109ba05d216bc2cf0fe2185a167cbe90fe22f72139c44f099502ce2a7853d00b30f84167952880af09cc24f82c1068614f428d83df2c22113c02b84d1053210d202bc273093e1b5416083430a9e14f428d83df2c22113c4e38399076649ac02b88ff1bb60bbc1678509042602cc02c8c15183e30345d485bb0b42363a02cc2d7173e01645d042d7867216fc1c8876b23ee472cb2d87eb180902ce5e38bcf1712191467d40578686154448f814904e610ac4e380b3098204cc2f286d5007a0f7c2a782c105da199429e8001089e10241e2845d22423d7406c81a303ee1bec16b921d0096015c2219170878b0d0c2a8891f024a113c1609611007a15bc5e642d788ba448406c8c8913660b5c8ae427386861544227827318f2133c3098125123d09ce32a844f138e1a0c13983c50686154429e844f099e184c48f94d924b109ce32a844f069210cc0a58273084d0b061ef844f007a271c31b83bf0dea0b0413b840c8deb18dc227849b25b11b56227803d138e11fc36a8637077e4b6413b84ca8dab584423f853d0a360f7c22784cb093e0edc21acc1f1816304c5e6917d0c8a598c3da43b7890e2bf21a1c54f0aa214f428d83df2c22113c01e89c7009e0134010801b00e201cc14b87910ec2127c1a68343076e130428482130daa10d437a8485090e257237ac87900fd10d6347890d120e247448c8915090656d42df84d70b3622621dbc03d07be146c3c8844f0ec20a5c24f96110686013c32a8053086a186c1db853d09a211fc37a8907123a245432295b1055e0ad441388968deb113c268847f007a58441ef851b0f221d8414b849f0686013c32a8053086a0edc29e86f5055e1c1494787a30d8e486c40b87f112c645f44da4705933e26844ae93d70fe11bd62278761009e01cc038804d0a9e1544377c87908cd08b6326822c8dab270c4ba89af0dbe24a21a1c92f12f626c436f89c8807b12744ce8343007a0eac2d4846108ae1b5424b80b913011b56366844f097a57a2366c6512456171c15f961e868700f42a78545075616a424e8dad08ae0d0a354c49d121d1a1612c8afb15fa21dc574403d8756334424e85a906f6134422b868500ea008400f8d65038a00f2342d5ed07561274268846108be101a33fc21510dd187625c8612845b16f40e9822c8c3312e422386128c2b116422a84068c2700e4265460b889e010a22dd26308b6101a301d25b09b517ee3469678852f013c934403b80760a5a2fbc6350caa14ec8e8841d0cfd179e48f872c8bab135c3258cd90ff116260e995810e3e561a2bbc52110ed0fc64a683f08adb288c0218a268acf18043098400889b1134228840682bb14cc24e849b0922159c3578b1f0956057458245679612175459144f981ba4b5406a42df99b634540bb8cf681f7027c07d95bb29920ace25f801481f7124424d849d0a66))) (q (q (ReplayFast.packedGroup 6 0x4b7c5908943006107462a281d0892f12dc2aa4401a9164bf4098812f114e10041ff802b01124bd2170c49d05a2125cace82e10172014a217c3bf09721bd421792eb235917c61dc84d70c9622ea2f3c5ff299d150e07d84d08a6718d46bc85430e6a482ca9f91d105521b6a00bc0170b8a14840418532802f17141d880168ba717bc268823f047a02322dfc2971be9103e29e8653081d116e23b877c8037006c22d459b803618522b7c01b0d5115ae00d8618816f006c05b45558036184a2a7c01b0c39057600d815c807f006c01f409f8036027a226c01b089900e600d80388a67006c2f340fb803603ea296c01b0a65148600d8d5689d7006c63944dd80362e62264c01b09b9029e00d80a68977006c482449980361f2a23bc01b10c1101e00d889487bf006c61043cb803623821cfc01b12890e5600d85f0870f006c496432780360f2a168c01b124d0a5e00d891e8523006c489428b8036479a05fc01b121d023600d890880e7006c40240718036101a017c01b005d014e00d808c80a3006c47f404f809e254c700404f98b23e62026c1831d2d00867bf817f1cf5007e2e38350803b31fc9ec401b803e00744ee801b12a201c415b839f2be5007600d895100e20adc323801d00a20e641d586b31251007e00f88cb00e216fc02883ab0036191c00e839900a60adc9aa80c1102a15543b686af06720e5449282fb0522247200fc8ed0d6201c200dc01b126e006c03882b7132a0074028839900a6030435886af131a263c1d5829115b2261c19c83de803b02fc00dc297003e007400d859a803f014426184c1096a007c3c8968900e1007e026804f00fe014423380710d3a01cc00e801b0042279400f83ab070d007e00f89dc8043014c02782bd1bb5007e00e801b003e00843588699134e251c2b18968817f0b4403840779d22062c7fd407180e2240a03ac491081901c6028807300e2007400d807500ee02fc14583ab2cb2493ca8884c110f20c9c1c3c11b01ce05d2193c2bd06d10a2e028807100ee0ed424e828b00e601c403a807710f212dc193428b80ee014405f8071076a1274027804d0916119c352828b02ea0af41b495da817f0e1cadd961100a20eac05f84b709220c9e29684ca817f5a1423b832713aa25444ca80bf0a150c9eb428499123a2b6441d8907064e168c33f44998b42121424c84bb099224dc6dc87a31665132626b84850b421a442dd8d35265a228225dc691009a013c4a08987115204842e180c118ce34d224cc4bb0932085442844bb842a20fa24cc485042a212c6a6885888ef26bc4d0884f1276245424c88a50d1a0854996438780ee014403883b5093a01cc23b84cb070e12ec249950288ef5a1412c88f3096e12e4b4288ed0a421ad446f4443897a132a1f8c4d70ad61f6a145c69305160142193cad90242225a028c051064e23b2028c05112061ac447d439f90ba0e5e46e881480a30c9c02840bf93aa074c45b405180a202fc00d801d11da133c25b8161009a013c62640bf817e5a1400e801b072e27341cf84b9096e26340b083f0872f010c25c84bb070f007400d804d009e058424540bf8042007c00d801d128e02fc4a586b512a102fe00e801b003e00841c380bf128e010c4a884cf09a2127c25b849d093624ec483870f126502fe1c388d70036007405f84b702c20e5c1f8c2fb08850e5eb428258817f0e1c029804d009e0e5c25780bf02420fc21cfc07300e20134027807500ee13341cf848a87e30144b42801d003601340278075057e174c5ed88af02c2364a1cbc98d0086133a1c3c053009e12e4a7d4051ad0a0e5c434805108ee014c00e801b009a013c0608edf1dc20e1c1f890ae88ef007400d804d009e226c1b883f1896e0584233405180a2013c12f83f1128224f449b43f1809a013c23b80c10a9e04847344397872e23ec35a88ec872f23ccb42804f00ea0ac42e98892864f0e5c19383f1099248ac32e82b11135132615b895487e313ac19383970992475c25b856f07e2241a2b7c93b245619748eb924f29c25a14242856f0c42274445881d30c2d15be24291d729c215bc30bc05300a2013c7db90f921fe12fc69b90fc8adf475c24f922b0cba5384b4293150a9f22840e9898689930c9c4aa84eb064e1abc26444eb864e2542264c955129615bc32f4327864e23ea23bc05300a2013423b4327872e13ac264854f13321abc2598327131d153e1cb801d00360134027846705ae185c34086cd070e166c2a746cd80a601340278e6d03023a6a340c053009e0e240c281971f39185e026804f072e0b5c029907d0c2e0e240bf8fd68c2f0134027839705ae014c233801d00363b7c1c390af0b3712d40b044c9872e166a193c327056e240a193c053009a013c85784bd007a0c9c248892f09922874243897a8b3712bc20484eb0a9e12f4248852d09a1153e026804f18d21d4c39b43f1a9c2127492780772d0a01d43d38559245618340398dad07e2118a275c4eb00e601c4026804f00ea01dc37744eb896e475a1cbc07500ee153cb428397057e38421cbc54f2d0a23ec275803d00ae59642e18259118a030446b88db05f612141cb454f91f613ac157859b0c2e0c9e02b803d00a60a44366854f09ae0c9c23f84cd09a2127c21d84570d010c9e2df86d515b2212c193897e8dab16fcaf9881510221e7cb1d89151b2e) (ReplayFast.packedGroup 6 0xb5e16b835d072b372c6f5817f1c090cae95d82e50656131a135c52d097e5444262847f08ae10ec01e8057079612441358c1f17d22e1460183bb251e452c3d08c310f124f9c5dc843f187509ae248826a86ef2fbc56c8bc122962fd2135c3cb0a5a131422f846108ae10ec01e805704d62fbc56c8bc122960f6c5fa426b8a5a131423f845f08c2115c21d803d26d20f6c1358afd16d6302c1bb851b072909ae02b803d0876115c230845f08fe131429683db0c8e0f2c00d85ef0a3614f465383c704d600345d643db8a8a0e521e5c52d097e544402b849104f10f1e6098c2522962de21d3c4d10717018401c436586820e9c2ae422181f6133210ec21d015e088217fc6af14910b9e262801484d71b7c56c8b7910ee2d220eec51929421452084cdf302fe05dc6ea94fd1bf5018602c810903ba0abc0308457007a015c1578a39147e292c51e8a4d00b61c8c1f0426794d62a3c02d8a5683bb006c367406183ba146c00d85ef07320a8c63f865709da57c4084843b2a1a016402b803d05ce0a449438cab04ce018458442679322099c31289a52b9a09aa133c64504b10776084950d0036016402b82e704ce0772173c53d03b201cc2f741dd941a2cac5a08b15267a07741f0426782125434227825900b200f422b852d016a189413387f10fee27f4586870d15b1099e40a881124361b1402d89fb267a2b72084d50d0036016415196530d0e535c99b861f0a360b141578057007a0424133852d0996127c05a82590c4a1fc440a88110f8e1b1402d8ad90ff22b52133cb41162a09645068b2b05ce4cf2084c03d00ae01641338a8f150e27c40848a6d14fe167c27282e783ba1fda133c03d00ae0164296854309960e6424f826714c2299456b82ff14b1099e173826714de297c52b82ff86721592173ca7928222942133c7f1102a20443e386c500b62b643fc8a4e80c32cb4507870d15cd016632891db096e00f402c85cb0c26099c030836905c3269457e40618b96184c32891db093e56ec02c806105c22a6c30a8629262a2a5a170c5cb0c2619448ed849f00c21c3c13382e10c52598440487c705fe4e94343844f05cd0bfe28d853d2cf9018601e95bb104a00f413389fb0b96184c02c8add0c521354add8a910ca2476c24f8a3905fe1a1c21d844f00c10bfe28d853d267a208c12c406180c22b62133c2a905560a5c13342e18ca2476c24f80591486185431693151619099e00d85ef0cfa172c30986150a85092e15582a9052d00fe4c885628037006c15f924e803708f411f801b04ce00fa0e8c607199907362d582e080c70c5c03140ff849600a407f828680cf036c033406587ea0192030c69100c102ce0e88e0e811b13640e6403f811a00fc059868684cf006c11e823f04ce023401c80be84cf0aac11e829680370afc15186570036543411e823f04ce0f2c2f2853d05fe04940a685430ade133c05f8491160e127c1b282b70b822fec57292af16410d96618806d183d099e151823d047e0d92132c2b71499098e6eb82631e9a099c789426384ca098c78742858bfe0a121bdc2b7167d0db64448be286cb02343434101825204bc1e3810108f90b5625c82d4864b111c192434182a2317a101c33504050cfe1d78160863f005426542dd86565074a7382e4858f0b1c18782dc85f3086c37842db85b62bf42438c1285b712042428bdc85ab196c8ec42238096086618982f283ff111c0ef41f5932e3cc20f6ca7d02f6061473f41c9ad4253ac91341b78a7614ca0a0c1ff024212bc17d81ec81af146c5e8406d80da12740a083ab0b522c2423295e709a2127c21d81b72bda26a428d837b05aa035c519887f1435035e1dd84e10c5e55dc3de878301ae0f6a0dbc49d07561344af3844d097906a61d5803d17a6587a0a0c14111222cea0a0c141149a283c5a0932b1012492ca8e41419612035e2418b40812b0cfc1a086be80db2b9c584806d012a1c345a040959612120416d859d06760254036863110be218c519869b04462024403921b0ec61dfc999836d29c605040db8093063e035c6a7409595ce01b404a81f507761b7c24083770c620cec0e4843b0732127c0d441f583ea01b204ac06d012a2b5c0facbe9090a06ec50f4095812a01b45c28483142e06eeb35932a812b01b48be88710f6a1e74236848107760ddc19d863103920c7406b809528a61b843bc81ba812b01b4240917d0f6a1ebc403932b17721e74aa7406d89c2295c535833b090218bc1dd806d093e0254438917d06ee072406b87b50f7a10ec18e83990f3a1e0c236887b028255fc3748777035206eeaa783a48353172c17c409594ae297c53580950f4611b43c0887b09c218bc0a0957f0dda1e6c16d83bb09020f6c190963b29650256535859d09020b6c19d921b0ec64ccc1b2934503ea035c18f81bb012a08649c481a8837729ac16d859d0ec64d1419d848106ca035c03684e10c5e222c44784d50a6e17341c58d43151e05043bf94de82830eec24082db10f605041ed406d8b3a29ac24082db0676222c44787cd0dbe452cb2787a30f4207d419087630efe0d949a2887b01ae0504361806d0e061f440d485cd1a8621b49f18534835306a410c81ba8c33075c0da4617a5fa4c4c9d0403b895600ea309cb390c2e184cadd8aa28c2f2ce430ac4b92a21184e57b80c11672171c58a864f0242)) (q (ReplayFast.packedGroup 6 0x127c31e92b0811f0acc26085ef0a36127424f815d16562c1c36f8ae48013078c006808f04e212440ae8279001241a426792951d9a05b40bc901c84e309ac1c54009898a0022047c1e300ae124424e800d093605741738009098a0ecc1d8803922461374331910b27ba05c433691151eae0f5c5f24009892200340f1815d093a126c26782e7223e172c0048271071900269bd80c71c4e009c04792bb00124452138c385281a09c21c6cb49174e2e3c5da964b17710b9e2198ba709562ee2138c427071a0e3a0f1c2e7001a07bc0f1827103160042138cb3b04e22ce20f1c49103c6306460b82718a5a48020f1c491002214b4590400d8936124413882b303c60acc97582e708fe14b40f78cc10876010c5fe8c33182e00345d843f1835e4a5c1c241e3a5d609c400882e70922532426783f108a22a7c58e841703ca078c01481290709105e12c8af303a612a487643f189221274a648b37153e027c5be8bfd182e4ab45f0427186d65444138436bab7602da138d61125d6476c138865d007109c62628cf3094503de9d18309076217ba006c64b0019038e10784a32735004620b80e308720fc4090864f077a10241b5801101ee2bd406082b1093200c4177825904be1a3497586590b92146405b8227039e1f241388c671ce61ce434b87e6893300441f88245149103de20b80e3087212941f881210c9e004407b8af487e3105c008836b0932292431694950572038c21c865d077a12942ca868d15ea096419e864b01ee142caca83f0893300445504497896e532221cc0e306d6102402185cb0862004458f40e380222bd420b849706d610e415c801101c615ac2ca8b050ac62c7a24bc011162510e61b5801110d22c4a218c4b7063d105e0088b3c86d700441b586b116790e5e15b839707c10f0e34683390f4a016a1b5c011167d02ae0b4871680330cec24183bb0c56006434d81571012201c3b1877f06d602ac1ee40118022378a1b6c55b09dd089e0978131010e00ac01491af03b9070602194c90aa9004635a85cb044e097c321836d055e23d447c8af701820f0c59084a9067a105c25c86a50d46010c58a846d024200c41de857707324a5423782ef05ee096497f815902b6569ca8985190ed61dc41998029034a073c93d92db0e761b2409880110fbe398427086790e0e070220bd2eb04b2162450643c381c612dc24c436d8d6a089c12f886923f2010c12c8af7162a15dc24b8b20864b1834b0d4227864a21a458a8aa323f2532425b8259044e2bda192c2b91545089e2bb8b20840b081411341058c360924082838681ef0cf41de85950d1a0bec07b878b082d0c8e22e83d307b23ce20decbab037a45a41ec8f78837b0f5428a412d896a124484f84ed092212d419380e326de2f6ca698de107620ecc91185830b1a15ec25a83c9078610c42288297037a04b4307866f29b210e20dec5830b1a04b4af8820b0a4d04b625d89df040a0c8c30781b481c712d40968491064a54a42c1936f0b964fa48e9843124fe038c0de836d1bc618e42438b3c886312d41e483c32bca10c4a6c84c68a2b0f4c7b7412d8b96124425a93e9213e1d6c096925289db1d6c2aa44758cc611d2250c33d05f612843df93fe83db29f40f6902102f23b420c6c18d2042554483644e9830a05ec73e41eb931205fc0f544e5a91605d20f0c4d5042a1b4c18387af046a078226cc0c115e51266021855488fb3c640bf8e5688db00e4268410982123832234cc3f145e30dc5da87ff159d105612586868827104c33686691c69104e717866b1c7d0e6e7aa8f51044a395a1c8c483090a2b5a1bbc487090a2bf21b0d62704b50d6e1ec831b188d0b3e76d866d1e0503be79e89bb1c8a060c077422f82ca113415f8bf2803f1a4c00f418f80360b120c5c18f03160adc0c7c44f0a5a12443058279093a115c21d8be9170a063c8a585970f4630c451981b7042a36e461d418b889e14b4248860b04f2127422b843b0b66062c56c8bc106ee4abc0db8bfa831716cc227852d0922182c13c847f08ae10ec9b482cf0c8e1f94b378235102a204c40887210f121e7c2098469031615c411742cf897e1314201867d178a127425f84570a5a4da4305926b08fe2b94947833b141a33fc3d141ef802a13420dec1bd03dd092e12583a684d3011c4b2401d84d2007422b847f04961342134c01d08ae11fc3be92a1274215441348119052d09a6324801d88da11fc01e8ad704d20b3c2428afd0a7a006c1e5801d29ad0b3e2368b0684d311b423e826900b22fa2134c46d08fa2f742dc849900ae2f04325803d15ae19945c7833905f612b4134851b0a8a4f449d187f906c22f5c3e1835706b60e6c3db913309ca13a42f9863103e61e64406426988fe174c24c805708da11f45e08bdd0c9600f456b8399171e0ce417d85bb09b22fa425685650722146c3b5876d0d0e07443c491cb102a10ecb2482cf082a073c157826926e62aca26cc49908fa11b402b96592a22130c9ab8ca6893311fc1e5447d88fa0184236803d15ae121457e96590576126223ec46d007a2b5c2428afd08fa0e9c33e80612cb2006c93a447d88fe174a236c47f079e0f2c00d82c500b2018415d43cb80ae0aac15483cb052e528c1d3401d8bde57c400e43f588ce0f6c0b283d903e90f6e7ea8edd02fe41ea1e5c2ab052e174a1e3d6151fb5) (q (ReplayFast.packedGroup 6 0xdc415984b7292e15d406b886902c2013c04d83992a6a022a04dc5af02ae096457984a11621013e071800f06e212dc32e91f901fe058404d886918ee027c91582b3009e01f4b338087011e2872071c09f001e19749158371096e035c8fc8869163a096426c8af31622119c17d864b023a00c204fc00f0cba48ac1b882b3096e525c2ba80d723f221a4349869d26f64a543eb9297018e031400a939f004a008c042808301020a1c0d98607048605d4071810b06ca115ca028b37142a022c607856d14e2216c603408b890a06c2007c00f01164c94159809f26f64a5494b80c7018a1924011808101c7046c0ba4013877a048412c8af303a6004a04fc86923f2035c007808b27de4c9424f8665009e1a7435d881b0dca2a7c58e8bf906d23824162930727e2157c27e8a090932119c63b81650f6207d49c587328117035c8fc8869001e0da404f886923f2035c027800f01c60da40768b1d1c120394162808b03ce081c10793f10612287427e8a090932268c23384830a461ccc1f48165132e51dc0bf83151dbd03960718e09058a574c9f8808902a64af422e89a306020f1a071c0c501065752007d1d706d621a48fc804f249e0b149f8800f08ce10cc94a80e30bdd003e8fc82c525f621a49f8922b0c1a17fc8eb84b706d6171cb0f924f190231dc0b2800f014a1ec46fe801f0b4e4e1cb0485ef05c2130c09d404fa3f221a4027924f0b8e475ca4b84b723424714072825901d22a5c54c8a93154235342428877245a2a42074c2b103a6415475d817f01820d3457a40e584b22a8c57b81411629013e06b804f153e03941618b6c81cb21a4088886906e20acc32e8693291605d443a88ef058603940c8404f81ae47e4434825f06d203ec076804f11de04ba027d1c508ce097c7048369238a31dc12f91a1143a2c7424182c302ca541c0f4804f032e098c066817f05d6094c7d640d78b96004499282b310d2010c26880d701d259d415a40d78b9600449f780d6856b00449f7865110d2010c2e591f901ae1a1c3418333243106464ef828509b504469a188ef2b8103b625b86ab0d5a1834b124015802a10ca06bc869008647e4008932505660ad406b9325093e21a45758a3b15da18b498a80ed08ee0b1206bc86923f2010c219801104b2035c11c82c5032213f4151843681af27bc5018a01022221dc06b89f4856b16dc57b927104b22c845068b1509ae0b6419e8599042a1f520c8c2b509d23ff415a84e903223a4a1f1c215110a1c721b4cbfd153e2ec40a08c32869b3edc36593f121fa19b487842f1ab9e4684af842d5890a10e20dbc43f04b106c60768ae715ca35a416a8ae10362018454841b1836e09640768ae715aa2b940d88ae30d622b8402b83e315b10b560768ae70d622b920dbc0ed15ce2b94353825f15ca1a340d88ae3081e06dc02b8ad714c62b7451c882515b227ec1dc84d527e6570a0d8c0ed15ce04063578ae481db22fc461869302022b6416a8ae30c8203b42e395bb152204841b48adb077a129456a8d910282096432c91f9055e0afc11380c1006211bc17782f705e205640ad94072b4e14640168025034a06c43e488b9069a1b0428485691cdd0da607695bb1522040456c84b725d6096456a814183a616f40a042d580b20b52080c36915c612e4080436986d2584457043698d6a2b92076cae101da004216ac0ed15c10406076951115c103b657282d515b603b41dd83bd15ae040456c42d58b96182c2184101853210ba076c68d01da2b5c31b870915221ac4573933506d20ac428d8a39104a0a3c15591f10202096416a853b15b22b743278121115a552a076c0ed0c56172c346860b15aa16d4060842715b612a4944839903dd109e51c84b727de532497582af15221a7c12c41e383c604b21c8c49b02e9018e02b8442800f001c3ba806286073fc44788fe68333004428f8c16809b066402642e182d217bc1d895ed05ca215405b84c3084e309c1f493272be2172c18184bd0d3a007c27e8a1d0b4e2d3417086b9103a1f3c6a38701244e4222170c39105c10ede89b83b716d112ee0b2814f0ee510d619a815300a505ee67a8d1102f63622194c435065112660b4846687af16f4326952687a71a3498f420184020f4c8a783d51ec90f4e1eb83d31ed1080662e91568197080467240ad8492560a048c09101961b64056426f8fae4a5c06e4013895e004a037c06f0022291a037c4bb147e01bc2578a3a80df292424c8a4d146a12ec51f8121149628f498b878b0f0e1e3c3e3879f0e7e01bc5209593147501be51a864315be196412c82b100de074c335826e8977292424c8a4d2c22292c35a8a46893329243578a4a880f132c20384cc88eb197456f40bd817a20b4459445da37613f221cc33d2656202440096770bf510ce94a84d0884f53f426844178cda4a12094c27f02510ed61da8e5e881707f49e99228876b3a7c2058e9a871f13ec28085472a8507ae0a684d2832f07ac7cb8e95032e41b21a5c14d0842023a093c34b0b1a181c0968451052e0764a8a8525024e1864017438d97ee0f1a1c5c08b01060ed2120c2411c6244e2191d3e704b1078e84f84b5020a11d2047d34309c90036191845d211a0f547994009893600340048491011e0574590408f85661304138849d011e169c2f685af02ba2d04583849f15ca1f343638817167a) (ReplayFast.packedGroup 6 0x1d459d82b707c2204436280a30566033457088150e4200fc26c8af31a7a183430d8605068a170415b86951672282410a9309046608d40e786af166e180c06889bf0589034625d82bd0549033602d8b38814701d401f836109220c9c01280c70146500426c8b391e0a121c57040a3864e0094063849100ea2cec15b83e1102e1bcc01f83611672055c57984d906b2068478282bb023a121c90082a317b6195c124828909962b8423081d705a101d601f80a301862c74b13839f00ea12dc01692eb0616096457982fb252e136477c40c3807e2c42051c03f1622129459c8483001e00fc57982b92b122a7c3d084d90b86193c09087892512098c1cc843b0a8500fe06180cd1672028c59d86af166e113cb298af30c6a00fa066c40916722c74b139319092212d4aa08487252e136478240c3819a2ce42418a9f0146030cac486c71016205c98e8a8b265628b2066c12d1639030e0518bb300762972051c4b925d607540968b39163a096457984832b120cf426b87a30bf62822046c2b9001d01c6188913d21c2094c7b9400580e200141d5849d089a1342038c08b000a16a411f82bf07562c6c24e84d1068e55140618071029a12f424c959e80971fc4025401b8c7a191c589400581a2033406981b1000a03b415f800f011a006c07e9359162e2d04b1b8b22800b034c002823f0d2a12445ed847909ce132c051822f02e903f6046801b01fa2c143578b0681fb03b415f808d003608d40808b3d141a2c54256843d116a03f2080c68f06721684243805b0e9620243578b1314162c7c25691b5092236da076c2bf001e006c57c80e395ea1abc57b40d38362023415f800f019a034424f80d30876130c11a801b01da04045a0808d057e003c06680d1093e034c21d84c3046a006c076810115f2023415f800f019a034424f80d30876130c11a801b01da04045078339011a0afc00780cd01a2127c069843b098608d400d80ed02020c6434685c3042a07845848b2d01c60f0a080c1010d5e2c52080c10101fa1abc50640fd8d5e16943478b0715ee085419c88cd16564f9c12c843f0f1a15fa076cb3f141606c42d28b0515ea2cf42e082150e1a0f0c59480e389ae0c8a069c2bf001e0344069861109a1036e98a870f1785034e26080d1000a0afc007808d047e12f4062869508ce139ca9940d1819a001415f800f011a006c11e823f089a034c1bd80fd2362031406a8a73096a10ac21680d10bca178c2ee82970982144c092817508d2137c1db817a81a31134161808d2362045420482bf08da1344092820502e601c441e80d1061a3322069c44d000a0b0c11f82bf018a07b2066c2bf001e0b0c00d8a49019a113413281670bca13440ae8a4a819b023400d8005057e08fc5258a49001e031423380d50d5e047424f8a6f04ce4b345354005819a17940b684cd254e059400282bf01a6036c0d981b081a703342f2816d099a059400283350bc2176c161823d01a60afc046801b0c120a0c2f383fd03fa46ac1a88003071e1564287841881b70afc0078852819b0b0c0b2823d02da001406982bf001e0234066832d2b4a0b9401695072986179c429808d057e05b40b28005019a569419682e5005a541ca61823f004e030c6a082170c020e840d881b30999034e0a69479080d03360b68165000a1134046801b057e51c495380cd05860afc0cb866b0a520632066c00f160a28741bd83f4800b0afc00782c3011a08f426584d10bca0a5c1d88155000a1a5425e8c7719020494a8382e510a635bc0b38ca9040230a4690400589960b0c11e84d1052e05541d885dd0bc6179415f800f011a08d41fe84c9096a000c21b8213035a085c8d5802d050a0b94a61800502ce0adc5268a0f15ce2cb44668b08800b023400d82bf14920dec41e8201000a138c5ea408d847a166c97183ab093617942f185dd052e132c06681650686159c07683fd074202340718216819b08f42cd92e3052e17742f183ab093604641c8856709bd02661d892e2809718f461b40499daa3f2c0bf9072808b0c840d34005a1ae00144158049063a539486a4005a1ae0114863832103f60012024cf43218e435c02282c1056a40448e281791d5501161608f43019a036c0698eab21aa384c0b480992022530440c90d0800b435c16090c71e8604fc00288c70092011434389e3001e0572024c0351911001601a83d5242611140029382808b012c024804521a642cc2888eaa858319b486342b5821620f4129813f21ae0ad40b688c6856b0f543ca400b8dca1c0c00540af890a06ea04bc097015d0a1e5078a4d2a3a2cb213bc44f0d0d063613b92a7031a19ac1604277934619ac0cb41ed83da19b45394263a3c22c42125c1e90605081e455913a83d31d5c1af83571be1074e56894fd07d106ce0d995591b1a12620d9c34b05ae28720c9c3cb08ae092a0c8d5c70a9216fa0b0c67d0495044600d85ee81ff182c00840fb864a4f52076c4730596233a03bc37528e6266a010c0ed00ee05dc01040ed9f263dfc0bc8e6281d3200c31b844725b20efc19783df099613441d6827681cb584425c8447063d038e01682dc81af035c8058ea1032642a206bc5fd1355027e22784b9063d026e22b845a81170afc007404f893e0882007c0d7001e19749158b39001e0dc425b865d2456035c58e800f0cba47e407180ff2456))))) (q (q (q (ReplayFast.packedGroup 6 0x34c0758151068208fc231820327a61eec6ff8053079e0fe46138855062e069403482f3107204e44ad404782ca007c0098c810426033402384d12956019cad38c7709a204b402e8213001e065c0028201023a10dc0f28167057a072c0aa821100a5019e00f86930026033402384d1045a320408080a50505011e0098c81001e007c35180cd0426065c34994710986523c0b28169030e077464c818900aa092c15f813705fa489c37e929705fa092c023805501d60bc403380d103db0bcc12041dd99024df40f684188313007c0668169056606c20c3c01f098603ee00280e8803f007c0b281890aaa007c0a8821325fa4bac0fd81970916001411f89d7052d007e00f82130312155497e848b25d607ec002937b072205d467984c50521007e10981890aaa4bf4102800f00261a4c640800502da05a415e84cd014a04d494b83f1119e007c14180ef0c72060c76c83e903ee0a14277835b0651004e25b800525d608d41708213032e03ec0098555047e4bf4679846304ce0544262929501de10341e4832b0c7205a419483d915ae0d7c0c1d553136e060c0c38dc0832319640ee404d809a0c0a07cc63b0691004e110800f0d46124c32c86510cba183c2ff83c1032e001424a848d2c5a004cb2a84cb0b0a0f2408e811f05d611640c881fd2c12082407c81b5070d024682f8e031d2a410c10d8090863b1cf48bf41cf8cda53d20c4c65d039d043e24487ab0f5a1b9c36e9381021d01360c4804c830b06146f242c9a7420ffc6e882c925f101360268e69030e3e62181c30318d10c66724881f1e690c5619c810c862704345c742ef8cc60efc044844b023204941ff82ef25ed0c361db8c1b170212045f2430b9d3e417411290648613115c00843038e922dc2180c313064244fa0cec2fb268506260268189033a397a14cc6510532114a17dc011089e0b0217bc54d1ea90bc629582f102fe3bb41af8efc85e307a47f842ef8592374204cc5a12cbd004e04c801283230644009416182c2004a002c0050025018e031801285d70bc400940158b96005204fc5cb013d0b8623a801285bb112400942d98816004a16bc5cb071503de07b80128597314400942c18b960c7a093c127002509c61388012803b007400941938326004a00fc01f0025063e0c7801283df172c0f742b7874e004a15ac415002509ae135801280c30184009405980b2004a159d48900250446088801281db03b400941a98352004a14bc5bf0025005e00b801282c7058c009403d807a004a02bc05700250a462518012850b381c00942838a12004a069c0d30025099e6fa8012816702cc00940b18162004a132c57d0025098e290801284bb13ac009425b9352004a124caff0025090e59a8012847f276c009423d8b9623ba11bc5cb281d017602e8012846b596400941d983b2004a119d5f1002508c63308012845f587c009422d9b5a004a110cadf0025084eb088012840b57a40094201ab76004a0fec297002507eea88801283db4e4c00941e18522004a0ebd3ab002501ce039801283ab271c00941cfa3b6004a0e4c539002506ce2a480128357151c00941a78a8a004a0d2c5410025068629f8012833f14f4009419b8bbe004a0ccc5d90025065e2e38012831b1714009417b8b52004a0b3c5a70025055e2a8801282830eac00941318766004a096c3b10025047e2f68012823b17a400940e98bde004a072c5291345028e0978131010252b201fc22d10820f5a009c0a3007e03940468a9f05622ce407488eb11ce0ef4252864f0242022c26c8af300620cf42e182ef05ee11bc009951302b6056432c85c90a3206940d58227039e1f2435f8e611cca319c39281f11cbe0f8ca5740e99622039607480e5007d04362598552813707ec04d4105952a2a8a04cc455013101360cd804c820311cc46740fd89360d0a053c105014d03b600295ec81a700142a5403f807e2cea068c20f086903361b582b280d310949d1406780d2019a05ac0b51681019603295a48187050c0e4409b8642043202dc4a7082100fe01f8b0316724804384803f16062ce404d805a80f7111c24d83bf00f5026e223849b077e4804344807b8caa18dc04d807a80b71a7405184651672480422b805a81472c740618b390146480459d40a39672034407484b7091a1034051825f019a185c32c8983001e030c59b9297057a3b642aa822108aa0e2c335836c8187034c0518b1d0ca2034401f80ed01860f4458e40c397164b7c0a080c281db00fc0668bbc81a7034c074c03f1605034e59d80a301a60484327825f185e2bcc98e881510261f1c39d930704da0a3c3be92a10ca62342069cb1101a3034458e409b813603a42b380d325b1034606880a281a74c4c12e40d184be04b2051c0a3157e02340cc803f0e122bf2066c4b704624f52061c5c917b1028e54f849716762ce4900803f0e122c0a04bc3bb07a501d61dc93f280b712f42aa403f967201d459d805b007e096c0618b1d0c8e120c50496652421016e01f8b1100ea2cec15b83e1102e1bcc4098647077200fc1b08b390c56028c0ab929715e613640cf81a1023a048408f8a9f019a0afc03a8b3b056e2a7c40886c5102a1c842e08b390d1a1abc90082a302d2016c1f48a090346168c10a86f90df64c2490a8743046e0a6c6e48c7d012d03363468c830fd2480412194cc8147) (ReplayFast.packedGroup 6 0x42006c01105720af403486770a9e00340b4817300ce0af403486350ca2019411c88d280cf049c5068a03057a0a644ff82bd00d218d4328848300ca01fa006c2bd00d218d433b82990ca2003403381c1019a019403f88d304722834501848313fd019615c812f046e1724113400d824e0af403486770c6a22040b28c85057210dc0a3816d07d2187c14c86650a361a746408c77294e4b4461381c103de02f4a50819101a6079c16b834f001a068c64480750df626cc032847d0e8652c4870400d801a1a1203ac14703461be437d86ff0e9a1d0c3ee86b700ea3d744f483ef02260b1c715407585360a743428245090649c45858aed0baa0962034c65127be010c341402b81b601a4a38802b0fae08aa015c0692a7251c400880db070600ac13780d480570c2403495390056523c03a804302fa004497e865701b610ec15f827f012a100c28b8399195501a6008830901b601d4021806901ba122c15f81af02fa4dec2e8809507d62c84339867705be12c40c5817480d30c2401880db00ea010c0b6816502d231dc03482bf02fa04ac1c289b71db214740778db31882086c12989f281b701d402184bc812b01d4358809480eb004406d86b10016115c01880db01be18b4346849f008610ec5848b1715f201d41dc86350e6a09642f88939113a1fd203ac00b08ae00c40218491141e08544488af90b6a2c5c58483b901b6037c316868d08c2127c21d8b2d050e13542d883070b261c4403a8259066e146c38d8aa50ca653540e8950f267d037e06d80430d62293206dc043014f2d0458a8a0d072e2bda04ac043164611943588011008600c40538595087601b46118b17149a2c2448088fd165a12949ad931509061cd4235869b04b2056c0ac8809100e2004925877f2ad21e741ee8247230609442b88094814f1ac4507405980c2016405340ad804e320405d8174813f2bf45c880da806300c4a51809f098a03ea04fc03102a6027c11f819308c5027e00280318022027c26294a30922127429684bf024200c406f82bf01c202b206fc48f0805027e04f801105520a8c33d867502a6528c090845f05a2133405c858b06fa0d940ba8107075e0f9a04fc01102a60aa404f893109860af4056409f85860aa4151867b0cea06c4a518ced0242117c06f809f2b4a4aec01681370af25a1a09bd2ed18c9037ea518a8306be0d5c4c980df1b2a04dc27b817f038d04de6d585d11ab9048622f8050813f0f942e885cf2221025e6fc81771be102365528b09012e0962018cb41013e010c00a81b1024e018c00782af162a23e447a8af716420e7425780c1153a4bfc583876b0ed2126c39d87890f3e292c9ff808d15461004327812110d6091404588b90062397c10c826c813f027c008406386720cec5d3401388ae126c15a801300c5049e25b800a814f09c415d80a6812b158404a86d70439043e08f80e902ce4f4a082c17b070104067598225217103e6989846681a70ccc3d440bd8d4a003a017c1b5005d02b606a804d05f659ea034c2c5047a067403440a78326063a052c6450b0d028e25a800a813b37bc0bf8dce81070014162406f801612d494b80c52936346a02ec005252e00a60b480ea802712440ab845704ae2e5402e81190515002e005849103c60f24a948327099a132cb03844f08a218ec0098127038607f2009c2fb001701bc2328491064e00945ed938d0916013431c800b002604c409682bb09ba0afc265816502d203bc09a818307d200a419483d906be043a014c14102620f24195941d253a116412e8232801712442658327004a2f6c9c6806f0916124431c804d00520f2434a948f00860cc44e582bb057e097c05380110a3a0fc4332919708c20a8c32b836f2a7a3b6405682890b5a03bc09a81f702d232140ed80830536060c1f487450f520ca43a0830f09c20f641af800b02264122041d2bb039a3592037c491064e00a4a9c84ca80d34a9c0264067896e0b02032d07700ca3b5c94b80a3205205dc7e7406582f205fc81484371f9d011e1e7837700431204590401f834a068402940078426003c00981970d26007c06686a3008e00840ba937b000a080402c82bd045e0194365800700fd019602e84d1017602740968027004609340b3816307fe0f3407c4007832e00141178201001e1a8c066869309861b2c06987470ae61c5c4698135051a01940fb87bb1bfe0c5c1ec80068043007c00782132916011c35180cd032e1a4c34e800504020164117816f057a0084074811d09864a540b38147051a01fc46983e903ee01a41fd806f00ce1eeca0e8a2b105e0fb2037c9c10cd6000458986bb076a207462a80bc80d30a340a382130d3a140c16c95a725c21eec42a80670a622704335831b2845019e0d186fb0dfe48743ee81cf0d76409c3358179059d008602c8201000a007c0668213032e008421992950f920314063823f01a6020c01381910ab1008600782bd02de065c002822f00b2080400f82132916011c0668013051a01fc03384c3028e008408c806f061a0a4c0824021833604b409884c3000a0fa446981fd0416098c1048c2700420fec0348b130cda08941858dd31d62086c0614069843e08940fb83b5105a068c64482230dee0bd47388eb10e161fba033c047000a007c00782132916234c15e828d03ee05bc1f4805904020334349846d0e2e)) (q (ReplayFast.packedGroup 6 0x6cc0d28083055e146c5068b2b00da096200cc00701060abc00986af00b62bd2004c007003200bc2678335005205cc0b8816d000a002424d84910362056c01e817702ce00fcb1f80c701d600340a68052807f001c0028ad109e613c444f92571146081c049888302861be417c921521be527c872402f800e00a40b9817102da0014004849b0922006405b84bf02b603bcab7802f007a059c0d581c904ba03ac06380272c7e0c143e2403d82b6126c24881b10a3600fa017c00701de55bc4338409012a170408a825f093e0014568826504b606c404194c7020604a413e82dd005e021407580c7004e00941728db3193200f46e68dc500d203cc4b8841680d302546648c890c7a26b4ae68972807b001c0318095000a2b4493887d9007a489c37e86ff0e521f7411d86bd0b4a18f40348258807b001c0028ad1212a413470589711b8d00be003828b018a097416980a927a600ba014c0070032020c009800509a2133421d8335093e00f4014805308b2031400981b100de01ec04a85c10d1e01d45068af71022169410a833901820f1203dc0070c6606c4009851b0b421a6c40388010f12460403a80b5020e03fc0e481b680eb006c9aa406f960e2c14357800e8053001c00280130106006401e84d1099a096c68d80ef293201bc014405d800e134468d84cd000a096c077805d293100f600384d1066a13340d880a3088e107c2108113007a15d42c0824300ea181c27882890a1a009463b80c71bfd01d6b1f80c7067e01fa01ec007083e107422380b304ce047c28c863b0af209ec1b34019800e06c400283990332066c0fe803d0876075c261845908a2001c0058083055e004c03a862d0b4201ec06f8019013d01ee2d0869b10024604357813716264c54af98ba480eb001c0058083055e004c04a8b9b00e900f600381fd0362020c1578013007a124424d803902e205540ad8177024a025403ac5c11642006c9578b06807b001c0fe81330362004c002803d0d1631146888db11ac635fc06c81a30cda030c37f85a50fba1af435d82150c5a1a6c2e081bf15e900f600381fd007a05240b2929500fd01ce219807e807b001c002819b0332137c4f684cb03fa04cc096813102aa05d495283fd0992028c2388003035a49e44b58c8505c60bdc10b802d29421d942ab8c89073604044d982532279004e003816100ae00f40ea806102ae09c403a8199033601cc0fe84df252a004c0aa843702e9004e003801304e200748d8816500fd01d6003801d04e200140b081a727a625ac332819f0002015c9d1815700c2075401e8649056e02fc9e886770ce612c40f580c9041a332c171852f14263222036c8310fe101a626b858680cb2cf45958a0d0dbe06e4583862308764b8a027c00700c201940038061009e010c3578c08809f18b4204804f2629019631680590da212140dd812080b335ac06f40518c5a014450186d10241014612281bb109a12141498b1e809b1abc06d80af00d100fe04a8b0716422cac0c386de80774fc4026402b81f205d200ac065002a10e4502401180b2001e008800701290046003802b002218a431680148023001c090808b000e00ac0338239042a001c01f800f00221c2409585950372164c926851b051e4a82015c03b00220a8c015403b800e00fc01d868d0256003c09080e1011618b4028825909ae193403688090fb602641de81b12552041a036c721054d014610a85b70076165400891e90362121404c8809100214dc3ce85f9251e127c977403f807e004401d8007079e01b4241862b0b2a014434d80670116201c39a808c80a300fc008852d0076120c00382c3057a04e40ae910e807f00ec003801105460f3c0368067005718d49ef802b2ca500ee008803b089e00aa01dc03b0022594c31a8bd103de0e6428d80070b2a16dc01f85d70fc21c4c0bd403f800e04e201dc007002200fc29680a303de4a540ae811300a20aac154803b27e20b4423382c30362059422e848704ae05f2028cd7b002100fe00380cd056201d411c8215002214b426580dd048a00fc0698189000e033400880dd048a01d4158807b0bee2bf405e8043267e06e438d92508077057408993f1252a56a2003c6b100762c8405180068077119401d802b01de0b0201dc0110caa113c0c5805100f6004435882a3160e292c01d8aa280a301ec3588b070022113c0f78655090206c41d683a900a2062e34186870c6a146c3588a4b141a164c595407b80221954384807b0ef9062601580ef0995061e24f84ab00162c820bfc4470591011e1bb8047160d029e0f4817f08fe0bc41ab875c800f001c053409f800e027a046c0070119004e003801282fb001c5cb417b800e0a1a0bbc00705cd058e003827880db001c036415d800e214a0adc00702b902d600380b482b3001c5464139800e224209bc00706e504be00382e88257001c3fa4127800e05f2090c007141d044e00382ba820f001c58b40ff800e2be207dc007167d03be00384bc81c3001c55240df800e2c8a06ec00714ed036e0038bf081a7001c60a40cd800e2b1205ec007175102560038b408117001c5264075800e289a034c0071441019e0038b2c80cb001c5d74043800e303200ac0071501003e0038b08801b13fc31c4007800e022c00680ff0029003600782bd001a010c13b80108087003415e80430d0e) (ReplayFast.packedGroup 6 0x111c0834015812a010c24280148033004c00d80191415006e0038009041e00140fe84d1066a06a40d880170026146c00c8b1f165202bc59e4019800e004c004820f03fa133424f84d1066a005c00282cb0b2206a40d8828f0a3618f435780651641005e00380130012083c0fe84d101a2028c02e4009800e146c004847f003206c400f819903360094051800b0036121c01480070986127c1cc81b10106003c08380ff0672159412c801701fa0464970815525722c3c2004029800e006c012800b093e0064051801f073206c404182af0026146c3578b1315ea0ce4af98565102a096490d81c90e61006e00980250146025400d801f073200640d8831515ed0096003801f025a04c41cc80190362002423f8013004a00a401b809500c600f402982ef061a18f4010c021062500de00c81b10012004c2428058805300640d880090052121401b86af01bd00de01b8029800e002423f801f01de132c093812d02620e6400c81b101060abc009809500c6170401e801b0d42014c40884590f3e2c843e68312804b00640d88009008e009424f95f902c6001c0098025003206c40048047093e57e409b801f026211fc265845904ba04bc28d804100990096003801903620024023801f026211fc01280ad03fe00640d88009008e11fc07791e3000e007c0988019036200240fe825d0052121458c8b0b008300640d88009090a004c28d8051153100de00c81b1001212140098b1e804b001c00c81b10012011c00f81310a36042c08c81fd04ba00a42428b191042045c501401f800e002423f800504b61344266801f26f6031c01180a102ea054408d8773088e03ba00fc007001211fc002825b09a2133401680190362004c00f93d309ea356c10481c5021e13cc012858106ce00dc04080bb014e015201bc00708fe017412e402d829a010200fc01f0156001c002801f005a1d1c0258c6d03461bf43948009003211fc2688037198a08ec10a81b10b4a1bec3a186f90dca020c0898a2900921014295825f01ea0954129824f090e0d5414d8d271a5602542e0866727c100de00381b108fe05440b7816500b6090417e80c3012e0d7c10d90dc805b236486081f3220d007e003804b000a1d1c004847f099a134412d801903620d5c016806d0082007c4e5803700be01ac0b7813500d101ae42a81ec806f11fc0358311006e05bc091401f800e002423f800504b613442668019009600b4036804103620d5c20e80f7003e03ac0b487ba80db001c002874708fe13440d88081026611440a6815100d2528401380bb014d01a69b18357139600dc035805f05da07c4864405f800e0014881895f217900b60038019036200241ae804b000a1d1c23f84d1049200b402f8081026611640a6815103464aec01b84410dfa009c035877701760e941c4809c80bf001c0048019009600b400282490e8e11fc26684d104b606c4020805b139604d401b8441034601ac37e8777074a0e24882895f217d00b60038005049206c41ae874708fe1334268825b005a010402d8135006e068c03581f103ee1bf475490cb0eee252202dc00702de0fdc075825d27a100de003813503461bf43bb805b006a00dc02f8f471292392a02dc13503461bf41ae83a3013a05a4416402d800e00143a384d1066a021c040813308b205340a881a327a24aec37e80b3004e00b405d850d190a37341d1809c8097001c004847f09a200640d8800506fe012c02d8261195e24ac1ae835700f201a4037806d0102116405d8027257501be919904680db001c004847f000a096c26884cd008214c400c837f0096016c1308caf125606c41ab806906ba01e40b48747049201b41e780f1062210a4838406d800e001423f825b02d206c4166847b008d01a60038f3304920c6202dc007036205440b780eb00aa09741fb93d08097001c002837f001211fc26684d104b600640d880130266010409a816f02ca0154048877307ee0a541864041884253540774019800e002423f8005069e0504117818d273e551c05c937b02d205bc27a91ad0032012c1308caf06fe3a544959071103e04cc64f80408097012c09e8e4f02f23c82025c007000a1d1c0d186fd0eee016c025902302f23b4a02dced502f2409200cc007000a0504004847f045e4e7c9bd818d2a8e46b427a816f02d20d3c00c805b028627ac00380050e8e068c37e87770096394c0bc8f2280b7001c1a78141001211fc002822f273e4dec0b4816f2a8e13d40c691ad0032004c1308caf06fe24ac8a98319052a2bd200cc007000a00d409f825300320984657837f1d1e207c8244019800e094c09f80050e8e068c37e87770032012c80a81791d5d012e00390388033404c0bc8eac8013001c0028009093a0504117818d273e551c9bd816f09ea46b42ab8747041a0de41718ccb12d601c46444009800e004c0d88009034a06cc2f580190146002c24f804b012a4994347801b0b822bdc19c85871419012e00380190016127c05181b1001206cc2f580130c5a1a6c4009181009601d4090404b800e00240d980130a3606ec03386af1651006600381b1001206cc2f5803d0a36012c0dd806700322c62025c1b1001200f40098121007f1abc505403d800e49c40d985eb034a020c1578013012a018c0bb92650b8200bc40a87e3042a2832017c09500964d4a014c007012a))) (q (q (ReplayFast.packedGroup 5 0x31d41399144802f004c12f8003002d006e4bb801a8063001c265831d19ce51c4223841b08464aec1a485070aae2a1431d8c8909c241dc335935c8057001c00f802a801b001c0028029001900ae00180e88053001c009800305420a7c0fe80e8804b001c0018024801b001c001800d238a009694a80e8801b001c002800c803f001c002400d800e004c00180e9001a130426180731f8609a44f3814702d205944e2810902aa00cc0fe81d9003600641fd94d90146320200dc01304be000c83b90ab1e76429c6ee80448033004c12f80030346322437d8743002a005e375829a802b0c048a24013800e000c0098057003a0ad422b80310222078400a875b29fa003200ac00700ae09ac00e92fd02d5004e0038003000a03b407482330226020c00980b7002e006c00a84bb05490056003800301da001407481130106004c00b801b098602dc00c8007016e04c40b78014803702dc989817501ce008c9614019886600aa00bc00700060014076811301d2004c2618083258a04c46bb92a503a6059409d801b079e006405b83ff25c2272c072801709fa0e3401981f90cd2341a00dc0070226020c00992c50006001407484c302ca04ec09892a501da35dc0e980b702ba039400b8a1d09fa07d41c6803303f20f5433483210329006600380b70262028c00a4013800e00140898083000603a407681b1001615542628153019613e4a7e803b088e011c03e40098732286497f8a248007002415e80070012004c0a9822d01120204150814b029e000c2aa8039002b0a9495281b1143a03bc0bf80468007001c11681b108da066c0cc855500721a5426f82bd02ea4a540af84710006287400a88330ec9005e1ca81851b8206046e1401582ba0e541af83da80270054009815b0129004e00a815b002a004c24881768027005424d80130c7a005c583401380262cf200bc007141a085400a849d03621244031801700260024938847f041e07f4147851b15ee2c8403295b503921e8caba8258802f005424e80250361005600380050012083c0fe825b09a2133421d80d1093e005c00a81c9003606c400c801f004b16842d28a0c803f49c4009851b003e018c12c8645167a00a40128af680530024147851b0c4e19c2012c6450ff61fcc3e3957523021dbc1149352803f004c00f86af14160b5458f401f80261abc57a401b800e02e40824019800e146c0098009051e083c0fe84d108760cd400b80150392001405985af012a056404a927101f6048407f80df04b218fc2d1833d042a135c2c74015800e005c0098009041e0ab40fe84d1066a133424f80050a3606a40d88019012a013c00a9411001e) (ReplayFast.packedGroup 4 0x41b18355000a03a41cc801d0b82003407180158d1e0304259810d072617d43ea400d800e007410a803f141900260038009031a16bc00180ed036200041b18355000a03a41cc801d04b2135c006801501be048407f800b110a030424f8769072500563578645021a2bd2006c4d7012a28340c3868f01490026003818d0b5e000c07681b100020d8c1aa80050052020c15780e9003a11943488485012a12ac0178259102a135c322876d0b0e0022000c0070006007c07480070006000426282b5098212440068013252a005413a815b02ee451c59e401582da0352000c001003e00a2000c007003e000c074800d0002522c8d884470996001c0068001291610ac0a481fd03ce46c422383cf0812007c00c801513da4dec1f940158006005c8a49145002a19a40a28cc8802f050c0d186fb0e86005a00cc01304be000c83b90ab0136429a000c007003e0034009800300560504041802504fe279c016817501ae039c2618027270a00041f980cf20cd00060038003002608c40008557041a006400d4001806a2fac000402d800e000c009800d010609fc118801f13ce09f4140820d004a08cc030802b025a04c40a08bed13da00cc0a6802d28e2111c029800b19ce00c4172821118ee18040584033841a000c00d81a30df61d0c00b8dd92292)) (q (ReplayFast.packedGroup 3 0x365838f5d0cd606f2005c00700060014074813101da002405d80231aee00a40418399004a004c0d8800108fe002c265848b04fe54e4118844706ee0b6c04a80630c8a0082004c007000600140748029004a020c07681b1000211fc0098009001a005420984c30016060c13f814d0462023c223842306ee0b6c0bb8e1f1c86141471d4015800e001400180e9073203b40d88001003a170459e8a0b15ea168410a83390029003600480070002000c07681b1012a121400280e90052007406f80fb0016130c2094009800e000c00280ed0362002408e8167001a025409080ff00ce08542e18352801b001c00180ed0362) (q (ReplayFast.packedGroup 2 0x14076802901d208cc098800902de02ec6bb80270016000400680148003130c0d8800108fe025400780ef03be0dda007c00103620254243847f2932003a006c007098604c46bb812d000211fc001801301de11eca4c86af25da0032009c007026202ec01381b1000211fc0098003014655bc0ef837700ee) (ReplayFast.packedGroup 0 0x8800100060bfc000808a8007292c000c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30843 : (runProg 6 (evenMask 217) (s30843,get4 s30843 0) p30843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h29 h64 h78 h87 h94 h96 h103 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30843 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R Z7298 u80 80),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5106 u29 29) u86 86) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2185,Z5815,Z2185,Z2185⟩,⟨(R u121 Z2931 121),(R Z6781 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4297 u90 90),(R Z7456 u80 80),(R u68 Z168 68)⟩,⟨Z1386,(R Z5407 u90 90),Z1386,Z1386⟩,⟨Z2353,Z6060,Z2353,Z2353⟩,⟨(R Z3100 u128 128),Z6923,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4419 u29 29) u93 93),Z7608,(R u65 Z427 65)⟩,⟨Z1790,(R (R Z5546 u29 29) u93 93),Z1790,Z1790⟩,⟨Z2611,(R Z6302 u80 80),Z2611,Z2611⟩,⟨Z3475,Z7028,Z3475,Z3475⟩⟩,⟨⟨(R u15 Z711 15),Z4597,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1974,(R Z5705 u126 126),Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6522,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3712,Z7176,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3892,Z7344,(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),(R Z5164 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2222,Z5853,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z6821,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4336,(R Z7475 u80 80),(R u65 Z212 65)⟩,⟨(R u96 Z1426 96),(R (R Z5428 u29 29) u93 93),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2412,Z6118,Z2412,Z2412⟩,⟨Z3237,(R Z6942 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z512 15),Z4500,Z7678,(R u15 Z512 15)⟩,⟨(R u4 Z1838 4),(R (R (R Z5564 u29 29) u93 93) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,Z6368,Z2671,Z2671⟩,⟨Z3540,Z7057,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z731 15),Z4632,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2052 u48 48),(R Z5727 u103 103),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2761 53),Z6646,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3737,(R Z7197 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4149 u86 86),(R Z7399 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R (R Z5332 u29 29) u90 90) u93 93),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2266,Z5923,Z2266,Z2266⟩,⟨(R u57 Z3002 57),Z6879,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),(R (R Z4374 u29 29) u93 93),Z7506,(R u23 (R u15 Z301 15) 23)⟩,⟨(R u96 Z1637 96),Z5485,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u112 Z2482 112),Z6184,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3321,Z6969,Z3321,Z3321⟩⟩,⟨⟨(R u4 Z561 4),(R Z4536 u103 103),Z7719,(R u4 Z561 4)⟩,⟨(R u53 Z1891 53),(R (R (R Z5586 u29 29) u93 93) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2699,Z6422,Z2699,Z2699⟩,⟨Z3582,Z7083,Z3582,Z3582⟩⟩,⟨⟨Z889,(R Z4686 u126 126),Z889,Z889⟩,⟨(R u121 Z2115 121),(R Z5759 u126 126),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6714,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,⟨Z3784,Z7232,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4186 u86 86),(R Z7425 u80 80),(R u4 Z152 4)⟩,⟨Z1343,(R Z5373 u90 90),Z1343,Z1343⟩,⟨(R u112 Z2287 112),Z6018,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3040 121),Z6903,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4400 u29 29) u93 93),Z7548,(R u68 Z366 68)⟩,⟨Z1750,(R (R Z5528 u29 29) u93 93),Z1750,Z1750⟩,⟨Z2560,(R Z6236 u80 80),Z2560,Z2560⟩,⟨Z3380,Z7003,Z3380,Z3380⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4568,Z7801,(R (R Z651 u79 79) u93 93)⟩,⟨Z1943,(R Z5678 u126 126),Z1943,Z1943⟩,⟨(R u53 Z2724 53),Z6478,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3674,Z7124,Z3674,Z3674⟩⟩,⟨⟨Z967,(R Z4721 u126 126),Z967,Z967⟩,⟨Z2161,(R Z5784 u126 126),Z2161,Z2161⟩,⟨Z2898,Z6741,Z2898,Z2898⟩,⟨Z3827,Z7263,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R Z7302 u80 80),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5111 u29 29) u86 86) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2189,Z5825,Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R Z6787 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4306 u90 90) u126 126),(R Z7461 u80 80),(R u68 Z172 68)⟩,⟨Z1391,(R Z5412 u90 90),Z1391,Z1391⟩,⟨(R (R Z2370 u14 14) u48 48),Z6076,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R Z3104 u128 128),Z6927,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z436,Z4474,Z7639,Z436⟩,⟨(R Z1816 u103 103),(R (R Z5550 u29 29) u93 93),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2635,(R Z6322 u80 80),Z2635,Z2635⟩,⟨Z3496,Z7034,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z715 15),Z4605,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1984,(R Z5709 u103 103),Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z6588,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3719,Z7181,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3930 u103 103),Z7349,(R u65 Z31 65)⟩,⟨(R u23 Z1140 23),(R Z5179 u86 86),(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨Z2232,(R Z5858 u126 126),Z2232,Z2232⟩,⟨(R u57 Z2951 57),Z6827,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z225,Z4352,(R Z7483 u80 80),Z225⟩,⟨(R u96 Z1438 96),Z5444,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2416 15),Z6136,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3259 u128 128),Z6948,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4508 u126 126),Z7685,(R Z540 u79 79)⟩,⟨(R u68 Z1854 68),(R (R Z5574 u29 29) u93 93),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,Z6378,Z2678,Z2678⟩,⟨Z3548,(R Z7068 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z817 1),Z4638,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u112 Z2067 112),(R Z5731 u103 103),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2782 117),Z6666,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3743,Z7202,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4154 u86 86),(R Z7404 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5337 u29 29) u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z5958,Z2271,Z2271⟩,⟨(R u57 Z3012 57),(R Z6886 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z334,(R (R (R Z4378 u29 29) u93 93) u103 103),Z7514,Z334⟩,⟨(R u65 Z1689 65),Z5498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6192,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,⟨Z3339,Z6976,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z574 68),(R Z4542 u103 103),Z7728,(R u68 Z574 68)⟩,⟨(R u117 Z1914 117),(R (R Z5661 u103 103) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2705,Z6430,Z2705,Z2705⟩,⟨Z3613,Z7091,Z3613,Z3613⟩⟩,⟨⟨(R Z914 u90 90),Z4692,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u121 Z2126 121),Z5764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2843 117),Z6720,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3791,Z7239,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4258 u29 29) u90 90) u93 93),(R Z7431 u80 80),(R u4 Z156 4)⟩,⟨Z1358,(R (R Z5380 u90 90) u126 126),Z1358,Z1358⟩,⟨Z2316,Z6034,Z2316,Z2316⟩,⟨(R u64 Z3069 64),Z6908,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4406 u29 29) u93 93),Z7567,(R u68 Z379 68)⟩,⟨Z1762,(R (R (R Z5532 u29 29) u93 93) u103 103),Z1762,Z1762⟩,⟨Z2583,Z6250,Z2583,Z2583⟩,⟨Z3417,Z7007,Z3417,Z3417⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4576,Z7810,(R u94 (R u78 Z686 78) 94)⟩,⟨Z1947,Z5684,Z1947,Z1947⟩,⟨(R u53 Z2728 53),Z6484,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3682,Z7141,Z3682,Z3682⟩⟩,⟨⟨(R u4 Z973 4),(R Z4729 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2166,(R Z5788 u126 126),Z2166,Z2166⟩,⟨(R Z2907 u128 128),Z6753,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z3837,Z7269,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7311,(R u1 Z18 1)⟩,⟨Z1018,(R Z5130 u86 86),Z1018,Z1018⟩,⟨Z2210,Z5829,Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z6793,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4314 u29 29) u93 93),(R Z7465 u80 80),(R u1 Z176 1)⟩,⟨Z1396,(R (R Z5419 u29 29) u93 93),Z1396,Z1396⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6086,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6933 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z464,Z4480,Z7661,Z464⟩,⟨(R u4 Z1825 4),(R (R Z5555 u29 29) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,(R Z6336 u80 80),Z2649,Z2649⟩,⟨Z3527,Z7042,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z719 15),(R Z4613 u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1998,(R Z5716 u103 103),Z1998,Z1998⟩,⟨Z2753,Z6610,Z2753,Z2753⟩,⟨Z3725,Z7186,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4126 u86 86) u90 90),Z7367,Z35⟩,⟨(R u23 Z1154 23),(R Z5191 u86 86),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2237,(R Z5862 u126 126),Z2237,Z2237⟩,⟨(R u57 Z2955 57),Z6835,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z251,Z4360,Z7490,Z251⟩,⟨(R u23 (R u15 Z1570 15) 23),(R Z5463 u103 103),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨(R u15 Z2420 15),Z6150,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 Z3266 64),Z6954,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4513 u103 103),Z7703,(R Z545 u79 79)⟩,⟨(R u68 Z1862 68),(R (R Z5578 u29 29) u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2684,Z6390,Z2684,Z2684⟩,⟨Z3566,(R Z7073 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),Z4648,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u112 Z2073 112),(R (R Z5748 u103 103) u126 126),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2807 53),Z6676,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3756,Z7211,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4172 u86 86),(R Z7408 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1296,(R Z5358 u90 90),Z1296,Z1296⟩,⟨(R u112 Z2275 112),Z5974,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3026 121),Z6892,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4384 u29 29) u93 93),Z7531,(R u4 Z341 4)⟩,⟨(R u65 Z1700 65),Z5507,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6210,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨Z3355,Z6983,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4548 u103 103) u126 126),Z7779,(R u68 Z587 68)⟩,⟨Z1929,Z5667,Z1929,Z1929⟩,⟨Z2710,Z6442,Z2710,Z2710⟩,⟨Z3637,Z7103,Z3637,Z3637⟩⟩,⟨⟨Z926,Z4700,Z926,Z926⟩,⟨Z2143,Z5774,Z2143,Z2143⟩,⟨(R u64 Z2877 64),Z6725,(R u64 Z2877 64),(R u64 Z2877 64)⟩,⟨Z3800,Z7245,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4274 u90 90),(R Z7437 u80 80),(R u68 Z160 68)⟩,⟨Z1367,(R Z5393 u90 90),Z1367,Z1367⟩,⟨Z2334,(R Z6042 u80 80),Z2334,Z2334⟩,⟨Z3076,Z6912,Z3076,Z3076⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4410 u29 29) u93 93),Z7579,(R u1 Z392 1)⟩,⟨Z1770,(R (R (R Z5537 u29 29) u93 93) u103 103),Z1770,Z1770⟩,⟨Z2600,Z6270,Z2600,Z2600⟩,⟨Z3424,Z7013,Z3424,Z3424⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4581 u126 126),Z7823,(R u94 (R u78 Z697 78) 94)⟩,⟨Z1954,Z5695,Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z6502,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3688,Z7152,Z3688,Z3688⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2174,Z5795,Z2174,Z2174⟩,⟨(R Z2911 u128 128),Z6758,(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨Z3854,Z7279,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,Z7334,(R u65 Z23 65)⟩,⟨Z1082,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1082,Z1082⟩,⟨Z2216,Z5834,Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z6801,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4325 u103 103),(R Z7470 u80 80),(R u65 Z202 65)⟩,⟨Z1418,(R (R Z5423 u29 29) u93 93),Z1418,Z1418⟩,⟨(R u112 Z2385 112),Z6102,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u64 Z3172 64),(R Z6938 u80 80),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4492,Z7667,(R u78 Z479 78)⟩,⟨(R u4 Z1833 4),(R (R Z5560 u29 29) u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z6350,Z2665,Z2665⟩,⟨Z3534,Z7049,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z723 15),Z4620,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2030,(R Z5722 u103 103),Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z6630,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3730,(R Z7193 u80 80),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4142 u86 86),Z7390,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u23 Z1186 23),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2241,Z5867,Z2241,Z2241⟩,⟨(R u121 Z2980 121),Z6865,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4365,Z7497,(R u78 Z269 78)⟩,⟨(R u96 Z1586 96),(R Z5479 u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u112 Z2433 112),Z6170,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z6960,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4521 u103 103),Z7708,(R u4 Z554 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5582 u29 29) u93 93) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2693,Z6406,Z2693,Z2693⟩,⟨Z3574,(R Z7077 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z882,Z4680,Z882,Z882⟩,⟨(R u57 Z2086 57),(R (R Z5752 u103 103) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2817 53),Z6690,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3778,Z7220,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4180 u86 86),(R Z7416 u80 80),(R u4 Z148 4)⟩,⟨(R Z1310 u30 30),(R (R Z5363 u90 90) u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 Z2281 112),Z6002,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u121 Z3036 121),Z6898,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4390 u29 29) u93 93),Z7535,(R u4 Z351 4)⟩,⟨Z1726,(R (R Z5523 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6221,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,Z6989,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z612 15),Z4556,Z7789,(R u15 Z612 15)⟩,⟨Z1937,Z5671,Z1937,Z1937⟩,⟨Z2716,Z6468,Z2716,Z2716⟩,⟨Z3645,Z7116,Z3645,Z3645⟩⟩,⟨⟨Z952,Z4708,Z952,Z952⟩,⟨Z2154,Z5779,Z2154,Z2154⟩,⟨Z2891,(R Z6733 u80 80),Z2891,Z2891⟩,⟨Z3806,Z7259,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4281 u90 90),(R Z7441 u80 80),(R u68 Z164 68)⟩,⟨Z1377,(R Z5403 u90 90),Z1377,Z1377⟩,⟨Z2345,Z6052,Z2345,Z2345⟩,⟨Z3093,(R Z6917 u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4415 u29 29) u93 93) u126 126),Z7598,(R u65 Z418 65)⟩,⟨Z1777,(R (R (R Z5541 u29 29) u93 93) u103 103),Z1777,Z1777⟩,⟨Z2607,Z6286,Z2607,Z2607⟩,⟨Z3470,Z7019,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z707 15),Z4586,Z7840,(R u15 Z707 15)⟩,⟨Z1968,(R Z5700 u126 126),Z1968,Z1968⟩,⟨(R u117 Z2739 117),Z6512,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3696,Z7165,Z3696,Z3696⟩⟩,⟨⟨(R u4 Z989 4),(R Z5101 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2178,Z5807,Z2178,Z2178⟩,⟨(R u57 Z2926 57),Z6773,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3861,Z7290,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R Z7299 u80 80),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5107 u29 29) u86 86) u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2186,(R Z5816 u126 126),Z2186,Z2186⟩,⟨(R u121 Z2932 121),(R Z6782 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4298 u90 90),(R Z7457 u80 80),(R u68 Z169 68)⟩,⟨Z1388,(R Z5408 u90 90),Z1388,Z1388⟩,⟨Z2354,Z6065,Z2354,Z2354⟩,⟨(R Z3101 u128 128),Z6924,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4420 u29 29) u93 93),Z7635,(R u65 Z428 65)⟩,⟨(R Z1813 u103 103),(R (R Z5547 u29 29) u93 93),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2613,(R Z6306 u80 80),Z2613,Z2613⟩,⟨Z3489,Z7029,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z712 15),Z4598,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1975,Z5706,Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z6526,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3713,Z7177,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3910 u90 90),Z7346,(R u65 Z28 65)⟩,⟨(R u23 Z1134 23),(R Z5168 u86 86),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2224,Z5854,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z6823,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4337,(R Z7476 u80 80),(R u65 Z214 65)⟩,⟨(R u96 Z1427 96),(R (R (R Z5429 u29 29) u93 93) u126 126),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2413,Z6122,Z2413,Z2413⟩,⟨Z3256,(R Z6943 u80 80),Z3256,Z3256⟩⟩,⟨⟨Z517,Z4502,Z7679,Z517⟩,⟨(R u68 Z1848 68),(R (R Z5565 u29 29) u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2672,Z6370,Z2672,Z2672⟩,⟨Z3543,Z7061,Z3543,Z3543⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4633,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z2053,(R Z5728 u103 103),Z2053,Z2053⟩,⟨(R u53 Z2762 53),Z6654,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3738,(R Z7198 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R Z4150 u86 86),(R Z7400 u80 80),Z88⟩,⟨Z1235,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1235,Z1235⟩,⟨(R Z2267 u48 48),Z5931,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3003 57),Z6881,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4375 u29 29) u93 93),Z7508,(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5486 u126 126),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u112 Z2485 112),Z6186,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3325,Z6971,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z563 4),(R Z4537 u103 103),Z7720,(R u4 Z563 4)⟩,⟨(R u117 Z1903 117),(R Z5653 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2700,Z6424,Z2700,Z2700⟩,⟨Z3583,Z7086,Z3583,Z3583⟩⟩,⟨⟨Z894,(R Z4688 u126 126),Z894,Z894⟩,⟨(R u121 Z2121 121),Z5760,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6716 u80 80),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,⟨Z3786,Z7234,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4187 u86 86),(R Z7428 u80 80),(R u4 Z153 4)⟩,⟨Z1346,(R Z5376 u90 90),Z1346,Z1346⟩,⟨Z2292,Z6022,Z2292,Z2292⟩,⟨(R u121 Z3041 121),Z6904,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4402 u29 29) u93 93),Z7553,(R u68 Z367 68)⟩,⟨Z1755,(R (R Z5529 u29 29) u93 93),Z1755,Z1755⟩,⟨Z2576,Z6238,Z2576,Z2576⟩,⟨Z3412,Z7004,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z683 78),Z4572,Z7805,(R u78 Z683 78)⟩,⟨Z1944,Z5681,Z1944,Z1944⟩,⟨(R u53 Z2725 53),Z6480,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,Z7126,Z3675,Z3675⟩⟩,⟨⟨(R Z968 u87 87),(R Z4723 u126 126),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2162,Z5785,Z2162,Z2162⟩,⟨Z2901,Z6745,Z2901,Z2901⟩,⟨Z3830,Z7265,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R Z7303 u80 80),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z5112 u29 29) u86 86) u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2198,(R Z5826 u126 126),Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z6788 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4309 u90 90),(R Z7462 u80 80),(R u68 Z173 68)⟩,⟨Z1392,(R Z5414 u90 90),Z1392,Z1392⟩,⟨(R (R Z2374 u14 14) u48 48),Z6078,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3105,Z6928,Z3105,Z3105⟩⟩,⟨⟨Z440,Z4475,Z7640,Z440⟩,⟨(R Z1817 u103 103),(R (R Z5551 u29 29) u93 93),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2639,(R Z6326 u80 80),Z2639,Z2639⟩,⟨Z3498,Z7037,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z716 15),Z4606,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1985,(R Z5713 u103 103),Z1985,Z1985⟩,⟨(R u117 Z2749 117),Z6594,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3721,Z7182,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3934,Z7350,(R u65 Z32 65)⟩,⟨(R u23 Z1146 23),(R Z5183 u86 86),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2233,Z5859,Z2233,Z2233⟩,⟨(R u57 Z2952 57),Z6831,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z228,Z4353,(R Z7484 u80 80),Z228⟩,⟨(R u96 Z1439 96),(R Z5452 u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2417 15),Z6138,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3260 u128 128),Z6950,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4509,Z7697,(R Z541 u79 79)⟩,⟨(R u68 Z1857 68),(R (R (R Z5575 u29 29) u93 93) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,Z6379,Z2679,Z2679⟩,⟨Z3550,(R Z7069 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z4641 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u112 Z2070 112),(R Z5738 u103 103),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2785 117),Z6668,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3745,Z7204,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4156 u86 86),(R Z7405 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5338 u29 29) u90 90) u93 93) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2272,Z5962,Z2272,Z2272⟩,⟨(R u57 Z3013 57),Z6887,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4380 u29 29) u93 93) u103 103),Z7515,(R u4 Z335 4)⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6200,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3341,Z6978,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z580 68),(R Z4544 u103 103),Z7730,(R u68 Z580 68)⟩,⟨(R u117 Z1917 117),(R Z5662 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2706,Z6434,Z2706,Z2706⟩,⟨Z3620,Z7096,Z3620,Z3620⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4694,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 Z2128 121),Z5765,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,Z6722,Z2859,Z2859⟩,⟨Z3795,Z7242,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4266 u90 90),(R Z7432 u80 80),(R u4 Z157 4)⟩,⟨Z1363,(R Z5381 u90 90),Z1363,Z1363⟩,⟨Z2318,Z6036,Z2318,Z2318⟩,⟨(R u64 Z3070 64),Z6909,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4407 u29 29) u93 93),Z7574,(R Z384 u80 80)⟩,⟨Z1763,(R (R (R Z5533 u29 29) u93 93) u103 103),Z1763,Z1763⟩,⟨Z2585,Z6258,Z2585,Z2585⟩,⟨Z3418,Z7009,Z3418,Z3418⟩⟩,⟨⟨(R u78 Z687 78),Z4578,Z7813,(R u78 Z687 78)⟩,⟨Z1948,(R Z5685 u126 126),Z1948,Z1948⟩,⟨(R u53 Z2729 53),Z6486,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3683,Z7143,Z3683,Z3683⟩⟩,⟨⟨(R u4 Z976 4),(R Z4730 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2167,Z5792,Z2167,Z2167⟩,⟨Z2908,Z6755,Z2908,Z2908⟩,⟨Z3839,Z7272,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,Z7313,(R u65 Z20 65)⟩,⟨Z1023,(R Z5133 u86 86),Z1023,Z1023⟩,⟨Z2212,(R Z5830 u126 126),Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z6797,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4316 u29 29) u93 93),(R Z7466 u80 80),(R u1 Z180 1)⟩,⟨Z1398,(R (R (R Z5420 u29 29) u93 93) u103 103),Z1398,Z1398⟩,⟨Z2379,Z6090,Z2379,Z2379⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6934 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z465 u14 14),Z4482,Z7663,(R Z465 u14 14)⟩,⟨(R u4 Z1827 4),(R (R Z5556 u29 29) u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,(R Z6338 u80 80),Z2660,Z2660⟩,⟨Z3528,Z7044,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z720 15),(R Z4614 u126 126),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2001,(R Z5717 u103 103),Z2001,Z2001⟩,⟨(R u53 Z2754 53),Z6614,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3726,(R Z7189 u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4129 u86 86),Z7368,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u23 Z1155 23),(R (R Z5192 u86 86) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2238,(R Z5864 u126 126),Z2238,Z2238⟩,⟨(R u57 Z2956 57),Z6836,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4361 u126 126),Z7492,(R Z253 u14 14)⟩,⟨(R u23 Z1571 23),(R Z5471 u126 126),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u15 Z2421 15),Z6154,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 Z3269 64),Z6955,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z546,(R Z4516 u103 103),Z7705,Z546⟩,⟨(R u68 Z1863 68),(R (R (R Z5579 u29 29) u93 93) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,Z6394,Z2690,Z2690⟩,⟨Z3568,(R Z7074 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),Z4674,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u112 Z2076 112),(R Z5749 u103 103),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2808 53),Z6678,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3763,Z7212,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4174 u86 86),(R Z7412 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1302,(R Z5360 u90 90),Z1302,Z1302⟩,⟨Z2278,Z5982,Z2278,Z2278⟩,⟨(R u121 Z3027 121),Z6894,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4385 u29 29) u93 93),Z7532,(R u4 Z345 4)⟩,⟨Z1706,(R Z5508 u126 126),Z1706,Z1706⟩,⟨Z2507,Z6214,Z2507,Z2507⟩,⟨Z3357,Z6985,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z592 68),(R Z4549 u103 103),Z7784,(R u68 Z592 68)⟩,⟨Z1931,Z5668,Z1931,Z1931⟩,⟨Z2713,Z6450,Z2713,Z2713⟩,⟨Z3639,Z7112,Z3639,Z3639⟩⟩,⟨⟨(R u23 Z935 23),(R Z4702 u126 126),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2147,Z5775,Z2147,Z2147⟩,⟨Z2878,Z6726,Z2878,Z2878⟩,⟨Z3801,Z7246,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4275 u90 90),(R Z7438 u80 80),(R u68 Z161 68)⟩,⟨Z1370,(R Z5394 u90 90),Z1370,Z1370⟩,⟨Z2336,(R Z6044 u80 80),Z2336,Z2336⟩,⟨Z3086,Z6913,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4412 u29 29) u93 93),Z7582,(R u1 Z395 1)⟩,⟨Z1771,(R (R (R Z5538 u29 29) u93 93) u103 103),Z1771,Z1771⟩,⟨Z2601,Z6274,Z2601,Z2601⟩,⟨Z3465,Z7014,Z3465,Z3465⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4583 u126 126),Z7827,(R u94 (R u78 Z698 78) 94)⟩,⟨Z1961,Z5697,Z1961,Z1961⟩,⟨(R u53 Z2736 53),Z6506,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3690,Z7154,Z3690,Z3690⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5087 u86 86) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2175,Z5802,Z2175,Z2175⟩,⟨(R u57 Z2917 57),Z6760,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3858,Z7280,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3888,Z7337,(R u65 Z24 65)⟩,⟨Z1088,(R (R Z5147 u86 86) u103 103),Z1088,Z1088⟩,⟨Z2219,(R Z5835 u126 126),Z2219,Z2219⟩,⟨(R u121 Z2944 121),Z6803,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4328 u103 103),(R Z7471 u80 80),(R u65 Z206 65)⟩,⟨(R Z1419 u32 32),(R (R Z5425 u29 29) u93 93),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6106,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨(R Z3183 u30 30),(R Z6939 u80 80),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z490 u90 90),Z4494,Z7670,(R Z490 u90 90)⟩,⟨(R u4 Z1834 4),(R (R Z5561 u29 29) u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z6354,Z2666,Z2666⟩,⟨Z3536,Z7050,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z724 15),Z4625,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z2031,(R (R Z5723 u103 103) u126 126),Z2031,Z2031⟩,⟨(R u53 Z2758 53),Z6634,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3732,(R Z7194 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4144 u86 86),Z7392,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1208 u32 32),(R (R (R (R Z5329 u29 29) u90 90) u93 93) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2242,(R Z5868 u126 126),Z2242,Z2242⟩,⟨(R (R Z2998 u90 90) u126 126),Z6866,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R Z277 u86 86),Z4366,Z7499,(R Z277 u86 86)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),Z5480,(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨Z2439,(R Z6174 u80 80),Z2439,Z2439⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z6962,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4524 u103 103),Z7709,(R u4 Z555 4)⟩,⟨(R u53 Z1879 53),(R (R Z5583 u29 29) u93 93),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2694,Z6414,Z2694,Z2694⟩,⟨Z3575,(R Z7078 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z885,Z4682,Z885,Z885⟩,⟨(R u57 Z2089 57),Z5753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2818 53),Z6692,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3780,Z7224,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4182 u86 86) u126 126),(R Z7417 u80 80),(R u4 Z149 4)⟩,⟨Z1312,(R (R Z5368 u90 90) u103 103),Z1312,Z1312⟩,⟨Z2282,Z6006,Z2282,Z2282⟩,⟨(R u121 Z3037 121),Z6899,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4392 u29 29) u93 93),Z7537,(R u4 Z352 4)⟩,⟨Z1729,(R (R Z5524 u29 29) u93 93),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6224,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z6990,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z614 15),Z4557,Z7797,(R u15 Z614 15)⟩,⟨Z1938,Z5672,Z1938,Z1938⟩,⟨Z2717,Z6470,Z2717,Z2717⟩,⟨Z3647,Z7119,Z3647,Z3647⟩⟩,⟨⟨Z958,(R Z4714 u126 126),Z958,Z958⟩,⟨Z2157,Z5780,Z2157,Z2157⟩,⟨Z2892,Z6734,Z2892,Z2892⟩,⟨Z3808,Z7260,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4282 u90 90),(R Z7453 u80 80),(R u68 Z165 68)⟩,⟨Z1378,(R Z5404 u90 90),Z1378,Z1378⟩,⟨Z2346,Z6054,Z2346,Z2346⟩,⟨Z3094,Z6919,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4416 u29 29) u93 93) u126 126),Z7599,(R u65 Z421 65)⟩,⟨Z1782,(R (R Z5542 u29 29) u93 93),Z1782,Z1782⟩,⟨Z2608,(R Z6294 u80 80),Z2608,Z2608⟩,⟨Z3471,Z7020,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z708 15),Z4588,Z7844,(R u15 Z708 15)⟩,⟨Z1971,Z5702,Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z6514,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3707,Z7168,Z3707,Z3707⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5103 u29 29) u86 86) u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2182,(R Z5809 u126 126),Z2182,Z2182⟩,⟨(R u57 Z2928 57),Z6775,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3862,(R Z7294 u80 80),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R Z7300 u80 80),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5109 u29 29) u86 86) u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2187,Z5823,Z2187,Z2187⟩,⟨(R u121 Z2933 121),(R Z6784 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4302 u90 90),(R Z7458 u80 80),(R u68 Z170 68)⟩,⟨Z1389,(R Z5409 u90 90),Z1389,Z1389⟩,⟨Z2356,Z6070,Z2356,Z2356⟩,⟨Z3102,Z6925,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z430 65),(R Z4469 u103 103),Z7636,(R u65 Z430 65)⟩,⟨(R Z1814 u103 103),(R (R Z5548 u29 29) u93 93),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2623,(R Z6314 u80 80),Z2623,Z2623⟩,⟨Z3491,Z7031,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z713 15),Z4600,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1976,(R Z5707 u126 126),Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z6570,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3716,Z7179,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3914,Z7347,(R u65 Z29 65)⟩,⟨(R u23 Z1135 23),(R (R Z5170 u86 86) u126 126),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2226,(R Z5855 u126 126),Z2226,Z2226⟩,⟨(R u57 Z2949 57),Z6825,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4340,(R Z7477 u80 80),(R u65 Z218 65)⟩,⟨Z1429,(R (R Z5430 u29 29) u93 93),Z1429,Z1429⟩,⟨(R u15 Z2414 15),Z6126,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3257,(R Z6944 u80 80),Z3257,Z3257⟩⟩,⟨⟨Z529,Z4504,Z7682,Z529⟩,⟨(R u68 Z1851 68),(R (R Z5572 u29 29) u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2673,Z6374,Z2673,Z2673⟩,⟨Z3545,Z7062,Z3545,Z3545⟩⟩,⟨⟨Z811,Z4634,Z811,Z811⟩,⟨(R Z2055 u48 48),(R Z5729 u103 103),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2763 53),Z6658,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3739,(R Z7199 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4152 u86 86),(R Z7402 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u48 48),Z5938,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 Z3010 57),Z6884,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4376 u29 29) u93 93),Z7510,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5487,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u112 Z2491 112),Z6188,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3331,Z6973,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),(R Z4538 u103 103),Z7723,(R u4 Z564 4)⟩,⟨(R u117 Z1905 117),(R Z5655 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2703,Z6426,Z2703,Z2703⟩,⟨Z3585,Z7087,Z3585,Z3585⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4689,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u121 Z2123 121),Z5762,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),Z6717,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3787,Z7235,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4188 u86 86),(R Z7429 u80 80),(R u4 Z154 4)⟩,⟨Z1347,(R Z5377 u90 90),Z1347,Z1347⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨Z3052,Z6905,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4404 u29 29) u93 93),Z7554,(R u68 Z372 68)⟩,⟨Z1760,(R (R (R Z5530 u29 29) u93 93) u126 126),Z1760,Z1760⟩,⟨Z2581,Z6242,Z2581,Z2581⟩,⟨Z3413,Z7005,Z3413,Z3413⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4573,Z7806,(R u94 (R u78 Z684 78) 94)⟩,⟨Z1945,Z5682,Z1945,Z1945⟩,⟨(R u53 Z2726 53),Z6481,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,Z7137,Z3677,Z3677⟩⟩,⟨⟨(R Z969 u87 87),(R Z4724 u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2163,(R Z5786 u126 126),Z2163,Z2163⟩,⟨Z2904,(R Z6749 u80 80),Z2904,Z2904⟩,⟨Z3833,Z7266,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R Z7304 u80 80),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z5113 u29 29) u86 86) u93 93) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2202,Z5827,Z2202,Z2202⟩,⟨(R u121 Z2937 121),(R Z6789 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4310 u90 90),(R Z7463 u80 80),(R u68 Z174 68)⟩,⟨Z1393,(R Z5416 u90 90),Z1393,Z1393⟩,⟨(R u112 Z2375 112),Z6082,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6929,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4476,Z7641,(R Z461 u14 14)⟩,⟨Z1818,(R (R Z5553 u29 29) u93 93),Z1818,Z1818⟩,⟨Z2646,(R Z6330 u80 80),Z2646,Z2646⟩,⟨Z3501,(R Z7038 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z717 15),Z4608,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1986,(R Z5714 u103 103),Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z6602,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3722,Z7184,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3958,Z7365,(R u65 Z33 65)⟩,⟨(R u23 Z1151 23),(R Z5189 u86 86),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2234,(R Z5860 u126 126),Z2234,Z2234⟩,⟨(R u57 Z2953 57),Z6833,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4354,(R Z7486 u80 80),(R Z249 u14 14)⟩,⟨(R Z1444 u90 90),Z5453,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2418,Z6142,Z2418,Z2418⟩,⟨(R Z3261 u128 128),Z6952,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z543,Z4510,Z7700,Z543⟩,⟨(R u68 Z1859 68),(R (R Z5576 u29 29) u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,Z6382,Z2680,Z2680⟩,⟨Z3563,(R Z7070 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R Z4643 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u112 Z2071 112),(R (R Z5741 u103 103) u126 126),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6673,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3746,Z7206,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4158 u86 86),(R Z7406 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5339 u29 29) u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u112 Z2273 112),Z5966,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3014 57),Z6889,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4381 u29 29) u93 93),Z7516,(R u4 Z339 4)⟩,⟨(R u65 Z1694 65),Z5505,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6202,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨Z3352,Z6979,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4545 u103 103) u126 126),Z7771,(R u68 Z581 68)⟩,⟨(R Z1919 u103 103),Z5663,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2707,Z6438,Z2707,Z2707⟩,⟨Z3633,Z7098,Z3633,Z3633⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4696,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2131,(R Z5766 u126 126),Z2131,Z2131⟩,⟨Z2865,Z6723,Z2865,Z2865⟩,⟨Z3797,Z7243,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4269 u90 90) u103 103),(R Z7435 u80 80),(R u4 Z158 4)⟩,⟨Z1364,(R (R Z5388 u90 90) u126 126),Z1364,Z1364⟩,⟨Z2320,Z6038,Z2320,Z2320⟩,⟨(R u64 Z3071 64),Z6910,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z387,(R (R Z4408 u29 29) u93 93),Z7575,Z387⟩,⟨Z1764,(R (R (R Z5534 u29 29) u93 93) u103 103),Z1764,Z1764⟩,⟨Z2598,Z6262,Z2598,Z2598⟩,⟨Z3420,Z7010,Z3420,Z3420⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4579,Z7819,(R u94 (R u78 Z688 78) 94)⟩,⟨Z1949,Z5693,Z1949,Z1949⟩,⟨(R u53 Z2731 53),Z6498,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3684,Z7145,Z3684,Z3684⟩⟩,⟨⟨(R u4 Z978 4),(R Z4732 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2171,Z5793,Z2171,Z2171⟩,⟨(R Z2909 u128 128),Z6756,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z3840,Z7274,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7314,(R u65 Z21 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5136 u86 86) u126 126),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2214,Z5831,Z2214,Z2214⟩,⟨(R u121 Z2941 121),Z6798,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z181 1),Z4322,(R Z7468 u80 80),(R u1 Z181 1)⟩,⟨Z1410,(R (R Z5421 u29 29) u93 93),Z1410,Z1410⟩,⟨(R u78 Z2381 78),Z6092,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6935 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4484,Z7664,(R Z466 u14 14)⟩,⟨(R u4 Z1828 4),(R (R (R Z5557 u29 29) u93 93) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,(R Z6340 u80 80),Z2661,Z2661⟩,⟨Z3530,Z7047,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z721 15),(R Z4616 u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z2002,(R Z5719 u103 103),Z2002,Z2002⟩,⟨(R u53 Z2755 53),Z6618,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3727,(R Z7190 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4130 u86 86),Z7380,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1182,(R (R (R Z5313 u29 29) u90 90) u93 93),Z1182,Z1182⟩,⟨Z2239,Z5865,Z2239,Z2239⟩,⟨(R u121 Z2974 121),Z6837,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4362 u126 126),Z7493,(R Z254 u14 14)⟩,⟨(R u15 Z1572 15),Z5472,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u112 Z2428 112),Z6158,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u64 Z3275 64),Z6956,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4517 u103 103),Z7706,(R u4 Z548 4)⟩,⟨(R u68 Z1864 68),(R (R Z5580 u29 29) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2691,Z6402,Z2691,Z2691⟩,⟨Z3570,(R Z7075 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z859,Z4676,Z859,Z859⟩,⟨(R Z2079 u103 103),(R (R Z5750 u103 103) u126 126),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2809 53),Z6682,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3775,Z7213,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4177 u86 86),(R Z7414 u80 80),(R u4 Z146 4)⟩,⟨Z1304,(R (R Z5361 u90 90) u126 126),Z1304,Z1304⟩,⟨(R u112 Z2279 112),Z5986,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 Z3028 121),Z6895,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4386 u29 29) u93 93),Z7533,(R u4 Z346 4)⟩,⟨Z1712,(R (R (R Z5521 u29 29) u93 93) u103 103),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6217,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,Z6986,Z3359,Z3359⟩⟩,⟨⟨(R Z595 u80 80),(R Z4552 u103 103),Z7785,(R Z595 u80 80)⟩,⟨Z1933,Z5669,Z1933,Z1933⟩,⟨Z2714,Z6462,Z2714,Z2714⟩,⟨Z3641,Z7114,Z3641,Z3641⟩⟩,⟨⟨Z941,(R Z4704 u126 126),Z941,Z941⟩,⟨Z2149,Z5776,Z2149,Z2149⟩,⟨(R u64 Z2879 64),Z6727,(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z3803,Z7257,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4277 u90 90),(R Z7439 u80 80),(R u68 Z162 68)⟩,⟨Z1373,(R (R Z5395 u90 90) u126 126),Z1373,Z1373⟩,⟨Z2342,Z6046,Z2342,Z2342⟩,⟨Z3088,Z6914,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4413 u29 29) u93 93) u126 126),Z7583,(R u1 Z396 1)⟩,⟨Z1773,(R (R (R Z5539 u29 29) u93 93) u103 103),Z1773,Z1773⟩,⟨Z2602,Z6280,Z2602,Z2602⟩,⟨Z3467,Z7017,Z3467,Z3467⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4584 u126 126),Z7837,(R (R u78 Z700 78) u80 80)⟩,⟨Z1963,Z5698,Z1963,Z1963⟩,⟨(R u117 Z2737 117),Z6508,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,Z7159,Z3691,Z3691⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5088 u29 29) u86 86) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2176,(R Z5805 u126 126),Z2176,Z2176⟩,⟨(R u57 Z2920 57),Z6761,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3859,Z7281,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3889,Z7340,(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),(R Z5152 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2220,Z5836,Z2220,Z2220⟩,⟨(R u121 Z2945 121),Z6814,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4329,(R Z7472 u80 80),(R u65 Z207 65)⟩,⟨(R Z1420 u32 32),(R (R Z5426 u29 29) u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z6110 u80 80),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3211,(R Z6940 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z493,Z4496,Z7674,Z493⟩,⟨(R u4 Z1836 4),(R (R Z5562 u29 29) u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3538,(R Z7053 u80 80),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z725 15),Z4626,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2033,(R Z5724 u103 103),Z2033,Z2033⟩,⟨(R u53 Z2759 53),Z6638,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3733,(R Z7195 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4145 u86 86) u103 103),Z7395,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2245,(R Z5869 u126 126),Z2245,Z2245⟩,⟨(R u57 Z3000 57),Z6872,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z281,Z4368,Z7504,Z281⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5483,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6178,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),Z6964,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4529 u103 103),Z7714,(R u4 Z557 4)⟩,⟨(R u53 Z1885 53),(R (R (R Z5584 u29 29) u93 93) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2697,Z6416,Z2697,Z2697⟩,⟨Z3577,(R Z7079 u80 80),Z3577,Z3577⟩⟩,⟨⟨Z887,Z4684,Z887,Z887⟩,⟨(R u57 Z2095 57),Z5757,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6694,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,⟨Z3782,Z7227,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4184 u86 86) u126 126),(R Z7418 u80 80),(R u4 Z150 4)⟩,⟨(R Z1313 u30 30),(R (R Z5369 u90 90) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2284,Z6010,Z2284,Z2284⟩,⟨(R u121 Z3038 121),Z6901,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4397 u29 29) u93 93),Z7540,(R u4 Z353 4)⟩,⟨Z1734,(R (R Z5526 u29 29) u93 93),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6226,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,Z7001,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z632 78),Z4560,Z7799,(R u78 Z632 78)⟩,⟨Z1939,Z5675,Z1939,Z1939⟩,⟨Z2718,Z6472,Z2718,Z2718⟩,⟨Z3649,Z7120,Z3649,Z3649⟩⟩,⟨⟨(R Z964 u87 87),(R Z4716 u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2159,(R Z5781 u126 126),Z2159,Z2159⟩,⟨Z2895,Z6737,Z2895,Z2895⟩,⟨Z3809,Z7261,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4290 u90 90),(R Z7454 u80 80),(R u68 Z166 68)⟩,⟨Z1379,(R Z5405 u90 90),Z1379,Z1379⟩,⟨Z2347,Z6057,Z2347,Z2347⟩,⟨Z3098,Z6920,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4417 u29 29) u93 93),Z7600,(R u65 Z422 65)⟩,⟨Z1787,(R (R Z5543 u29 29) u93 93),Z1787,Z1787⟩,⟨Z2609,(R Z6298 u80 80),Z2609,Z2609⟩,⟨Z3472,Z7023,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z709 15),Z4589,Z7846,(R u15 Z709 15)⟩,⟨Z1972,(R Z5703 u126 126),Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z6518,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3708,(R Z7173 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R (R Z5104 u29 29) u86 86) u93 93) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2183,(R Z5812 u126 126),Z2183,Z2183⟩,⟨(R u57 Z2929 57),(R Z6779 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3866,(R Z7295 u80 80),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R Z7301 u80 80),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5110 u29 29) u86 86) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2188,Z5824,Z2188,Z2188⟩,⟨(R u121 Z2934 121),(R Z6785 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4305 u90 90) u126 126),(R Z7459 u80 80),(R u68 Z171 68)⟩,⟨Z1390,(R (R Z5410 u90 90) u126 126),Z1390,Z1390⟩,⟨Z2365,Z6074,Z2365,Z2365⟩,⟨(R Z3103 u128 128),Z6926,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4472 u103 103),Z7637,(R u65 Z431 65)⟩,⟨Z1815,(R (R (R Z5549 u29 29) u93 93) u126 126),Z1815,Z1815⟩,⟨Z2634,(R Z6318 u80 80),Z2634,Z2634⟩,⟨Z3495,Z7032,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z714 15),Z4604,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1982,(R Z5708 u103 103),Z1982,Z1982⟩,⟨(R u117 Z2747 117),Z6582,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3718,Z7180,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3919 u29 29) u93 93),Z7348,(R u65 Z30 65)⟩,⟨(R u23 Z1137 23),(R Z5171 u86 86),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2228,Z5856,Z2228,Z2228⟩,⟨(R u57 Z2950 57),Z6826,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4346,(R Z7479 u80 80),(R u65 Z219 65)⟩,⟨Z1430,(R Z5443 u103 103),Z1430,Z1430⟩,⟨Z2415,Z6134,Z2415,Z2415⟩,⟨(R Z3258 u128 128),Z6947,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z535,(R Z4506 u126 126),Z7683,Z535⟩,⟨(R u68 Z1853 68),(R (R Z5573 u29 29) u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z6377,Z2677,Z2677⟩,⟨Z3546,Z7065,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),Z4636,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2056 u48 48),(R (R Z5730 u103 103) u126 126),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2780 117),Z6662,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3741,(R Z7200 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4153 u86 86),(R Z7403 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1244 57),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2269 112),Z5954,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3011 57),Z6885,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z4377 u29 29) u93 93) u103 103),Z7513,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 Z2501 112) u128 128),Z6190,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3337,Z6975,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z566 4),(R Z4540 u103 103),Z7724,(R u4 Z566 4)⟩,⟨(R u117 Z1907 117),(R Z5659 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,Z6428,Z2704,Z2704⟩,⟨Z3586,Z7088,Z3586,Z3586⟩⟩,⟨⟨(R Z913 u86 86),Z4690,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u121 Z2125 121),Z5763,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),Z6719,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3789,Z7236,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4254 u90 90),(R Z7430 u80 80),(R u4 Z155 4)⟩,⟨Z1349,(R Z5379 u90 90),Z1349,Z1349⟩,⟨Z2299,Z6033,Z2299,Z2299⟩,⟨(R u64 Z3059 64),Z6906,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4405 u29 29) u93 93),Z7562,(R u68 Z373 68)⟩,⟨Z1761,(R (R Z5531 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2582,Z6246,Z2582,Z2582⟩,⟨Z3415,Z7006,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z685 78),Z4574,Z7808,(R u78 Z685 78)⟩,⟨Z1946,Z5683,Z1946,Z1946⟩,⟨(R u53 Z2727 53),Z6482,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3680,Z7140,Z3680,Z3680⟩⟩,⟨⟨Z970,Z4728,Z970,Z970⟩,⟨Z2164,Z5787,Z2164,Z2164⟩,⟨(R Z2906 u128 128),Z6750,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3835,Z7268,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R Z7305 u80 80),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5114 u29 29) u86 86) u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2207,Z5828,Z2207,Z2207⟩,⟨(R u121 Z2938 121),(R Z6790 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z175,(R Z4311 u90 90),(R Z7464 u80 80),Z175⟩,⟨Z1394,(R (R Z5417 u90 90) u126 126),Z1394,Z1394⟩,⟨(R u112 Z2376 112),Z6085,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6932 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4478,Z7656,(R Z462 u14 14)⟩,⟨(R u4 Z1822 4),(R (R Z5554 u29 29) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,(R Z6334 u80 80),Z2648,Z2648⟩,⟨Z3505,Z7040,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z718 15),Z4612,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1995,(R (R Z5715 u103 103) u126 126),Z1995,Z1995⟩,⟨(R u117 Z2752 117),Z6606,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3724,Z7185,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3970,Z7366,(R u65 Z34 65)⟩,⟨(R u23 Z1153 23),(R (R Z5190 u86 86) u126 126),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2236,Z5861,Z2236,Z2236⟩,⟨(R u57 Z2954 57),Z6834,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4356,Z7489,(R Z250 u14 14)⟩,⟨Z1553,(R Z5456 u103 103),Z1553,Z1553⟩,⟨(R u15 Z2419 15),Z6146,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3265 64),Z6953,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4512,Z7701,(R Z544 u79 79)⟩,⟨(R u68 Z1860 68),(R (R Z5577 u29 29) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,Z6386,Z2683,Z2683⟩,⟨Z3564,(R Z7071 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z4644 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2072,(R Z5742 u103 103),Z2072,Z2072⟩,⟨Z2806,Z6674,Z2806,Z2806⟩,⟨Z3749,Z7209,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4160 u86 86),(R Z7407 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1291,(R (R Z5352 u90 90) u103 103),Z1291,Z1291⟩,⟨(R u112 Z2274 112),(R Z5970 u80 80),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3015 57),Z6890,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4382 u29 29) u93 93),Z7518,(R u4 Z340 4)⟩,⟨(R u65 Z1698 65),(R Z5506 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6206,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3353,Z6980,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4546 u103 103) u126 126),Z7772,(R u68 Z586 68)⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨Z2709,Z6440,Z2709,Z2709⟩,⟨Z3635,Z7100,Z3635,Z3635⟩⟩,⟨⟨Z917,Z4698,Z917,Z917⟩,⟨Z2136,Z5767,Z2136,Z2136⟩,⟨(R u64 Z2876 64),Z6724,(R u64 Z2876 64),(R u64 Z2876 64)⟩,⟨Z3799,Z7244,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4270 u90 90) u103 103),(R Z7436 u80 80),(R u68 Z159 68)⟩,⟨Z1366,(R Z5389 u90 90),Z1366,Z1366⟩,⟨Z2321,Z6040,Z2321,Z2321⟩,⟨Z3072,Z6911,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4409 u29 29) u93 93),Z7576,(R u1 Z389 1)⟩,⟨Z1765,(R (R (R Z5536 u29 29) u93 93) u103 103),Z1765,Z1765⟩,⟨Z2599,Z6266,Z2599,Z2599⟩,⟨Z3422,Z7012,Z3422,Z3422⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4580,Z7820,(R u94 (R u78 Z695 78) 94)⟩,⟨Z1950,Z5694,Z1950,Z1950⟩,⟨(R u53 Z2732 53),Z6500,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3686,Z7150,Z3686,Z3686⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R (R Z5074 u29 29) u86 86) u90 90) u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2173,(R Z5794 u126 126),Z2173,Z2173⟩,⟨(R Z2910 u128 128),Z6757,(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨Z3841,Z7275,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7317,(R u65 Z22 65)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R Z5137 u86 86),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2215,(R Z5833 u126 126),Z2215,Z2215⟩,⟨(R u121 Z2942 121),Z6799,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z182 1),Z4324,(R Z7469 u80 80),(R u1 Z182 1)⟩,⟨(R Z1415 u32 32),(R (R Z5422 u29 29) u93 93),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2383 78),Z6094,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u64 Z3170 64),(R Z6937 u80 80),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u78 Z473 78),Z4490,Z7665,(R u78 Z473 78)⟩,⟨(R u4 Z1831 4),(R (R Z5558 u29 29) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2663,(R Z6342 u80 80),Z2663,Z2663⟩,⟨Z3531,Z7048,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z722 15),Z4617,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2003,(R Z5721 u103 103),Z2003,Z2003⟩,⟨(R u53 Z2756 53),Z6622,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3729,(R Z7191 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4134 u29 29) u86 86) u93 93),Z7386,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u23 Z1183 23),(R Z5326 u90 90),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2240,(R Z5866 u126 126),Z2240,Z2240⟩,⟨(R u121 Z2975 121),Z6856,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4364 u126 126),Z7494,(R u78 Z263 78)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z5473,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨(R u112 Z2430 112),Z6162,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),Z6957,(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4520 u103 103),Z7707,(R u4 Z551 4)⟩,⟨Z1871,(R (R Z5581 u29 29) u93 93),Z1871,Z1871⟩,⟨Z2692,Z6404,Z2692,Z2692⟩,⟨Z3572,(R Z7076 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z879,Z4677,Z879,Z879⟩,⟨Z2083,(R Z5751 u103 103),Z2083,Z2083⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6689,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,⟨Z3776,Z7218,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4178 u86 86),(R Z7415 u80 80),(R u4 Z147 4)⟩,⟨Z1308,(R Z5362 u90 90),Z1308,Z1308⟩,⟨(R u112 Z2280 112),Z5998,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u121 Z3029 121),Z6897,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4388 u29 29) u93 93),Z7534,(R u4 Z347 4)⟩,⟨Z1723,(R (R Z5522 u29 29) u93 93),Z1723,Z1723⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6218,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,Z6988,Z3372,Z3372⟩⟩,⟨⟨Z599,Z4553,Z7787,Z599⟩,⟨Z1935,(R Z5670 u126 126),Z1935,Z1935⟩,⟨Z2715,Z6466,Z2715,Z2715⟩,⟨Z3642,Z7115,Z3642,Z3642⟩⟩,⟨⟨Z945,Z4706,Z945,Z945⟩,⟨Z2151,(R Z5777 u126 126),Z2151,Z2151⟩,⟨Z2882,Z6728,Z2882,Z2882⟩,⟨Z3805,Z7258,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4278 u90 90),(R Z7440 u80 80),(R u68 Z163 68)⟩,⟨Z1375,(R Z5396 u90 90),Z1375,Z1375⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨Z3092,Z6915,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4414 u29 29) u93 93) u126 126),Z7586,(R u65 Z415 65)⟩,⟨Z1776,(R (R (R (R Z5540 u29 29) u93 93) u103 103) u126 126),Z1776,Z1776⟩,⟨Z2605,Z6284,Z2605,Z2605⟩,⟨Z3469,Z7018,Z3469,Z3469⟩⟩,⟨⟨(R u15 Z706 15),Z4585,Z7838,(R u15 Z706 15)⟩,⟨Z1966,Z5699,Z1966,Z1966⟩,⟨(R u117 Z2738 117),Z6510,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,Z7161,Z3692,Z3692⟩⟩,⟨⟨(R u4 Z987 4),(R Z5092 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2177,Z5806,Z2177,Z2177⟩,⟨(R u57 Z2921 57),Z6762,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3860,Z7287,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3891,Z7341,(R u65 Z26 65)⟩,⟨Z1099,(R Z5156 u86 86),Z1099,Z1099⟩,⟨Z2221,(R Z5837 u126 126),Z2221,Z2221⟩,⟨Z2946,Z6815,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z208 65),Z4333,(R Z7474 u80 80),(R u65 Z208 65)⟩,⟨(R u96 Z1425 96),(R (R Z5427 u29 29) u93 93),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,⟨(R u64 Z3221 64),(R Z6941 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4498,Z7675,(R u15 Z500 15)⟩,⟨(R u4 Z1837 4),(R (R Z5563 u29 29) u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6366,Z2668,Z2668⟩,⟨Z3539,Z7056,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z729 15),Z4628,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2042,(R Z5726 u103 103),Z2042,Z2042⟩,⟨(R u53 Z2760 53),Z6642,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3735,(R Z7196 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4148 u86 86) u103 103),(R Z7398 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z5331 u29 29) u90 90) u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2264 u48 48),(R Z5872 u126 126),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3001 57),Z6876,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4373 u29 29) u93 93),Z7505,(R u15 Z290 15)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5484,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u112 Z2481 112),Z6182,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3317,Z6967,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z560 4),(R Z4532 u103 103),Z7716,(R u4 Z560 4)⟩,⟨(R u53 Z1888 53),(R (R Z5585 u29 29) u93 93),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2698,Z6418,Z2698,Z2698⟩,⟨Z3579,Z7082,Z3579,Z3579⟩⟩,⟨⟨Z888,(R Z4685 u126 126),Z888,Z888⟩,⟨(R u121 Z2112 121),Z5758,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2820 53),Z6702,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3783,Z7229,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4185 u86 86),(R Z7423 u80 80),(R u4 Z151 4)⟩,⟨Z1341,(R (R Z5372 u90 90) u103 103),Z1341,Z1341⟩,⟨(R u112 Z2285 112),Z6014,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3039 121),(R Z6902 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4398 u29 29) u93 93),Z7543,(R u68 Z361 68)⟩,⟨Z1735,(R (R Z5527 u29 29) u93 93),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6234 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,Z7002,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z634 78),Z4566,Z7800,(R u78 Z634 78)⟩,⟨Z1942,Z5676,Z1942,Z1942⟩,⟨(R u53 Z2722 53),Z6474,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3671,Z7123,Z3671,Z3671⟩⟩,⟨⟨(R Z966 u87 87),Z4717,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2160,Z5783,Z2160,Z2160⟩,⟨Z2897,Z6740,Z2897,Z2897⟩,⟨Z3823,Z7262,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4294 u90 90),(R Z7455 u80 80),(R u68 Z167 68)⟩,⟨Z1384,(R (R Z5406 u90 90) u126 126),Z1384,Z1384⟩,⟨Z2348,Z6058,Z2348,Z2348⟩,⟨(R Z3099 u128 128),Z6921,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4418 u29 29) u93 93),Z7601,(R u65 Z424 65)⟩,⟨Z1789,(R (R Z5545 u29 29) u93 93),Z1789,Z1789⟩,⟨Z2610,(R Z6301 u80 80),Z2610,Z2610⟩,⟨Z3473,Z7025,Z3473,Z3473⟩⟩,⟨⟨(R u15 Z710 15),Z4592,Z7849,(R u15 Z710 15)⟩,⟨Z1973,Z5704,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6520,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3710,Z7175,Z3710,Z3710⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5105 u29 29) u86 86) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2184,Z5813,Z2184,Z2184⟩,⟨(R u121 Z2930 121),(R Z6780 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3868,(R Z7296 u80 80),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30843 ok30843)
