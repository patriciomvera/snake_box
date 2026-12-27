import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s35242 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 7969786161343779700768) (lf 90117)) (node (lf 11476967587) (lf 1135020364721520718) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 9298086866831360507980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022435875286089788) (lf 1876069) (lf 1876069))) (node (node (lf 1384601) (lf 3260743) (lf 7674728331454972461094) (lf 1384601)) (node (lf 11879669925) (lf 1144052852273938439) (lf 11879669925) (lf 11879669925)) (node (lf 13758980235) (lf 1144034160575987796) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 1153009474932572172) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3187075) (lf 1153049060707205182) (lf 1812127763)) (node (lf 3959840803) (lf 1008923970718318620) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353743) (lf 1022408384273760268) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 1153040261392826382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404368996933625331722) (lf 1135002772669693998) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 94905178124558541550600218) (lf 7600977391653600460852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698504347) (lf 140754333941786) (lf 14698504347) (lf 14698504347)) (node (lf 140753864687800) (lf 6936696430122569564182) (lf 140753864687800) (lf 140753864687800)))) (node (node (node (lf 1597573) (lf 3195163) (lf 1153024869437767712) (lf 1597573)) (node (lf 8412526037914533249156) (lf 139646903238740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 9298140910026889052236) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 140752723673156) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7969849220534656024624) (lf 7453250302387237781643)) (node (lf 846773498378748044) (lf 98961684070428) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912724082885) (lf 8855419057754612645974) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 8560117989505461846028) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 138547391594503) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1144037459110920220) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 1022424877082640398) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 6493974571253223391252) (lf 974965) (lf 974965))) (node (node (lf 33537051025421) (lf 1080962875541815348) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 8265123228703135580212) (lf 4094074909) (lf 4094074909)) (node (lf 6510190621) (lf 140754333990944) (lf 6510190621) (lf 6510190621)) (node (lf 1153060609606975724) (lf 7010591492808599076886) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 565253) (lf 3260711) (lf 1153035864554209312) (lf 565253)) (node (lf 3825541159) (lf 1135026961791287386) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1135020364117213262) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 140754334580840) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11745239183) (lf 3318163) (lf 7969840217733447778360) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 1035930175722176540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364581849158054887438) (lf 8855446081551400173658) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941709) (lf 7010429358823966933006) (lf 1941709) (lf 1941709))) (node (node (lf 1761431) (lf 119855827861532) (lf 1761431) (lf 1761431)) (node (lf 9002857885867424759956) (lf 9297996778346138517550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 1022424877485293588) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 6789194534027151147028) (lf 1859795) (lf 1859795))) (node (node (lf 1319067) (lf 1008908580172857402) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 8412634134196832010298) (lf 1564859) (lf 1564859)) (node (lf 17114554583) (lf 1022420480646676518) (lf 17114554583) (lf 17114554583)) (node (lf 17249067233) (lf 6493974574551758274586) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 598033) (lf 3473723) (lf 7969849213937586257956) (lf 598033)) (node (lf 15637815465) (lf 1144037459715145824) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 9371981930616901648462) (lf 14564270277) (lf 14564270277)) (node (lf 15638257833) (lf 6936651388628737638412) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436219409) (lf 3457387) (lf 1153025970828460092) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 981897974504865820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 9371981940512506298464) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1153011674090078222) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 810743599364210734) (lf 10805780629) (lf 10805780629)) (node (lf 104465954029718) (lf 8855401021365870575662) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332287348761) (lf 1022425977131155478) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 7674701299961603538964) (lf 16443547829) (lf 16443547829))) (node (node (lf 1564815) (lf 963882479369502796) (lf 1564815) (lf 1564815)) (node (lf 4094042145) (lf 8265123232001670463546) (lf 4094042145) (lf 4094042145)) (node (lf 15101272225) (lf 1022435874480783408) (lf 15101272225) (lf 15101272225)) (node (lf 3383707) (lf 7674728324857902694426) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 7010591498306157215776) (lf 155655)) (node (lf 8338730055520019054755) (lf 117653516222469) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1008918473160163404) (lf 55531042086981) (lf 55531042086981)) (node (lf 64328208785445) (lf 140754334220348) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1006739467) (lf 3408207) (lf 1153040263003439142) (lf 1006739467)) (node (lf 11476967565) (lf 918829986595848220) (lf 11476967565) (lf 11476967565)) (node (lf 14698504387) (lf 1135030259721961556) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 7674584201973245181964) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 3416479) (lf 1153035866970128452) (lf 12013707411)) (node (lf 12148170915) (lf 1135024762163740700) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 1022424876948422668) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 6789077440436839301140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111115) (lf 837768495797583924) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 927840484922605620) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402715) (lf 1022418281220735008) (lf 8389402715) (lf 8389402715)) (node (lf 1024123) (lf 8560009908611962896406) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597575) (lf 3211553) (lf 7969849211738563002400) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 981902372551442439) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 9298167931624653324364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 1044959921408114758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797112474236461060) (lf 3178841) (lf 7674728336952530599984) (lf 9887797112474236461060)) (node (lf 1062952877562298508) (lf 1026919677798285340) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912724033677) (lf 8486511197877514797142) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 7231979437793722482700) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 98965106622492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 1144039658134208540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1022435872199081998) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 7231844334202947633172) (lf 974931) (lf 974931))) (node (node (lf 33537319477269) (lf 1144013270459334708) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107381) (lf 8855446060660679245876) (lf 12685107381) (lf 12685107381)) (node (lf 8389304349) (lf 1022420480512458788) (lf 8389304349) (lf 8389304349)) (node (lf 1139548161054703804) (lf 7305757412386998288406) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1613957) (lf 3457327) (lf 7674593222366639472676) (lf 1613957)) (node (lf 7046766629) (lf 1026943867054456839) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 8412679181188222074958) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 7674485122781442850828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892968591) (lf 3514795) (lf 7674701319752812838968) (lf 13892968591)) (node (lf 97318524477583) (lf 927853678659469340) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 9298185953719744233562) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 6936651389728249266190) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410071) (lf 125353251864604) (lf 3825410071) (lf 3825410071)) (node (lf 12819308723) (lf 8265060175009817395246) (lf 12819308723) (lf 12819308723)) (node (lf 14564384979) (lf 1022435872601735188) (lf 14564384979) (lf 14564384979)) (node (lf 2007157) (lf 7969786154746709934100) (lf 2007157) (lf 2007157))) (node (node (lf 12819112079) (lf 1035930177937129530) (lf 12819112079) (lf 12819112079)) (node (lf 17114325179) (lf 8265069188806141919290) (lf 17114325179) (lf 17114325179)) (node (lf 1761487) (lf 1022425978204897318) (lf 1761487) (lf 1761487)) (node (lf 141304224686305) (lf 7674566195271317061658) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1106053) (lf 3350935) (lf 7674728330355460833316) (lf 1106053)) (node (lf 3959808043) (lf 1135032459349426276) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 981902372551442516) (lf 15638143177) (lf 15638143177)) (node (lf 16175145161) (lf 6936669403027247153164) (lf 16175145161) (lf 16175145161))) (node (node (lf 14026940559) (lf 3441009) (lf 7969930291925018607676) (lf 14026940559)) (node (lf 7583703081) (lf 1080977167783411740) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434569) (lf 9298194966416557129828) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718383) (lf 7674638246268285353998) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563942553) (lf 927837189676056622) (lf 14563942553) (lf 14563942553)) (node (lf 3825639449) (lf 8412724199592309817390) (lf 3825639449) (lf 3825639449)) (node (lf 12691792317210438467608) (lf 140754333909014) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248985321) (lf 1153029266679037972) (lf 17248985321) (lf 17248985321))) (node (node (lf 2214830097) (lf 1008918475777507404) (lf 2214830097) (lf 2214830097)) (node (lf 1441185969646010400) (lf 8855446063959214129210) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 141302345441489) (lf 1022420481854636088) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260681) (lf 7231862355198526914592) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 8560118000500578123808) (lf 548875)) (node (lf 10773132748219717271556) (lf 123154228576340) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 97926681115943860034904068) (lf 1135019264605585484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132933) (lf 1022435875420307518) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403029131) (lf 3178833) (lf 8560118009296671146032) (lf 10403029131)) (node (lf 15906250917) (lf 1008901980485435420) (lf 15906250917) (lf 15906250917)) (node (lf 44535388921925) (lf 1144039658134208596) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958091) (lf 7010555458514021908492) (lf 1958091) (lf 1958091))) (node (node (lf 12013756563) (lf 3539325) (lf 1153040265150922822) (lf 12013756563)) (node (lf 1466515) (lf 1035947767908483100) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 1044959917515800588) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132506789224625) (lf 5903651739295679725588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983751221386) (lf 98961684070407) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 1008905279020630068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107602973) (lf 1130507970812559392) (lf 6107602973) (lf 6107602973)) (node (lf 2072827) (lf 6494001593950499291158) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3178789) (lf 7674728328156437577760) (lf 1335443)) (node (lf 127005338443943) (lf 1135024762768031830) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486173379) (lf 9371972922318135263308) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 1044959922079203408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918813498284261508) (lf 3293529) (lf 8560181059691454447664) (lf 918813498284261508)) (node (lf 26941189349391) (lf 1144013269854748700) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980517101) (lf 7674728317161321299980) (lf 16980517101) (lf 16980517101))) (node (node (lf 1252013892092182534) (lf 113254932381701) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 99517816152213) (lf 1135039055815114780) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933445) (lf 1022399588717477908) (lf 5704933445) (lf 5704933445)) (node (lf 111830139851395718072385586) (lf 8560009907512451268628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093911069) (lf 102263507550266) (lf 4093911069) (lf 4093911069)) (node (lf 138551150198964) (lf 9298185932829023305780) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114603739) (lf 936838889090973732) (lf 17114603739) (lf 17114603739)) (node (lf 1720444884832141374) (lf 1153024868766679062) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 581639) (lf 3506485) (lf 8560081973902582349860) (lf 581639)) (node (lf 11342766245) (lf 1035951066443415559) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 8855419053356566134862) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960348811304) (lf 6051198665889813790732) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2214731791) (lf 3457381) (lf 1153029269094957112) (lf 2214731791)) (node (lf 131403519221903) (lf 1008918473160097820) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 9372026973210245202010) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 6493974567954688507918) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 131950321729564) (lf 5972893717) (lf 5972893717)) (node (lf 12819308695) (lf 9298086850338686091310) (lf 12819308695) (lf 12819308695)) (node (lf 119311441649815) (lf 1022401787874983958) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 7969822183543728963604) (lf 7852564565) (lf 7852564565))) (node (node (lf 12819062935) (lf 1135009369739460666) (lf 12819062935) (lf 12819062935)) (node (lf 4228358201) (lf 1008908577555513402) (lf 4228358201) (lf 4228358201)) (node (lf 1843297) (lf 1044959919260631078) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1153012774407028762) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646727) (lf 3473729) (lf 8560262117887677497380) (lf 1646727)) (node (lf 1400995) (lf 1135033558861054054) (lf 1400995) (lf 1400995)) (node (lf 5167996995) (lf 1080981565829988436) (lf 5167996995) (lf 5167996995)) (node (lf 893027) (lf 6051252709085342334988) (lf 893027) (lf 893027))) (node (node (lf 11879587985) (lf 3539313) (lf 7674728344649111994430) (lf 11879587985)) (node (lf 11879702673) (lf 119852807913500) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192781) (lf 9372081023002843512934) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 1153022669206519822) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 32437539397651) (lf 981880385204600878) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515673) (lf 9371972905825460846638) (lf 1515673) (lf 1515673)) (node (lf 14564384921) (lf 1022420479841370138) (lf 14564384921) (lf 14564384921)) (node (lf 16443580601) (lf 1153040261795479572) (lf 16443580601) (lf 16443580601))) (node (node (lf 10625756950164750401552) (lf 1135019265209892940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 9371972912422530613306) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214162190496) (lf 1044959920468590648) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195149) (lf 7969741125347505913888) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 7305757417884556427296) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 131950321729620) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 8486466156383682871372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 1022425980218163268) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476787339) (lf 3342673) (lf 7969840213335401267248) (lf 11476787339)) (node (lf 12684927117) (lf 1144009971319816220) (lf 12684927117) (lf 12684927117)) (node (lf 44535388872717) (lf 1144046255204073556) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 8560081960708442816524) (lf 2056395) (lf 2056395))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 1026943867054456860) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906933904) (lf 1022405085873045518) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 7674539170375017906196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214830107) (lf 1008905279020367879) (lf 2214830107) (lf 2214830107)) (node (lf 8389107771) (lf 1135006070466052148) (lf 8389107771) (lf 8389107771)) (node (lf 6510256205) (lf 1022431475360464928) (lf 6510256205) (lf 6510256205)) (node (lf 2072701) (lf 7010555464011580047382) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3309861) (lf 7969885240535582031904) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008926169741606919) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 963883575726997582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1044962122311188646) (lf 1044959922616074328) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 9961593089371192508422) (lf 3440987) (lf 1153040263674527792) (lf 9961593089371192508422)) (node (lf 34637770743823) (lf 963872580610506780) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 9298239994716249522262) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1153040261258608652) (lf 15906676941) (lf 15906676941))) (node (node (lf 118207768879251) (lf 5637373959) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 8264952088618760306734) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1022413882368851988) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 7231862348601457147924) (lf 2007219) (lf 2007219))) (node (node (lf 4093878285) (lf 981886982408585274) (lf 4093878285) (lf 4093878285)) (node (lf 8523341871) (lf 7600977394952135344186) (lf 8523341871) (lf 8523341871)) (node (lf 17114603727) (lf 1044959919126413348) (lf 17114603727) (lf 17114603727)) (node (lf 1153061709118554302) (lf 7674737329858134196246) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1630343) (lf 3309881) (lf 8560118002699601379364) (lf 1630343)) (node (lf 11879653541) (lf 1135030260326170720) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 9298167932724164952142) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659625) (lf 7010429357724455305228) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473613) (lf 3228009) (lf 7231979464182001549372) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1135019264605519900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 9298185957018279116896) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 7674566188674247294990) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893333) (lf 138546786828295) (lf 10268893333) (lf 10268893333)) (node (lf 12819161239) (lf 1135002771931168814) (lf 12819161239) (lf 12819161239)) (node (lf 972895731106496662) (lf 1022413882503069718) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007269) (lf 8560136008302017871892) (lf 2007269) (lf 2007269))) (node (node (lf 1564827) (lf 112155823800325) (lf 1564827) (lf 1564827)) (node (lf 4228325409) (lf 1135009369000935482) (lf 4228325409) (lf 4228325409)) (node (lf 53332287299617) (lf 1022420481317765168) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326211) (lf 7010609509406131847194) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646725) (lf 3227973) (lf 8560118003799113007142) (lf 1646725)) (node (lf 12550791339) (lf 1135039056419192944) (lf 12550791339) (lf 12550791339)) (node (lf 5302214667) (lf 1026940568519524436) (lf 5302214667) (lf 5302214667)) (node (lf 909387) (lf 7010483400919983849484) (lf 909387) (lf 909387))) (node (node (lf 1204243) (lf 3473779) (lf 7969930293024530235454) (lf 1204243)) (node (lf 16174686353) (lf 131948912214044) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461164236816) (lf 1022399588180606988) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 7305793436785970806798) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738724379) (lf 1035923580733145134) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399003) (lf 8412553066105004310580) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1022431474957811738) (lf 1794139) (lf 1794139)) (node (lf 17248755897) (lf 7674539171474529533974) (lf 17248755897) (lf 17248755897))) (node (node (lf 1335331) (lf 963883579015348302) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 927853679062138956) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 1022424880169648188) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 7010555469509138186272) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 8560081971703559094304) (lf 155653)) (node (lf 12013838499) (lf 1135020364855738446) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 9371873843126332932172) (lf 1613893) (lf 1613893)) (node (lf 64328477483045) (lf 1044959920737026108) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1646745) (lf 3293511) (lf 1153029267886997542) (lf 1646745)) (node (lf 12685025451) (lf 1144052852877934716) (lf 12685025451) (lf 12685025451)) (node (lf 13893198019) (lf 1026943867054456916) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 6493992581253686394892) (lf 1958125) (lf 1958125))) (node (node (lf 5570256915) (lf 3219847) (lf 7674737355146901635140) (lf 5570256915)) (node (lf 3959840787) (lf 1026938369496236060) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573265) (lf 1022413881831981068) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074417) (lf 1153049057485979662) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627475) (lf 1144009971790233646) (lf 12550627475) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 918833285667848244) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 1022407286104293408) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 134155989614776) (lf 7010483406417541988374) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1138823) (lf 3244315) (lf 7231979448788838760480) (lf 1138823)) (node (lf 1368103) (lf 139646433132551) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 9371927886321861476428) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273252903) (lf 140754334285892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887580933094851559428) (lf 3424599) (lf 8560145030894435418160) (lf 9887580933094851559428)) (node (lf 1062952877965000868) (lf 963869282075574300) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912724082829) (lf 9298140915524447191126) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 7674692288364302270476) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980840616371656237060) (lf 95666437472284) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 1035953265466703900) (lf 64325255864341) (lf 64325255864341)) (node (lf 6107619411) (lf 1022425976594284558) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 6789122476433113088020) (lf 958547) (lf 958547))) (node (node (lf 1946378253) (lf 1135006071070359604) (lf 1946378253) (lf 1946378253)) (node (lf 8389107765) (lf 9298140896832749518900) (lf 8389107765) (lf 8389107765)) (node (lf 8389402653) (lf 1022408385884373028) (lf 8389402653) (lf 8389402653)) (node (lf 9445872513900345131196) (lf 7674674279463350894614) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1155205) (lf 3309863) (lf 1153040262600785952) (lf 1155205)) (node (lf 7046766631) (lf 1135026961925505114) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 1144027563506171982) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 5903597691702104670220) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13892722831) (lf 3375457) (lf 8560136028093227171896) (lf 13892722831)) (node (lf 105015240155307) (lf 1080966172666970140) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920481182758551566) (lf 9298167939321234718810) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 7231790287708884205582) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 123151744991237) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 7600977388355065577518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788998) (lf 1022425976996937748) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1859763) (lf 7010555462912068419604) (lf 1859763) (lf 1859763))) (node (node (lf 10805764239) (lf 1026922978548154426) (lf 10805764239) (lf 10805764239)) (node (lf 17114325179) (lf 8486421110491804434490) (lf 17114325179) (lf 17114325179)) (node (lf 1794263) (lf 1130506871703568422) (lf 1794263) (lf 1794263)) (node (lf 141304358904033) (lf 6789122479731647971354) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 598041) (lf 3506491) (lf 8560145024297365651492) (lf 598041)) (node (lf 15637881001) (lf 1035953267547095140) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 9298239990318203011150) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 7674521151578461880332) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731956877) (lf 3285391) (lf 7969876248729490063420) (lf 9731956877)) (node (lf 1450033) (lf 1008919572671741980) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 9298240000213807661152) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 7674593210272011567118) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 810743599498428462) (lf 12416393365) (lf 12416393365)) (node (lf 104465551376534) (lf 9298122879135705120814) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332287332425) (lf 1022431474689376278) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800679) (lf 8560145015501272629268) (lf 8523800679) (lf 8523800679))) (node (node (lf 855771900466610318) (lf 981896877879017548) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 3825606689) (lf 9298140900131284402234) (lf 3825606689) (lf 3825606689)) (node (lf 17248821457) (lf 1044959919931719728) (lf 17248821457) (lf 17248821457)) (node (lf 3178761) (lf 1153035864151556122) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548871) (lf 3227925) (lf 7231952427191074488352) (lf 548871)) (node (lf 1351717) (lf 117656670355540) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1026932871938080844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1022424880303865918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812045835) (lf 3440975) (lf 6936804530807277813808) (lf 1812045835)) (node (lf 12684976269) (lf 95663149137948) (lf 12684976269) (lf 12684976269)) (node (lf 14698504331) (lf 1144037459110920276) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 1153011673955860492) (lf 1941675) (lf 1941675))) (node (node (lf 14161191059) (lf 3441021) (lf 1153049061109858372) (lf 14161191059)) (node (lf 12148170899) (lf 1144031961552699420) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 1022425976460066828) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347177) (lf 6936651393026784149524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14698373275) (lf 918833288956182580) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 8265069185507607035956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305309) (lf 1022420480244023328) (lf 6510305309) (lf 6510305309)) (node (lf 1040507) (lf 1153009475603660822) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3244321) (lf 8560145022098342395936) (lf 1204363)) (node (lf 10847144904496058220550) (lf 1026938371710943318) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 9371954907919625748556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 140752723689542) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731940491) (lf 3211609) (lf 8560172052492199690288) (lf 9731940491)) (node (lf 1062952877964951692) (lf 1035926877187244060) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130306155323533) (lf 8855446079352376918102) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 7674701295563557027852) (lf 7315693645) (lf 7315693645))) (node (node (lf 98966046916740) (lf 102263507337244) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025198314593337364) (lf 1080990361923141660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 1044959917650018318) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 7305631310497920057364) (lf 974899) (lf 974899))) (node (node (lf 2214830101) (lf 918836587491065914) (lf 2214830101) (lf 2214830101)) (node (lf 139100906021045) (lf 9298167918430513791028) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389238813) (lf 1022421580024102948) (lf 8389238813) (lf 8389238813)) (node (lf 2089087) (lf 7674692293861860409366) (lf 2089087) (lf 2089087)))) (node (node (node (lf 122887) (lf 3309873) (lf 6789194542823244169252) (lf 122887)) (node (lf 3825606697) (lf 1026943869403299936) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 8486466157483194499150) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227497) (lf 1152999579327774732) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7600842263877932630150) (lf 3375461) (lf 8560145035292481929272) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 112155823800348) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 9371972930014716657754) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 7305586271203111387150) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893719) (lf 125353386082332) (lf 5972893719) (lf 5972893719)) (node (lf 12416606375) (lf 927837186387722286) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748167) (lf 1044959918052671508) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 1153018271562596372) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319055) (lf 1080966174076698682) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 8855364999165921312826) (lf 1564847) (lf 1564847)) (node (lf 2089175) (lf 936839988602601510) (lf 2089175) (lf 2089175)) (node (lf 17248952545) (lf 8560009910810986151962) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1187975) (lf 3375425) (lf 8560172045895129923620) (lf 1187975)) (node (lf 3959775267) (lf 1135032459483644004) (lf 3959775267) (lf 3959775267)) (node (lf 8560262142083443769540) (lf 1008923970718318676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145129) (lf 7674539165976971395084) (lf 16175145129) (lf 16175145129))) (node (node (lf 10805715085) (lf 3457393) (lf 1153035866433257532) (lf 10805715085)) (node (lf 7583703057) (lf 1135020364117164060) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192783) (lf 9371981942711529554020) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 7969786151448175050766) (lf 16040714415) (lf 16040714415))) (node (node (lf 14564139161) (lf 95666437783598) (lf 14564139161) (lf 14564139161)) (node (lf 1405154423310975000) (lf 8855446057362144362542) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691792317210304249880) (lf 1022405086678351898) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985305) (lf 1153030366190682132) (lf 17248985305) (lf 17248985305))) (node (node (lf 6509830173) (lf 1026932874152804428) (lf 6509830173) (lf 6509830173)) (node (lf 1441185969645944864) (lf 9298167921729048674362) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123709622460577) (lf 1022424879901212728) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 7674584212968361459744) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 1153022670414479392) (lf 286739)) (node (lf 10773348921001831055364) (lf 123154362794068) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713432342723) (lf 1144026463994544204) (lf 112713432342723) (lf 112713432342723)) (node (lf 134705812644037) (lf 1044959920871243838) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476770955) (lf 3211601) (lf 1153022671488221232) (lf 11476770955)) (node (lf 12685025421) (lf 1026916379263352860) (lf 12685025421) (lf 12685025421)) (node (lf 5167996997) (lf 1080990361923141716) (lf 5167996997) (lf 5167996997)) (node (lf 1958059) (lf 7231916387398939181068) (lf 1958059) (lf 1958059))) (node (node (lf 14161240211) (lf 3359103) (lf 1153040265822011472) (lf 14161240211)) (node (lf 12550824099) (lf 1080983764853276700) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 140754333827084) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419117745) (lf 6493947549655459119124) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143888236565) (lf 981883683739484212) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548349) (lf 1026919677798547508) (lf 1548349) (lf 1548349)) (node (lf 8389353549) (lf 1022424878290599968) (lf 8389353549) (lf 8389353549)) (node (lf 2089211) (lf 6936723451720333836310) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3195173) (lf 7969876233336327274528) (lf 1597587)) (node (lf 11745419427) (lf 1135024762902249558) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 9298239989218691383372) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999238) (lf 140751447810128) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1171471) (lf 3342681) (lf 1153030368069730352) (lf 1171471)) (node (lf 34637904994343) (lf 918836583665713180) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697804) (lf 9298185951520720978006) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177933) (lf 1153030365653811212) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 113254932381703) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 1144046255204073500) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933397) (lf 1022401787740766228) (lf 5704933397) (lf 5704933397)) (node (lf 2056437) (lf 1153009475469443092) (lf 2056437) (lf 2056437))) (node (node (lf 33537050976269) (lf 102263641767994) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 1843419) (lf 1022431475628900388) (lf 1843419) (lf 1843419)) (node (lf 1720444884832075838) (lf 7674701301061115166742) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1171591) (lf 3178809) (lf 1153018272636338212) (lf 1171591)) (node (lf 11879653543) (lf 1080987064797626464) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 9298140911126400680014) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960214593576) (lf 6493920523659648335884) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3288473615) (lf 3424615) (lf 7674737348549831868472) (lf 3288473615)) (node (lf 105015105872015) (lf 1026932871938015260) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730831) (lf 9372081016405773746266) (lf 16040730831) (lf 16040730831)) (node (lf 8523735119) (lf 6789122473134578204686) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825475609) (lf 131950455947292) (lf 3825475609) (lf 3825475609)) (node (lf 12416508055) (lf 981880382318870574) (lf 12416508055) (lf 12416508055)) (node (lf 14430134471) (lf 1022405086409916438) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 7010609506107596963860) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269911) (lf 1144016568860000314) (lf 1269911) (lf 1269911)) (node (lf 4228358193) (lf 1026922976333430842) (lf 4228358193) (lf 4228358193)) (node (lf 6510288977) (lf 140752723427366) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 7674638252865355120666) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187973) (lf 3522881) (lf 6789194543922755797030) (lf 1187973)) (node (lf 1532075) (lf 1135033558995271782) (lf 1532075) (lf 1532075)) (node (lf 6107537483) (lf 1135024762163740756) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 6493974566855176880140) (lf 893003) (lf 893003))) (node (node (lf 14027071633) (lf 3359091) (lf 7969876249829001691198) (lf 14027071633)) (node (lf 16174686383) (lf 123151745450012) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418129) (lf 9372081028500401651824) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 1153024868229808142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50029725442067) (lf 981880385338818606) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622761) (lf 9372080992216517935150) (lf 12416622761) (lf 12416622761)) (node (lf 15101272265) (lf 1130506870898262042) (lf 15101272265) (lf 15101272265)) (node (lf 16443449529) (lf 1153049057888632852) (lf 16443449529) (lf 16443449529))) (node (node (lf 15100813465) (lf 1135019265344110668) (lf 15100813465) (lf 15100813465)) (node (lf 5570601027) (lf 9298194943326812946490) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 140752723574840) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 1153012774809681952) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 7674692299359418548256) (lf 1138821)) (node (lf 12148088997) (lf 138547391594580) (lf 12148088997) (lf 12148088997)) (node (lf 1026930679425286276) (lf 9298122895628379537484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 1022431477776384068) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624270987) (lf 3375445) (lf 1153024870511509552) (lf 13624270987)) (node (lf 15906349221) (lf 837768490630152220) (lf 15906349221) (lf 15906349221)) (node (lf 5436448781) (lf 1144052852273938516) (lf 5436448781) (lf 5436448781)) (node (lf 2056363) (lf 1153018271025725452) (lf 2056363) (lf 2056363))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 1035951066443415580) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609772716176) (lf 1022407284896333838) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107209818288) (lf 8559982885914686996500) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15944730714125) (lf 1026919680013271092) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 1144013269855010868) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389402709) (lf 1022435873407041568) (lf 8389402709) (lf 8389402709)) (node (lf 14020088513050675347516) (lf 7674638250666331865110) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 106501) (lf 3162407) (lf 1153030366995988512) (lf 106501)) (node (lf 1384489) (lf 1026940570734198874) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 981897974504915022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 140752723837016) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9961593105863934074886) (lf 3473755) (lf 1153049059767681072) (lf 9961593105863934074886)) (node (lf 34637770711055) (lf 981886979388424220) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139599) (lf 9372081014206750490710) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941733) (lf 1153049057351761932) (lf 1941733) (lf 1941733))) (node (node (lf 1253527) (lf 9060384796) (lf 1253527) (lf 1253527)) (node (lf 103915996881045) (lf 837765193840148526) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704818709) (lf 1022418280415428628) (lf 5704818709) (lf 5704818709)) (node (lf 2056419) (lf 7305649324896429572116) (lf 2056419) (lf 2056419))) (node (node (lf 10805797015) (lf 1008908577555300357) (lf 10805797015) (lf 10805797015)) (node (lf 69823216705583) (lf 918836584202731578) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843407) (lf 140752723410980) (lf 1843407) (lf 1843407)) (node (lf 17249067261) (lf 1153030366324899862) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 139271) (lf 3359035) (lf 1153024869706203172) (lf 139271)) (node (lf 12416524453) (lf 1135030260460388448) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 9371954909019137376334) (lf 14564270279) (lf 14564270279)) (node (lf 16175145191) (lf 7674512144379207122956) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957261) (lf 3309929) (lf 7674701321951836094524) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 1144026463994478620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893165199) (lf 9371972933313251541088) (lf 13893165199) (lf 13893165199)) (node (lf 17114734831) (lf 7969714093854136991758) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805780631) (lf 138547525812252) (lf 10805780631) (lf 10805780631)) (node (lf 104465954128038) (lf 1144009971320127534) (lf 104465954128038) (lf 104465954128038)) (node (lf 1777753) (lf 1022420479572934678) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 1153024868632461332) (lf 2007221) (lf 2007221))) (node (node (lf 12819030159) (lf 112159112200268) (lf 12819030159) (lf 12819030159)) (node (lf 4228259873) (lf 1144016568389894202) (lf 4228259873) (lf 4228259873)) (node (lf 1585320401054597152) (lf 1022421580829409328) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 7969840201240773361690) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253521) (lf 3260741) (lf 1153024869840420902) (lf 1253521)) (node (lf 11745452171) (lf 1144046255673950320) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 1035947767908483156) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 7674566187574735667212) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 3539315) (lf 8560226103384309628990) (lf 1543675923)) (node (lf 1080961229026295952) (lf 138546787287068) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573325) (lf 1022401787203895308) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 1153029266276384782) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 50031738707987) (lf 1035923580867362862) (lf 50031738707987) (lf 50031738707987)) (node (lf 32439015923739) (lf 8855274923874838855732) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388194831515674) (lf 1022435873004388378) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 15638143161) (lf 6051252714582900473878) (lf 15638143161) (lf 15638143161))) (node (node (lf 2617548835) (lf 1008919575154917454) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8043708269816829296716) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1022425979681292348) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 7231916398394055458848) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 1153018272367902752) (lf 548869)) (node (lf 11476983971) (lf 1144027563976278094) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 963882476215369804) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 1130531062436134972) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646761) (lf 3342663) (lf 1153030367398641702) (lf 1646761)) (node (lf 11879669901) (lf 810743593928343580) (lf 11879669901) (lf 11879669901)) (node (lf 14698537163) (lf 1035951066443415636) (lf 14698537163) (lf 14698537163)) (node (lf 1941731) (lf 7010501415318493364236) (lf 1941731) (lf 1941731))) (node (node (lf 10134659219) (lf 3375485) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 1482931) (lf 1035945568885194780) (lf 1482931) (lf 1482931)) (node (lf 132505178595473) (lf 1022420478901846028) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 5903633724897170210836) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14698111123) (lf 1144009971924451374) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 8043699249423435006004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510305365) (lf 1022408385615937568) (lf 6510305365) (lf 6510305365)) (node (lf 140753059381432) (lf 7674566193072293806102) (lf 140753059381432) (lf 140753059381432)))) (node (node (node (lf 1204359) (lf 3277083) (lf 7305766425083811184672) (lf 1204359)) (node (lf 56628003282983) (lf 139647037456468) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687899719) (lf 8412724216084984234060) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 1022431477910601798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000833945388945089052676) (lf 3473751) (lf 1153025970023153712) (lf 81000833945388945089052676)) (node (lf 1062946280492531852) (lf 981883680853491740) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 112713566560397) (lf 9371927891819419615318) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 7969840193544191967244) (lf 8389533805) (lf 8389533805))) (node (node (lf 810731505810817156) (lf 95666571690012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1080989262411497500) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 936826794463068174) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 6936696429023057936404) (lf 958515) (lf 958515))) (node (node (lf 4093878299) (lf 1135006071204577332) (lf 4093878299) (lf 4093878299)) (node (lf 8389107741) (lf 8412724202890844700724) (lf 8389107741) (lf 8389107741)) (node (lf 8389304397) (lf 1022413883442593828) (lf 8389304397) (lf 8389304397)) (node (lf 1153060609606975676) (lf 7010609507207108591638) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1220741) (lf 3359023) (lf 7010510435711887654948) (lf 1220741)) (node (lf 3288670245) (lf 1144034161046044762) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 8043744299713359953998) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 6493893502061884063756) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113811198713999) (lf 3440993) (lf 1153024871048380472) (lf 113811198713999)) (node (lf 97318524510351) (lf 1135009369000722460) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758518798) (lf 9371954915616207143002) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211047) (lf 1153002877996924942) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 123151744991239) (lf 1677910037) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 918829987132964910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788950) (lf 936830092997951508) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1728691) (lf 7231916391796985692180) (lf 1728691) (lf 1728691))) (node (node (lf 12819112087) (lf 1026922978682372154) (lf 12819112087) (lf 12819112087)) (node (lf 12819325103) (lf 8855355991966666555450) (lf 12819325103) (lf 12819325103)) (node (lf 1794255) (lf 1022421580158320678) (lf 1794255) (lf 1794255)) (node (lf 17249050865) (lf 6936696432321592819738) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 598057) (lf 3522875) (lf 1153025969217847332) (lf 598057)) (node (lf 8560118009301034123428) (lf 1035953267681312868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 9372026966613175435342) (lf 14564335817) (lf 14564335817)) (node (lf 15638241481) (lf 5903651734897633214476) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715087) (lf 3375473) (lf 1153029269363392572) (lf 10805715087)) (node (lf 3288719377) (lf 1026933971449659420) (lf 3288719377) (lf 3288719377)) (node (lf 62127843434573) (lf 9372026976508780085344) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 1153012773601722382) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877013) (lf 837765197128482862) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 8265123225404600696878) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1044959918186889238) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 1153025968144105492) (lf 8523800663) (lf 8523800663))) (node (node (lf 1318945) (lf 981896878013235276) (lf 1318945) (lf 1318945)) (node (lf 11806195463340117327904) (lf 8412724206189379584058) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 15101206689) (lf 140752723509296) (lf 15101206689) (lf 15101206689)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 7674674284960909033504) (lf 155659)) (node (lf 55528894275619) (lf 117653516222471) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 1035940071327039564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 936853182742134846) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 3457359) (lf 7010591507102250238000) (lf 1812062219)) (node (lf 12685025445) (lf 963865983540641820) (lf 12685025445) (lf 12685025445)) (node (lf 8043708269824413548682) (lf 1080989262411497556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958115) (lf 7674593209172499939340) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 3473789) (lf 8560226107782356140102) (lf 10403111059)) (node (lf 1532083) (lf 1008926169741606940) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 1022431474018287628) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 7674521155976508391444) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120409073868947) (lf 98961684070405) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 963869282075836468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107603021) (lf 1130506871300915232) (lf 6107603021) (lf 6107603021)) (node (lf 1007707) (lf 6493992586751244533782) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335435) (lf 3277089) (lf 1153025968949411872) (lf 1335435)) (node (lf 10847144907794660253702) (lf 1026938371845161046) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217821732469624815622) (lf 8486529206778466173004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 140754334302278) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758472331) (lf 3227993) (lf 1153029268558086192) (lf 13758472331)) (node (lf 1433647) (lf 1080962874132037660) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 9298167937122211463254) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501005) (lf 7969849200743446724620) (lf 8389501005) (lf 8389501005))) (node (node (lf 98966248267908) (lf 102263641554972) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025196665124454420) (lf 1135033558256893980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569875) (lf 140752723230734) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7674566191972782178324) (lf 811059) (lf 811059))) (node (node (lf 33537319477261) (lf 918836587625283642) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091067) (lf 9371954894725486215220) (lf 16980091067) (lf 16980091067)) (node (lf 15101288663) (lf 1022424878559035428) (lf 15101288663) (lf 15101288663)) (node (lf 1720444884832141422) (lf 7969840199041750106134) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 188423) (lf 3375413) (lf 7231916400593078714404) (lf 188423)) (node (lf 7046832169) (lf 1035951066443415557) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 9298122896727891165262) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960349040680) (lf 5682263784414951669772) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187857) (lf 3391845) (lf 1153025970560024632) (lf 1187857)) (node (lf 105015240155279) (lf 963882476215304220) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448519) (lf 9298194960918998990938) (lf 14027448519) (lf 14027448519)) (node (lf 8523735143) (lf 1153003977508569102) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797333) (lf 126452763508764) (lf 2214797333) (lf 2214797333)) (node (lf 12416606359) (lf 8265069182209072152622) (lf 12416606359) (lf 12416606359)) (node (lf 14564384967) (lf 140752723279892) (lf 14564384967) (lf 14564384967)) (node (lf 8389566549) (lf 7010591491709087449108) (lf 8389566549) (lf 8389566549))) (node (node (lf 1564833) (lf 1080966174210916410) (lf 1564833) (lf 1564833)) (node (lf 17114325167) (lf 963872580610719802) (lf 17114325167) (lf 17114325167)) (node (lf 2089167) (lf 1022431475763118118) (lf 2089167) (lf 2089167)) (node (lf 1157564759124345056) (lf 1153009475872096282) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1253511) (lf 3408193) (lf 1153029267752779812) (lf 1253511)) (node (lf 3959775243) (lf 1144039658604183652) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 1026938369496236116) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 8559982881516640485388) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456909) (lf 3482023) (lf 1153040264479834172) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 1144027563506122780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 9372081021903331885156) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762097385646) (lf 1153018271159943182) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7969822190145161576596) (lf 963865986695086126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515701) (lf 9298167915131978907694) (lf 1515701) (lf 1515701)) (node (lf 15101272279) (lf 1130491477735243802) (lf 15101272279) (lf 15101272279)) (node (lf 17248985273) (lf 8560226080294565445652) (lf 17248985273) (lf 17248985273))) (node (node (lf 6509830169) (lf 1035940073407561804) (lf 6509830169) (lf 6509830169)) (node (lf 1441184869865881632) (lf 9371954898024021098554) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 141302345441441) (lf 936849884207251512) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326217) (lf 1153011675298037792) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 7010609512704666730528) (lf 548883)) (node (lf 88255274414891845003001860) (lf 125353251864660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 8043744298613848326220) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 140752723623998) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624254603) (lf 3244369) (lf 7010609521500759752752) (lf 13624254603)) (node (lf 15906349233) (lf 1080959575597105180) (lf 15906349233) (lf 15906349233)) (node (lf 42336231399437) (lf 1144040757645852756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 7674638245168773726220) (lf 1859787) (lf 1859787))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1135026961187029020) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 1022398488803180558) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464107210014928) (lf 6789095454835348815892) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 18143888236557) (lf 1008905279020367877) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124085) (lf 1035926877187506228) (lf 4094124085) (lf 4094124085)) (node (lf 6107537437) (lf 882793496149786656) (lf 6107537437) (lf 6107537437)) (node (lf 2056411) (lf 6789194535126662774806) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597603) (lf 3227941) (lf 8560172043696106668064) (lf 1597603)) (node (lf 15503515811) (lf 1144031962157006934) (lf 15503515811) (lf 15503515811)) (node (lf 127008023109831) (lf 9372026965513663807564) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071984270166999206) (lf 140752723771472) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 43433863553039) (lf 3359067) (lf 8560226095687728234544) (lf 43433863553039)) (node (lf 26941189316623) (lf 927843783054671900) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 9371972927815693402198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974509) (lf 8560226075896518934540) (lf 1974509) (lf 1974509))) (node (node (lf 1252047977019793414) (lf 113258757996572) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103916265447573) (lf 1144052852273938460) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385285) (lf 1022405086275698708) (lf 5973385285) (lf 5973385285)) (node (lf 2007267) (lf 6125057704176870785044) (lf 2007267) (lf 2007267))) (node (node (lf 1946329101) (lf 963872583899070522) (lf 1946329101) (lf 1946329101)) (node (lf 4228341807) (lf 9298239976024551850036) (lf 4228341807) (lf 4228341807)) (node (lf 15101255887) (lf 936838890701586468) (lf 15101255887) (lf 15101255887)) (node (lf 14093884496544902529086) (lf 1153025968278323222) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1237127) (lf 3211577) (lf 7231952429390097743908) (lf 1237127)) (node (lf 12416524455) (lf 1080987063388209159) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 8412724217184495861838) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 6789068428839538032652) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957263) (lf 3457383) (lf 8560226100085774745656) (lf 5435957263)) (node (lf 131403384938639) (lf 1035940071326973980) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448463) (lf 8486529217773582450784) (lf 14027448463) (lf 14027448463)) (node (lf 8523735087) (lf 7010483402019495477262) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 138546786828293) (lf 5972959257) (lf 5972959257)) (node (lf 12819259559) (lf 1008901980485746734) (lf 12819259559) (lf 12819259559)) (node (lf 14430134423) (lf 1022407285433204758) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 7231970434992514236436) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819062927) (lf 1144016568994218042) (lf 12819062927) (lf 12819062927)) (node (lf 4228358177) (lf 1035930175722389562) (lf 4228358177) (lf 4228358177)) (node (lf 6510288929) (lf 140754334040102) (lf 6510288929) (lf 6510288929)) (node (lf 3227907) (lf 1153018271965249562) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253509) (lf 3547567) (lf 8560081975002093977638) (lf 1253509)) (node (lf 1400971) (lf 1144040758115811430) (lf 1400971) (lf 1400971)) (node (lf 5167996939) (lf 1144031961552699476) (lf 5167996939) (lf 5167996939)) (node (lf 892971) (lf 6789122472035066576908) (lf 892971) (lf 892971))) (node (node (lf 14027202705) (lf 3391859) (lf 1153029269497610302) (lf 14027202705)) (node (lf 132503030849681) (lf 125351037141020) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553310987325458780586000) (lf 1022395190134030348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 7674701296663068655630) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 32437539397643) (lf 1008901983103090734) (lf 32437539397643) (lf 32437539397643)) (node (lf 12416622745) (lf 837768492375031860) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 1022424877887946778) (lf 15101272217) (lf 15101272217)) (node (lf 17248887001) (lf 6493947550754970746902) (lf 17248887001) (lf 17248887001))) (node (node (lf 15100813457) (lf 1144026464464650316) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 9298239979323086733370) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 140754334187576) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 6789194540624220913696) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 7969840204539308245024) (lf 1204357)) (node (lf 15369314469) (lf 138547525812308) (lf 15369314469) (lf 15369314469)) (node (lf 1026932878448541828) (lf 8265123241897275113548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 1022435875822960708) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476885643) (lf 3424597) (lf 7231979457584931782704) (lf 11476885643)) (node (lf 15906152589) (lf 918833285130780700) (lf 15906152589) (lf 15906152589)) (node (lf 5167947789) (lf 8265123247394833252438) (lf 5167947789) (lf 5167947789)) (node (lf 1663147) (lf 7305739392490930634764) (lf 1663147) (lf 1663147))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 1080987063388209180) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 1022408384407977998) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 1153006176934510612) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 33537051025429) (lf 1026919677798285319) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 8043744285419708792884) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510256157) (lf 1044959918857977888) (lf 6510256157) (lf 6510256157)) (node (lf 141304224719037) (lf 1153018271696814102) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 172037) (lf 3211559) (lf 7969930276531855818784) (lf 172037)) (node (lf 2751782949) (lf 1026940570868416602) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 1008919572671791182) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908841) (lf 140754334449752) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3490139) (lf 7010609525898806263864) (lf 9961593105863866925062)) (node (lf 91277957943850287122169894) (lf 1008908577555300380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 8412724223781565628506) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 5903624714399380570126) (lf 16980484301) (lf 16980484301))) (node (node (lf 1237139) (lf 117653515763717) (lf 1237139) (lf 1237139)) (node (lf 6936804533563976614036) (lf 8264979110216524578862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 1022420479438716948) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056403) (lf 8560027921910960783380) (lf 2056403) (lf 2056403))) (node (node (lf 10805797007) (lf 1008908580038639674) (lf 10805797007) (lf 10805797007)) (node (lf 1432213954964701230) (lf 8043699252721969889338) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 2089185) (lf 140754334023716) (lf 2089185) (lf 2089185)) (node (lf 141304359002353) (lf 1153035863883120662) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 204817) (lf 3391803) (lf 7231979450987862016036) (lf 204817)) (node (lf 15637749925) (lf 1144037459580928096) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 9371972923417646891086) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 8559955859918876213260) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288604689) (lf 3342697) (lf 7969849227131725791292) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 113255335444508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532684431) (lf 8855473106447699329120) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 1153009475066789902) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393367) (lf 139646903238684) (lf 12416393367) (lf 12416393367)) (node (lf 104465954128022) (lf 8043744282121173909550) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287348821) (lf 1130506870629826582) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549861) (lf 7231979442191768993812) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237135) (lf 112155823800327) (lf 1237135) (lf 1237135)) (node (lf 4094107697) (lf 8043744288718243676218) (lf 4094107697) (lf 4094107697)) (node (lf 15101272273) (lf 1022424879364341808) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 1153024869035114522) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 3342661) (lf 7231979452087373643814) (lf 1384593)) (node (lf 12550758563) (lf 1144052852273938437) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1080983764853276756) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 7969714092754625363980) (lf 811051) (lf 811051))) (node (node (lf 1812111379) (lf 3252619) (lf 1153035866567475262) (lf 1812111379)) (node (lf 1466419) (lf 139646433132572) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 1022405085738827788) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 1153030365788028942) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738707979) (lf 1080959577006932014) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665770) (lf 9297996781644673400884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698569931) (lf 1044959918455324698) (lf 14698569931) (lf 14698569931)) (node (lf 140753864818904) (lf 6493974572352735019030) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 2885984291) (lf 1026933973798649934) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8265069198701746569292) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1130512370738184252) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 7305703374689027883040) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 6936804522011184791584) (lf 90119)) (node (lf 12013887651) (lf 1144027564110495822) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 981896874993287244) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 140752723607612) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7379454317793767374980) (lf 3457357) (lf 1153035864956862502) (lf 7379454317793767374980)) (node (lf 12684976293) (lf 837765192095219740) (lf 12684976293) (lf 12684976293)) (node (lf 13893197963) (lf 1080987063388209236) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 7231862344203410636812) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 3391869) (lf 8560226106682844512324) (lf 10403094675)) (node (lf 12550840499) (lf 1080981565829988380) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 1022421578413490188) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363505) (lf 6493929535256949604372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550627467) (lf 837768495663366196) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 8265060178308352278580) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305357) (lf 1022413883174158368) (lf 6510305357) (lf 6510305357)) (node (lf 2056315) (lf 7969714098252183502870) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335431) (lf 3178785) (lf 7674701306558673305632) (lf 1335431)) (node (lf 10846892702916925472774) (lf 981902372551442437) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 8855446073854818779212) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 1022435875957178438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797105876965343236) (lf 3490135) (lf 7305793455477668479024) (lf 9887797105876965343236)) (node (lf 1062952877965000844) (lf 1008905279020367900) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306155323589) (lf 8412724221582542372950) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 1153024868095590412) (lf 7584194637) (lf 7584194637))) (node (node (lf 83572884127876) (lf 98964972404764) (lf 83572884127876) (lf 83572884127876)) (node (lf 93089501971846011145191444) (lf 1135032458745249820) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134467) (lf 1022431474152505358) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7010483405318030360596) (lf 974947) (lf 974947))) (node (node (lf 18143888187405) (lf 1144013270325116980) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 8486511179185817124916) (lf 68723570810909) (lf 68723570810909)) (node (lf 5704884253) (lf 1022418281489170468) (lf 5704884253) (lf 5704884253)) (node (lf 1153060609606910140) (lf 7231970436092025864214) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1351813) (lf 3408175) (lf 7231871364596804927524) (lf 1351813)) (node (lf 3825541157) (lf 1026943869269082208) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 8265105228598277226574) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243881) (lf 7231763265011608305676) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745222795) (lf 3490145) (lf 7231979461982978293816) (lf 11745222795)) (node (lf 105015240155303) (lf 1144016568389681180) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920480632667160590) (lf 8486529214475047567450) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 5903633721598635327502) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 123154362794012) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 8043699246124900122670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 1022431474555158548) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1126034062429536434) (lf 7674638249566820237332) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1319063) (lf 1035930177802911802) (lf 1319063) (lf 1319063)) (node (lf 140200551866543) (lf 927843783457488954) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089179) (lf 1022424878693253158) (lf 2089179) (lf 2089179)) (node (lf 17249050849) (lf 7010483408616565243930) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79791760605869320014184452) (lf 3309887) (lf 7305793448880598712356) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1080989263820882020) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 9372081009808703979598) (lf 15638077641) (lf 15638077641)) (node (lf 15638241449) (lf 6493947545257412608012) (lf 15638241449) (lf 15638241449))) (node (node (lf 11879456911) (lf 3408241) (lf 1153030368875036732) (lf 11879456911)) (node (lf 7583703087) (lf 1035941170838618140) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 9372081019704308629600) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 7010555459613533536270) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458905) (lf 918829990421299246) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 9298140893534214635566) (lf 3825639465) (lf 3825639465)) (node (lf 12691760790363645214744) (lf 140752723296278) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986798679) (lf 7674728321559367811092) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830105) (lf 1008918475643289676) (lf 2214830105) (lf 2214830105)) (node (lf 1441185969646010416) (lf 8486511182484352008250) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 17248821409) (lf 140754334122032) (lf 17248821409) (lf 17248821409)) (node (lf 3227913) (lf 7010501426313609642016) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286731) (lf 3293461) (lf 7969822190140798730272) (lf 286731)) (node (lf 55528894308389) (lf 119855693643860) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 1080976068271833164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 1022431477373730878) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3490127) (lf 7674674293757002055728) (lf 9597722763)) (node (lf 11879620749) (lf 981880382318559260) (lf 11879620749) (lf 11879620749)) (node (lf 1679437) (lf 1135032458745249876) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 6789194529629104635916) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 3506557) (lf 1153035867104346182) (lf 14161207443)) (node (lf 1466531) (lf 1026940568519524380) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 1022435872064864268) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314353) (lf 7969669061156398088212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120409073868939) (lf 98964972666932) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 981883680853753908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389353557) (lf 1022421579755667488) (lf 8389353557) (lf 8389353557)) (node (lf 1007675) (lf 6936714444521079078934) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597579) (lf 3326241) (lf 7305793446681575456800) (lf 1597579)) (node (lf 11745435815) (lf 1135024762163740677) (lf 11745435815) (lf 11745435815)) (node (lf 127008023060679) (lf 9298185946023162839116) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758505101) (lf 3277145) (lf 7674737344151785357360) (lf 13758505101)) (node (lf 26941189349415) (lf 1135006070465789980) (lf 26941189349415) (lf 26941189349415)) (node (lf 936861435992506508) (lf 9371954913417183887446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177957) (lf 1153025967607234572) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 112159246352412) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1144040757645852700) (lf 101716973740181) (lf 101716973740181)) (node (lf 981902380672499858) (lf 140754333843470) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 7969714097152671875092) (lf 679987) (lf 679987))) (node (node (lf 2214830093) (lf 927843786880041018) (lf 2214830093) (lf 2214830093)) (node (lf 16980091061) (lf 8855464075059188760628) (lf 16980091061) (lf 16980091061)) (node (lf 15101288655) (lf 1022425978070679588) (lf 15101288655) (lf 15101288655)) (node (lf 14093884496544902529086) (lf 8560136009401529499670) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 319495) (lf 3424565) (lf 7674638258362913259556) (lf 319495)) (node (lf 7046897705) (lf 1035951068523839584) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 8265123242996786741326) (lf 7047028805) (lf 7047028805)) (node (lf 13282128667113555558440) (lf 5903624713299868942348) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140973581) (lf 3424613) (lf 7674728341350577111096) (lf 1140973581)) (node (lf 131404458762415) (lf 981896874993221660) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 9298239996915272777818) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 6493947546356924235790) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 126452897726492) (lf 3825410069) (lf 3825410069)) (node (lf 12819308711) (lf 8855364992568851546158) (lf 12819308711) (lf 12819308711)) (node (lf 14564384919) (lf 140754333892628) (lf 14564384919) (lf 14564384919)) (node (lf 8389566517) (lf 7674674278363839266836) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111055) (lf 1135009369605242938) (lf 10403111055) (lf 10403111055)) (node (lf 2089151) (lf 981886979388637242) (lf 2089151) (lf 2089151)) (node (lf 1144037465285902542) (lf 1022435873809694758) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3162371) (lf 6493992588950267789338) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3440961) (lf 8560226089090658467876) (lf 1384583)) (node (lf 1433771) (lf 1144039658738401380) (lf 1433771) (lf 1433771)) (node (lf 5302231115) (lf 1035945568885194836) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 1153006176397639692) (lf 909421) (lf 909421))) (node (node (lf 14026940557) (lf 3506545) (lf 1153049060572987452) (lf 14026940557)) (node (lf 11879702697) (lf 117653516222492) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418185) (lf 9298240003512342544486) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 7674674275065304383502) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 963865986829303854) (lf 1269787) (lf 1269787)) (node (lf 1515689) (lf 9371954891426951331886) (lf 1515689) (lf 1515689)) (node (lf 14564384969) (lf 1022413882771505178) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 1153035863748902932) (lf 16443580633) (lf 16443580633))) (node (node (lf 6509830161) (lf 1080976069681348684) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 9298185936127558189114) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 1022435875017654328) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178765) (lf 7010510433512864399392) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548899) (lf 3227927) (lf 7231970441589584003104) (lf 548899)) (node (lf 12148056227) (lf 126452763508820) (lf 12148056227) (lf 12148056227)) (node (lf 918844288368394372) (lf 8265105227498765598796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 140754334236734) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403045515) (lf 3260753) (lf 7674692308155511570480) (lf 10403045515)) (node (lf 15906250893) (lf 1135002771930857500) (lf 15906250893) (lf 15906250893)) (node (lf 5436448837) (lf 1135039055815114836) (lf 5436448837) (lf 5436448837)) (node (lf 1859755) (lf 7969786150348663422988) (lf 1859755) (lf 1859755))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1144034160575987740) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 1022399588314824718) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464107210014896) (lf 6936669407425293664276) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 33537319477275) (lf 1008905281503756340) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124061) (lf 1080962874132299828) (lf 4094124061) (lf 4094124061)) (node (lf 8389353501) (lf 1022425977802244128) (lf 8389353501) (lf 8389353501)) (node (lf 2056379) (lf 6936768487716607623190) (lf 2056379) (lf 2056379)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 7674737335355692335136) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1008926169741606917) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 9372081008709192351820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8781695141208057757862) (lf 140754334384208) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 1153035865627951152) (lf 9961448974183116652550)) (node (lf 34637904994319) (lf 102260219002908) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027648652) (lf 9298194958719975735382) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484325) (lf 1153035863212032012) (lf 16980484325) (lf 16980484325))) (node (node (lf 1252047976952643590) (lf 8926167068) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 101716973625493) (lf 810743596075876398) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385237) (lf 1022407285298987028) (lf 5973385237) (lf 5973385237)) (node (lf 2007251) (lf 7010501419716539875348) (lf 2007251) (lf 2007251))) (node (node (lf 4093878293) (lf 981886982274367546) (lf 4093878293) (lf 4093878293)) (node (lf 8523341883) (lf 9372080995515052818484) (lf 8523341883) (lf 8523341883)) (node (lf 1843415) (lf 1022435873675477028) (lf 1843415) (lf 1843415)) (node (lf 17249067199) (lf 7674728322658879438870) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1368199) (lf 3277113) (lf 7674674287159932289060) (lf 1368199)) (node (lf 15637749927) (lf 1080987064931844192) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 8855446074954330406990) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 6936642381429482881036) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731789) (lf 3211625) (lf 1153035866164822072) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 1080976068271767580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 8855464099248444571744) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 7231844330904412749838) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 138547391594524) (lf 5973155865) (lf 5973155865)) (node (lf 12013854871) (lf 1080959575597416494) (lf 12013854871) (lf 12013854871)) (node (lf 14430036119) (lf 1022408384944848918) (lf 14430036119) (lf 14430036119)) (node (lf 2072821) (lf 7969840197942238478356) (lf 2072821) (lf 2072821))) (node (node (lf 1269903) (lf 927853682350473292) (lf 1269903) (lf 1269903)) (node (lf 4228325425) (lf 1080966172667183162) (lf 4228325425) (lf 4228325425)) (node (lf 6510223393) (lf 1022418282294476848) (lf 6510223393) (lf 6510223393)) (node (lf 3293443) (lf 7674674281662374150170) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384581) (lf 3195205) (lf 1153018272770555942) (lf 1384581)) (node (lf 11745452195) (lf 1144040758250029158) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1008926169741606996) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 6936696424625011425292) (lf 909411) (lf 909411))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 1153030369009254462) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 126450682986524) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461298454544) (lf 1022398488668962828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 1153025967741452302) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50029725442059) (lf 1026916381478387758) (lf 50029725442059) (lf 50029725442059)) (node (lf 1531963) (lf 8264979113515059462196) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 1022425977399590938) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248886969) (lf 6936669408524805292054) (lf 17248886969) (lf 17248886969))) (node (node (lf 123156108083344) (lf 113258623828046) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 9372080998813587701818) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 1022421581634715708) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 6936768493214165762080) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 8560136014899087638560) (lf 1335429)) (node (lf 15369412773) (lf 139646433132549) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878649892996) (lf 8412697194487219961932) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 1044959921273897028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624369291) (lf 3490133) (lf 7674701315354766327856) (lf 13624369291)) (node (lf 15906349197) (lf 927840484519739420) (lf 15906349197) (lf 15906349197)) (node (lf 100344827885064449117683724) (lf 8486484176279750525014) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023323630321834) (lf 7674674273965792755724) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286613) (lf 1135030259721961500) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 1022413881966198798) (lf 5839167571) (lf 5839167571)) (node (lf 9445818463007429755056) (lf 6051252713483388846100) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1946378261) (lf 1035926879268028468) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860061) (lf 8265105214304626065460) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402701) (lf 140752723378208) (lf 8389402701) (lf 8389402701)) (node (lf 141304224653501) (lf 6936804516513626652694) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 303109) (lf 3227943) (lf 8560226086891635212320) (lf 303109)) (node (lf 3288670247) (lf 1080983766262743130) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1080977167783460942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 140753059471464) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731956875) (lf 3539291) (lf 7674692312553558081592) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 1026922976333217820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920481182758551622) (lf 8486511200076538052698) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2072813) (lf 6051198666989325418510) (lf 2072813) (lf 2072813))) (node (node (lf 14429642899) (lf 117656804573212) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 8855274920576303972398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1022421578950361108) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1153011674492731412) (lf 2056371) (lf 2056371))) (node (node (lf 12819112091) (lf 1008908577555300359) (lf 12819112091) (lf 12819112091)) (node (lf 12819325103) (lf 8265060181606887161914) (lf 12819325103) (lf 12819325103)) (node (lf 14698602703) (lf 1022413883576811558) (lf 14698602703) (lf 14698602703)) (node (lf 17249067249) (lf 1153040261929697302) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 335889) (lf 3440955) (lf 7674701308757696561188) (lf 335889)) (node (lf 12416589993) (lf 1144037459110920199) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 9298194954321929224270) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 1153002877862707212) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436088337) (lf 3359083) (lf 8560145037491505184828) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 963883575726948380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 9298194964217533874272) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194287) (lf 7674584203072756809742) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877015) (lf 139647037456412) (lf 14563877015) (lf 14563877015)) (node (lf 101167016493206) (lf 8265105211006091182126) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287348809) (lf 1022424877619511318) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 7305766418486741418004) (lf 16980549813) (lf 16980549813))) (node (node (lf 1564823) (lf 112159246417996) (lf 1564823) (lf 1564823)) (node (lf 4094107681) (lf 8265105217603160948794) (lf 4094107681) (lf 4094107681)) (node (lf 17248821465) (lf 1022431476434206768) (lf 17248821465) (lf 17248821465)) (node (lf 3547567) (lf 1153025968546758682) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3162439) (lf 1153025969352065062) (lf 1646737)) (node (lf 12550758539) (lf 1144052852743716988) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 1135026961187029076) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 8560009903114404757516) (lf 614443) (lf 614443))) (node (node (lf 5570207763) (lf 3449251) (lf 1153040264614051902) (lf 5570207763)) (node (lf 3959857203) (lf 981902372551442460) (lf 3959857203) (lf 3959857203)) (node (lf 114912858316945) (lf 1022407284762116108) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419363561) (lf 1153035863346249742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10404224881745549475850) (lf 1135002772535476270) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 94905178124558541550665754) (lf 9371783757939645825076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 140752723329050) (lf 14698569883) (lf 14698569883)) (node (lf 140753864818872) (lf 6789122477532624715798) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 11208532131) (lf 1080977169192976462) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8412643151291691417676) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 1022431477239513148) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 7674638256163890004000) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p35242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28f4419c6990d1e1c6c71b883301e2021c8af80531c5a137c69784bd13f928b639986530efe196c334866b0f02489461787950d1e48ec5e0871b1c6e28b42b69238945b20cc34c868f183e021c8af805314ca28b471684df084e27f260fc0ed1a2638dc3ca86990966126c60f858f18152f06334866b147b1e545e087950b1e166c9198a3ca4771ccc329877f0cd21e049128c2f0f2a01d42ba857102ca353c91d923d09fa107c711853b17832f042c48c78a47b1e543c985cea4771e5471b92398bae32f42c78c82947b28f451d8086a46f291c5258086a46b45743f252338f2a142c2878c250b2632f2329d225185e1a3c329871b24661e5491a8589178148d63ca8c78a4671e542d492318b1e2c3a917c56b0fd3019c3f488aea45b0cd41d84bc198f2320c2c985091815194e14992250ca61c4441982e30cb619a41b283930d322f04259841e986330c43f3522788a205542ec856b09f222b4618c8fd112930b617c80869783344c71b87930d321e5c2588e23093230b45e08c31076e487c8eb48339c6e1a6402480430962388c689849913d5194e91287930d1e1ccc37787170e2a1df412f80f508ca05ac9138e4105e60a4c1468d131b7a00ec124922d0ca6235c4818833042607ec6ea834f22d2385c1dc8976a45b11242278e2d1c4601640248086a4571a6c3479169010e48a602982e0906b23f441a522794da29bc04352258e761a3c39986630e2e0a3430c522381d2021a910c22306bd487e88f83e6a43b246c90191f4a43705ac043521989fa173a617c79519922c9c617858b19b130be3ca8cc9164e48642ca8c2ea4331a6434785090e360a4c259521785e61b7c16e52158292055c2a2520d870248342bd5213848a0842908d1f70b061a7c296852b04ea483e1388036a41b219443a88bea4171e4c37087b8a4031e34900520991fe228a903c8c9111d481643a8864a40723b446a519b8d02466c4305201876e1eca8ffc91310b61ebe3c587af0e560df28fed149120947ee37b82e305b1467e2fb919ea3f31d8c36687aca3ef1a543a08582a3eb109c31251f38c7e1bda8f8c4fd09bd47be23d84aca397118c043511b8f2e44641c7911b06260c548e5481f9202207a8f6c7e900cd44663cb869d04fa09fc88c4859918221628f5c6c70f5947a64708680a3cf1e243b287b08fb71f6c48351e589ca1be28f1c30d234d470e13c91c28fc31f84482879aa3c3471c34f48b5922a22d28efc78b0f6510d621a9116a3bb1b4c3d948c7920e242443647dd8fba231a893c797224d476e13f818723770f048dd448782820d8a241c487090600da8ecd1a523af1e2c3b186cd0f5d18a62fb8628a3ab1ef43dc51d3879a1ee28e8c5fb0bfe08e246fc7e111be1a028e7c6b522e60a8c1798238917b1f7445e51c3861a05bc3cb91c2916f242445b51cb8916472a8e6c09f031a472e2448036a39309cc8ccc797061a46628e3c48108fa00da28bc517116d47161d686bf0545470e1e28390a38318fc31351bfa34624628dec5fd0bfe00da8ddc797061a0e428dcc7650f59221e47688868fa31f443fd80b8a36f447447251b58d8245ba8d9c6c723631e2c3d751af8bf21d7435b8618a35b40b47b281a71d5d46ae0648279078a0b728d4c5f90d7645ba8d3c14106b946968c88912a34723fc46951a184d20af28cfc4270c51229646a88ed1149467607682faa33723b4470519987820e2a8a1d1430f69465e33a867f0df20ac426151958a3e150a3d6c78b0f59464e13482e70579464648a8904a31f23b442447e991c61fa2087c3110e8e043c1ae518d87ea10e2316c0570c5a0b2c11c4347808e09440ff8220867b0cf439c8346a31703c40fb51899012461e48188288213042c0848746a30b0c1c1c55183860a0d7281ec0450eb604b281cc5490e8d40de81b9039088a40f28c0d1811fea093c8015181849609348085037888e114481b517f808a058c043517d8bf618c434f517b8eb60d028bcc05704de09c411c5177a04a1124815517384a60944151503fa2e640d4225903ea05f40bc2228443206140be81b844b205d45d626c83fb086d45ce229844f2061445688a9171087a10ec26683f5095945c622b84590959445626c9114a2df1e5c139869ea2db1b8c8b5c47b0d3d45a602b8255010d04960838124a2cf041c0b18124a2cb09bc360847f0d3d458e2a98746a2c311642668518a2bf016422e8086a2bb240c419487f920221fa8adc0ed016145663c886b70eba1e8a8abc467010d4556398837d22a723dc47f885ea2a30414095514f80f615da8a6c51f0aba150a8a5c185031200da8a4c91510b5451e0e783628a2f1f6c48b45118a2201fc28b4c939656167464951458f160eec36a82690f66450e8978380a28317e430b513f902e23f43ff513d8f2a11fc2c1513b8f221af423f87a90e6e160a439c91f07d61f7e3ef8872a2730c343a35137a23a230a89ac21b010d44ce3cb830d071544c63c59130a2571e2c89587e1120a449442e87db122e44c63d887b30e4219bc3cd512586fe1c94892512f922e44b6484885ca2571e2c42d891306fe1cac3d8512985fe0df2893c30d04f20e2a892c3810cea1e6a891c7fb12022242890c3f508ae1d6420d511f90d6447648a8912a237160c3a2838ea233160c295852d006d445e2fd86e5046e18ea88ac3fb087d) (ReplayFast.packedGroup 6 0x29042c68a1a8f0f1e542d28786905f23b446847d193e2278c2c7878793b6164c507473f80961f42399c6cd0c49194e47e87e700cd143e44c81f110d220ba27bc4f71862019a17ad15b0e662f04419866b0d1e143c38d865305ea27e491c865b0c7a18043c3873f0dde38dc6d088ad0ef60be4043857102be05946a78e231c5a111471e803d1ad201346fa81531c6e037c347871b05e6344c0fc92331b7a091c190923580ce48d410852338e7e0d1c1af4e3d8e961aa42fa83430682082c1c9860d0f36233c47f890a9c4710ec01a82f31a271cfc11c835e915b38dc39992391b42037c3c08e3d08a205542ec84f7112a224447e8901115a1fec2b585690a7e344c21d803307ea388c29c8d4f02c6049a689ce2d00a215046b4815d010e03b40738d131a5e022405c515b8e662f04419866b0d1e143c38d89f92472196c37784b91c6e368406f923b0f0238f40aa85d922b610f491980e72455456e71b8e3d08a212e439e853f0ad222b447e889509f2456c919855901ce48f60ae8086a2b7123c21c918d005e388c24c915b1a2548ee91d8571010e039c2a69232a47712e43ca8793087a48cc07380870aea173a163c2c7047148e651e89fd0f01461e45488139202204a6fec575010d27f60b389fc93f31a3c34c805300b2137c6fe877b230e48cc4fc48f5921223d439852339c6e38b425e8d2e93f31cf402a80590ab227e471e85411c59461e02a8d689bab12f42a089f88a1f20cc5e0850f0e66461c3c087110cd63754915c371010d224e0f88893102d375671e8de70e7a1a6c347805500a6015c02c8d691a5e375416d8e2d0ab20ad42a0896ea44b488408f92199156202648188088a1f2f043298833230e03bc079850f0a164862910c44d0ad548663008e3d1b424864689521d985e1f9290cc41f1c4614d424e85d51811461e388877b243203cc6fa91871bcd39062c48e40a4331dec388866b1bea379c6fe808702d2461e1f18da0983b31dc2d28c1c9c83164c2c78c089bfb015c02a873f06bd141607d813285eb20cc3358bc10f2a1e4c39f868f0e660bd438d85050f0226246fe9187010e15c490c8e40a30f142c720c7951c0b38147208c290b1a3222720c5850b0e3042702ccc31842166463f47f1a30e1fc26fec5751467143c04345058d1e0bd438d88330cd62f0434d8505076628cc1b8808701d20b743c987971bfa2fdc1dc8b409bfb0edc1da8b7294670ecc39f89a580aa015c1b1450590661dec34782f50e36196c33586530c022f0434d8371134a03bc1538505054926963bd85f50f2a1e4c3c3873d0f2e021c8af805514862a0c4e88a730ab21b343b18a330a460db43da89a512320bfc3a98dc391fe23de47b87308a0b1e543c9873d0666088401a8027010e143c2828e1708720d442ac85ce986f23f44564c1f904e280e48087fa939307c44c0c8ad112723f441542f59066194c5e0873311261e041b882f491ab1d8c366855908421ed48df862485eb19ac32d87330f022354388863d0bea1e1c39e86990d1e260417a922b010e457c1d982cd00aa29cc2ac84df0d9a1d8c6e18a32930319ac32d87330f0223541b687110c7a17d43c3873d0d321a3c3cb82f9010e457c02a805313a229cc4c089a50ab2137c3668763077209a41ca82ff1466280c1be91f52406218246ac79315060dc46164893912623544e448a58ece150c452862493931e4c3ca8cd31936161467348d5978220cc335879311262a0c3888575010e326c07687930f2a334c34c84b30b1a30da449c8330ef61c4432d866b0c7a194c30085f517821a6437788d50ba215d42b68c1f11261d943c386990d1e014c02b805914e6272426f86cd1b871ed490e8a02912728f404380cd01da039c259841f1c6e36846898d2f1c4600ec24d8089035e112c27c80a5112630be48187f0983f28cc6164bef86be077c1ad48d590661dec32d866b0c7a194c2fa8bc10f0e1cfc3cb8bef17d6337c3668763183e057c1db87b5123623b446a92210c4d307e52d8c2c97df20cc3bd87110cd62f0439f8989147a38dc2eb8da094d705041af4a3d82d227f6078808693931cfc1d9835a9313015402b835e9067194c5e0873b0d1e1ccc38b87150efe27f412f80f513122724043916900b218d44198a72931326244e4c047009239046de86051c45262607a87330efe097c17189fd010e45a4347873b0c6a01643a586a90e661dfc1b287930f0e1e5c41989c914ee0e641db83e7118e1e6a419ce411baa188c716465397821cec34787330ca628f441986630e2e1c5430b877f0c32097c07a8049010e45a453587971c120e8c1cc821f131129ae347873b0c6a01643cb8a7313a229ac1ca821f134929ae7028dc30c4637f2419cbc10d1e20cc535825f0cd61c5a5e0c68f0e6619a438a8b7988ca1df2535ca3d0ca61a6c3478b790e362f045348a6b010e03bc1534bc18f2e38246f3839907c227144e18da101e6021a5bcca3d0ca61e5c5bc8e09073227144e18c2c96f328f45348a6b185920ce51e86530e661dfc33586691c1237d41ef83dd1b42379c3888832947b194c3cb873313fa382451e87811bea05a41ef8da0947b198c1ba8a3d17de0e545d84a3d86ea198c516c3a307322de24fec7330efa05ac3bf46538e66194c3c08a2d13fa05a46d049fd945a1ccc329877f0cd219ac9128c2f1b42)) (q (ReplayFast.packedGroup 6 0x1b44024861714d217d402180470e021c4415282ab072622b447b897e915b1ee453f876310651e1e17a897f1ad201dc03484070cb6007c11c8a710092185c53485f500861ce43ad87711436268c1ad840913e222b43c384b09b2b21144d18ea906b5290617e830d139e1e3c134839506fa0afc8c7886093f3074c1c848f784ce1b441e78e4714fe1ca4419442393460bd44bf8d6900ee01a4203865b003e08e453880490c2e29a42fa804306b6108c25888ad88fe29042908e708847101c02180470e220a94155827307610c6e17a897f1ad201dc03484070cb6007c11c8a710092185c534802100f2108c68989f906361c6c84186dd056a280421c90a9097a429a18dc97f05c6211418d875313450c6e31e85f5008a012442289a3041e3be47438f291b2a408c4568f3b06360d2453f886f0e8e1d8c47f851d11ed3be642289a3008a012477c8f5d0642431a77cc9a30bea010c02380491d520bf418689cf0f1e09a41ca837d10b62454465860b0d5627c4258869d1daf0ec41544e87908a268c490877b1d0e3b0e1a48ea98e8e14747384e8781a201140218039009243c47ae8ea921e605340d38089014611443f34e718782391c13489ce9c8f0f041e789cf14fe1e3c1ca82ff0ec6455271bd1530e6127e668980490c2e29a442289a30ea601244bf807700d2101c32d801f04720bd46b4871113f2427415a907c9a2701dc03484070cb6007c11c87390ee22fba4fcc2f51ad2101c31e80490c2e29a42fa8043008e1c4415282ab04ce09cc1c989cf0f1e0bfc1be885b122a232c30586ab13e21e1e2848787079e29fa211c42314352116022804713f1108e17a897f1ad201dc03484070cb6007c11c8a710092185c53487511a2621142114df597821c6a211c045008e108c4d189f9860a37d2211c07300d2010c00d8049041e27e44f8842309623b5c23d80ca884729c44908073008a010c01c801b00d20084024807913e212c423d8a010872032c77c8ec31c8e108c0a681a701ae3d624fcc5a712ad211631e80490e721d6c3b889a313f221141f190d093f301140248f290642402a422c97f0bea01cc021801b00d2012471b8845122a232c30586ab13e212c423d89f89c6f1b4415f8269139e36f61e0835a9a270bd44bf8d69080e18f4024861714d21c446de8d131c4701140218047054a0aac13382730726273c3c7837d05fa0bfc4d18df586da0d0a689c5f500e6006c03480491a2536f6203871112fe18f4024861714d217d40398043003601a402382f50eb635a44d182a50556099c1398393139e1e3c17f837d1a27216c48a88cb0c161aac4f884fd13f3032c77d4407880e011c6dd84070092185c5348e210c0a38fa447c23d1ba11f9e90e8066880f38b420347b5858a0b341c8440785ea012430b8a690f6a1d6c50d89f91c6e344c4d18e2312fe101c02180470092035406780b51d123a1c50084091e69101e03b8069003e08e4538802100f2101c20489f11ce2223c6de8438880f01dc034801f047229c42038921008a010c0108047009201e479c8e871bea046c04484390fce12e405c4e2393f229c403b8069003e08e4024861714d21ed450d82f50eb6344c71189a29eb3019c90e80a89e7b1b7428087149e770c8419283e49c4739c47114f3589fa27c275fc047009241b2738c11b12ad38de4fc8a710f6a1d6c4d18a1b0092185c5348045008e190c1078f3d20d614e4838877306ce41623fdc043008e1fea716c6df05e61c5a711c073008a006c03480471d7e223c06584dd09a21c52689c9a318620bcc4bf89570236344a6fac0470092411c835862320cd36f636e84fd0e29344e4ab89a30742344c6b4c3b3077229fc6a7c6db0f71344e02280491a9e18147ae8d131ea9353e7b18f591a270f041d84c318086011c38b8bc18d260a923fdc0d1019e39c23f3c045008600e402380490ffe1fec47e89010fce1fbc03381191ca23ce420480a4880f011c0248641080e41aa4fcc6d90c661c5426689e30db21c54319807300d2008403c84370b6e144c4fc878714fd27e6905854d069e1e124f1c6d90c691ed617a87b514fe234e36d83cf0f7122b61d9836507860f341b689cf12fe268c3c7826905fe0e541f2837d1147452443547b58f6a280436e87150a0213f44f88a590b32286a3dac8ad14b21b4c3c589e30db21b7c538897f0ec60ee43da891911fe228c3be856d11a627e24f1c8ad14b21b4c38a84e10a1227c423789e3097e222c47f88a30efa27e62ad856d1462286c3b2919493c710843be86330ada29c4469c427146122b625c85d111a61b7c456871491a725fc2e884b90f16010c023877f06ca0ee48ee8913122a21ac45687150e3e1a4c17182a907260f9a456c07300f21e1c289488f808a011c79e8f3b0c463cd230bc5f90c2d20ce3c5826704e6273c1dd87b505fe245c896837c8f67234c47f888a8f0f296427e8a010da6138402487d108da1a7434886950f6629c48fc891312362454476886b111a130c059878714d2185e3ac86630c2d1e1e0218047106625fc1dc82a50086011c17182a907261e1c1f548338796011c02482dd0e2220cc88090f50c0a4192419c3b905e625fa3d9c6d30f16196c3198635084212fc44788c9123a1ecc1dc823712fd1f46021804909691e1e0f5895685eb0bd402180490d3212d43ca87d10f0e) (q (ReplayFast.packedGroup 6 0x249a424c609108b234c4d347e1a23e0fa23c3c2692251140632d89e285070c5c11287890092185c14187870a021f844bb89c3145a238442447e183ca0894354874f0f12010c02383a311c223dc3cd8905120e2454484885b10da0fac17182a50c1e099c89489c68a030a0c17a85008f0f0bd414187e10092185c53682f505061e1c3f0c1cd1a9d1e1e11283a305ea0a0c28086a90e9e1e244c189d304d20bfc1da87e08a030c3403a8073003601a400f802100ee09cc1e08787072208e40fb865b0db2062c38a916f0a1214042464283844a1e24024861705ea0a0c4bb83a311a629b41dc8849108a270a424c6d50092185c13482ff06fa218443288ed10ea212448f91d714c6196c4f1860f115b088c17182bc908b01140218949078246b2340c6dd0a021c6a307c65b07cb1b6438b4283844a0bd414183e50c1e238435485f50e9e1e2402280430072011c02486ef074623dc7f6906d1e7e3a2c3cd814d01ae069c486890711da2424468886d0c1a18f42278c3105c60f9c1b3865111b2236c47e88c10fe61fac051800700cd183e17a822505060f943408d4f1306274c1d183b50c1d1a061d982f5044a0a0c1f283a3079e183e35485f50e9e1e244c189d304d20bfc1be885b122a232c426860f065a14ec51043e584e60f0442280450086011c7f690651e7e3a2c1dc81a712450a0e11282f50d02353c354874f0f120e8c1f288ad0506196c53a8979138e0ee436a88d584d212463cd919123fd0a0e1d1878900920a0c4708912850730c41718d4f0092260c4e983b509220a0c46a90de915b353c0228043115a196c53a8979129a0ee48d648ad84e60c341c88049115a244c1dc89230316165c4b84913a202181487a48ad84e6211618683911a9e2112446c8ed11190f961d18d4f0d521d3c45688f71306274c1f283b5186218f41a648f7884623861dc83b712c90f961d186a90bea1e24024898313a60ed41f2834d0506235630290d8915b1aa41868273072221143c487630d9a1e6c482891512261eb2422c95d0316165c5224681844a1aa43a7878907661a0432d88ad12f20e8c1e08845138d22b6340863d07660894354874f0746108c1e083cf069920ce2498e7703363f12249c193034e39a21a6c6a90bea1d3c3c480430092274c1a6898304d20bfc1be846d10b62454465860b092612d44fa4681844a20cc3028c3105c60ecc354804507461d3c3c486811ee5211613482ff0fc30df43f0885a906730c417183b30d52011402483a30e9e1e247b486818f360c8424ac9110fbe0f9a248c9d314ea260c13482ff06fa1b6431989e322fa218438a84c9044623b450288490dae0af2211c78923b21e6a1f2c04300920d34236869f0dba1c2450284b107c9101e29c922487cb11bc4fa434d93a6260c13482ff06fa1b448cd422586360894203865b14e2012430b8a6900d2007c03b82f512fe08e46b48609134625fc36886950d2e18f4021804700920a941548711072612c44f8834d139e0f941e0878687cb255c1e08045008634fc68381a71b1d0d3635587530bea1e3c13482ff06fa216c430891511da232c470860b0d0212542488d0c844b0c6c4bf804705ea35a411290650092185c53484070c7a25fc2fa82f51ad218244d187530086011c1e089cf0f1e09a417f839506fa216c48a88cb0c1a1aac4f883e50092101c0218711096d0896203865b14e20bd44bf8d690c12268c211807700d2007c11c82250086011c3c389cf069a1e3c13482ff072a0a941be869310ca1ee443a8a7f0ff7247c8eb4787861a09cc1b181bb0721108e021804707820d341f2c3b105550d3617a897f1ad2273c3c7826913460e5417f837d10c223b4470885b122a21ac024861714d21d4c203865b14e21b4411281e50c7a17d402182e30e061c4479d83e506ca0d3477c860710650d364e789a3072a012430b8a690ea601143c383b11ea90896112831b8086011c179826f0549089638080490c2e29a44bf831b0ea60bd46b48047044a0d34211905307c63fb2211c043008e0a941558e2304e60e4c42d89cf122a0bfc4268328869b012430b8a690ea60c5c20387390ee2286c1a68409084627c21a6c04700923fa482683e320a90896024861714d21d4c18b82f512fe35a418d807700d2101c32d801f047229c42fa8043008e1bbc17187111a2608943fd8ebf069a1aac4f884b10d3a0aa44228d95061a0ec2422c045008e1dec7618f371fce418482f8539244d08963a9897f0da217d44908045008600e40238a411b2a1dec4228ec3208a3cdc7f38e8520c2417c112814d034e035c22684991eb121164bf804700923b0c82e4701934618263ad88448637012430b8a69063618243038043008e1e1c3808df5069b1e1c380884513460bd44bf8d69080e196c53886d100ee01a400f82390092185c53485f500861c0c1a68d9505fa0c344e7878f04d20e541be886111da2384419c68108da12c434f89f1050612542488ea2869b21144d1897f14e218f42fa877b115a1ee453f878b0ec620cc17e8745069a0c3446a89cf143628c4134839506fa147c71b48338f7229fc03b8069003e08e41b18a710ec61e2c4bf86d111ee09cc4e78395106523de02180470d3e0aa4236839313f2273c13482ff23360df2456c845134625fc2fa8ec28e0321144d182f512fe35a4203865b14e2) (ReplayFast.packedGroup 6 0x3cee1398f3aa2a30fe420b5143a34a1e6a894c6e50c65449607482dca2430fd421b511f8f3647f41bf5115881621a403351018d6e1d743d050f588b611743be50f391ea245a838c6b720e1437e131866ca1b3090c32950d182c604a2863c2790715427608481289eb31aac7ac5083843e0cfa7dacfb50a8243fa83fc7d30ff941f609988130fb141c63ae9140a0db1af43d0506b85fe370a833c7570efd4196130866ca0c30394043505d84c21d643364f598812182a738c269070938f644592090a8536561fa843a8f9f1f3c3ec49fd80763d624e3c7891c7924563ca921092131e3c90649038dae465a480c5f91b2922962fb88a491ff015c8e748fd8f12449247dc76723e923e602c911491e717dc73841398272271a476c79323a51ed63cb87b4892706a424947878f1e1e1a282c04d0a091cce2fb8732858f015c16348eb84be27f2471c03f242523363c991d4825b010c09643818f1e0e02305c5f50c15047601e811c8c4b17dc3124213807e084a10ac03f0429084601f8210881b0104206440b8082102a207c041081d029e01d80a6814700ec05140a580760292054c03b015104ce0268132826f013409b4135809a04d2098c04d0261048601e8120816f012c05b40b9809602e205ec04b017902ee02580ba8453013c114422b809e08aa113c04f044d048e01e812288230104208422d809e08b208fc03d023d10ae028842a885b0144216442980a210a23d8c78b0f61189e2fb86269193242446647eb922a1faa43dc8e310f521064718840906f238c41b47f591c61fd2400c8e31001225e47188969103238c44047d591fa1f5243cc8fd10f120fe47e883e902f23f440b480b91fa202a453c8c9114d227e464889e91bb23b48f448cf91da23aa427c8ff109d227647f889c90fb23fc467486990d221f246dc86911b922ce43488b2913321a444c488590d22212460c8c111b5219e46088669097230442548439182210a41cc8c110711f4e48187d290ef240c43b4821920620823e7c9010f9d20ee480883a8e6323ec39847ed91f21cc23f5c8f30e61019e3f680668fcb1fac03347e38fca019a3ecc7e300cd00663ec80188faf1f5c00c47d58faa00623e9c7d3003121d61dd86d50f1605e4134914290cb219443a891f2361415636285f7238141363c591dc86fb1e3c1be43858f1e0e121bfc78f06fd0e0e3c783828af71e342bd460d8bea183271bc0591c6d391e02c8e46948317f45204d4f8f26353a4f1c5fb13c50896359822485eb1e4417a504784de485a316c2530c59411602c918ca01709cc8e24fe98dd646aa7aec6d323713cee3cb91849e6f01648ba4f35808a459a092c045024908e602b82388877016421d443f80b210fa21cc059087110de02c8436887b016421e47b98f261ee21c8c7970721160e3ca85828f4b1e443d240b1808602c2104c5ff041110062fe8400825701140954127808a049a065c053019518ee2fd863a9e5701148a84129808a04a2794c045025918662fc86188c3b17e430e46398bf618e231bc5fb0c6d18d62fd86348c6717ec3194221808e088220cc0490831105e0248416883b012420e441b8092106a20fc049083d0e2e3cb838a871b1e5c1c6438f8f2e0e3a30dc5f90c35187e2fc861e8f531e443d447a78f221e9a3d1c7910f451e863c887a09bfb1e246fe4027808e009a30bc6af0c2d0c6e35a831a9df31e548fb4ef780ae4742761c04922411f3e3e780188137026c34f4ec1887617f41fe87469d7f1d1c08a8e869d53149c29480369d47408487585d921d93a1e34b8e86880f054402084069d0f1a5405091bc9d0b408486283e3213512361ff848d005614ba738c6cd0c4d391e2648e3787f610e2711c7350ef914062fd82370a0137f63c6878f17c537d618683c1090d36562ff869704420a926b4c7630eca32da689cef7056a41fa4d5c3711355341e7ea81951d3530c650285f094eb05a40fb49c78a52271a520c45b08c21002502c5731bf9235646a8ad91822164461049f982be05743c049c78ae215624d5c36f010d269e335836f0efd244e7968ebd097a3caa013c06f004e0882483ce79036a3c9a47bcec11ec212f47af48d9838217c246ac8d50b4e165463f48d595f6163458a48d386e204ec1ae47fb90ca21d43fd48d18b52288242ec74b04d20eec36a84918f12124242dc9ab0b4a26c2422c74b0d521e6e3c4879a869b17ec2804069863601a2141d05b1eb60c8486242258086012428484b680d30894024861705ea01a4141860911a22112141c2250e9e01a414185fb0092185c17a83a3069a25dc4bc86a911ee234c4c1434d844a0e8c03482830bf6012430b804705ea216c6a7885d14ea274c1da8dab1c1629b4302834c90bb0ee470a485b85061a5c023804300d208941d182a505c61d3c3c480490c2e01141d98d4d1b760c841f3886d1212241c42e879b0f0e1aa44e148498086011c154406985060bd4034807723a21a5c3a183c113f20d8a141c2250092185c17a82831092216c30488d191c21e244cd8961130e1aa43a586d50732235242dc8490f12012430b804300d2008402380790c120c344cd89610d521d2c1dc885b133e196c36c860f0c661c54171827322de0aa42648393086e1e6c483890910da0f9c1b283c1234d216e424860912c20ee4024861713361d2c3548423074a)))) (q (q (ReplayFast.packedGroup 6 0x35c01d804d01f61f8c40492eca5e31a2c34e84b2a5df069c05452ed834e047a975c0fd0326047a974c33702514b9e3b0861ea5cb221440e52e38a720fc4205484b822e0c8429c834317250bb63f2884b05d94b8620588690ff14b7e07a851aa5bb03bc28c52db810a02042bb52d98262004c11352d785f6097c1308784a5ab059c0fb52d380fe07da968c6830d2212ca967c6c1239d4b364348810a597021403e85188e7f023439f52c9820a049a963c0f105f602040fb52c581d629d2961d259024e1d6c08452c18892194a95fc0f50a32021417d52bd8d4a1d3c1d1879aa5770c141ad52b98dca08dc31a52b78d121a7415152b58d7e4ace3af87a8a563128c255869ea2ef091c01f804d029247b2811c15101f63b562a08132871313440654111822202441c4819089ff480c3f6412389fe40a409184411daa40ac8bb8453089e409c81183f5082e1534956c57709f610da955c1110e8d4aa607d811ea54f0c143a34203840608827c1c06100ca110420d84170c02123c1098f8301511fde031806100ca084441c880f0fee4a5608e800d0145409620b86b91fdf1d6430c4fe7820e049a7c1c8390fed3b5627f9295205113fe2288447204e40947c180e91daa13fc26692aa89ff11448138f8301de39e40748ed501ea3fe42269023088e40941fa84552056110424784ff087218843178fef255207ec7f392998c2a106a7c1d2ad1f0611348118447204a0fd402c8451204e1154815812300c6019422091cb04ae09741308fef1fce3fe40fd9299091e12a473c92a71daa134421b84390a7e18841158843103604d2953c06100ca0ad404492a7044d4aae22a902b089a408c223902507ea110420c86151fce1804228902700ca10e46c886210c5e03d47f78ff903f60ad495552af81fa066c08f52ad888211448138447204a113481183f525254aae11492a304254aa60308065056a022411492a7814e30bc41e5293899a155c21b412388824a4c8148447089a409481183f508364a4c814844d20461144813844100f611548158447204a0fd409184cd0872195428c52a5812202c294ec4191b2310e432a851482474a4c814844d2046111c81283f508a2409c22a902b00ca11046c78d91082e106c27d86010c2a184c21c8fe70c4218bc7f781fb02463c9c084822b107a457410a83170255048e9499029088e409422a902b0882113481183f5087218bc7f781fb08a2409c21b853f095239e403181b50a6e048c190900902ba3e0c07d811f100e204c282412380c6019410a92a102454a4e032844102d605948048f270ae24a4c94e9027088a112c2299025204640ac6ca84310c5e18847f7841b0c0218547f3832103f6085411592a3907620c2950c839101d4a760b29293252a4a7294fc3f51b2a195c20d529d89720184220902b22ee113c26890231daa0fd420b848f095239e4483929b811202e405287fd985e1ff2949c57108824a6c813929d2046113c221902b204a10f403d865b2526146294ec5712536409c03d8441253a4a4c289529da53a00d42b8929b204e057c7c181651e4e03ec0b590090102018c2548415120e4a7c3f9880b023a0c5c19082211fcd4a7e0b285712536409c25489071cf2123c03080a50112022c76a81d71f8d4a762208571224245dc94d902702be3e0c0b28f2701f605ac804806300c2019420b848f095239e4483841b0c0218547f38321023a20343fa8837014a003c10a529b8882111422590252242408a94cc3f5082d4a5e1888036a4df49bc3ff52958eea40b2949c5e920594a4608081810266205c411528f8c26106a946c08b0146060440f87ee8f5f44748a487aea51721b4435912d223a1eba944c74306bd4a1e3c7872711ba218448d87ae8e4f1c9c3969285a3624a0e897837ca5030964110527f828e49cc08087ff102e04ca8e5c049239500568f68067103222140998015085149f630a841ea4f7148c28f8c7ea4f31cac1be5277820204c293ac0d301a23ffa939c08d017149c606f80d51da149be40b81309e7300f4020803f1e7121d61cb8874a4db1b541348490a4d71144718526983f608aa6e7ce271b9e188c71c52678a6e047a932c76323ae46fc3994d9588ae3652931c1fb042149866a583251b71497e3ae841b0959497602480430961496e2108546a2731e5c89c525982ca3ca292bc739071d49561869244a4a70f748095061a0c20b72928c8091029493e36a91b0a49b046c195524b849247b2912c30d0786489491352498fea2032923c2ff072a0dfa922c3bf04f20e42921c6d516d549064578566a47f1afc1d687a2a4771d943d85233846e0d8a5e5c36d23fd2f165e584e31789489e1e187b8a44b1a4c1c8521d873223f28eec75b23b92ebe3aa8baf172d485e105860c975f1d445d752138cfe0e12908c39d0f0d483636a91dea3ff0c148bd51f78ebe1e8a476c6e911d947d63ab8780a3d30c3c11c51dd86da1e028ecc30506da0cfa8eac26f054d474e13782dca3a31d843a351cf84de1a7a8e2c4e10961470610f8344a35b0e243a350838ec2420a8d5c0ad054d466e0478036a32f087c30c51918c7a18d28c6c6530ffd461634e82a6a2fb03ac2584b7b96f62ed41cd8bf496f70e9c1cf8b7a840f0274103803685370a6c34f5175843e459e35d861ea2b71ae420d51558dd61a7a8a9c2730715) (ReplayFast.packedGroup 6 0xbfc1db86a32362246c48c882f1b8614c6298860a9c2306ac9ca4df19be20f8c6f14a498bf61cd431e8a490f060edc66a860314aa21bc14c8293270a06ac9cb8e131c220f8c0b28d38a72f17e42fe9372a72b384469d53858bf217f46c186051b264dce230841a9c2306640d583e31c21384e6d386051bd5384669c81251add29569bc8a7490df21bc67e8199035633ec9b98cf690df06bc0d181b51ad64dcc69a4603963618fc58e40ff87260d943bb87790c06293452880ff14920edc43740ff9b3a38e46888e11035e0edc07f4a518d2a17e42fd8049149e291c52984b50c7e279c688849d1c3d29369c2816700e607da524c5f90bf62f9c5f2863f17d121be1b285fb149233f41f4886d10d644b488e91d717ce2e9c58d81a3248d180e1b283930bf6010c14c8293270a29545288e1319aa29246c183e90c0621bc436886b109e44b488e91d717ce2e9c58d82ff2729292666a8a4906ca17ec5268be917522c7466e82ff0ea6475c48c8917109e44b49cac32b2703067c9234cd58d2a1d042fc85fb17ca2e9458c8cd523ae245c896924702de05e42c18cbc949b1b1c2f985fb0c7e19243258be7149a2e9c58d82ff0ea6079c0f491ed115e4e040cc81ab1af63cd46a453818f1615a42b587650a3e43cc8d84e139b3a38e470880ff033207646be40ff8f1617cc2fc85fb16362c645538b1d0ec6475c17f87530d46246c48c882f109e370c305832b01fe101a708cabd138234fe0cc938094ab17e42fd83b717ce2f945f4863f1b3a0f6c6f14a519b56376c7098e111b1e00fc122845502aa037452491ed115e15ac29b93951a7e020c7944a498bf217ec5248a510c7e29529cac5f90bfa14d420d8e0aa72703bc2894b798e6a119c5bc50f58e6a43d29c8c189030a46f29c7c25b04414e367948d4ca71736246c183211a694e2639a8a92a70f367c6f983e31bc94e169bc92d49df70eb43468efb270a2fb277dc68d1df62c849c2c7bb27053bee34a87410d7e3bec0b78179270a1eec2c18cc4a70b1cd43d05383879e1ee277dc68d1df61eec3dc81d91afd3bee1d785f90bf61cd435f8a5d14c22eb46708cdb0f421f14672863f1df64e043bb937d1e52322c08d8d3b035e0f8c67b82931a714e066be81ab035e352c688937f820e465e04891bc9df7465c0e085fb19c217e466d8ce50c7e2eb46ce937d024a3bec69a537d8bf217ec9bdc083010219b29bcc07d01e203ac48051978d2a1d042c18cc50b22322a781c07d03ed3bee08d8c8a9de303d428c4ee18eba1ea2766c761232d0d5e02683571d991fa63f485649d8b0d1c4cec6bb22810d5e1ab875b009e3b941a98ef106ae014477e8f2b1d8a3b847808ec30eb21dbc77d8347133a3c0a770cf2b1d8a013c77283531de20d5c770853926f23bea770c04f1dca26441908ee10eb20d1a9bcc35700a23b0c77e4d2f87ea106a4cecee1064218144ce4357809e3b940288efd1a5e4de42a8845b00aa0d5c1a9877f0c5e3b029bcc04f1dca0d4c3c0537784a6098431c5375862609f41c54b4389e213ac5a1537382ca04929b8c0ed01ea12c28bec0f322f94dbe07584b2a6db03c453a536b8a4615ea9b4c6b10f8a4d829b3c031044148fe3ab923ea6cb1b6432d8714a5671ac41d592b2904b200441253638d620eac8fb5319952e4c6454853618eae1e829afc16f269315ec45e891d1eb94d068a187ac952f2a542d99341152d1c7e9a48a8e8e3b1c7c341871c91f717dc47d427f8e8a09fa9aec7db25794d6e7ff902707ae40329acc90d119e1bd213fc52b0a5a062c1c8827d04fe00da9abc46f097d4c6698c8a9726ab1d5c9a9c3ad26a31afc3d4534f8eae0eb49a6c6bd0f514d2e3ab9138a6932a442c28a8aa68f2a3c99fd33f151545b62fd916ca68b2a5c2cd8a8aa687100c3055341951e163c54548cd8db60f3c466533f8b1e16145488a97152b1d5c54a533da36219ec1be5333822614ba54ac7c715271afc3d0474995264ccc54b86b70e922a543d052878d8e0edc9434a95952a1f1c548533b8cae1e0a99ac4271eba246c44684be952b4cd435f8a94a2b317342884a958e922a5454c87bb0f460ebc8ac5339879e353a998c3cf23054cbe45183e6a65b1e4c9534a95952a2a4e549875115152a5654a9159a65e2a1254ad333152e1adc99687492662246c46783af043e456430c87c50c7a2a5499bc6c70d4e13c437a5331a6662a5c390874926621e8c1d58a87076e1ec299aca9726671d3454553318f8a47ac54a532f8eaa2a2a996ca8b15121d343aa8a97150a1af43a483af0f5147be27d91eea63b0b8c98e5323a646246a995d3190b52165c5aa85b316a54ca610f86bb0545232646488e6a64f0aac153821704ea00da992c63f0c154c8e46786f6a6430db48c1531f8e9e0e743cd531d84160a8a98dc1650aed4c662cd9318a32f1aec8cb53198b462a2a98bd1b70de94c566498cdca62719ac0348086a623146432d843ca55b4ab420b530f82124be2986c2bb044d4c2e1908210a61311ec37592ce900b221440253078dca0b62982d2f30fb14c0e29c930181f6048297fc6830d2212c225bc63b0cd912be25b8689095d143e06f850f09e94bf6189827d071d4bee22183f1023e4b3420552f982c2049a97bc2d5259d4bd63118228a2d7106c20b86b922d54bce40981308c2318442538418a5db)) (q (ReplayFast.packedGroup 6 0x223e9ec888f1b714fde1929262a7eb05540a68d48a7e747b4406811e9a0b35c40ca8d04a7cf1a5c3a185f90bfe1cd415382a310964f9a9f8c0d727df022c05153eba7d637a49f6c3e11bad4fae1ef83e31bb14a062fc85ff25014b4e04192d2a7d303840698d26a5934b241a053e786820882964c35d02b3056496453e583960b8218ed3e51a7a0c7469b53e5863e0c846d453e3a3da215c1b553e181d607da9efc08104363ca29eecd891b160f746c340ff8d7e1cd407f87a8a7b737fc2ec8e00a7b309241218da2a7af010401f8daca7ab114c2278e1aa7a707ec91a53d1a7a206a40cb8d32a7a334f40c98d70a79f058c7f353cd8bf217f420e53cb81ae037c686529590124a529e4c02b024d378e6f18d05034e34f26f1c1a91bc5008e011806b01614f1e19b938ea78b013c0258d1ca787023c0654de3835a33da52ac6f314a936fe6df8de3047e37426dfc24d048636fa6e7c45b1b9d4f068f6882d03e14efe40c8132a77b364c0c98d74a7771c4486f53b99a8615046984407832603f420353b78bde1e829dac1bf03760d729d9c1611e51461e09991870ac94ec692c8d9aa75f041c09553ad832a035c04593ab81461fc63f881f081ff03fc3e39388a753117c77d538f8bf217fc9c753a7805602c29d2c4d108714e8e3028d92a7430d1c944539f828e04ca43dc87b10314e76028804d1ac14e6e2c68aa0a73302c40158128a70b14ec6a453818e8217ec2fe8559099a10e2437d37f10de366a9bfc5d70baa38ba9bcc5f90bfe097411053239c4214e471d52659b2614e46cd506b85f21c6a77dc5f90bfa106a708c5f90bf6437c832938699ab33546c248c191821f926e7c5fb0bfa153421d4cd58c46365a5d7c0ef0e35295615a82ec94a3249c49480869493248c4928086946f38ec71a85d91b3d26fe31f8e3e81ff1cd435f87a10f8a03fa4c4c743131121be2e98d98909701149bf47e183ee02040ad81758e8617ec2ff835d06be0f2c11c410380e601d40fb40ff8e6a1afc3d080ff075a0ebc34a86970f76040c0248047008601cc03a82a5096a07dc171804900f217ec2fc80770cda010c023839302ea364c6c18cfd093a27ac3028d9c82eb07ac2eb895d1256254449383b702e9040e08180fe8be7058c79441718bf217ec4258af882071afc1d783ad0e6a1e843dd8171020514ce0338869082105d636391df1236245c467912d0df219d43518abf05fe0df2081c1030bf217ec0ba81eb0baa175c29985f30fc21ddc3ba8def1c5e0f8c23390651bc11f8634a85f90bfa38e4718877908ca37c420d89be8be717e42fd863d0be61f842c2884b95ee18fc57a45f38be63be23f0c5f90bf62c4431f8b0e8be717ec9c885c300e2015c02c806d129e15dc6e7453392a62be42c28a37162505d63c585f30bf217ec0ba87790eea49646c48d9d1a6a1f846c383d710964c543b191d71232245c896886f175e16742998a4d20d62b0a437caf917ae4e045cb484ba4b234d42fc85fd0de63664232841b1b2614ec4258af5172621bc14c938a909717ec31f860515ee360c14c886e8fc30a4c146886f271629320bac3931b36174c6cc8a490b1616745288175076e26cc51b8bce82eb1b1c6cc8d9b07261d0c2fc85fd0e6a477c3f0891b06ca233c3c1863d26fa119c0ba86f51e52106c14c86a31a6a364c4258d8294a317ec98a8bd7172e31f48fc83b71df2245c0b7912d248d29266cd85fb0e6a29246ce878306ca29445619315076e1b343f04a518bf217ec36387e1076e2b0431f8abe8fc31f848ef4a4d8bf217ec5568aab0c7e2aa2524c5f90bf61ddc9be84671e5219b469a825d0a6e28e69c58aa08207040c4af8afd0b0a2c5c51bd3911df126fe14984b525bd040e0f5859d1286040a4ddc45f01de12a428d49438bf217ec6488c990c7e3252081c59d0d1a1a5c2fc85fb020605d43ba82931b36361c2e98d9908ce03bc336851904ae13546c28d1905b60ad45ad47fb922e44b41bf417787761fec3c341039b3a06640d58d3f1afa352c036812481ff0eb41d786bf1df64e243e2810301fd05c65268176820717e42fd807900ee010c3368a5081ff03fc1c985f90bf629240b8817702063844171894316362c6455e8b1d0ec61b341db86a3264646c24a1c73510de1e0c9be8f2907e706ac0d78cf6820705d408141778e6a4de41f941759b3a33f49be81a3036a35ac0928d3482e303fc52483930526384408189431b0e36241eb8cd502ea05c40bb8d6a92871cd407583f394aa07dc106d37d0f0505de0ec8d8e82e31a543a0816f0b0605c20bac68d0e860ecc1db83b907ae2cf46c391d302e7070c1ae41718bf605c45f38b77137626fc5f48be10d9a49948eb875306d20d9c351817302ee246c41788cf0c16183437a86f708960fc410641718f1617cc2fd817902ea05c46608a3714722e8465f86c70d460bfc3a9836906ce1d8c8eb891b123220bc4678dc30c16183437a86f707e6112c106c20d01c21f3a081c78b0be617e42fd8b1b16322a9c4a18945157a2c743b186cd05fe1d4c1db86a32362246c48c8917123e20bc4678dc3225a1f7c305860d0dea1bdc1f9924706fa0fa42258245041a0384081826d06d21f3a708c5f91be24df479493851c222c629cac25725114e166f8937d0f1617cc2fd8f291c222bcc58d8aa7157a2c743a887630d9a) (q (ReplayFast.packedGroup 6 0x18e220806307ea085430884cf1aba356c6c8862a9f2703a406544c980c611041fa82150c22133c6ae8d5b099218ae138869e80c711041fa82150c22133c6ae8d5b00c63984077809328f5018e22083f5042a1844267862b1eee4a647c7804900c235746ad808b1b221a7ca30848f0346018c0528f0b0fde280c76490451f0718bc7c981fb1f053b2625c84d101723b22723c26122ad364610a83f50882128426494471c8e364432a80f301d214447c08ec90ba24eaa315c62b1e163e5ca304f9f813e027434f4f9788820fd410a8d5b1aba4a647cb8fad08aa3ebc30884cf020e016402484a11f3d3e0e1fa92991f1e11046ae8d5b1a5e3e0c30981af261e3e027cbc10707ea01640248165082e34bc95681290942129c2a587610c321d1c2678309297e1a7a315c62b1f5e11547d683f5288a0852315cf97042a0fd402c8049088235746ad84cf0c5618447cfc69f013a483a7cbc21509425182315c44107ea08542678f971cc201246ae8d5b0062518424780630942129c34f44cf8c56133c21c4063836a01640318061255e20343fa80a89f2f0854048865981de51ea10ad46107ea11047d584511f5a114c7d7928f1aba356c10a94c91e1508562208d2f22d63eac2288fad08a63ebc02c82151f02199ca3942159f5611447d6854d088234bc30084531f5e11447d692991f1e01943bd8d9528323e7c310862f0caa19641908f9303f60854418883b04520ab41f182fb1f2d53260b2944aa98b1dd47d8516b88823eac6ae8d5b25a24bc4a62916aa98f0c2401b54c588a215347d654c3a9322c3294cc3f529863eac22992991f5d530e1fa92991f5e1154a60d4451f594abe0da92af023e3ddc07c94bf813a00da9d5c1af0112018c03093aaa97b1354a5dc0e90a2552e636e847b0d661a7aa5bc2e70ded52d63ab906ca4df116421c42dfa4e6040493742d785be1a4c16b42bf8d960afaa59c65725713b8635b8ee0a963247c8ef54af8d8212b28add15b09654c963519324a26f47ac89b85daa95b05840938fe70216160aa55c73906b90dfe1cd837ea93352642c2858b0b122beaa54cb0d18ee529e2d48cc2a94b1a9498f4275815a09d405054a3a9422bcc2d28ad0a94316ac2d48c08a93f1b6431948a5884e18fc452549d8382160a9fdc0fb27f55266a4c949b963e163c57954998b2e164464452a9828a4aa2a4bd1ed115e15a28b5d12107ea45aa429c36b25e6214aa4ac311022952460449490a92717bc0fb4f0381023c0aa48c0cf0149523e35c8618a91b0a2434f4017802e084aa45c1fb044d4ac695880b0a913010422591eca90f12e49395485804a00740b28465010d520e22d8086a9030234a1b54798076037c0a39478a8ff1dcc08447f18fe20292a3ec45909a210da2b3c567023d51ee25480b0a8f301349825477832607c2a3ac45b02d215342f08576a8c74b043ff9272a557518c08e411382264aaaa39c46928d10aae40c813085430a8434582aaa8e314fc099546fa5ca10b2a36c0332531408e18b812090f749bca08440f8a720fc4811887b081d51ae2168885103a04caa34c16909ad159e40888b30acd519e0cd9458a8cb118c20d499d933a0882a31d2f3100d474618291d0a8c30fd422b8416a8bf12a4289545d88c215daa2dc0db09320292a2cc08b0149224e0a388930265506e1318086a7f70514a0d93faa8af022406780b89a9f1efc6a7545588b610daa29c08f01c602c2a28cc2f10ee12740d7840b00220292a27c107283d4b0602892c0a89b00740128086a07b40f4093544b8212049a94acc2f2529512624e80a4a88f0fdc20c544588ca13342a68436a88704a481ed03d02110ce602883f122290cbe094832f06721d1aa20c33521a14bae0a692ea812b0cd479a40938126025434f543f88ca50f60af854f0aed50ee30a8418a533118c94c5439857602daa1bc4bd017150d615a80b6a86700bc20b53f3807a4fcaa18c03d02a211449f9542f957e2aa41ce8b26a56b0fc4311842aa0d71ad483544d7808603ac04344cb8996135c34f4e41872a0ed43c34e05875e4ad260ece411c0a30742cd859f180d39067208e0491ab2354168942f0b521694567542f85a22bc42d58c0685a3165c2c7859315950b1616282d10d3d4bee07e819f0a764beaa16c0fd0642047271bc45d0c5e38da4c0c5d5035614dc0f889810ac950ae02784490c461f94115c843045550a603f807d083600d41105427807e052c0268455249550960a38101112604c2a11c0fd033e054429b9219823e48642b25421887a10fc03f802f0195507e0b28126a83b136c21b514f80fe453a10ac23d03f60852a0dd251023d506603f929e800b22048f680050851505e28c85130d6612d204cc099058a032a8c4c1f12312047aa0ac45709b644828abc0f522ad504e1648239005a032aa08c08d016d503e19c85f28927124c72681971cad341668281ad032e33eaa06c2a3055203b4058540b8a8235926ecc3db07aa3762a04d173058e0d72977c0d725dd4fb61ef93eca4ff0db42f95197872a2aca6f4c0972379180e3018b189b4f034493f4d3b8046465a18ec31d1b4e37a41928d3aa80f034469354058de63662a01c36d271d50060ac8d52a7ff34d40a88d9aa7fb05149fdc0fb02614fe63a18363134a04f474353d98e8607240e18362a7ab4f5470f844b1c61) (ReplayFast.packedGroup 6 0x278e3e087c713c5542636486f6a9d717dca7554a1821204aa44fc30f2941214644f8850aa0f09ec13b8036a9b31d4435394d91eb147663ad91d8aa0b05e4a7f5503879648caa80c3cb234d53fe1da8269070105b609d816ca9fb480c47d54fb8446189aa7cc5250e8d53de1e594c8a9eb19fc1c044858dd6121434f54f381220642a78c41b095d53be1e58360a03f0f741f1901ea9db044c0c848c991921bd2a75c7671b8546468c788cf057a1bdc11191908faf20e43eb54778c7a3b32184c30928ed53a63708634a9cf118420b547784e251daa72c6890d3a0aa2a6bc3f929c5499e13794d70d8209bc2fc9175043e499aa6bc5f90d7645d4a6b94e2a3a3011c02182a0a38345d476691d107f24702a71d1751d9a470623184168ec31d848e054e187825372a6fc273060e0ea41c754dd87523ceaa6dc4770af5479636491e4a17b09cc8dd508d812602c2804d0bd211a0f8480454d991921bdaa6bc3f70d3d5346341869109593f06a6881ab1f81535636586f6a9a7195c31a438d84f20f141c65127877e449a7e0d4d1033e3f02483c907035606bc72c54d19e26066479054cf80b210cc01b54cd84aa08e2a65c4e1095d532611b9306a98f027c04884b2a98b0ffc29754c184660b5aa5fc4af096601248e354b78f1a148447a54b199a6278e2c88b34915b1b6438c88ad13c5528613b82330411447e4228905229244743a586a9223e0e04395948f8cf646c2a40c6a90e961832a16c6cb285951ee11a8208a8f311fc8da5477842e08228fdc6e5257208dc31e91faa8e71b7c13782f30d6a0b641a382a2a41f241433d920ea26709cc899545184de1ad434f544588ba10da8f9c2e723e550fe368863f285950ee36a82e710e6477a8a1d143236128ce2868a32a86f4c7c8fe9210a62719a49894003809a000a30cc5dd0c3146260a69188930305544c0456782a2159a19cc4430671214e0a48852a857090ca15432f82c60cba9f3c68527cd497e35e925e9d830164760521b872a486a730c4551cc150b635294b691270404449440f888e103aa0cc10128f1504e06b9450a7ef0234a1a5335828e51da976c14725d91c9e36993348cef19dc39349018d0a2402002c14b0009129e22f84a6a7e3053ca1653c381aa52029dfc0d5286d4ad622792b4a3a317e48e84ed582963b529d5c5a329414cbe11e93f69a77010c69d531981ce504a94dc0cf25354b8e22392e2a607052c98152f584864bd2985c24726153dde22e8f769d9309747644275890209d2988c5dd287d4c3e231943aa4c708f493152e9832a4fc295dc16325d14abe1b692ba91f71b3c47d529388b24a4a93ac0d524e949c6070927091e71d8c4794505828a1412399c7630e650b1e12982c6825b05840964a87a6322a1a956c7c729694a7e0b08fe686af012c1ab4d2f88ae34ba94ec0e3278545d63b09174a243115c89042f58d0e0bd2822c45720894a6637580c905c149f61ca82e72435455e18594c68d431a8464386a319061a94644910122ae1eec6455267a59e129415251578d42321c3528c891c0a2e443518c831dc20eb45e882ff072619bc33a83b722ad48660a89218a4370ed49978e40a3ab0bcc8ea520fa2920df2350c6a11916486c2e3920ea4371a844668c8aa3ef0ebc8fb520fa93231da7d7c3c31a9d1a8657986a1074a0e846448e0517211a86579866f0cea486c5e8927d25321cac17f920f172231dc23f9267076e19d433792990e5646c448b912d070205bc3508a1314223ebc5aa86df12294a661db866f0d4219d41be916b10c21d8c8c78c85069a14041118b55057a3ebc1718c890f8a183a93ed21b17a20edc60486ab190649f45c882ff22d61d8c642928f8cc6185c36c94610c6549f660486ad24cf3814644521ba436302435693551911486e9aa8a131422526463b847f0316160c1e0827ea41f0edc0bc8865070145ae337867525093ebe36a83b904d20e647d7872b22af0df4891d20529613ebe1cc83b90daa09a43d78905108a320c8d88917225a39041be8b910e4a1e6c3528c871f57198c7664fa984be486a00ac16300293e9e20b948f08353e5e22880e10fb13e3e22c84cd08790056a07944a800b15040808132800700540028003277d3e0e042807f05f5084e026814b0ca5026e121860503f6084a04cc0e70196026404d4f778c5e10e2785c46324f93b2630a82209d8703f40a8819f24cd398612781570ca5364635a87188017010443c86530016102a6aed12309e900060008003030118ae07981f6842b30bca48406380c63e9c2278faf089a085230cc4cd0a9a4c42309c029083518460b29485024d152e0148416899f1a0c34982a289930fdc20b44a7809203bc254808700521062250d499161a2bc42cd8b1480c7018c7d484491f5e111c10ad4c51f59081e0798a7480c711046ae8d5b07ea4a6410a8063082e34bc25084a709923ddc7cb8f0b0a6e3eb42a582071d861862103c3f500b2012426786130d3e1d1c08982068a9734bc39b854b253e1862264c21507ea018c2648f0b0a6e5302264c44100c208541fa841709523984045848f034602943f78a031d92411494c8f8f1aba356c2648fad08aa3e0c7d744c982ca512c697876124b1018e10a92990882018c7d784551f5a51842538fb11a5e1dac30c4063842a0fd422084c900c6398407784a92539))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec31a83fb28890c4e17f9211073a1d3cad8427d862609f41c8519f8d9e467ab12c76526811d861d494df060e1d849e79082a9f3024401b4e718f2a53e2432c72f0e520eec4328e70ab6f0edc907d16b2b6e483c3cd55d7abae2b1c1d28bf6a1c71d6c0238045068500563ad80149eaf3d5c29d90e2a7a7013c9e947c38f8623b2b11c72f0af55886a4c8c7e918f0e940f588c6ac3f2bc42d18c76ab47117421c46d18da218928eac6b523a908463c795a283fb09140fe8210ac3b1acc284961b88fe12b2668c5b319a15866856860520a5585e2cb8afcac2b0e641db9142ac27163c2d48afeac23526463b960f8b461282b06c5b311a9582e2ce859915b158261d28acaac0f4ae45b1560587724832b01c3b724f146968d291dea4f3477c3d8867b24f154dea9b8546aa3b09a4a8e560181be4f0288fc3b7223d57fe36391deabf718fc47d55f39f0603d428a55db8c7e576aa0dc90d119e50b298bc7ab13c523064608650a493116c21d4bf385ce47925f3c6c7262e47aa5ead24925512f0e233941a95832f545608be717e657cc9568bc2a8770ee4a1d4ac197aa16745604bf3abf62fcaafec7bf267157ee5ea85a9158157e63e287a0abef1f7cafac2e707d557ce2d38ac0805b00b40188190a7a708f49e952d9902e20fc96c55f1811202daaf7c4610092014c0738fa8abdb42e47a58539215957ae1ed90ccabd3203409048c7918e2112af3ce75036a3c8a926c3a12499455613c91548fcf1f9c97455e5919e2182af0c6b32bc156fe07d93f2aa5b113ca9651658f2a4592242c79509094fde06993f6a4bb1d94adf4225844a4972314c7630c5113f635984fca39f1e448e755438d2e550a7acc7511eb151ee187947aabc717b49b65305809e4c12af0c5090e352e165c2858d0b4e2a925c2cb850b222a72aefc59d09411ade65185911611187e35b861eabbb1b2427586f4abb71b1437a5291811a4a42aecc26906f9479635391e4abaf0e5c1cc8b34abab0bcc6c855d3872e0e5455055d1872a0ca2ae7c397072a2a92ae6c397072a2aba909d12d116e484a9f2c1cd27c938b635a8e2cab9713ac37c55c989e21a9c37c55c78d8e1bd2ae2c7950bf61b948b2535789c64d5a9a1c719095a18f49a1552382f22c7a8c3c14b230d13b627684be893f1bd4a91849e86ff05e41bf5213a42615eaae1c5f50d5657063c786d504d22372ad8d5b110bd2ffe27584f117fd2e062788b80ab6b1e44ada51f78d7e47da431c6eb23a519e6902891f10c622f429191b10cf215eaadfc6d3236156f636a95bc85230a04148869eab7b1b4c5a855bb8a121c72adcc421097d1ae635c91c7006e105425655b7a2d6450aadac6eb239d56ce08d839b065556c64278328a4bb1acc024804309fa4972ad7c68325a212d422f8518ab5b046c7b255ab8d8e1b4c62b55a980aa014c0f155a78e8a160aad2c4670a25568e13488dea65309bc99445178a2e46e2ad0c6c72371567e17f832ca50b0eec36a82692509237e36b846f11bd547623b951c90a32144195559d8d260a9aacdc6b50549566620a8400a67b44748a4933c8c531b34314531984a64c62ac9d593170d4a5e1879296ab2b561caca8abcab2f0edc895559587322c7aac9cba909ca2e2aac8cad108122c62ac7c801016d563602380450689562e1dc924eab130f2c5b65473879651caac3c3a5072e2faaac2c0eb25a9559eab38b76aacb55945d583a1163d560e0c592448e631e2c39855078f1e44b4a834be18b222f82ac0c5911981505e77c94170b0532762c88c9caaff16a467355738daa55caabed5672af70e9455e55798796460aabbc7950dbe4592abac73905fa1ea41c9837c8cfb217c33e47318cee1cc46e192050cfb246499e46778cfa19daab6d56d17da0ee459e55738da62d32ab8c395175555be87690e50a723d6a053c089019e029aa28c6df28a1529ea4c94a7094155b61db83b516dd063e0c7818d23791d7e3af906caacf0e54ab3556b82f22422ab4c78716d9559e1cb8aa6918f231c1f45565874a0e8c553556384e60e42a83c72d11e9505e295852d2a0e1a7a92ec0790092010c039941724b913f627e847b0961558622f841eaabf173454f555d875a44ca955c0fb028a4aaa00ac33f002a0d12aadcf9f29d955660d98e64aaaf0f3c8d350c78b322b3a1e3c3c7218d55563708632a39f1afc07f91cea9ab0b9ca6a555388c2107aaa8c2e70d961be230fc049008e187aaa7c1ff0549553623f84b2aa9709cca9255498b4a16a456d55478bee1b3c23b88dc827f04fc2948114aa8b0f2c82346558caa4ae219ec28f0679550e18683c12376061c4d281832379550622a9496aa7f0f2c8fd553d8ab654c2a9dc6e30c65455e8ab8746a75b05549d655398a3e53aa396c67d0e5a0df2a9bc12f2a6b088c1b1552f8c7a54baa99c159264154c63ad836d0f0554be1b28782aa5b1814206552b8e6e1e0a4f1c5b313c554a639b858293c7278c3e095278b1e16a458b5525831646eaa91c63d08064502a90c16f2375547e06a873f89ea1cfc448551d8dae2372a8dc05700b218eaa8cc69d0549545e30d89769083089c4208818aa2b16b458355138b1e16a4589551183fe0d7aa87c1ff0471186e35d861aaa1b16942d48ab2983f307c0f847f18116035c0ca87f0aa171ae430d49e38f821f1c4f185b319a5) (ReplayFast.packedGroup 6 0x1f2c0b98bb7065654c41b68743051a0d0c4558105283d22ae3a185fb0bfe0d7416392888fd34e8c6c1432baa620db439a87430bf617fc1a0833f0656096414782f32ca208e4082966086571a343428719040e4f720b9c63d0d2e1a1418b832b02e60d949c782a314fe0314171954317ee486c1798b7282e70c5c39a878302e64a0492c831c82e729fc54180c50d1a1a5c3a186850e3211949ee816902e603cc043960f2a862dcc5fb83b5072a37dc8b9964c8a071a5c3a18685054a11ac17982f706be5964279c13d2cbd11ae34b8685054a0bcc17b8ef686570c5c53f954307610b6e36286c918c1031666885f90bf622c44df85d1018a4df486f877b0eee0db4a01844108ce117423193d705b636ec71d8e351c5638840288f291a9a054429c9221173622ac457820f10ee47b427992e285b7031445885f90bf6437c231836d0eee1dec9be85f9192238ec710853927190316458837128060db41b789bf0ba20d946688735018a140c3be87c713c61a8c34686970d0a17ec4a18c9b144228945cd8a23192a287c6dc8e3907461d2c95e86c5041e2434485882f2406233c427860b287e1bd437b8403089a2d6c27082e305d60a9419586270c4a088c21082db08d6038c043432b8e561d9c19581510fd1140e3bc94811c7d03161b7868d0d2a1d0c39d85f90bf61cd45368a6f19d632444f18e3f1c4615cc2b68a051d8232d47158623084e374c62e8ef70a06031426f49bf937e28de07f87cc937f22c42fc85fb137e437c3bd93ed08ce28dc45885fb0bf226fca0190df08c64f5c22e844106da4fb43bd863d19a2336c52f8ce1175a1a8c3628e3b1b7638ac10780ff19ce4af448688cf0dee0bac70a92d51b3d38560aa83db292e38542a083511acd26fe66885f90bf6588466d89bf19c158864588e3f1c4617e4a4080ff19da166c4a15481a80636ec30293971c4128de96a8a3691631d0c39a96532c4203fc45853ed8bf217ec03f807d0cd94fae2fc85fd28c922c63e6966719a2594c9f5966911621b143e685f92ca64fac66889e31922278c352863d0d2a1a5c342874b27da21f4a40860b0416100c15183932c06243446786f509c212b424b8c12a7db242c42283dd27da179c6c456698f9a17ec4f18c9491631f34458966793c6326a458c6c51bae17ec2fc87751bc218f434b86850d4a1bdc47488e710fa468c3ed966708ce19b412e82a30726580c3908625088e22c2b33c63d0d8a1a9437b88e70fb623a443e8dd70eea37846ef84511163055c2e885f90c7a278c95e856b116221641b5824729023242ad1c5fb0bfa568a9f5c5fb0bf2594c668868d0d2a1a1439a826120ca4fac233845d08c611a426f878101fe1f3425689e31826326c64a8c4309ca3894213859318ea16b46405665838a0d6a0b9c743039205cab31c6f31bc9594e39a80ff2ca61dfab30c35b2cb6597e0ed8e86acbb1dfc3c1856d0f99596e3a18678acb31d0c2fd85ff047219e29f5c0e727d60beab28c6970e861a142fd85ff2ca14fae3a182cd05920d6a9eed3eb27b9595e77b82dd8d1a1a5c1e5817503860b72b2ac7432c9d50166ce94051b0d594e3c185df0f9937ce7038df307be367ab10d6210f020d6c1af8469038a3842b28d4092511593e1ad964d838a0d7ab25c5ed14e9334607f8cf31666168c2cb8cd119c9592634a85f90d0a17f422f9647896610723f3cd931a1235d406b814d0fcd591607f83b0ac870db434b8685271e0a8a6f4c10d1bd14186346869720c23bdab10c5f90bf61cd412b87812c2311a4336560f8d1a1a5c11782daabbf119428c4e6f9cde3f340d18e809cdf06640d78e6ea3c7478c79981af1cbd478e0d591e2a963156421094a6a447119491154a7a3f246fc31451f1ac1e5264250859d18fd478e0da8e80a22716145904feda962326a79fc3c10b86557479f85b72bbe0f042e1955d294e3cfe1e085c32aba16dcb1083c10b8655742db96109d170ee417390a49beb00d411a843893a31dcc81c49cd808a010c0238f3f1d16069c7f649c58782557418685c30f2e478c6fa82551dee007c11c8273138a1b0446a49c580e6010c02382a505f6196c36c80690c661db63b6916293831aec32b8fee9373175c2ea9112936b4a5c3a349b38cd219ac04349af80e201b42bb49ad8dba0164029847b23e118de2378726896f12dc4e0806d00e215dc4d985c30b0a26e225bc5dd0bbe590c4d79645137216b44da89b3096e27442d4892c896f26cc02c8057005201bc038875720da44043d089ad082e271434186b10812273425b84e50c6e440c2138ac0ac8b26cc2c8892cac87177c2d789b91366163c2c689d1296a26b2908c6e5046e48448e756418cb618ca1d3c3a72c0547be36091eeac7f0c3c3a3563d81621ad4049563b87c20f6c870548380b2520ab1cd25504f21b9411b9233039e0b82b1bc6d50921495e35f83ad04e6495c3d4563584460d82a47c38706b944ae1cf912a8cf30d6c0e8835e870b148c33c9213070a245ca4754db8a46536ab19d1d7237e23cab18c459087558be3de88eca33f1d9c8cf562d8166131a8abc75b0f2a1a542459156ac57147c3b28730a9eb0edc3b28523072e05e42bd867929e958a672095e529a94a0e1db8491892258a43929282ac5346c43908490ac4f482c11c56038d4a1e6aad8c8bd123a22fc9029602a423)) (q (ReplayFast.packedGroup 6 0x352a38bd2651a69190619a85f289e738fc71086051b75129e3f48d9c830f060c0c391bc87db35342038d7e85bb07641c740c58bf217ec23393ba8157031405587c5271105ce96a87e08207342424d8e1a81570fb454182dd01560314346868502e61ddc08180ed175d05ce1f680ab06da2edc1b8836f28060b740b980c50d1a17e434286411a96498470182930e321c5c25387791c3e13cc71c464187da02ac1b68bb706e20dbc54182dd02e60314346868510961904a20829300561c6442a80ef2899215603f85070161190634b87431c060e3c1ca8bf687db02ac93f83ed05ba02ac06285f90bfa0dbc1b884a710aa0a4ca32864090ab1a3434287190eee1c6a1f6c2dd008602ac0b980c50d1a1a141f68d4b1c3e190414987170e321de43e580ef1c7214e45128c8b1356141c4584641815605cc70183a3074a0db455843ed85ba010caa183ed01560db41d843ed85ba031432080ed05e60fb2320d6430155140e34b8685054513ce29c8c9a88d74c8c6a643ed81560db40b980c50d1a1a543a086850bf61dec081871100aa014c02c89a914ee26144ea84df0ab239045038a3529fa218216ec2dd01560db4342869728063b5a1adc68500d2190216ed543037729fc468895c82070dc43bb9312817f06ec1b140ab8d2e1a140558103054a02fc08180ab27ba0b7402189890e8617fc2fe8735109602441a1803707620434a4742dd817e040c9ee839305ba0312195c9e319010b7634686950e8217e4342858305ba332c6698b170d521d2c42285ab0b4624346118cc5105e14249a142dd9fda549cb0b416d84ae08e2081c0ab02e6031445581030e6a1d0c19f8f2b063a2ac45db83a502d9040e05580c50e860a4c235835b07821d0c06280ab0a06438c1d840bf818a17ec2ff80bf118e040a0b6ce030e1e381a081c0bf11561d0cb3240bf818a17ec2ff9655020602fc12b82dc82071d0c0b6835d02b6040c0fb807f00fa13ca0b6c3591e0605d205fc68d0d0a1c5c2f78718815703142fd85ff0e6a0cac3c1878126f219ac38780ab017e0cec0b6965505bb0b7411c40bf8e861cd41a0816127b902ae062873506561e0c33581750e6a0cac3c18047018a26244d987810e1e19ac334937907da02ac14c813d237a13cc05f80f689e72624b2a835920c102ae02387430e6a0d0408280aa86570fb40238989018a1a34342873509e61dfc38c87cb25020a3419544f3808e262434686850e6a19a4335877520d61c6c04389f911550fb60628495137e0fb224ac7350f061c343c043ed818a05cc24a873507da1dfc3898df0892b36741f6c7110e1a4e1a0b9c0c50bf61cd431e817307da1e0c3bf855b0f96125448584e10e26269c279885519c226fc6c48d8707ba211448787dd0bb526fe023846513121d0c0798169010e0944b274855818a1cd431e87830efe1f2c38984f3008e262432189bf062e0cac19d8299040e36246c38d3519fa053c06c836b10aa06d494a49bf88ca1d0c2fc834706b60d7c4a181c519a913ce31e8735018a1dfc38985f9137e0d1c3a1835f06b60794023898927ba0a64b2d84f2937f18f439a878308ca03143bf87cb043650f40ba49a7934e18f41f687350f0603143bf890b0f96081a4d3c0c50e6a18f41f6877f12161c4c24a8783272e384c3f483e31b4a18146ee491189521062485c495018a1cd431e83ed0f06262434686850e3222ac0af890b1286269c9cb8910934f011c12c8c2c92231a34342863d018a1c6437785fb0bfe2444463c253118d2446709863d27aa22ac3a1835b038a24424a1c5fb0bfa154421d490b8c7a0fb439a87830d1a1a1406287191156125437785fb0bfe01e4042844108c2116c48582c7038a250c4888e12928717ec2ff82c7115626243a1873525020a341478341020a076c33c8e869223093c9eb87e902a6244402789431b6636bc06f86231181250e30281fb1c36386406f942a9223368c3028dc692171a34342863d018a1c643a185fb0bfe0d6c463c2f3047122c62cd859f1825125606287350c7a0fb424a877e8a0726243a182f305ee0a4c77b850306b502ae8de86850bfa4c9c055913487db1a141f694030d2e22c402182a49163244431e8685018a1a341f687170f9622c438c836502e6231c4d5850b1215231e34280c50d1a1c5c3e58743134a29841d988c712bd244631e8685018a1a341f687170f961c640b9850712174eacaa48afc916318f434280c50d1a0fb438b849582e617e43e58cdb0b3632421f6c2e306ca05cc062868506da12541f680690f9629742cd8a20892b1d0c2fc89a914de26941d183b3092a21121f6c36d018a0b8c1b285f905e60fb45d98b71243622c21f6c0c502e618f41b686410f961de438983650d521d2caa180c505e60b8c1f68bad17da486c5b743ed85c6242c5bf83a307d9242e171839907db1e6c48887df07da0ec49ed48b1aa862fc2320c68d0d0a1c545bc80f5135505ce31e80c50d1a1a1439a8a8314fe05cc38a8717134e1dfc5bc80f5245505ce062863d0bf233b42fd8cf10c86190453f8a830d1a1a143e58ce702e62edc1b69531065622c438c890b040e250c0f58b3492872edc3a1873506862a0453e8d871b1234d40a7836b10ae47b406c829919f9242e34686850c7a1c6467385f919da0cec1038b35272e07ac3f448b1818a18f45418a7f0e6a) (q (ReplayFast.packedGroup 6 0xd6e0138e1b106e0d6c07080d518c23774407cd211b8e1fde12982c91ded0d6e0138e1b018a02ec6f5814f007a1cd48f680511c320d6c22d845d0f050d6e01e80271c36031405d8deb029e47b40258d2100a238642fd85fd09b610e2062c44108a211144a18e1c804f02ec6f5814f022e00f43a18735017e03146ba80fd004e0c5c1a1811d068220346ee835b1a42012c06991ed07c6364c71080f30bde07dc0b4815b15010d6e05d81170e861cd40138343068237746f583e307ae2dfc6c94027818a35d407e80bb1bd6053c013811d101e216405f836a804f03146ba80bb1bd602fc0a78117007a1d043a1873b0bf217ec2ff85fd0e6a0c8418f8dad1bf2011c1a0822126f2009c1a382991bba021470f8dc71a12036402793ef0fe6194c9608baf1c324e9475f40c5818a364c079815d02e5031606280d103ae3482062c0bb1bd6053c01e85fb0bfe0f7c1ec83e31bf2382c6ee828d05260b1c6d68d091b8e0c840fd87f727a502fe2fc85fb0476093c1258e1f1bba1c44233866c81772edc0628ddd0176364c0d5814d017e457440483db07c2382c6fc838706b60a6407f8dad07620c5c471801302390d6e0628ddd0176364c06e81ab176e202461786970d0a3424051800d15060a9205dc0bb01e60d6a062c0bb01ea03140d58d9306b7059c0fb815d8bde3882062c0bb018a387c08b87430e6a0574684828f052636b46fc8345064a1a1414987350f520314526892906b505765db8c2f121e05746908a1f8112028a0aec90f02ba02fc5db81bd1b26053494a490f921e02fa0aec0bf02ba243e06b80cf1b2606f4690415d976e30bc051800d02ba1de4710415d862e4e3c6d680bb018a387c1248bf11c3a243c0a8853727e502fe05d8bb7185e35d405f8d0903361f9c6ee8a1f018a057470f4a1f976e35d405f8d09033603f405d8809023a05440a28e1d2622357a0aecbb7185e35d405f8d0903361f9c0ae8ddc8fcf03649f7415d82ba364c18b938f0c7a02ec0798d75017e34240cd8bb7185e1a5c342825f27de033c690805301fe0d6c17d92551dad0d6e389835a82bb35d405f8d09176e30bc97440bf9aea03f45f880bb176e20243f38d93277a053408e8317271e36b40ae80bf048a09246ee80c51c3d057605d85fb0bfa1104030815d0ef6387c5d7844919a2386440c8439100212e426892731a41057607780431c3a243c54084471c3e057470c826322bd1f9e05d80ef176e202496a85eb1d86387205fcd7501fa2edc4048d93277a053408e8317271e36b41928df9017e0a4c6ee40bf9b2605346ba803d01ba194c3ff80bf1a42504415a82b71b8e0d3c70540bf8086045c3a087430bfe17f4029808f006e077408a40bb976e457408b803d0e821d0c2ff85fd0176371c0278c6119aa377411f80bf1b2605341ed8e0b18ba0ad4690805319d61f9c021808f143e00da3f3cceb017e02ec6e38cd51bba08fc0278cb5007a1f9a675ccd51bba02ec6e3803d009e2edc8ae8c61047e02fc6c9814d07b6382c62e82b503aa348262ece1b18ba32d41764c5d98ba388205fc0bf02ce1a543a0868503ee12b4a4e8a9511a907160cf81b51aea4a9468440bf8176371c0e28bb722ba3184617874301d603946848d210112028c0cd80bf1ae9071605d8dc719aa377411f8bb722ba31840278cb5007a06fc6ba81c50392357c6908145231a4fda66accd51a4233ac6848089176e457405d8dc718c230bc0da80a299d70a4c1478dad0176371c5db915d265e37e266acbb722ba02ec6e38c611012014c6758dad19aa364c0a68ced0086023c8de80f9052637e419281a9023933b65db8cd51b2630bc684810325dd33ae0298bb7185e011c9c7828f06660c5c6848df903664a549f781451aea37a46af4cd581764f62630ce1b01c2036c6ee8d0905260a3c6fc932f1b5902ee65a8e1b04aa3bdc05d80e101aa37741648d20817702ec1a98d5f028a2fc401e91ed10324ff205dc2551dee0ab46308819100233546ee82c91a4257c405d8d09097212f41478e191b5a568c1248e1e99ab0d3c70585f9048a36b41a3833307a637e25dbc81518c22eda668cd5f0bf617f42208cb515021dec70f84491c3210ec665c53f0a092a0622087430e7617ec39a8e1d088e4e045404cb59c3611449ea877b1c39317637987771c3d2ede6e38bb718b9326e06f81f0976f2edc1a88e0b107a500c6d681fb261a07746904bb784862edc70f4c5d902a3172630c35318bb4ff46af4c2d809e090c3f14bf1809e01346e383531abd2ede3bb8e209767088c1b2965496e317e42fd8441175e2dc470f4baf8882243c2248943928638621a0c7430e6a0a341a0928096ff07247054b7184c21c3c3364a83a78e4e3c6a08317034e053408e4a819d82386253bc241044d29be1f18d9290e721cc8eb4a6181a2037468f4a5f80a6015c17047e98fd2015c3468697078a48a43f44a35a31a50423f4c7430fd1288e02285ff0bfa025c0838036943f076c08a4a079aae35943118d6093ab26a47124985930a365a4dfc9bf08aa114c71749bfa4d638e24d4ce310c4637324d3c167231526166c286231b39243e22784551c39242e2fd85fd087616fc21c48c7918e2bf459a859b1641231e46388d1aafe322a463c5a31163167464d48559df2307229cc6051b6e14e469b47e9830e49123f0cd7d080e) (ReplayFast.packedGroup 6 0x2dfe685803d16e2114c34a868d0166137c06a804b0bf217ec2479491272e2b9c57287f31c4e190c0a8865296e317e46978e248e7f000c059800900921a3434a85f90d0a17ec39a84210e7e2a049f593a909be38c49cb8ae715ca24d431f8ae90e2a1e0c3e5871925a623aa541c1452b7d200e421880294df17e42fd8a6e95034ea46cc4a6f8e224192488c0f10ffb1f2c0fb473f8842111400180090e7e1ff4270869508421a3405984df001203fc575891127d62b742cd8ae31313179c7114911a72e00223fec6950d1a02cc27084df1ad61ff449a884b272e34d46cd853715b91ff606a84e10d2a17e434285fd096633f420c80890936029423087f91b3622642e984f48e7f1d0434a816f0b06108434680b309c2137c570873f0b0a1a54210868d0166138426f8adc8e7f1d0434a816f0b06108434680b309c2137c39f8ae10b2603fc575473f888a03544c4400380121a543a080030ffa35ac44888371b3203542c193971b36174c2288911091e1cfc6cb84bd13112956354874b08451cfe06a85fb208a12e439f4911906e3664059868d0d2a17e42fe841908ae137c6cb80ff122122466b581a319f91ff600488910ff9293671f96631c6927e603681f6928717e46974911897a27e2448c0090bf6224482285c91b29224600480031222000c00480eb1122178453a4929a27e1412448c92901d64f34247894301aa11140e38a2303ee174427a88951122205c50193c3277e35ec6a8800d1da9288e0418efa93f327e4600859717f527e62ca85ab18a526266ae93c2925324a44a1c8371af2067c6a3816127c224f62f38e34925317ec25c9045097a24466bb81a5033e37ec6a18efb272e1cd423186410f0520de2fc85fd08be24423fed6491df5073e2f58206821b17e400485fd25a6106a081c055021a0312001c0092752070400493970166002434686950bf2000c69784de800736646cd8451020634d40a881cf01aa00243a085f90bf641146cb84bd0ffa031408685591aa615046248c4b27d6367432180028ffb040c3afcd35036a33f2081c1030011073e6cc8d9b01661a3434a805500b2243c6a984df1baa365a081c1071df6020c09340bf97fa165462740bb8ffa028a004c009039e177c71040099c3a00246a081591abe040c05d80bf01f22a043af40bb8a7e150405d475f8296073c2e88215826620744598568817f1d040048d4102b2040c5408d5f1c3a073c2e8869525f2049c0958d9301064e040138e190a8202fc6ba85830202066457f91870b1a163c56686b70bc61d7a05fce1d001235040ac8d5f0206049c0419381004e38642a081631bd602fc97c8d931502052c02681cf0ba2057441b8d21127a0344a4b41039c3a00246a081591abe052c0e785d10d2a1a1470d84ad1252364c06f8943020e057441b8d3b1a4207c46848103042a20a24a1c7411252073c2f886850d2a12b42c187c711a924a63428695095a073c0048d410e6a52b446a85e70f41243e3a0805500b21562471c0532335203e120836a839f238c0e780091a821a543a085fb0b06203c6c9890f1252175470e8e211b9e11943ba87791c32387c6f589431096015c4a786231b8d250e34a8685096a0f8c6ee871325bd24a60048d41039e1d0434a858311c601142ff85fd128e452a487c80f1b2600246a081cf0e821a542c1810711c61a1470d84ad0bae34ec0818ad091c7073c34a87410b0620dca4e8d92906f00246a081b1035e37e468480951312212a0e7ce21106e073c3dd949890af04148de48379c4220dc3e29499039d203e0048d41008a203a41bca371c41203e0b081c103ee072c0e6807f00fa01ac07580f120c24fe23f3c6850e6a19043d1462b83ba15621adc3171e55073e07f81cf29510d1e2d085a31841073e07f91f0838b0584315415d80a6288a05dce19004f17ec2fe9630801302ec6f581cf1bba29bc1ad83471a1203ac01380090d2a1a140ae84ad03890d6e1a38d0901d605ca1a3c0bb004e00240cd8d75034e364c3a193b4839f009c00481cf036a34220e7c0bb1bd6010c07683471766371c02b8253039e22ac41b815b1c36021c0ae92d2868f009c0048d9303520a4c6fc41cf839e02ec6f58117068236b41908027029e00f402b825311564f8c07680430e6a11045b889f9010d073e027804b101d009e05d8deb022e092c1238ddd068236b2004c0271c3602ec6f5814f0012357c07d83471a120d6c08e81cf01c222ac6ee435b817637ac190831f1b5a0a646fc43478012357c07d80271c3602ec6f5814f0bf2036c0e7811d062e0c849d08dac839f03ec0268e1b017637ac0a7803d0bf617f4403880d102647b422084451c3251c421d4009817637ac0a7835b10ae00246d6832106d503162ff85fd008653e2004c0271c3620dc01e80c5017637ac0a780091a42012c3f18c2f06b6203402a85ff0bfa011c0e78317023a03e400680fd006e35d404880a31a11073e05d8117068237740258deb029e00f42fc834726f2371c52a8e1e8013009c70d883706b620340628055017637ac0a7803d0bf2073c6ee80091b5a011c6f48d7501fa047418b831f068e4de46fc8dc71c3e0a646168d09185e1f9a004c35b101a009c70d8837018a02ec6f5814f007a0c8408e8009002648d20e7c0bb1bd6045c1a08dad27e2073c6ba483781aa037c69081c31b25)))) (q (q (ReplayFast.packedGroup 6 0x1d042fd8d511aaa355c6b08a0703f60fc497a8ac10b0605f441e483b8bf617f4937411d9312023c06684d501960ab41668053008646f407c87f714c20a3c02e805f1aca37446be8db910ae352c0c98b7f023a201c41d948a96ff352c1478db9064a0a4c701417d800601042fc85fb03f618143e9817d198d29862338a6e859b023c06682cd09aa032a517c3f108510b360478053008646f416680f9137f017409842cd93120b3415682930fee0a3c02f881b108626fc1ea8dab291637124dfcdc1291636a2420c8410261262606e8a6101be377c26a80dd01be377c00189bf0a6a3784232853b1a7205944c48a61019a010c047868d0d2e032c0f08ddb05b205741ec8dd6944706ac0cc8d39109635ba4dfc0dd14c226244df81e9144607846ed4a2387b237646eb93fb0c8234e24dfc0530086023c8de813d1ab126a63868518928703f48c44895888a47b2004c44923d9000e0049397000520de6df828f111d20d63f18c2f10170654a2c456b92860d4c9ce44a1832603f49f9400380124ea4001435b8bf217ec24a866c82bb1a3434b85fb0bfe095411c9169069e03d48924003801217e42fe868500061a54b234003800600243a18735106e0d6c06f80dd0d6e38bc6ef828f052636cc6ff81b127d605746a383450a6e0c94550415d906e03fc3fb86950e8217e42fd815d0b0634bc4ea8bf086b7000c004883726fe17e42fd835b137e288c9e6848f1df634bc0388a2f094238e47188e291a9614dc57b856b0386109c08184f51afa225440592ea8ad714dc90c942301f203146be44a1945e17e40048741144634bc77d93cd091e000c41b835b26fe079434a85fb0ad6160c4d4812f094217c43e38bf117f64c5c05591f90ec624649048b7f106a147c2a34bfb8f9605c241ac7cb10692fc65968af70b1e2c425bfd37f0e821a542c18b7f094317e434285fb0e6a1284afc860296ff4dfc0f285b716fd2ede57a9231164d2dfe2f887c716fd26a63a08003001220dc1ad8a23279a123c77d85f91a5e28bc2b5807100921d0c2ff85fd022a02b401b48ff95de2bdc2138adc8ad701c43a0937f03ca17e42fd8103018a15649ce80f901fe2dfc2b58e271c4a350c29b8af715ea190ca18456b81fe01c406293f5137e15ac2fc85fb0e6a05c4301877d0f8202ac3b2883516562c8c59686c70ea21a8c2c79615162206345604835884e20d431f8b2715ca163c2d78b0e906b2cc457485af2a2515ae34686970d0a17ec2ff86ef0e320a3c14982f30ad623fc41a80671132236c27c89a90ca12dfe2fc85fb15de10745828b03160218fc2f887cb2a2928be0048a231df601c42fc8d2f06b620dc00180491a7e28bc0cc81ab1a6528be5d793f50e8226fc9bf85f90bf6040c2ac939d01fe2edc5bf85a9196632dc5178643292d2ede5d781ab27712ece0d58d46975f06ac6a44b7f8bf217ec39a8c6f18da31ac31f877d0f9631c2511ca2316fe3ca2540c19915012dfe1ad953090af015442b4b718e6a1e0a540c1b11ae1288e51180089313037406b8d02928701440278dc8906b08ec77b888e8e7f307ca0846b781be501a2b5c03d007e34da169c7430bf617fc11c82d306b9070e71c940b1c5106f63fb93d8800700240e18003037a288c2f381f6883b584c35b41bd8bf217f403f81bc86b74fac00441058202461a001c003001217e42fe8d1928ca4ea46ce873f1b06092401f8d9908a610749cb8d9b020a361ca02894301c215ac41a82131aa60d4c6c2835b24c515ae0708895272e366c2e984f9091e126ca298cfc820b10746cc8053009217fc2fe856b01b633f40478037020a22ac20e80530bfa17fc0248d990ad6036c67e808f006e04146a993971b36174c3fb80e702ba1d0434b87430bf6097c8bf84571b2e26142ac8541195216f40f080ab1b1e0e443f2c3b7158115ae39f87f7083a36140278d9d1b32114c6c18249007e15ac3f288431b0a367412485f91a5e2614934456ba72e366c0a59400883b36746cc84531a6a15ac67e80db131210740a781511b1257bc6cd441d8e7e360c3fb8d85009e3674124803f009217e42fe87e3185e2a046b5841d28cd2a063fb8d8500a617fc2fe80971bd200dc6a980f9260926262b5873f115f1a5c34282a4883b123c20e456b9a6a15ac0a889888ad736642b580e11b0e1fdc02985fd0bfe012404780370e821d0c0ee81150ffb07541b1456b9b3a1cfc6c18249007e366422987fd23da22bc9cb8d3508a6366c2e985370ad51ff62fc80510ff926269cb8d9a92871cd4488c55b0f051cfe39f8735272e1e0a39fd3a9271e4f1c1998d8b272e366c69a8d9d0d1a1a5434293cd0a6e06dc2598171051e36420e1c0030386367a27bc26322fd070e0e58d2c837b106434a868501e64dba086c5ff0bfa014c04780370e821d0c0e181bd0229000e00485f90bfa000c27b9465272e262408644f78bf612e48228d97097a2a02001c00300121cfc27b85f90ffb34bc6cb44f780124ea42fc85fd00125194059868d0d2a17e434285fb09ee05844a184df1c522b9c572863f15d21c54488871889ef02cc34686951286137c71484f701d61a342fc86850bf6288c5738ae50c7e2ba43fe871489ef02cc4a18d43007a38a434a868d09be2dc406a804b0bf217f45bf841908c2389c0a884530bf217ec5738ae50c7e190c96985d109ed) (ReplayFast.packedGroup 6 0x159695c8a168a1f0eb416644f78112033c05d95f0885b1f1c9b0440f8eb60c1473842e58eba187a169c75b060a5632166c26f0d7e2122114c0cf125257c20e4c05700aa1d141b140178c0a005ca96417d81d205f20dec5d70a1d060e0c18315248905f622c84d10a2905ce98592a127e10476040807d2925045606a9488821b1e443cb83b080c3161455d405b956e016c55e875700bb166c562405b8eae2b1455b805d156a16bc02d405d8eb22afc3ad8a9b0eae2b141d1805d158e2114482911d1eba16dc55c405d8eae2b1455b85b100b7163c55d4019958a004e2c78ab6800b016c03080f9000a354c0098043019a1cd496a81f714ea020c040816126fa0d6c08687810e1e006202dc0050026000c20186950d0a016c03080f9000a354c0668a75000a018407c8d53019a1cd4062805d0f05018607c80051aa6004c00184030d2a1a142f2805b9ac6035468b84ad28a50016002805b00c204542f785eb0e6a1e0208ac0cd02e60012062c6950e82527405ad1f1293252a2030c00500b6179406692d480bb1a1439a93b725a9016e00980cd0006100c34a87410d0a12b495280ff0b06235200cd3e91a3e03546ef4005802603e43a08743018a35ac08081c901f203146b58101037a1e6400980cd0e821d0c00c8025022a016c6c380d31a3202d4030846709ee0b9407c8013037a03146b5810100321d043a18115019a1e6402d8d8701a6346405a8d83004a018408e8d8503f605f46cb805d1b1229dc97988431062206c9318005062e4ec2030c0f90006100c2538060823b119c12b917f05a502d63a193c703c20d72030c7410d2a160c2fc80610b52165c63c40618f3217e45db405b8e821a542c18d6b0006100c2fc828f14c20a4c2538d8b034a2eda00cc0f91ad6004c02180cd00c23464069808d1b0e0a3c5308d8300b6006402c802708b20b34327405b8bfe01842fd82c703c5006600180f91b2e0fc46ce805b00be01046c2898503f600643e98885107a4ad405a8228818b004c07c8003080617e42fd811d1b32103c062806100ae016468c80d31b0e0a3c53084a7130a2992207c0f9023a3664009810703ae34640698d87051e000c69a853b080617e41498a611b16129c0db8af4823b03e408e41bd81f206f42078d99023b03540708d19023a361a207c013037a03fc07c800308061d0c2fc8735081e041c69a853b0d6e323c57d81b71b160a64253877b06864e2c5cc440f81f217ec062806100e2015c02c8a731a3226140698a6f1b0d06f600980f90006100c207842d00c234640698d87051e298425380ff14c21ed40de442d881e03e46b580130006100c34a87410e86045407f85830aca1adc232842d094e29bc3bd8775270d1ade0018d9b0c9e14d40138c730a82365a2b2c0f9019a03fc001829927be362ca4281a51b3614d457d442d8bf22c9c664858b0bba3362207c0f91ad6040400987410e8607266cc80d501c234646c38061051e04540e480f91b061fdc6c2805d062e498c115d2f3106107262f988aa837b17e42fd85ff19d2078c163898480c3010c2ff85fd11c5004e207801301b2033c68f80f90396361a009c8ab0aca103c06780f9019a004c3fb92d51a31004e45581bd14c21adc3278027081e033c07c805d00c2017c0668003039221fc6cd8d85130a365c1f88541085a51ac4418013045521fe43f93d91a5921fe12f868d0d2e1c4c9f282fa8393103c06780f90e86354c0e48d168c9f1d043278558839307241b146b7881e036c35b8e3501b603e46cc80d92bc6377a35bc565019a29d42328565081e036406780f9019a34646c384d50a321c4c6cf4565881e15942ee80db01f236642f68e348acb103c06d80f90e8215942ac85b5107624f46cc4565881e03e435b81bd10fe22a42b285e51aa522a62f28d9a90ff000c20187fd8d2a1a1425a45658ba2036406780f900ba018400185f90bf6179468c8d871b2e29843fb83f10a8226142168c19196221fc20488a90ac906f620780d9019e036c07c81bc8d6f103c06c80cf01b603e401381bd9b32349c0de8dde8c9f11649c0440f81f233f420781cb19e9103e07c8cfd019a03540698d0d1a0617940fb8a610e6a059c0b4878281f3018400180d701a2262407c93cb19ea29843fb8d111a0205f468583f10c46103c67c81d719f6040432786b7085a4b949cf46b782fa342c29f85411a1e1774232931a8c9f03e406b840f19f201849e580d119ea26243fb8d0114c234440be8d0b0c46193c00183f100a6033467b86b70a82343c23282cc8d6f51bc282464f800617e42fd804714c6181467f440f81f2035c06881dd19e903e64c480df01f21adc1498dff081e076c1ea8e0e881f03e44c486b70fee1d0c0f0836281f317fc4c4828f01a2000c2fd873514c203e46958d1b0c0a1ed43fe864f00ae0b1c20783530f05103e6948d2303ca000c68b840f1a2a212c0f1464f81a203e43da8d23000626245308d2b051e346c302806100be3474311864f11ae457404d47fd81a203e43da8d23000626245308d2b0bf20a3c68d8605008603342fd846526221ff468e862314ca0b323fec05705991ed6266883a859b3ea4455417d89a220ea07cc0f90206262408ec7430fee1ff207cc0530086023c8de89890fee2984147805b019a1d0c16684d501960ab43da811d107604f407c80030d2a)) (q (ReplayFast.packedGroup 6 0x21ac88e924f0eca136244dc04503ca0f8c4e683211e95216e3e287a2803b182400e450f837601cc03b83af05f6474200ec225037625fc4b0850f12fa1ac400e889b124500760dd850f12fa2584112897f008a00744b587c510b63d6a00ec1bb044a25fc1d6896b037601cc03c807700ea29244b2850f12fa2584112897f05ca25dc022801d0036012408d87c51ed210244b3898912e206440bc8f1c8a1f06ec287896a913706ec1c9839b109209cc4b2450f8376258403980770dde0bec112897f05ca25dc35186c70ea601d40218047009201e435f900b23a20a944b288e10726099c34e82ff06fa1ebc52492050eae232c426889b11ca56cc08d891f06ca0cb48d9872909fa3d64ae391c512cd13f631e86050f06156c29e4225844a1bbc27e85650a1d216e08d89228fa3011c024950a8a1f143c27e82250d4a24a442d89b10fa211fc2c789b68fa313f436087d091071b0402180470092220a494c609115301d4039807700f2263c2d48a509107539425a485b873a0b4a287c1bb0a1e18244b0450f8376259411294a5120a452417f839d09fa1b0437780730086011c03b885b06fa099c287485b837623822b2c1bb00e6010c02380770d8209cc287c2fb054913f628783b909fa08940dd86090aca262c42d891723661d944e289e090b74d7411245658b4a29ba287c1bb0a1d13f60dd84fd0a1f259c2d2896a89fb0894352885b06ff0e64169c3bb110508962878609044a1ab41bf82d309fa22a42b2839924d9159635a85650726212413983a3130d15961bf88a909fa1b5416982250d5a1e6c8a189050eca282c79f856491531d3c4c744fd86fe06ec4b542d386fe13f2112c37f05a6143c4ed822509fb06ec1dc896a844b012411286a90c2e2852112c98f0086011c3a788a909fa245c3ed879b0726539411248a98f3206ec3b183a90f9625ac5088a17286e16242fd86d9136251e4507485d8db259021d4c6b500d10b4e1bf850f008e012435a92e705a60e4c1d4885d0d52285242ec1bb12d6285442e89b0910709a4b1b450f86fe286227ec1bb0086012492791b112ce1b4c27e896886ff0dfc2878609077e24148a4911d037623842b28965073249e22b2d11d03762384906450f8376010c0248609077e241488e96050a1e25a427e85a512cd143e0dd8f5d138a25b21dfc0490c2e1e6435a80690f960efc1d188450b36291a1dfc59b132d0dfe2d48950863705041b042d99236233cae341bb8c1206ea166d21f23bd06ee18d837f059a1aa42b287510376010c023804904de220c16c850f07461b04257879b054a12d4270890d05c611fc46783bf0d8e1be21dfc3bf0ac9220e16685a50ac91aae4d0811b12a1143e28786ab13de18fc4ae450f8d561aa42b287510376169416c83a30f36243448288cf223a143c36092b923f227b2355c6a90aca1d4430085a505b20e8c3cd890d120a233c88e863d037601dc03c826f063619b428786c113de1b1c49b450f863609bc2b281bb0086011c15282e30a62143c4f745318d8e1bda287c043009212bc25a847f09c21bf41dfc58f147d0b662b280430092262c36084b508fe163c4c942cd85b20c6c1bf856503760b3453c86c7257218f41df891b0d56477c3b283b709b328c479f89ce877f1a8c0218049105e233c7ac86f5299627c2166c2d90dca0c6c1bf8043008e0efc31e826f0d7e473c1669361054a0e4c3e3877705c61b940dd9117046e143c29888830d8e1b4c26c88a89107477c48d891f119e1f7c1f581eb12a21a8c37b453187660b840ee83608a1f15940dd80730086012452986c729b2279c8b084ae877f4ae416cc56505b229c435f894d26c21f1c2ce8a4e85b306ec03a80730086011c03b807905b2268c13786bf0a1e0b345289361054a261c1c987c705c60edc4cb81eb10e50b6616c83bf072a0e8449543bf85b206ec3b1831b0aca0dfc3a883bf14f2273c351863f076e0bfc398867d10fa14c21dfc1bb0d9a1d8c1bf8043008e47e448d8917119e0efc351863f0dee0b8c49e43bf8aca1d442fa892905fe52dc4a88a3f0b4e26244f742d9863609e40dd86cd0ec60dfc2b2804300920efc8fc891b105e480c467850f14f21a8c31f90550dee1bd47ac822305c613844f892ff05b10dfe1bf86b713350dfe2b281bb0eaa1adc441826f0d8e281c53482cd0a1e0e4c4a489c3076e0bfcb158a2b23be245c896837f0b8628ea503c1bb0d8e4af4352890d120a233c88e91f923be281c5314a83a15a126474d46b7808e012435b46ab837647e43d68a710d8e140453c45658aca286c3558609131e1d3c0dd826f0636286436386a50f364d0448689050ec6233c88e8a17126f281c8ef46ab8c12263c1c9839d224e26c22b2c1bb0086011c541893713b61aac137831b0d7e143c1528a1913620b8c36383b723be246c46786f70c7a18fc2b2493793124ab45088a0f0b1624da541c2e5142929de1718fe894e701345414a6f8b5624da532c65b0ef9281e1d991fa93131af4021804908fe12d24aed2b913d924f613786bf054924a628789ca91c7013483e48a9863627fa441c31b14cd21fe1cc95cc907b092422792ec837706ec47688318b7a1fde2e387bb01691f4e3dd88ec837728840dd87b592ba1afc9b087c70b3a297235bc75922cd187e72b8f25032a3c5a2f7c1531ea117ae4e182e5139d) (q (ReplayFast.packedGroup 6 0x1d60a5813280e713c42728bc880d31f2cadd40498036021c7d482610efd011e00d80f51c8e3ea43bf40458d5e198c7f7404386ba0b1c1af40218036015491e401d808212642259114803718241c3802100f201a42f480750036007431e804314f227c43e88a690c7e29c4aaa85cb086d010e00e863d0036011c0248043008a186c4f540458036010c2f489d700d227bc0dd89670d4a0ea495e890d119e554427589e705ce0074039807705f601d402380490f82586200ec0690036007402189ee803b007400d83a9070e007c4f88043837601cc03b806905f60e1c2b283be803f506c95e401d837601a400d838712ce15941d888828037007c2f481bb003625a403489ff0d960e1c50086ad0752007495e82e7121a233c37c84f113f6278c4fb401f80d206ec0398043009201dc00f804505f62a0a022c5e9003601a44ff81bb05ce25a200fc5e9003601a44ff81bb12d20b9c0398069037601dc17d85e900d201cc03c848f0a2a42da00dc1bb00d2006c4be84e50d920e1c4bf86ad08de01cc03c85e9091e145403a83a9003e011c03b8045055e243444688cf097e1bd4210863d0196555411c89790c464122022c06900ea0ea40228047009201dc03c90691ece0c8486782b105721ddc90586b70cd90ae603a80490752011c83480451ece0c8486782b100061e4c2f4802100f2441c15c955529d2482c21b834b0ed90ae60dd801f0042012403b8079047210e44bc90810c46440a158c0490f6e4422157c6ad0e9e1e6c24e82b0819706ec02380490c7a1814a8b401b803601a41c38a790b56254200dc07300f201a42f4848f0a2a01d400d81bb0196011c27282af098236c46da8edf05720f3c82f42b98d4e0adc15c91e511be2392260c069098206ec039804500ee0bec1738f4689830ea403481bb00e601dc19084c105f60b9c84744c1898201a41c381bb00e601dc17d82e70d6e42dc53487770c0a42d2260c069037601cc024807705f60b9c85442af89ca1a9c039807900d217a424785150752011402380490f121d3c157879b0562127483483251ecd0ac60228043008e396c1928e88855f139435386d708de01cc03c80690bd2123c28a8075003606ec06583a9003e01dc4868905111a233c37c86f50c7a0ac42608d250842237caaa82af04723b8a158c4e50d4e011402382b705620ad446f8dcb1c1a35146d8834f064237b22f4c5cd00eb00740348a7b070e29fc0dd898307524af448688cf285a1a94aa885e914ba18f4039807705f6011c02480750c3629b203ac01d0376260c1c38a7f257a2434467942d05ce011c02480752c3117a631e801d14f60e1c0dd898305ce01cc03b82fb008e01242e884f10f9a27d4b0c87d114d9143e1908fe4877f0ec48e8406980d20ea61c388a9134501a61c3801d00d20ea453f406980920e1c00e81bb0086143c0558983144216944fa86b300d21f2c1df8a5d120a16148a48a451c8211fc4e9916f0e0a12c2287c38707531efc1d444fd8d061e821c3c3870f7606ec0398043008e01dc1e793390f720bec3418bc089b33c840da8e72870f0074510801d0f690b963ab8a92844b1d6c996407593c6288201cc3bb04d255aa00ec1bb00e601dc26c82fb00720b9400e86d500ea01e41dc84fd05ce0894134850f23a20e4c94583eb07ce0e1c4cd894903d6226c3e39236870f0074112826907721b540dd807300ee136417d8043008e00e435f82a50d26143c27e82e70bd21a8c1c3891b122e46448968e41133d0e1e00e84fd077257fa112c609003a13f417383b9037601cc03b84d905f600e436a82250086011c35f91d120160a941c983870bd6099c349892b0bd21a8c560919110e20fac1f381eb11361f1c4de4387803a13f417383b9037601cc03b84d905f600e40228043130e249c30e8f4b1d363a2c0cd83871fa9187603a8073008a010c3e381f7120e0e1c7e044fd837601cc03b84d905f600e402384fd2016272a27ec03905ca13645338757003a1b5430489a10ea639041ca82ff10c2217c9028701105e2274427891f0e52254450c86ab249a0cb41b284fd1eb227bc4c49201147d17a635183b90daa47cc8db91d6807300e426c81bb00e6010c02380770c3a0bec82985e91d05187611284d914f20b9c00e4039844a136453c801d05ce00e411284d914f200740dd8073008a011c024807705f60ee47a5860913460c9419083e70d6e21c453488cf0d4658642984039807217a611284d914f200743d581bb00e601dc17d87cd05ce187450d8049008a3d142f485351e911876112861d0c12268c08d8a1a8c3b08944ab45e98086011c02487750ed617a430e84af14d227c42048607893642a201cc22512ae212411284d914f2248400e87ab037601cc0218039009201dc17d87cd07720b9c2e88e9323a20e4c35b8a690c0e1814a6a8e9911ca23c43bb8775223a1f7c7478e9723660fac123814f089a1d940f494969093089426c8a79003a06ec0398045008601dc17d82e71ca51c0617f928489b31364112885b23a21ad403488490e1e1c4c3808273139d1c0642d82250e02007413483bb0daa089417f83951c824a144308763231e22b4538485b8d621d5c42d44d9803a1b54112839326d21ad403487cb14b20ee426c86091346448c3c344d9803a0ee41c982250086011c4e78273054a255c17181eb07d6) (ReplayFast.packedGroup 6 0x296628292512551294e0209114949f204c9fe4a498f261a3c34387910f9a1dd438c48058d0a1a5425844bd897a4f0c402889a948f036c3ec865314061fcca2b84e3014908fe5238a49049a08fc83c4a49948e41cc1219090948f0904127824b20e9124e30f81ad092520ce0ce81a11c9d187e419861e801b0ad40064a45a29e29d251fcbd5014528f674f84f71ddd28ee7dc8fa31e1a3edc7318f79029e127497d4a358a7612740da8aca94671eec3ab87a10d0628c60e687b8945f3bb425e90b29457091c1259052944306e47404a1b833e3cca4e6c2eb1399232e3f488ca94331d6c2fd92a6942f24a48da462382ce03cc3114a158bf21aec34f4a118dca473a507c14b0a8215a24c7c053131d0c7e0a480fb063e048210ac10108a208520abc15102aa055c79144df8d2a1a3426f442b897a4f0c402842a935303bc22f945e8c5b119c4d445158bb24eb2231c0f50e22119c28a429183fe18b402b84630c2a0a44494944694171504503c0fb0acd28160b485768ee70bfc1ca874f0ee52806ad894f490070ed41ca880293ff1c9c379899a93f748541f4814702aa15121c2c179070923d63a887551551228621388f5114246524fbd0fb20be181487849f58bb23dba4f8c0e7010d27be02a805706c127b63ab87a493d72dac2728b4c93cf13c42718ae893c32c7456884e515c5276e3a8860c93af01cc5e28be880e701cc5df84eb17711a2e345868314bd274e7b1832121950e6e1cd8700939f1d6c1b6877e870309a41dd8380939b233c44684eb2bba0ba426184bf089228d24e5c2ff072a0df24c3c489130d272617182cc8f931f249b149c7860a0db41a149c58eaa0bfcb1549c384ba098c1a14483890608cc94c49bf8f9a1df2479c63d044623ca09ec237027926f61db91b1225e491a4d9c25f04b60a82144c4a9082d024e077828901264ac210ac14b042926ae06d94668f130e743c449a5a8b61264970484182020602218c7630eca3cfc4208cb7160a0f0421848418eca1d8c79f8273160a54942cb8c9e88630c344d2875712e244e413f8c9f0b16165465492ad183109ee35d8fee801f0c1419f400d847e4b643ff80b7001a003c420427782ca517209ec6e30c7610c406483cb05c209ec13b897d006e04f4a8148a78776493a32fc435114e481c213865e886b24743d8891d23be1d9448e95ff0b1226ac2e891d7262a1b4c4d9858b15d210d458349b3923a57fc2c489ab0da61b543b289b2936f116426894ba9357247482689b726d224748eb8c5f0a0226aa4dbc9b70b924da448e89bd0cb648ecb0349bd8b924da448e8d690f6126de48e920c8c1f1d5c32d860f26ca546c833877d08ca05ac02349b590ba196c210877d0ab6150a4d9cb4f0b922d824d8c3cb255d26aeade91de93471c94b0148a384a2543a401c3eb11461e1a113c8951006089a200c47d0801265e3a789969343117c28a499f86da0c1410f835f02b20d0a0fac751264907ce0f981f5010d266e47d91bf1eb9265e01f803d073a567a4c9c1011406204c4df941082bb1d9c21386cf08ee148c71e84be8037006c0ae48578036215a4c7c01b2445262e00d8de88fd3006c3f441878036061a4c4c01b1365261e00d91569307006ca41497f803626d235cc01b0d7125f600d929692f3006c8a549778036505a4b8c01b2a8525b600d94ce92d7006c519496980363ea24b3c01b1a7d259600d939084ff006c13f496180363aa2480c01b1201257600d8ebe92af006c6184951803626aa4a6c01b1409252600d92389287006c51e48eb803623aa49ec01b2231245600d8914926f006c88d44838036120a495c01b239924a600d91c6924f006c8b449238036457a01bc01b006d021e00d80868c0f248c24e860692473a5424b8e929243467c8df925c91e34694b0146e18dd21b8411c48ef91da589a470c149026121263ad88488f6f01443db40178492005a29cc53900050e163b2838491bf1e34a8e461b8326186a197d397065d1cf639e8388870f13941c348cb8f2e455208ac04b02290d6e233835a868f162c1a348a98bfe58fa1d3c74f074d219636a8864913b166cb0543398eaa0ce244dc443145d08f611e948a912b0344a084883819e57c209fc311027d0cfe3ad833e868b1d6c1a2487182c605943c24849860a4b2241ac6912b5d202e3ad89c689db1b24276461985fe574219cc2ff2b6509862338618803b010419c400b803611a41308a3c800f126400587f3014a001c008801c8fa30fe4a3247b781be22523dac49909811ece81083d921891e263ed912d05fe4c7c33a837c8ee71d94adb418f8036063c77c476d8eae1ea239fd1010eea41c20b9c1fb02e50d0e3ad83428e5327242b446b7a40e23ba357c01b021e4782355c4b50966117c07485188cbf1b4c29184770a86174c25f43e58cbe0f92311c01b1785187601d88348c3703444a1460981a21cfa214c801110202e400884288a4f096c19b936725750cbe0b284610aee1dcc3bd947f065e4aec2938fa68bd702c414b80928bd305042ac45ab8c4a1ecc25f456586c247a41ae44c181ae202a1dfc44b08a644121d4c03d0076393a1c4c16525850e1e23786c9097d0c2e0bc8382858f08dc94c9210857300bc019819085630abc81683d720250abe1f195ea837703a41c440cb889a102a03cc03f249501de3ad830b0689)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7a6d5c3b11aff0a641a14d019a0235fc7994d01835634026d2cae11b3331042c88c5295c32b74575858f15c1348606a80e11dd9347606b80a481b7348468e8f3081b3036406d90b695272a4c1d84a7b8d4a1a9c56c46fd94f61bf26cad14f2bbd0cc6198825d0405364e47682388fef16f43fb4d7f83623d6a680c1b7204132d60b5857697ab03fc08947f78fee2f540ec87b90d06171c6bf43bf877e4f0465a8d009b1f06dc67a819f1f8935e6379910897ab16f45ea4a1b9af2286c0cc8f1c9b1312bc35e9101096611f420d4bd58dde453c5ea85cd2bbd361e0c981a91fb93586360828b0d3d2f563fb88ed1ac22f545228ced079e1ee40f1815f0aee1184a684bd59ac20f3c3fb92db24161ee497f846117aa15da6c1d00507b2424a6bfd361016935f639a87430e822572511ca231b0d35ee0d58199035e393253dc0dd14f535e60d58a1b94363f320cdc19b033a3a9a6bac6c1054d2f560af816b1ae909c6360827105492d865ea8b6096ff2dfc742900507be424a024c0ed009135de74d8ebb0de63ada6bac8ed0ac935be7a58f730de63dba6b4c1012519186e7748f471fa642a429d861a9abb3d2c29d90ac9a8f35746a38f2c9acb3cb473d8a352061358e377851117f627826b0c5bd0b8e0f3c3fb87b90d064d8460e4d5f81ce01226aec1ab03323c626acd0411ede064c7f14d579e96064c7ea4d25843e271a67ac1ab0362066478b400d82920032659c2e707c628f2658d3971a95299e5b08a66890312bc017848122b530b69ad8d251859143e658850f07ae33d2287cc1f1966143c95547f78bbe1fda6aac5c7016935060d88d409aa306940dc8e6489b313640d781ab1ca5352e3428695095935261eb8ff697f73f043798bfa9a8f067c7e44d1182ca3f9c42a4cd19df2235253fc04d14fd32d61df8d112781299e60f8a670a7640d47fd86f320610fe623083f91f4d1b860ff86e0845708ac74f4833996a334482582492121187e8f6865310321fcc9fe80a31cc5124e249861f106655647884d4587462b126a0c1af033239a269fc1b51cf519263248645164534166828d399b1606946b54d379b9e137a41ec1af1cb51ede41e87b699f327847e086f319f1049609295630761315634286970551309614282970d3d2ffe5ff8c5517fe13946124d338d0a1a5c1534d2da95e02c2695c6892309349e341959c98c3349c63081b70372393a694c87f1581349e0d881ab035e395a630ce77036a3c925fdcbfb0356066478d4bfb983e067c7e549e797f631824f0c6ef13c2279c2758ac899f334847988e7f03363f2a14dc2870535300667c8c009a4b0f8c1ed90c89a471b042594d21835606bc72e4d1f8de639b268ec1b51cfd346e52788068d5f0c3c35742db8d8e0b6a4e9c9d320c50a7614e948c9a2f3d1c9fd8f9a9a2b1a24a8c480385ce200a688c44f0892440a687c4f71d5533a686a906f06423db266acce919a9143e790850f1fe9342e7a3908f0642413a684c6a526b2340a250c14d0941340e3a79602998f26741018cc69a034434221910699ff40341238fea94ff014453f4c6198c23c140a48f2297031bbcac984eb170133e61ed83e3219532d66688cb48457398c744822b1d6933de01e803f0076394267ad02b0de6409a676c5cd253933ae7b093fb1f6532ce7be86f31f11299e5338c1e98df32cc7a7483d907a42fc1f0908e94cf40fc8c08a6718dd1ede7ff900d07ba406a1dfc0df03e220ac41686530f6e0efa5eac0dd17a9307e60f8f2c96c32d845ea41739eea3e547838f8d02e63e42674c3e307b63d325fdc14d17f533567a183d91e812d860708b6099a30934122824b196e4162008c0410ca61fcc24e944900224452665cccb2156110c8584ccb889e11248534cb5996e32d2663c5ff0e8d32de762823e996b091c12790509967433c7d190d5089e09345394c1f9e421bcc7984a6789c2299c3798c1e99633fd43799010907b0f7c1f190968c0b3e8c7a790d5219e415c41e8e9e8457054c7588e6b1d1a026c080822a8a6700fc302844f0a65323e2248a5c98df40fc5398f84914b1b144524c6d809a31b243cc3211ef512669f780a301123b3a208c1d31fa9001e24c945b000e1fcc3258879082131b60258ec68bdf055c2f749a588962692630c14f029a05147bf4c5f9bce37943a34a6d9e8e42d4854908f14da3e6a4f8c05313e131760668c3100a6021a3dacfd51d361ed48564c4b80ae021a536c24f14d9002675080091d3931262e687cc8dfb1bf476880cf1ce530c66188c4901b603547214c499cf6033c76c4c3181ae037c0688e48985b423c1ec909e983f3ffc8018f7d08a629ca60ccf4f07b23d82600d09107b2428a5fecf9507b23e625fdc153028e3c225f8c05301c6021a5ead27524e23ba237ec0d701a2391237dc6fd0cde1bea5e2c5d7216d2f0e77690051e96186c7ea4bc18d0e1a642594b7f85c62dfc7424bb78dca546a5bfc3e124a52d0e86b83e3208129e60a68a7893d71bbc5a189eb16912d860698ed8969f3e8c1f18f84969b12a49874aa980b2115c0434a8381ee021a53fc04b1d9529ee06980d91c8502ee05d945694f305440a28f8694e3051c0aa8f0e94df39d427b8ed2801301440044a6d889e29ca534c0ef0a35299e7988a731f11298e35d8a5f8eb2450252ec04d007a1f644098ccb0aed) (ReplayFast.packedGroup 6 0x442507cd1305660adc77242299d563bd47b082291f6510ae222842a93a31a1c34c84b0855f0abc4e845058a0a04cc0808f1093a3424c1ec90a488531414214881893173dac0d38eb292ef04049cf48f199ce2fac5d5817719bd1e36001840325ba1ff4288473f9ade12ba37ec97d06b91b863798bb28c931b1c47845ef829a17ba319c78d2a8d187e2238a0e8c1f1ac4307461d8d4a577230dc399223d181e0a293008c0703ac6d945ab829a29c2144c45f0511143e23e9598843b199c10e449f84a21b82240c05313150efe353849e86931b2c8c8404788ca011a132c6cf0b55080e06b861c82e71e544bb411198b61394615405d956e017455e4009801219040b9811104ca514ca5a82e482e71de4004411180120444ac281cf02e50446132820300120d242e1877b0ef2293405a81110f2227421a4c0090ef61de452685c317aa02d43c8834913a10996101800902e7170c3bc877b016a35bca5a8172847f36245aa8b590b122d4a101c0090dde170c05a8779296a187a08cc28b099500262e180b504061e449c4838902324b1400482030dde04642b794b514d2514c2e491012aa6286c4f08b4320822f1430d42038b8602d46da811904ca514c132823f02324b143ba879d075e00245fd85710ade153c2a685c90a7e080c533848117f6358c1df42038406107a1dfcb6114fe279c28783e3169e0efc7a78fd721aa434c22488930b0a1282287cf9b1e8e42bc64790b4877f0f8c5a78fd725223bba132c79d047e046496287750a9a0994a68873f0c660ebc0048bfb0a9e046437783bf03c230b414c850f0bae180c60043bf8a9e279c5fd854d0b8629fc5b08a6709020a6479c83bf0bae29b42c28aa5161e2c4431f8ce884cb1e4411f8cb102321dd42b8856f0b9212943038bf1253a0a6497b82648c0f002411f8119258a1dd42a487910f3a32c43a385710ade2f5414c80af1f4e00a4043835504c908fe377811908ca172496e41198c0e170c60e8a3d0dfa08fc08c87750c0e192400485c30dde28d4a028d1f0bf217ec6f881710c06161486346fd8dfa28f69c48119146b1e441c446fd8f22046437e8a7502b201f40ba83888dfb002432485c902321dd43c886070712501468f89e11966377a324c6ef0c0e187e2e485108c0f04643038d7724b1181e9cb87fc8a9712645a4859516c912662d0858b168d0b962e180b48233170c08c82e482e728d46bc41198b9205cc08c823f81ca29d208cc14102e629d4066806b0a961bbc24c8a490eea1dac00485c31afa172c2a690390f9a1e7c6c78a7f1afa381411f89e10c0e345c85a8ee91e8e423c8578fd3170a0464127808d007a112430f460785ce181c1eb8a3c8c0f343c77a454b839a05ca24cc46504e303cc28c417382e600242e585c903c21bbc537876b0f9a29243cf8775093232c41389038893333e4616427180a608fe97892d10d5d05ce5fe879f0dde00243b585c30b9215342a7856f0eea15c40b98cf90a22279c53f86fd1a7e3814101841f090235946598607199627f474a4203a0e2152c54141739a7e15c42b7854f0a9a15240b984af09660fdc9b98a83128e24ec2c2894082e734fc4f38a7f0f221bf4377853f0a324b2c0358d7d12ba381413a8c1f040609c467b82a50d2609bc3198239047e37240b98135102a206461791ed0932192474c4c1f8f2241c420a897e97fb1bbc2e587cc97ab153c0f140098b86002417242b18562360c8524bc183b24c82537c0e92bbd00260eb800883231e441d681908013070400448338b1616842ce8c068013513c2e181d9001106465ea8190890332dc41940098b92002439c91a6801300242b78775090229bc08891a694df307c4f08c2c890315246588a6f090204445249038890312045e094ec94df1e5c8d6487990f23c12004c5c908ca1bbc29f95df25ba144403d80cd091e1dd4988854d03b2002426c8a6f17fa33542828815185e374c97783d91d1d29be4f3918120063df47908c8f1ff900260ec854d0eea14fc0048a6f1b92373448382b71c8606d475e4a6fa30229fc4f3848f055a29bc6e8890694df048c1eb8a6e824739e409189fc8013279c24783e319aa0f6c0048fa09ba73a44a488ee68013141401e8815103230bc17483e325de00226e8c3d72bcd373e1738dcd9b9a162c2ce8b529b9b2d942c88b549b9706ac66a4dc985ce1c7a4f5c2e713d535e68858d792159210604688409b1336242c2859b16cd36265b2858f16d9326e2eb8c9a85cb0b9405a4d7786760e24343869b054935be88084611b12554a51acd6f146a35da570cae11b4a16a42cb8c3a919323243064dc79652451455f4dc58d4658a26e0d1b3236e14c26dfc49b093a3f8268fc199035e347c7354db785e20bbc0434db58f2203fc1c44d8f8bda578c0e792c51b1e36d473581b51e3136d668f81b51e261bcc78d4d1f9a3e399a6c7cd8f0346067c72d4d8f833e068c72986f31cb933d66da8d8f19ea06947884db59b1e33d47924d7b9a960e243438699095935ce0d881991ae5259e4b38d9c9a7f35ec69f8e65036a3c4269fc1a3033e393a41ec83d1a7e3cb2637c7650e0129b653683e318dd307e26c80db0de6307c41ec1ab1079307e26c80db0de634fc60f4bfb97f6351a10ec21d04f52a0e13d821d05322a0a083c107032136ce9d392f89b63355c8024dad8e72)) (q (ReplayFast.packedGroup 6 0x1d8c65746898d121a4438a4b4f969e31aa60fcb1d19c616a464348a5995e316c6458ce119b6147c45245658dc6159260cc7950d121a4423f908c8dfb27bc37e4c038b5629e479748058006100c4024c0184fe160a5ffc24b049a430a5fec08300f614625f8ce810bb23ada4f9c08b011a392a4efc9df143a277c2cc89f297ab196c0b64bb3861e0d725c9cdad0f01277e2cd859f13bd2e163b687cc87a30f4480a8d49200d2deeb1d909b07aa42925b0c7130f992096420882524e502ee04480ba820f02440834b4f82362e7a5a3d5ab0f592d0e73b81a31f892d0610b800e967f06bc81049e99eae14d429b8f54801b27a48008edb201e3e1c0068ff0950711dc9a44a718a8210a2510c1b1144129b635e954c94d32dec5568b31073a2b0a16cc2d92bfd297e07792a493e304444f847a98f52174c2ea9026949f1d6c95349e993d203740688eea93d340040698eda930f1d343a5874f172523f6527882682e71b7c0b947a9a1f2175c8144015802a1cd434287a9016a005447ac9651df11cde71d85d51b3d145e36385170af5005616180148a0f0bfc1ca950685871d5c9a84015816a024c16180150f9a02d439b87072042231c28383b711ea245c47e8b010b5231aa47ec7650b8a56ac8d848f5a25a1f6c47e8199163a2bcc478c74d2c051cde5f58ce7163e0edc52490e1204206640ec8fdc8e0f2924abd43d382223392161c0b5012600543e68a69016a0b0c2d1839900b90b0e4dc85c50a221b0423f87950586410c1e9859d0aba2c22161ca8307c229b416192be802b02d404980148e0b1d34579469d8d524d0230cc74d2681133e2e28c58802b00542678beb0a0f2af42d48bd0899f231c28380b50b8a133c00a83b7294655dcab991df122e1f6c3c488450a1616a42becaa70a4f3eac58c450b8d4223c2283c0b50b8a133c00a8cad19ce31641db925d122e44b458f850b0a0e066480e901503be3e042a090192242405c29a8c888a1705bc0ec81d729fe411c5b645079fb253fcac444cf802a56521aac37b1b850cc61ba83548513142c283808683df07640e99320802b02d400a8093831624da00ac6b5016a0054534809308fe55dc46381ef051207840ec8275227a245439b852d0a561a4c36186d90dfe1c1c1988783006e477ca9882a319ea0d9410c89190152082c02e884f0b3623d430c8aae851329a4267901483df0edc1dc805d0b462d02049ca690d6a1e542bc89e914e20cc448a869d091215f42458987281a07bc80e85d320361c4c0498d2a83df17540f581ef05123f6c7d68d691d490a2635a85d50bae43a4389870d05124adc84c8a5f07c6149c86043318e0a1c1c1984a7199ea227457d859f159527a653487950b020764a2888c7113a133c80a83b707722cea3b4c24d23d9133e2ea85d721ba43a41ed871321310cc619886910dfe133c2c1852d257654aa198c6b50f2a24546c8857d256e1da433183310e8d005600a889d07a5261e4c38f2a87a70f4c2d1839717b10f4e02e839915f50f464f483d307a23fd24f4d00907ba3fe200ac0b513d22cfc23f86b50f2a44f448a87450a5a14ac3498a71002a26e401b870923552cfeaeb89e9016a55dc0ec8a83205a0edc1dc8b410b462a1a541c5d507aa43fa4dcc9b92086174c82049e9816a27a40e981d9264229c24f4c47f0d6a1e5489e891514e21d14296852b0d2600544f480ad006d005610b801494e321fc02e85a30b3a0e845cc4a6f8e964d02536d0050baa42e2039c66900e529a68768a678baa408252ecfab1905292e2cb8b2094930e641cb8b1e947b55f4ab88bea947728ec2cd859f181d28ee6198599192d284e0018533003a36ba4e8c9d125fe556a4f4c92913d127de2d1858b199d16566158595198927c661a84e318c927a625987050d3d1276001849d092e34324f3c14129dd23c61698b548ed755a45d5473f88d2119438c471f88d2119438e46138006113c2218e28845f08bc1b046059426292c20489e8845308a407f82e48b83335c2048c268ae31dec9c342f785ee0be404342299e7e08a2257c74f172108a61149369095d15be3c5876321e647e2060c6df0182474a257ca490169107e1e5835c86e70ed4aec435586e6021a177c3b302824c82114c5c3001208a458e8295ab02321a115c59d045508a60048177045208ae2c58c7c845300242ce817795f216145894135876e0ee459f40a995422adc57b8177151502664788b6c80e7198c3098988801301cc07f8073147a002404c85c11839026600184031a95002651e80730006100c004828d01320a4c40240998dde1f3471a8003080617e42fd87350dde15bc2b88a3520ca34dc2798bfe80e717242e582e50f2228f40048393052a0a4c1d6828d095e4d843b587750ef215bc2b891af0b86107c81c936d071215342a786ef0a7e02a403989e101320ab41778c5d13e208a204cc71f01322f540b78dc713ee0ee41da8ac6813327c404c93770dd902a64f381d903c234fc61889e11aca28ec1aa81350456205461780a927de36fa257c73f096612bc3b5877507ee11847d34073920e20f408883b700e511f623e84b28453279c11486051f0a40bc7968cff14b9181660c83d9219e14ec3024a3580a6357a088ca35022213ac6014a49881e0ec223ec47d29e10b0e16182cf0d3d28f6377800908ca17247784a3589e2) (q (ReplayFast.packedGroup 6 0x2e7c5008ba0813314f404c8093018232b46738c890a3e1d9426783cb0a02337c36683b72362246c48b92030a0e2eaca9888f3255d133e3b28b6d0776493c48b912d09fa54c431e865b19be16444cd84cf198513f651e876a895f1b6432e8d9108b2527a060c8c701820e7c1e584fc8183142c04c8093095e4c848ee953100aa04ec4c4870f018112be04c850b0a020cf41db84af073e15f42d486a08afb483c8a182ff0d9a2e9a285c39f09fb16a428540998126026427e8bed0796339467386a507662dbca1b854b175913f629e958701320ecc27e8ce3195a1d948d98917225a024c1e583b30a961daa27ec4fd073e02641e58cab0126152c1fc44fd873e026435282d307964caa185cc8518d630f44ff88728133234404984fd067a02645f48bdf17d62b0436395a11236245c90187db074e0c2c5bb4099983e13f419e80930d8e1eb448d92030afa337c04c830b8eb626fc957863d29f5026627e857d19be32b419e86c70f5a246c4679203012628f45d5809905fe160466c8759061618f44df430b8f5a245c896891b2406266c3138c590446171494c8cc304ce0c2a2c0c63f2bf61a8c37b8c5905c60324431457d867a1b1c3d689170fb6246c9018093074e16a45c886c72a624abc31e82230c4e321227ec09309fa2fa45ef8beb2b42245c3ed83a70a962dda27ec09309fa32ac6718765073e15f4a9892af0cae08dc66b84930d5229ba2bec76514ae2ea41fc874f296604f466b95ab0d3913f604984fd0a971f348ee44fd8d8e28f427e8cad14b62eac3b287010f5a2db448d9117027a223421085cf18b20e1cae28c2889fb1b1c35282d30a9652cc27e83b70c91152e59c8b5f0e9e589227fc51f09fd12be3a684ae89fb1d3c3a58ba487f333945f48b6b18de2ea213bc7592675024e04987f70b9a171c13b87bb0eae4ce44768b1d1956315c6608b6b08ee148c1fc83c909fa1ee21fccbe90b0205e413483b5121109de04995fd0126171c3fb8b1d022333042cb8ce28127024c9b48277012604441fc8b2116021d9458e86c70f5a245c579851f076e381455385078eaa141a049c2770ab62c7c57980930b1e15f42e28b0c81272c7c579874d16422c043b28947163a1b1c352858f26822c341c980930e0d0fe685e8abc84ef09dc645914f07f21d5c0888a450ab61afc6da936926a24d8469f8ce50eea0a6414991af1f820b9c5b783810156171460c8a1111490fe6463827784ee044485e427784ee4da405a827726d229140888277229e184477c89af0e3e152c69f8cf51832569c1fc471fa4b20ec467a46119df21e543bc83891a7e33d460c95a71b5515969e88d8a8a9705944c489ce87f336ac149871f0661064e7ad902103263f7219ec7650ec632a213bc2770222291492b94e10f9a496450d427784ee0cf40888a450f22173c96d914f01fe0fe498482fb1b6a33d47e083930aca0a521fcc0ff0d7e1e448a782950712323c69f8fc1211a0b9c375854a84ef0cf42e792db229e044452288510f9a11ec50d8e6f04ee18440568d2c867b0cf423f85c51b2a044452287a50eae44ec83686bd227a29b4256877505320fe23d2c7cd1df244f439e8a1a871b2d1c8fc876519510cf696d914f0222291419e885129c249643ab923f075a1dd469f92fd071a02c48ce802f2016539c4ce433d8b8a1e548a78111148a214447b83930eae365407f87a507121de41cb83a113ae2ddc19e87b691ef2914088914f0b8a214447b85c51b2a56ac52289d323ee49646ac89d72b260edc17f87fb079640b40c98f6493a703fc3ab85c50f2a29142ad87790eea0e244e98cab190e315c3b28f5d123248248ca8421084e44a466e49d38b8a36549a88e051a7e351c1498b810532275c7e083b70de60f2c4e949139a0e401247bd14f10a203fc96d82fb1b2a1e541c488f719562fa462b8c2716d61d947ae846f250a1c0448d95c3186a2ea410f8cd691ef351c4f58fc090a31f347378a1b016205949e44581872e2fa22b2c2e7167a2d945008b5e89271b1c9214111822215942498abd03162c346198af2892715940888b21160205bc249456582222c040b78b1d0aca062c5868af3289e30c22b2c111157a2c843638b010eca074c0ec816f137a4c8455343818b223312088c11107024d5405a43818222173c0e981d925b602d43c8875701fe1afc9b087792ab61bac2b24111935e074c0eb81d902de29143ca85c5031606242c0857f12ca04449b49451118e0e0429ecbd10b522faa1c0d5872b2e0edc6568c5907022db2088d44f229e156c6ca8cb1195e33946458c5b17da147c088840322420e5c29e9321175914f617f8755023623dc489853d07b22142088cd2d295e044441e4cb19b2a1e54a27914f2b5632c46598a6d295e44843ab944f02de1afc9a88e0526c20e4c3bc874705fa0a4c3fd8bd117922ddc08d8cd512251fee1db87fb23bd32ce9528907107a0edc4eb4cb1a89e1f34680932107610e061c0925c967f2cfc7534c338b1e30ca618cb210eca2c742c78b1f0eae30c49a883ad1579323e69f829319e915f65808b210eca2b8c7ae891924124654210857c98cb1ecc8704c5d8f8a02d261ac2ff138e2ea2249c49318674da458f4c318d8e26f455391f7075e1de48ff4381a25e0e022bec85d084e2c6a249c7730c3615f219ec33d09251a462fb8dc329d6) (ReplayFast.packedGroup 6 0x198c63c42dba2e210f205bc0930b7a02dc04982db0b66173216dc0b705b6024a1fcc905223a47e216dc5b30427165c0c3c5a918d102de1fc818705b633c46338a7d17ee33cc05b849319a502de21386cf0ece17dc291847709fa22ec45c888d2406482426384bf09da23ec2a185470de213a4323821311be18cc3ff826d016d124e2d9809285b7024c2be818787f2061c16d8bf518c633bc2138f5d1336246431e9209072e0edc3b28c97232a27142ad953117690b6e0c383f90126142c16d85b30eca1eb448d8917240622dc3b283b729ea3334629899b2bf618f46648ecd18fe07a45d14475a3ba0e245e5418787f2061c56086cd0eca11d435283a50a0e109c7ae899b2682246431e87230e9a1d3c9048b752a7a150a0c3c3f9012616cc0c385970925061e1cf876505b61a942cb82d30b4e0f2c0c3932102b234949a0874d0e9631e22d3c7650c322d4a1fcc09307f216cc2d38ca51976163c63a45a78b4e1736651859118e5169e2d385971941169e2d3859717b9169e352839f05a6169c36386a5079608dca5992af130e1e6c48688cf2a7e099c94145a78b2e2d722c0c2672a7d0fe604983f92bae15f46338bf719e61b242d98cd308ee13f445d88bf111a4814a828b730dca0f2c88b823704de1084b1682e08afb16cc29ec597097716a464043f981260fe425d452797c616445ec44bb8976142e5ec85910b662f8a25dc7650b660e5c1db8d9924ba246c48b88b7225a13f43968c7f199e07a45d1847119921a8c15f8b67046e26c215fc3b7119e463c13482e72aa2570425d82be87f3024c1fc84ee8a0f16a45e344ef8b66165c2d48bce88eb16a45eb43f981260fe41cf8765076e165c2d98475092716a463e44758d4a1b1c8a1874d0e9631e4238c21f13810fe62d98187876e165c3b281871eba245c3c4838d8b522e3a0c3c39f030e483c17f85a91711061e3a6874f171102665d1839b16cd024e04c818701260cf63dd833987921ee43419360812702640c380930f761d5c8ee84ce853b54dc8cf41879aaa0262060c6c1053a12c204cc0c126aa03049b480991c0a030204cc099157a2a9c5908b1d16021d941db91b3122e07a457940c18132530c060827f01322af40608b1f16022c840c38a49076e479c48b87db108a149a0c3c099157a2c7c5908b010eca2c7436386a50e0a5852060c0c1217a0ce2060c09916020ce40c58b0d0a46251c0c38797067a05bc5908273018252e45418ae281831b0458f8aa70e9e2c843b28b1d01821a94ab2934087032594abb433d81322c7c56883390316164c586433981322c7c5538b2116021dcc55e4319922e22dca90857a860304bc92d427f8316537a060d5ab092611ec465409981824d5404c41e7878225c49a581c904fd030604c954b0169026604c936901822f445f080c10132079c1d08e0516ed079e04c8e0501822f445bb811b0eaa026435f80ff17d22fb43ab8bdf0a3e1d943c880932942079c2d3876d177e0c0459e83cb2b8a4c245608bc9084e23e47af430188fe46cc48f87df1236233c8c789190d8e1e2c17383e707d60d940cc87830c7a14c437d86750ce21a8c27082bd1b862f94256954d04460bf418c8615052619e47e741e78d7e03fc5f68bdf0eca1e2c1d9956d04de12141638bc9071a2b04213891929d6529c90482fd2a6d03060608c8b03ce0e02060c09926d20302113c397140103060f383010132079c7028397052a089c0604301993a31aa113c3b70d8e1d948d989bd122e05e40f48c7683cf02649b481e7191602640498ce5060232bc28f875701561e3c3c88e05175a0bfc3aa822716de57149848ce118b617dc3b387eb0fda213490183392a5e23ea113c2ff0f1e49f4720822706ca217c351869119b609dc67043019916169c6154227a4fa54bcb1441e783ce4da404c41e78132079c1138cab18d61b1c1cb8301076e5714702833d173e26f417f875502de1cc428e913c86031d5c65583b7072e1e4460b80ff0d7e09bc2428c470a22139418083af0796436a180c3b7169e0f2ca508f60844f079c04c875706024d341cb83b7044d0c2e33f89fe844f1d9407f91650d8646c448d9203122e38143c893092b8a11fc35e83cb044e07a45d48ba71716467cafd899b04462e9431e91af051a0a6435582d6844f1d948d88917225a246c44682ad190e30f45c88c85133624844de89cb084e090c33f826b098e089c185430385fe1d541db962a8603026435f80ff03ce09bc24283cb24220c041b683af10910c061db95ab0eca46c448b830303d20c046434303974e2e1cac9863717150c066048c3d190a139431b41e98a3e141a0f3c0990126124cab6875703ce32ac5af82e7072e09a494587af07ce23941b287830c7a1bdc3518ca70cae381419e839b173d079e3b2956d092602640f391b1122e07a45aa851f0a0e381459c41e98eca124cab691b1123e1f7c48b912d1236463c1cb86bd04d255d4702956d07f20b9c8c983e704460d945f741e78eca55b42498099012646c448d8917105e079c5aa8b490a3e141c59c83af060a0db4a9890830c7a3d645b441e79c0a55b424982690eca0e6c8d88ba913322654ab38b8712360b9c942867725161a9c46783eb06020c0cae083e71b8255440f481e708ea11c412784ef0f9d13f60bc94da899f2a4c4f64483879609bc24195b48183)))) (q (q (ReplayFast.packedGroup 6 0x1fec8ef81791236245c48f8a29144e311489687df13960fa414e83ea85b70b6c113865685b7089c16d859d18e90b6e11382db0b3a2e3216dc22705b616745e642db8d7a1db41c981eb0b3a31c440186c7076e0bfcaff87fb1236245c48f912d0fbe17144e583e907d630e45068a09053b19d433f83691399089e1138637044e0a742ce8b9a853b16a42ce8b750b3a0edc5cb8757269a0e4c0f587650f62247c3ef83eb07d2092c2ce80ff0f2250ec175829d26122cda14ec6c70eca1ec448d859d053a44dc2af85611322263459b8b890fb25714501847917290a762758b88844f0a7416d861505b60a7411385a10b162ef2113c3a103d61d9417f83b707364cf443583e906ca089c07f87570f22168424c830b13ca120c1e5810e85b70a7416d858b0a850b6e14e80ff0f220b6a185c5d10b9d0b6e0f582db0b3a162c5e742db87421d9417f8227076e0e6c4e287b122d64cf463e8b53122e21ac47286c704de4c24a9f912d07d60e1463d830b06f90a763308323053a16745ed429d8cc20c8c1d080ff0d7e1d5c0f587910b3a0bfc23f8c9910062d6c13784852b8a310c16d84eb2b8a325421391650d8628941e5841f02de062414e885f111619c41c1429d944a468c14e95fb0e8e3244287897c883f109c23f85830a5614b414e888b11d212fc262867301661be413a82e3298200da14ec7450a3a109c3b3920923460a72191c757269a0e840f583230b3a03fc35f8bd70d8e50ecad08b3b123609bc24295c5079622349018bc7158213ac213899b2bf6467c262863d17a6088c05991af051a0b5a191c3a103d61d9423f875705fe0edc1cd89c50f6245ac99e867d122e21ac46188e5241244b41f4837d248e0d9433d816f0b8a160c319851d0e8a1cc4191841f16ae0f2c1ae81c71e4d107e20f85db0a8e1bd220fc5d309d615145a5812f083d198633085a68ce319fc25f46618cc216842ce8bba8cc30edc3b287b1122e44b492382ff07420df433f867b03d64cf443583e906d20fac48d89c522d61c042d085c50cc2276460789dd1399199e2758c7c8cc316745fc465d8b42162c60a46578b42167460246378b1616745c741b59cfa06d4797460f8f8a1b643074633a75e04ac296913c88f3480c4468427233e12fc2628479286918661dd91232bb118562d0858b1845184606495448b9b162c5ce45a98b3a16845c1456f8b4615ba2d3c59d0b42304a2bec59d0b462e641cd8bd88adf16742d08c108a8f18f448845438b3a320229ec6a31191145e2348576863309cc18c44158a46145a1fcc18326aa00e21e2c3c50356066478a43c59f86067c79143a7abce06ac0d78e54860315cc4b441879d4e06d47ad4183812616ec04985bd0306061c1fc818703060e9c0c18039078a148c18084770829124e8e1857a882b4d7c92a43c5830e060c1e283f98af23fb21e2c18703060e9c0c38183007216445ac857915c2148c23b87652b16245c45b857b02de42f2180c57915c1061e2cb8183830600e4049818729c216cc6518c5307f2334c3b28f5d12362464901920924aa0c341e2927b060233340e99535233d0fe62d98797078225c41868cd316ce0ee45d188d3288656b463f438daa66271a195c5090d6612ca0c3c03929c2061c2498092859b18f400f4187830600e404983c10b66061cb06832b0b6609cc1d2913323760e347ae89170fb6340c2d483f907722d4c1668c7c87f3070481681af03563abc7b28293012a0ac2195c2732a4a2b82166c2f30dbe57820c1c18329c200e20c1c09300720b340c14319872646620c1d66703060cac18c83a78af21074639431988ee09cc29183191eb90cae0c185791b490b3604980390b2e060e0c183a50b660e845d1418384e60caca928cd318a6328c1d38c2119463d7448d92030da6290c13987cb199e0b345b387e903060f1418691db224e46ec2938a17006e1b94666899b2bf618f420a8cc8859b09cc1dc82e7059a0d941e0830d2376074c1ae43a799a611bc7ae891b119e22343e58ccf0d4e13941c387272aa2571c2108ccd16ce18f4894432b8b6614f419585b30f96150c1d383c50da609cc4868905119e44747ae8ca10d4a47ec1fc8c9e882b105453145438b66150c1d3c5a918fa0e9c5c74543920a44747ae8b9d19422d743a783b90c9114f62d98ae08a4f227c119828d228e0b5a277c2b9266500e601c84ef0125142e36984ba83d31d941db81e924b90e161c28c3a83d307a448b45078bee15ba27ec7c7099f1d5c26744bb82f212ea277c7c70eae3814267421388ee084a276d5e52aa10cc63ad833089d3199c8e54385876e0e12118c2310cc218d2263c2e70d4e0d22198c3310f0104f64e19610807300e405bc5bb012502665db813c8073024c2de80b70126026401c4301a22e0c0491944bb88ee0e5c109d5b12c461fea04cc5b30dbe1f2c46a82f32bc100e604985b30426149c10980930b6600e45b98cbb18ce334c27e88bf240a575ca824039816e02640bc84bb189a2d8c23b8865072e00e225dc765097613f445e891d076e497225dc87516a102660498ca316ce1d9404c8c530f960e5c3b288a7122e44b448c92091236480c3ad83bb2bb21cbc4e789b50c7a23ec66644938b6612ea109c093016e13bc2d9853d0b66084c1cf87cb0eca2b8436983b70ee646c42cb85a9122e2e3c3ed89cf108a) (ReplayFast.packedGroup 6 0x12f634293611df21a342fc85fb0e6a1df42f8878108ce298486f95e111a912ee370940489331a342fc85fb0e6a1df42f8878108ce298452f95e121bd06be0d7889088f33f9c9e7937d16e110e62e885b70071107e0c983f38e6a513c9e7878087a717942f085e70006100c6a5938911b233421e2c07100d6146a1dec02500da049a0d2cd731ada06946c643a9853a072c4ae425782b2064a0d7c199035e33ea0bac74302ea095c1af43a7a6064b34971439ba1fa176487f438b9b0206646d0438582b2078a1c0cef90169088669382a11a5646a411043479bc633f46c581b31a690b965108b3e83270fcc3af419181e645820b6c193032205b479942ddaa521e8214fc443089a389a14ac4d304e10a2e03e80812731029e00680a7247e133a119c74512c2036c24342098ada47d2102c2dd071506e66fa810c830f061c0dc81b71cbd06d60da81a5036e3c720dacfdd033e3d6a0c8cd87033a3f320b6c1971e3904464fb811082af05244714119823242da09fcf4b03564012094ca0f214a41dc15d8eec82372fc475c4119a1663bb485684bd1fa9029e05385b705c9003605385c30019036e102954e801b00343e580da821b18bc0b640db98ba003205fc2490a65027e2d58498801b00342e180a6813b1a5460c400d801a4ecc08d851d0f9a1d5c9a880a70b9200340e6851d001a4b4c13880a71e7e046c3e6879f07261d5c3c88f03053a05040f281c1027e02743bb92d52b0a23ac072809f02ae20cc2ca943b1b9a09bc16b82a5069608cc4ce915112b9027e691847d297e086468a409d827e1f3411487570f220d845d9835d0f06088c3a283810ab219b48bc8e37208a285401986c31066165405f94b1158212ec65f409789d21f42019c929295d0036053800d0066147404b809d045649640778f2b0b9245845fe81290a52156204ec2291e56193c2e48bfd021a510a04bc51d0066029c67a8229001a00cc69f80ef19ea147408d80a7012e014c21c808f28a60a2c14f8299094604343e680ff023218ac7c9874512c24bdc10440978a3a00340198d3f19ea046c05385c90f9a1d5c08680ef0a2218b419c84a30f06050432781e307960d3c1cd8d608067046c28e8545275e029c08d851d04521f343cf87570f2200341e9819101fe025c04e809f01223e7c20f85c9005a029c29f8511106a12d406680f509b20a9476480db00660f2c6e7815680671364483803329920df453f83db075206d414a8a7908f10a5622a824d077a47b42ce9240806755b42ce858b1b9a0ed45e7400d801a147408d8544801b003428e811b0f9a1e443ce82930066083469f40338a3a046c3e6879d0f2208340ec80a7001a046c28e87cd052620f43cf89070b923cfc0c894c713ae0edc1a3400d801a00cc63093af045735046a88b42806700cc28e811b021a1f343ab820c8067003441e84d90a3a055c37980db0eee0e9c69f83d703b2241a006c51d023600342a18cf50f9a04ac7948033006200ac041808100f602c4770935104421342006c51d014e08a428e811b021a1f343ab820d0a3a150c006877717f6055e1158294801b150c6a380a7001a16742c585c90cce30ea006c11b0a3a150c3e683c51f820f5c2a39257053207841e28fc107c613141258157023614743e68757014e1e0c6a380e10a7e107c63685c9070a21e42828819102652248f68f97206640dc00683f51eed151e6e58fc7033e3c9a2a1c51d0236150c2a2c7cd0d7e2e122a1c0910a3a046c0c887cc8a3b16dc05341918f3a0642268d2b724bd131601e803f1e3d126653c8c0308f3052c78243c98de613e20abc5ef02ae0f2221cc4d10671107e0a080a687a73cfc05343c9a01e053c0a98f2e877b0934aa0439b8c721bb21cbc0e922c10e165d68b8b17422ddcad584ba841b17cc7949259041a52821c1c5d904290e063ba862f0bd10df615c843908b241144e8883b10090d1e4f883d286170e84185433988b2146208dc5cb014f046c2e3811b014e066a191cd1b0c0d029e0538636833716f4049417382c24272092c1612885029e08d883102360e843c985bd012607ac05386db1a9e28c41e481d906460ec46c58cf52886058c0b2887116fe1c4475140a7823616f447683a10f260f3c9c1868d014e28cc0e092c7244a0ec4870909b1fba0f5c86292d502ce03aca21819b1eb5029e08d83cf0b7a024c0f58173091e0e843d58323204240b41d88377061a42f4469812503ae074c7998edd1f164ff440d881510ce30bc1de80a7056e3a041499004864752d40b9c1730236089e3dd8339099d05ce08d85c7068e060a08dc2270306168c08d82271162060a08dc2270306046c0b9430b872e0e945be41738b4616745cc411b844e060c0b9954b0236089c0c181738ba202d208dc11b044e15bc0c1411b8236089c0c181730b46167463941738eca167423f86b50b4615f450e8b59070205ca08dc227030617443e6811a85b70734870411b844e0ec41d0818303d640849d98f5b023607ac81081cd0b4643841db8bd8844f089c1fc429d80d627e2113d369053a20cc9a78226853b079c113c22705b60a742c58ca4853b0b6c113830b053a1972185c58b19410a7616d82270b9a0b6c113829d0b162f7214ec3a10d8e0b6c11381eb05fe200c14e847b061656d45ae430b82f21fea14ec1eb10060edc17f83a10d8e)) (q (ReplayFast.packedGroup 6 0x4a94327848f004e15ac0d7820f0492284c57b864315e9092600685f90a72166c593420f8baa38e20e1caef02e2070a0d7c5f915e62c6458085390385009600b8737004906ae07f80170701058e4378162831b14d49c241638006100c6a58017001a024600185f92b222bca012c00d0006100c2358af2802f009400b87350bc61e02012c0170bc6005c01287350efa024424c8a6104c60dd4480409189c200342fc86850bf61cd43be8b790c7a298413190df0d0214244b5894f121e24fc49a892f0ece109c2378264804b1cd404880250f0104f64a5893b081224ba048c0170bf21a142fd8735004a1df45bc90df0a124d8466840258bc6005a011c29f0005005e39a80170f022dc43e5937d004a3f9c0128735002e1e043e58b7100461d0c8bd937918aa2dc49f680910279009639a80170f02008c01281630006100c34a86850355058e3a18162804b005c01287350f021f2c39d87350419009601187430e6a005c3c08b710f964fb48bd937918aa009409ec00308061a546964025815a064a00bc0250eee005ca9885f2804b133c00bc0172806008c62a4017a806005c01180248093001400184031c0634f46d48d5b13d2092453940258122000c20186950a0603b46964017802e388c3e587c700461744a0180250d2e1d0c1c7800d0006100c2fc85fb068a29a4694942f0c7e129c3f08e38802f1a342fc86850bf61ddc0248103027a0a3c38d801721bd04f63bb80230ba21d0c1a2813c809317443bb8d9f00060fb471d40258006362c7008d3d080e35c2011c0250f96008c0248b7126fa3f9c012800308061a54342818d035712c40c9c7c719a1063601180250f9619045b8937d27da000c2018695279234b2055d3f527fd008e00184030d2a1a140128023052612c43e080ab0f8e00342fc8cd102de127446a8acb125e2b4c56c818f0c365432011c0250f8202ac3e3800d0d2e1a14011818d16e218f4152937903261d8c36691f91236480c31382230e862fba0c9c7430bf217ec591880b165906360c280238006100c6a580250f8e1d0c011818d09a236aa0c6c0250f8e000c2018d4b00460db426883b0830b0dbc1b68900809300943bb9531004a1f1c4b883b0804b1cd43c08049030a02543f38293004906168ee80490ba20a3409e41758006100c38b413d801a000c02084030bf238ec2358d9f1b7635342268151154224e457a80f9041e48ba024d1dd0e6a1e042f9804880cf25c4b224049801a03fc1c9800308061a342fc85fb0762489c055846b1b3e379457b8af515f60f6c52a4017a1ea11040068003080638ec2358e2b1a9a282c6b3400d801a005c0e78067002e003409e95e3009234ca033c01707a6019c0e28017001a0f4c1148175027b1a1400683d3002e4db434687350e3609143bf93ed14e9019e00683d30452005c09e806702eb453cb25413d802e073c0064067802e00341e9936d0d1a1d0c2fc86850bf61cd438d80a7048a04f43bf4049802e00341e992c4802f012400b800d289e2a0469c4049801a005c0b2804908ca0f4c1148576802f06141e986850eda02d42e18185068e012426280ef254a123c0818005001a11941e9800300821a5c3a186850bf617fc2fe8735249226bc96d8577196a4e740ba93e70286110c1a08a6128121dfc4b388370e261f8c03392dd002e221425c92b51b45061600683d3009211941148cb503261d0c14c8343014d05d66cb81ab1a85012600683d30006100c3428185009208a4a278d4b0eda2152088c6410efd012602480a7035e095c5e04049814e00340ba87790e86058c342868d00920034149871907a605d451b87f70b8e1eec088418587a6029c006818504522f2a0c2c19307a6029c006868d0e8606340eb81d91a6e06142e787b90ef20bb20c2c003080606146a58d3a831b00340538743098a05d43bc8d7e82eb029c4e7804982ea00343ba83d30092063411483f31a090636006817502ca11a41e98576809300340b2877508d21dec1e9868d0e8617e434285fb0e6a06341de8577009208a438d833f04ba58420c6d259001905d600687750ef61a343a185f90d0a17ec05389c3068658441a0871a82c70cfc14793dc801b09145b8800d02b205d2012c7350efa098c19a90d1004a058c3428901245a298492a84d92626134a006c18d038206341e9800d0e821d0c39d8735038e0ea2006c18d07a61d0c39a95850f020034176c343053245ea0c6c18d0e6a1e0c122c36d014d06361228193097a040c0c68777272a0d6a122d1dd014d06360c984bd01fe0244081800307a6100c34a87411a5a01fc0c68559121602d20c6c193097a000c20180910d2a34b426c94af004603b4511807f1a76514c081809f000a107c22680410e861cec2fd85ff0e6a3b0426f939d031a1e0c4b382450976019c176889911b60ab432894cd130a27549bf849707910636076807d01fe0f4c3a1877727da4f9c3df8dab031a173a26cc68d0e6a1df483593ec897b0f4c07f8380802f457443b801688f33844526441f975e366a122c24d048a500c6dc43d387a611e425e841f035d134e9f682fa897b11e421c800308061a1425e85dd26c2134a25ec3d308f212f41e9849908f310e41e987c70f96177c2f184d9032611e40d744d98006100c269cd4b004613460c788d4899f47742f944c58aca4f446b5819d1a69) (q (ReplayFast.packedGroup 6 0x4762092c6b50411000e001812482e7000c0b940c1800603021dec00308e90ea60018c24871f000c52743898006358214dc00305350e06001955a86df000c357429180060a421adc0030bd50d1e001873c868b000c207434180060e22199c0032c790c96001897e863b000c73842ed80063e7a163c00322c90b160019308853f000c242429580065142132c0030995098e00182c48227000c08942578006512a124c00328fd090e001903c8463000c97b422980064b3a112c003044904260018108821f000c087420f8006458a104c00322dd070e001869e835f000c3a341ab8d4a571a0b1c63d02c50656359936483271eb48fc87651609063e1dc83b7150d063636f95d4830b17442db818280870c141af40318062010a0bac5d1030505c6a9880a682c7088cb19413d800644e208ed5d3156d04464f18afc82071b5430c401b8796006a07fc5e5052903e60ca929a8177033c05d40e58732565a062c1412af102860a4880e802f1b2c00b40918f8e0822033c6e5046101260258a46800f112c003404782aa1ca200dc26f058d005e1da919280231d9c32f400d98162954606400581ea11944b440038022001400680030806005c2f28d4b01f1005e008829d0009004600b80110d0a1db40234017802e179400240178006100c6a5800500221a143b686950e82527446a4011800a005c0e78010802f004400d8017000a1cd43bf85ed258a20142fd85fd004a4924006868d0d0a592c9b68f0301ca1c64b2b8d37093a2b5456b89e113a9005e00d801104ae001400b92c526da22ba00dc0110eea1a149b080030806352c00286950e82005ca4e8c1c802f17840024011800a1cd400880f3002e1e0c71181672925005e00280110e6a188c3c0811d06b5004639a80110f06190400887350f06388c00d800d0006100c6a58016808f0314002401b8006100c0028d4b01d6561495281928023001439a80110f0203fc06285e70009005e24e8acb031a000a008c77723ba019a002c049000a1d0c00b8091067e00440238165051e1a143b6801b1fce000c20186950d0a12d442a4091808e3cac02480051155011e00d80050092005c00687430d0a0d041a1831d0eda2abc011caa10b362a9a00dc0110bbe001400b8df2800b1a5c00b874300220014a27838f278e1a1439a87790f461dec0068003080617e470384f3004500161b680170d0a00443bc804904be05ac006800308061a54940800526e2352c23280a114a100160249281002e1a1439a80110ef21e8c12f877b02d6003400185f918aa03b44c1856b0c260244232801b008e00844478d9f000a277c30240058ba20012048c049002e4a0462a80110ef61de434686850e2a0124940801704be0242050ce071a9a0c946dd4091a33a449c34287350f46000c20185f91c0e35346dd84f3145a0c945d84049802e4f740088779002e367c39a87410e86381c1f08c5e802f000c20180170122012400880a101fe3442050c0110bbe028434293610092344400840a180921cd408880110092059439a80170ae628d4149944f0d2e1a5405088570ef622aa024c0170006100c024809185261ff2024c011004a005c0248779012226bc07f828d0e860d0c1d8818f0169024602485df0021012600b8011004a0034342873526c201244d781030efe05ac0238090820701243429361002e0034530809181220a4c44e849d159501260088049002d0016002800300824f040a681471a6101262b98575001a03e417b800d009103e600185f90279012600185f90bf6419471f80f91a99005e0818011009200944d780170f8a23d405a40178022012400b846502061e3407f8c488207004400b84650092009439a8103196a1dfa081c5710021005e081801102c61a1434687190006100c6a58049004a03fc3e687f7002d058e342868d02061c6400184031a9601249b08a4d002f28ec00b8c868207012400880250d1a1a1423487750e364df42bb40498022177c00885dd009103e629d817080931a140088573001a000c201868d0e36352c23c80030bf22be4592840915ad00962b68228802f000c2fc85c0802301240d5801116e2005c006800308061a543428fe7077a0204425835b09620092024c10300222dc4006886f06b6097407c8048820700445b88017001a1d0c081917b26f20c7455341038022005c1c98b710c7a00343a185fb020613841ad849513862c6c58e8aa701fe1b146848b1e8207003400184031a96024207ccb7114c217546f783e31bc102ae38787cc80931d0c1a181751471009e4a293c0804b21bc0484023964e0e6455f4011a4fe003400180ab02c606ac01287770046366c69a81751b3a1134013810306a6120467e8d851a324f1412180cf0021009e0018d9b089a00343278d53004e282c6cb4023804a06ac0b180ab002e000c20186950d0a03e43b68023096a09246994023802e02ac0b181ab004a040c077868501f21db43bb800d2806193c01380230d2e1d0c2fc8685068a0a8c02481af04be2d8438982fb041e070c1e38539285d03e63bb800d0006100c34a868504ae03e425a818526d20f142fc8091041e05c429c89650b0a2c3a0c2c777030a03e607f80f884af000c20187410e7617e439a825b0666331a0c2c00308061a5434284b5030a09265b0871322b103e607c800d0bf217ec07781030532) (ReplayFast.packedGroup 6 0x3640d1808b093602943f787f9140622641e384f509f242b425c8535134a001c1f79445217502fe2a090b31faa03ac0e58eed1a4202fc2478497069d02fe2a090b30a7e11440a58161009a547c25c9121215a14d40a18923217602fc82982af049e424c19b93b2855f01340a5804108a248ba0cfc02f07f634b20a1c085047610dc1f78a5280e70abc0e08fd5033e051408085e5216e174408f8807101a280c3fa85e12172114490c853f0a8242cc1e390ad092e26ac74d80eb039634840a18072878f50548908eed1a42521a1a7d46121590abe29b85e121710556802834f0bba055485c90ad0b6e0aba0aad005012a17442ee90b90a6a11340aa8eed01a207bca128fd482ab177485c90050ba2379c0eb84d51faa05540828e9b0a7e150494e90b31f1e11643728f370452514a1a7d005032a401404a90b701be1744a1242af88be17541578e9b095207bc7ea834f2166111c2a08105083e16942c69151099255842c1910119450abe0aa819583de3f520aac1550baa025406b81f110520abc8568827102600ec04587f1091e06547ce810111263b5429f90b3069f13348904195832a05540f88827140620ac0ef90a503ba0d5c77693c1287241dc1a990931cc228ac78590ba855f113429a941283df074c7ce81ef03b20abc79a8f4b27fa3d2c0a682af012a20544098809104e4aa464d8537216e42e40b584650bba15dc0128b7a865705647ce409583ca04fc0cc8fd50362426c04a82af83b20aba190c34f20ed0c7e2288445089642e485990ad09b6153489042f781a207ce0ee8eec832b113422390ad21660fd4949415b9bce03bc25483328287050c2f290b68287056c0b4816102ce050c85c8f4b0a6e114469090931f3a06548298d1b063e0a6484d419581f645dc19095e880e7051407d8a73023e08ec4088aa911664884856406993ea3dc2014c02900d219a433185090d6611f2014c0730f9614242f881f3135a015c014805500d2198c31e87cb0a120654956856d0ef64dcc1af961d05fa0c346fe817512b624fc4a7894b127624d43a583f283e701a43e5850900e619ac4ab85f10ede03b4af0866305ea1deca6887d1071e04f45498b7e80e701a4334866b03e61f2c034806d05ee5784075850900e6534217bc7cb00d219a433582f712921c0c95682f5075211fc1e3895b060325042c7893a85ef01a4334866b0f961dbc3b881f300aa015c5c940698a121acc3e580690d120cac25682f700e200a420d828f20490bde3e580690a121a2419580ed06021ce417b89cf025a4ab414986b30e2a1b7c361869305c607341028439038e2a5c02d8363076a088c8d08847225a21fc7a98fa50f0e4aaa180c77d06021dfa17bc0690f961424344832b0d6612b42f882f700524dcc147804485ef01a428487cb0be215d42b982f688f300943c140898dd21ee2024c0890096035c01d804927810e7e37586e520890dee2b687f685df133493740c5818a0bbc5e84373860e560a062c39f190e0dec5c88305018a18f41b983cf06da54c48d387f686e7031431e837b17220c141cf836d139e54c43e6879108f103161bd8b91060a0db40629557012503161bd8b9106da0e7c64386a119160edc2408393093214c46e088e70e561d94896837318d603145aa4499873e321c1bd8b9105ce2d541d780c503062bca240cc8b06f62e441b6839f190e12041738b55092b0f2c424448186f62e44182833f04160e7c64383b70d4214c46e088e90e4221f43069083190511e61d78469868245ea1cfc39f19161efc2344475939e2f2c8ee8669263511a6234839f88ea2bcc1cf837b17221a841698b55076e14046428a5514b911d61bd8b9119121ac43e287a7012600948ee4469a672322a1bdc31708f10bbe79f809282f317242db84750b86172c177848102f2315c2858b1c82f30edc0bc8b19076e05e4234837b0ea63814553437b8d4617d4ad58ae3076e57fc48d878f08ee237c46e8267076e57fc48b88b71236233c579933f0a4215ec1bd85072a7e2c6a0bcc179014d11a61db95ff122e1f6c24a84690732580a234c46918b1125639187250e96548c90944818b9616dc2e185c908ea0bbc6608cbd076e57fc48b87db0902330c1cc874b2c0512062db85c308ea33041db95ff1236172c2e482ef197a17d462786a3057e2d94467882f2b5612541d7826f0d7e31dc240953f197d120635187630c7e370498e89da85df0bbc2408495814e2c32242c39911e1120624083af004a152a240c21f23b10bbe24082ef090a05e60bc912b1c0a142c62c44859c0a526a240c0a7163a2a9c1db95ff122e44b47208af307da0bfc29087550a0e52cc58d44758b6e172c23a85b70b96170c6628e051496339a23cc0a715e511d60538b2088d3142c58f441f883e110460d87c708d111ae18b80a688d32b34053844123ee306a220c799083e17440c18acc883f305c32b8acc881f44b43ed89a306e510263dd91f6880f0c148ee89cf11a6145a1f9c5f70ece13fc47d43ed952e2a449a28e05150a4cfc54783e115322a1c5458749076e0e5417f962b0b862a321f0c5c7268d08ae11583d3839a029c1e4c1c7264108ae11594532a8a0f240d28cf5014e1d6c1c7830506da47641a38bef0f06085c5ea43c983de029a115c0a703de08aa1e3c0a708721f240c243c5aa421052104d2af1146))))) (q (q (q (ReplayFast.packedGroup 6 0x7e40ff9053007e08d492490b3140a02342328461216e42b49e183f120fd00be85990b7215a0fc4215402783823f540e38f9d0202052c155801d0a7e071c7ce85412166052c0e08fd503963bb400080071bce200401592d302020734013823911de04c440a8821086e173c1fe85791432029c420402b9dda12e426692731a4242da013c035046a10ea00ec1c11faa072c776808d038e3e7408081cd214a009c85c80751032200400e90b71a424f0ca1c9411017242cc83b82ad097200ac01781b903823f540e38f9d0202009c85c8075103220040e58eed003a42dc9e190b31a420734852808d287241dca0882ad0056154c2e58215017213ac6f390bb0e3a509c82988a31e7e286409a80a7166500be22e842f2176228ca139052805707047ea81c71f3a040401390b900ea2054003801d216e08540e58eed103220040468d210172138c25c93c3216621dc1e392d3215a42e46f3843707de0ff4065838f276657b200ec1c11faa009c00e90b8804f071c7ce81c11faa04040e690a503963bb40f28001000e379c2ad81690056009c27080f3010e312c83b82d7057625d44b78993026e176c2e18549100e27bc2438f3f071e206c462897306ca0bf425b80a712c6210c427858506f24aa411e8326804f05a40008007004e260c2a6914e804f072c85b8d21038e3e740e08fd502023bb40038de72166046408a8445004e10a440c8f4b11c20cbc849402b88ca118422d8118804f200444094572786226c74d90b701b242b200ec1c71f3a040403a88151012001c0e28ec31e950006003807d010207dc0a880011faa06fc0524001803a00bc015800100fa021400380490956009c2ea90b9099a45842a683e50879009e017802b009212a48568041012a009c77680d106ae04140a980010476001c04993c10a7e113444990b90aa23e72024c0271dda00040038049216e001c2ec90b90a9a4b6a024c093012a14fc0688893025d009e082815303ca00bc015800106ca08ec0038de7007642dc0138049253a13741c48b7e804f037c00384a5012a42b42eb80410896009a024c0c9000204141b280851bce08a411886e513ce10f201dc08f09460e5c14a81ba805f04141b2802f011604b2017c01d1dda0d5c74d802b091e0004082823b00fa001c0a980f90fe2080c25c84e7216e0ce435983e5208a42b4227844d2176098485c402b8002041403e8085000e00ec1ab8eed011600ac266851280574014068815302de08ec040807d010a42dc0288049016200bc01584b924e61ffc329803d024e3d2a024d0051d36244c024402fa00a02c401784370a7e0434097c5571f3904360688101273e20641ef917721360a64829405188960d3a01dc08100fa001c01d81f7200900ee0008007136e42dca298e9b047607747ce831f28310006000801d81164012000c1551faa04fc859810506ca08ec040807d00de02140f280011d36341c00e8eed007642dc222941902923e7201dc08500de01f4040823b020a42cc09f81551faa000474d8d07003a3bb400394bc803b035c01d8153000e014485b8513003a12e4a3190ba80a31114024401d800e262428d400182aa04fc859801d1f3a00047ea8051047601f4042800728a602c460e8eed005e47dc06884171e5642b46ae8f4b0886128200ec12f020a054c0f281551faa04fc859807d010a0254000810d2202514c05891f71dda00bc145801d083235745e1858715e104360038c1c80030254082815302aa3f5409f90b300a208ec04280070af217149c990b7178a111406f810d2782209c40f800082ab05540e0900482ab07640f28151820a0d94158413fa16604141b2813f038e05447ea81d1056105460e39005012a04140a9848f06ca08ec0a881550baa2f1498890b882ab071c80287f103e23a6c4138a0302aa42b406c90b7278607ca0aac0510082110c9e04151838e40140688eed0293076c158413fa166022c0828365091e3e740a49005012a02947ea801d1dda04b60f082b0803b3e7411d800701a204b44bb8da72522224c40a84b9178a1614617801d098242b44d48e9a825b3e74003853f0a824b6c85c4117804a2dfa08ac1cb145d04160829092821b025464d410580fa01bc042895081b3001c4d489bb0dba056a05fc1d71fa9022e7818007800e02fc85c815101163d2a05fc0070bc240140a68f4b1bce0d02052c1ef2009001e0529005032a02fc85c85dd014a401404a80bf2172001c7ce85d1216e037c64d854f104e20a44168a0310ee225c06c84b903be07748528eed145e5044a2a9121055a0aec01a83ef215a41dc24b81150896103408684f90c9642ea06cc0a5200a025485b8c9b104e280c06f80071f3a49cc0f940bf800e3e7405f81591e9502fe0038f9d0ba2045c29b80a5200a04fc17b918901fa1042052c007038e3e72045c32b000f001c0aa407391fa07c2003c5e5216e001c0e58d20800f17442f281c10bc242e40398f4b000e02fc85690b71faa036485981050b6e0abc20f812d1d36068c04580a50fe630dc30f412d825a12948fb94ad08390abe247849b0c063a6a082c451020a3f5206cc5d10bca07042f090b900e63d2c00380bf215a42dc22b83f5217211447ea85d10b6e5184a0e8437091e3bb425c951e817f42dc2288fd5020214d48c34007a16e11440a58fd50a7e150485980bf1d36) (ReplayFast.packedGroup 6 0x60a0a8c18315e1052e2e881498f3202d20a3c74f0d5a0e8c8a1413d862e04f201cc039027f174409f4039828e2d4c0a4837700722bc20a4c3cb060a0504243923304460edc63d94772c65051e63f82d30d4a1ab405a8c7d0052301a09fd61f18fd04f60538af0826f18f409ad2b907d904c61db8f3f156d04be17f8395020500ae1738000800b00ac002412d80560cc2095c02b0c45025e0158096823300ac1194033805600ca08bc02b090504560158c00802b00ac00a410d80560a22082c02b1b6d040601594be81f300ac1b740e5805651a2005c02b001503660158988819700ac19240bf80561ae205ec02b12f902e60158978816700ac26b40b180562582052c02b12a1021e015894c80e300ac4a1406f805623aa036c02b127901ae015891480b300ac49b4057805624aa02ac02b125100de015803680a700ac04340439f7e3e2c2ec8fbc805700ac02180a6805700ac02982c312b500ae01580a512a500ae02c892d00560f2c1f68269079e257c36a83930766015c02a82e725160f9c1b2835f05fa040a02cc3c10055010e02b805506da010a015c05312b61d5c02c892d00da01ac037807126d2254c058829d00561eec4af83b72bfe245c8968e0514a2491c0b795a88057014c4ad802b0f4102c6029895b014a254c3e39361005700ac3458924814b014c9b4895a80b3014c4ad8757039204f2029c05302de0164496818b0601016605280e512bd014e052895f00b2254c36386a500ae014c02a90bd125a0e641db837f124a0f2ca7782d706ca272202cc0590b660c0202cc947016624d40588058816726b42e2892f0b0e250202cc93f128e02944af8059129e47e448c92090ec6109c8a6893a8163170c058405980b2015c36c863a816316244a040a58b7a251c2cd893a80571bbc035806f055a0b9c01540958c3a1adc1c3408f8d92572a045c7bb23e90206a6b917480fb1a9c27884ed1c8101e63aa953880bf0c2c1d1839915350146364846f09ca130a027c39b20590106049936902f20102024c36524f9010679f8abc807f11cc20a402f87ba0002015c2fb0001009e012914e803b013c86c400780821fca000c01d200a06540158eed009242dc074801d200a009c74d80d7005e30bc00090b900be3e740a3804d000e0404260848f136e42cc2238ed51032078426a8b7b2b4a42ec03c803f20a50126013802f185e000485c805f1f3a00ac776801d200a01447ea87b5070614fc2a094152165009e00090b9003a401401390b70bb20122013c02b1dda009c29f80012172017c7ce854121665054856802f10ee001c4db947d091e0fbc29a80ca8093001c0248027804e2074459800121720074802805f1f3a051c0288fd5070642dc06c90ad089a17542b4402f902a009e00e900500be3e740158eed004e02fa000c02f003a40145e2801d00563bb4000898f02d60ac401581e11dd900be02f8f9d00563bb4000802f216e263c0b2816b1e964ff47a59093003a401440a88131012209c03e80d71d3603640408fd51aba4baa040c02b1dda00740ea82b080fb017c7ce802b1dda007480283d9266a42940ea8fd4805f017c7ce802f003a401406f802b1dda075c7ea8db1284900be00e900501be017c7ce802b1dda001c0eb81e11faa42941ec9093005e0124449405f805607ca028c01d014900ae00e900500560652024c53f012500ae028802b00be012403e9093066e414c18b8f9d003a4014013881b1072498c190407d80560c5c0288f9d02020074024836516fe0cec51588528057001c00e900500be01447ce80a70056051c06883cf004e0b7c40a84b91042173c2bc88408057029c00e80511f3a0404802814700be0ecc024802b011a034429f85cb12ee224c6d39291102a20840bf8081021611dc36b801d200a379c045807d0492045a045c889240e44b421a85851c822e6a040c12b009101f685c85e90bb256e202fc04902de02cc00e8384809301247ce80518056077c00e90a505620aec1a99076809300748028049104e204c01340499e9603f400e9005029a05bc6d8808d01a207c402488230302014440a88090b0a4baa028c01d004e4012024c01d200a010640b80268057007480288950ffe205c01580271f3900fe14c92e91d3500be00e9005014e065c19a909a805700ac00e802f06a60ac2017c359005702cc01583cb05ad00ae83b801d200a22543ff883f047a414c1f6816f003a40140538d57032e0cec84d4027828e49da00ec1c71f3a07040e581cd1faa3bb48528101004e41dc16b82bb003a1ffc40b883f11c24ff411e90931e96414c19b80a707d900760e38f9d039607047ea81cd214a00740139077005642e40b48eed05760b5c0468001000e504444180bd019a348474d84b9130642dc85984650a32109ca34834d12f500ae77682bb0a7e052c2a092772166206c40c88431002504402f8d21045a42dc3108f8e804f00bc01380412171009e0178027003a14fc0e38f9d03823f5408081cb029615048598237026210f440c8801005500be01382ad003a071c7ce81c11faa04040e58eed005e42e40a585412166116485b8d2110f500be03f800714e9009e0e58eed03823f540008027217200fc11c862100821194230845b005d010600e853f000e281201fc0272172007429f81c71f3a07047ea810103963bb40268007006a)) (q (ReplayFast.packedGroup 6 0x123c03c80270b9e05040f180090dde1afc3ab802d0ab21d142948363046a0154355402d8d7e1e441cb8553041e22a41888100804f0314aae848f00f21afc3c881c1004e0ae42e781d303ae0024016831b0dfa0d74a5580ad05da1d142f4863106f900b6004853f018a5574016848f00f203040df80410dde381435f87911e6a027c16183930eae044c1c094f300aa024425a883514220e7c17882d7019a29fc111805b02620edc030405babfe246c901805b0c5258cc224864713fa048c75689811cb1016e588858515ed002600482c2804f123c03c80c1038205bc0df8041018a557436386bf0eda0e4c0e9802707da02441dc91452bfe2ad402d891b05ce13ac836918f111a233c48187792c6a0af2013c6ef091e01e406081d30b861afc3b683930afe11fc0e0816f037e0104062955d0d8e484416381550172290465a802706ba054428c82fd0ff62ad40bac4eb1859024637783ed077257fc3d48091257e0b9c2ea90a082ab074c2e186bf091e01e40eb86ef0eda15fc062921111f202e428784010826047439c81550f0608bc336415586e20d2c08282d6823b1e443ab81ae8173062405c80bd0a4d031670280a70dde123c03c8e050d7e031423f876d079607840ec8275227a01ac296852b0d261bb401b947b0532086425a9429106903161d9848f018257fc48b912d26aa3814062811d00ae0552062c48f018238149aa83b32bfe245c89680410b0a03140aac3cb07d9054637682cf05960d82060c079037e1bbc3c88aed0eae4ab402084eb15fa0544585855d0b0a2c5c9a6906d1c0a4d4c558820d158e1d5417f878f02aa2cbc90880c115320b9c0ba802725b6577c17d8a6d0532342a0bac78304ee18f46e28b2882ab147c2fb87671141054657e92ad0082170c2c28b1681830d943bb927d026901e60408151037e03045588791058a2a6436582e705860eb45638e41076a09a4430918f2342088c2e48b0b00f22cbc371834929a61a8c59440798f220b1454c83ad158e390442f82ff0f1e01e457e40c18f220b140df8a990d9611ec377875b075e0c145e5834106da47641c78afd2a62095c841820b0c7a1f449bd8b290dc61d4406084e10a7905469aa8081037e38142e28791058a0fb41dc92ad0082054416195ff0726245c896858500ad0546552812f1575015e02b8aa0818b2a9455d95cf0f0d0246afb891e810338149aa808106ca029c56d8a9d15661b1c06283b724fa0fb437583cb019227248e94081837e02047028a9c810302040488a890eae4d4c0978ab28123024435f826f053e2b3c092c5850019024604881251c0a2e1a092c46b008102460488e05014e2a72048d355012203161d09196812302042358ab3076e003404889c5159902060df8ada80b345e445182a880af1e1c55b400d801a060c608400d801a304c0408bbb15963cfc3cc8154801b00342e587f700ae304404583650f760cf45dd88ed001a2d1493e91f71705015e3cc8057018a16242e3813e80af172c0ba8aca801b303c00686db00ae171c9c187bd1839015e2de800d8302015c02c8b4518260494608808117760ee43b09609001901660c08c0f00b22eec0928c110102304c1e68d4e824b4da4607405986e6016409f8c0f2566068a02ccc0f1776016460981510391016660780592c5e304202ccc0f0f861e6460e4057981e015c60985bd00ae304c6a783b30f7e183c608885d28c2185c605865b00b22eec0928b830d5250dc7168b44824b217432d875b14ca1dfc2a692db229e0dd44c1405980ae3ebc60940578c1e304442e94610c2e302c354874b069a1b640bc8bbb0a0208d45a286d5032a031409281b908821624b12813f0726015c02c41b982f23cfc5dd419582f22eec2db87cb10ba196c36c86b5024a3cf49b283fb0a1a10da0bcc60f182202061db8081122e475c6068179181e06540dc8c0a82f30edc040891723ae3034473839903761b1c352942d092216045a2408187320edc89687db0f1248744228b8302de302c04094e322ea0fdc2c18178837f381405341bb8c7a06ec60681bf181e18fc6058ecd030106fe0dd8195037e0726608885b075e06020dfc3b7073200320ddc1c9181606ec607860f182206e6354837f037106ee0e48c0b0c7a1a8c0dd81bf182106ee31e81bb025e2e0c3c8836d2a620ebc1a091fe839318f40ca8c0f039230448389461257218e45a28223002e211c8968e411d9a2e0a0e4c195181e1a940dfc37f03774ae45a241b98a022d120cac195027e060c0d1cc110b2e2b2a0cac195122e0edc8eb928f181906561db912d0fb6060c608921d0f1205bc5c1808129c612242c141839c0a06060538aca82f304fc2cb8151154103e616a80f882b70504a81415182a204fc2c480c5076e0e643cc859715f216ec570904d12361924901874b15ea3b34238863d15ee1ccc0bc88fe82a304fc2c480c500520b4209fc151018a00e409f41518b6e17440a8803980722bc40a4c3af014d00e601c82c318fd00e60ad8bcf07321e640a48c81027a2e3c0c086a9007231e20c0c18102b62f3c1cc83b705a62d4c179826f265231e452a94f718f506060ad8bcf073231f4352814919020b4c5a9813d171e0db424a41498b7a05220bfc6a507320ed4173817f10da239c1f585d72aa105fe1cc840e82b7472457880a7075631fc79f81558b46) (q (ReplayFast.packedGroup 6 0x28c2e88021017b116c2bb40a3a04202f406281d306a23f7487081dd1de6028c0a68f5b06da3caa051c6090576028a058ce090681011e86282470162416a010c0c5018e3d6c2a790ed0aae439c22390210a7e032405e81d303be3f74870804701fa0f6c751909b004255bc2b340c981a2077477940c78aaa38241c78f2a818b077c63240bd82b2074c0b640b987ae000204dc0e31c120a3c142829720b6099494e8463055a0bcc16490ef134205f483d90e521ce07ec04d92a325e902de70480df01ba0344875909b1de6514c36084a3050a0994131929c8163431470482410496093c83d909b21de51b414840a386a641ea04fc447089a439c1fa90e480e30964038409788be12a4a1986588043097c22f80f5004102461298070801711840058ec904ba00d410080e51aea4c3a020c079008202d203cc5c30125018604b809f0072123c46a80610b4a16642d9807880c300e40308afb0116246c46780a301222fcc1f640a38b26170c578409f8072028a048c06108de1b24048891b111a233c25f81ab0b4a108431e809e81472cd42d28afc812f00e4247809715f6028c44e8078814700e424785b111a9025e2de85a50b3e2bca01cc0610d7e10b43cc80790d92025c045891b111a233c9ab8bf3266e10841f6863d0072166404fd12911fd00e63cc80790b86161c2cc8038812f1afc21687570f421eec3cc8079012b166457e4061812e2bac04a8aed0f76123c3778061055a0b9c00095f30162102419e8ae3153e01f455a4061812e2bac04a806115d9025604886a70d8e022c48d88cf013e0254573409f812e2bac16183ad156a0edc04b8aeb0122022c48d88870d4e233c36386f90dea18f43ab86bf2bb62b9416183ad156a0e4c7668a9f0c8a0bac174891f0fbe245c89689331262272c33f826d077e028c3f9842d0ca62b8c1b481ed07d1020604092bc8123139404b84e5091e27842708aeb01622bb404f809081631f1c519837b0be1027e24784e515d627843e3923f13da2ad41c98add076e0bfc3aa962b013316dc02440978b4a2b72040c905223a022a00cc3cb0dde1eac2e480c90b8a218c17180972b6a00641db8081058a16ec3e68e168033006455d409788f6020605b808b1236233c36387ab2b922b3c040858915b102467028a9e8117022c18686c72c0a57fc3d683ed076658e4218408b8116024204ac6f52aa204da045d5ff07660ee41f6826f01161b9411b911702b60b8421980c70179024636391b90091022eaff91f90fc901e60208b1e807700ec58b40518ba21e64463404980922c240288b0b0b7a2c042e3858915fd01260288b0b0f7601e4476804907d901e60288b0b119a2c1a030c7d307c101460288b0726d22c240288b0700f200a40308b0080f32c2420f808b07da01e4581874b0d5a01445838ab9076e0e6421185011609022e356837f157101e63568ab900f20dfc1f6407980a22c1c55c8079076e19545828763028e3eac551407980a22c1c36686551609014603c800316022a8c55c809107da014458483950dde022c56f82ff077609a438095d90ec6218458292ad0dc6131c20f409180f22a8c55c80031602024427e8b0881230e541db86c70d4a1d3c211878909222c14473858081172c1c0458b010122000c585409180922c1a045c08b0b7a2c2a045c7c70f560ee41568b0705ce000425c8009083e57cc35391e509ca38cc47290fd04220f0455c404988122a8c3fb833d0116012455c40799c0a2c24028c6a515720dfc1f6826f07320edc3638aef0e9a1214211890d160a233ca9f400380a2246c03c83ed00060184584407980f22ae41e0955d00f22ae41e08051122e1f6c58492bd29ba2a8a03cc07902fe2c2203cc0511236233c36387ab05ce5724004841e80a357fc0c786c70326006c04c92b9222e2c2456f863d0842162404a8aff2b8a107a001c7ab0ba20144001841e80d71eac0044051919e1b1c353826f2a7e1afc46784f10d4e223444382ad0d8e2c14aed8b030eba161c57f85c515be11bc02884f7077d01862cd8aee80b7161457e403b80b600ec053911280b7016c956803b0b1e029c59a405b807616340538ada80ab029c57c403b814e2bf2016c4eb0ec62f9a013c38f014d00269568003818a123c03c86ef0d7e009c001847f00d6160c89d86930e8a14b429588d3001201fc41a80ad053200dc44f947b0dd9002623f85830a5614b489d86bf05ba1e74035869300124b7477886ab096a0a9413a841b043200da004c52b08fe29b4a5780af0532025c7d34003804e123c03c80c1037e0104062955d0dde38143c885cf0282002401692d304e2072c13a800306360d74a5582230e8a0c441878173296217a44b68b1115ce1f94275858519d5000e78192d302821afc3c88167134e4b543ab800301660464a4a85e91152032c02a83f522f900b624780790b9e05040048027018a1afc3c881e3005a02bc056929d04de016c161875705320a4c44f80b10c5606bc065803b06964c1c822819e80b7050418d835d295603e2016c0c5091e01e401385cf0282078c00480c1037e0104377802d00b60c6c1ae822326321d14a58862b15ce0e5c0ba405b805a03142478079004e173c0a081e300121bbc35f87910eae016c31581af11520e5c822831100aa12c202dc1410e8a0d8c98c80db299a031c08c402d818a) (ReplayFast.packedGroup 6 0x15c70280a700460edc4e28adc80af1d5c9a6839306ee030403c876523d6245c896891b119e17141db80e31c0a029c011805705fe272c1f6916b0cfe571404789ff15ed038e06081e901ad03862d08bb880f32a5403c40c1952a01e407085c70182025604a8ada818303842e393691666123c06040e18b8e0524053875b269a169a06fcb3315860c0c57c405b80b62c5a06ecaf900c2003206dc98b2075035e702807281ab1b4c10940d18d522c92067c693093e4c6415240cd86ca0e4c1ef83d081930f4480483d507b6422a063cad90b6a0182062c77908d102fe1628ae8807300e457440b9959e018458940b7891600da058c6ff0e16070a052c30704e60812051c7bf0f0102863ad91dd0e1a1e0a04fc25504a20cfa04dc165002901c61d88070812317dc366876306aa2372046d375044101d605680be80e7029c032406780524da4b06406580e60194033407380e62a949cd8a9c80cb01cc0328aa480e71714011c023155e01cc54e806126d22ab2039c02300cf2abc033936900122ab2011c5b30045011e3cc87cd0762011c00240679542019c3d589e300821eec2cd8aae80e321fc0024067aabe019c037c5bd0081019e99c8aad0b962a8c27583cf0b8e482c5528aab02ba157455040658b1e2a8202fcad900c22cc202cc8a300b203b4151404d999e544c09f40478f32017a01ec061153900867ef819d1ec9007675781b31ec9002e3ad8256800f00943c04005800a001c04d9020800f00140668e0903963bcc06a80cf01a643ac753909b0bca002c00392d301fd001e003835a80171c24199800789460ea2002c021218a019c00290ed001615740038ea300e23bcc2e8801d1f6202c47ad80fb134e00040e081cd00ea3f748708819011a0adcac7402181620014005956f00ce43b42ae800721d6114400e8fb11eb603ec01e8365008e055a005c01d1f6202c47ad80fb028a01bc0054007803a3ec40588f5b0042001c68093fa800f019c2e880650042001c8738459000a43b400e8fb101623d6c07d8145009a382407981910a261acc24780730a7e157c89084371f1e3cdc87283ef0db2050c529840b0386014c434816710224314090824b05060a0484d4073804200747d880b11eb629640e080c6800f019403385d1000a43b400e8fb101623d6c07d8145009a111c2a08021000e0244079807321ca027c050848f08d60e9a050c22b0a21027e00290ed003a3ec42a084470162281c7ad409181623d6c00e8fb11a022962032c0711de60014876801d1f6202c47ad84b900ca133453890e680cb019c00290ed01623d6c00e80651f6101ce22f807280cb157c2b1806514b101ce11d804702ce014a038c067000a43b40e58a6680cf019c038800500e614fc03380b10126179446c81b480e7019c00290ed003a3ec40588f5b01f60194010918680cb0014876801d1f6202c47ad80fb028a0194228844d08aa027c87590e521de340409590c50266206c42c807305060daa039cb4d030d019e00e8fb101623d6c9fd8021800a43b405885371eb500160028067204200842e8801d1f6202c47ad814500e6019c038c0b11a0101be00e8fb10162346c7ad40678bc2001600280b11eb600747d8806701623d6c00e8fb1000a4fea033c0a7062e0c8a005c11f08d60482003c03d27e647b4053880d204500160588f5b000a118405b4005800a43ac00e8fb101623d6c07d8145007a01340038a050a7e04cc40d881910b2019c862800b014241ec048800101c2092c8f6844528ea439a033c01d1f6202c47ad8145007a0134037877b000243bc07084530ed1002e18b801d1f6202c47ad8145007a0134862828300e20004070824b23da522422990e5001643ba003c0b11a02001487590210bae0102002c465018a031c7ee801d1f6202c47ad80a52042010404d8005218a0f6400390e103c23bcc04680670a7616142cc90e5104a519c05184b927263a9a033c0c5018e02c400e8fb127f63d6a002c0a52042119406280c70162010404d8fdd003a3ec47ad816b000a00043bd90ef00ce03bc0748ea713e603ec51f85852519019e126801d1f6202c47ad80fb028a00f4026892700a641ec12d83db20b643840fd81e11de602349fb82b50ffe0fb496087d500ce439c1f782ee814b031406382db08ca03cc0b48053014a00747d880b11eb64314955828304b202e2063c0b10369031605880c5039e3402062c207018a14fc0588f5b003a3ec452c80c701923a9c25480b68193123c00e8fb101623d6c07d81450266205461794910191031e062853f003a3ec40588f5b01f605140998815185e40844f68465018e3a9c06b8a1f0193075c77940c7a72616fc60e40c588ca07040ec90e1196a1eca058c0b11c124be4085838f276502c600e8fb1204203140638fdd01621744010942481630314058902121da175402040c7a79e076463240c5818a3f9c03d8083275e02c409640c5a04206647ee40b78a764392010c0df004243aa051d021091e12a475382e51a39026e06b80b71d4d008606e80d701a2008484d8ea71de613ec04d40219c12037406b80d121363a9c7799453253a128c2558262803b071c81080a3003a1754876401d83ba074c7ee902101923bcc01090e701623d6c01e814d018a0d4487083db21360014875844527861ffc3bd835321de007483d402182be)))) (q (q (ReplayFast.packedGroup 6 0x1143698013076e12e41cc86a50116124448d891704ce480c46787db108a1214b01872101ba2bd4360821d08e245d4766821f0cca2bdc822863d2c661894a8481ab044623fc17184e106120a9405780750272014a022c013007a01140288ae90116245c3ed848515b9014600885bb0081011e35280d0808b00f4008804100260e640228ae915da0dec3e091dd018d01162d785b92a4e2bf2016c06f0023004402280d8802300442e380628023018c35286ef0ba2004c1cc804702fe0fb41378051012a022c2cf89170fb6211456986bb08e23b3414f8ad50c7a00b40084051802605fc1f685d100c61bbc023834500c61e5416295c50dde174404e86c100260f2c02883b70b3623e447f90f680c71744056405b813a011602e87cb0f7e004c01e805700b6019401280450c2e198c09783ed0c2201f2022c03d002601743df8057008a016c012806505fe51cc08183ec80b71efc3e58062808b1efc3e58063017d00f6009839900ba1f2c3df803d008a0094061802506da1d6c23c865b0c7a0d1402e802506da0c143e580410f7e004c02d880b24622bd202dc36d060a0cec0ac838d06be0ecc1118097108a241488e914924f2016a04bcb292c662c8a022c03d00ba1f2c3df801300c601040328097076a011204bd47307d9018e061804b868a02b2022d4370d52166c57a403d8d6a01743e580410dde004c3008759008a198c7d5820b00ca009417f874f012e18841a6850104460fb413483b52bb20c4ca1b878910be0d94337859b108e213c3c182bd058222b4196899705c62ffc069804b039e053c80f803d0c9a23041ac88d700c6202495440979f56009433186170152063404b91d4815301743e580410f7e166c05480b080fb06344d491d480bb019c0098071000f0bd43ad801523ba0c141b6800708d1004e02e804100fa16cc009405d8ba20172009c013157503662cd8af881af1e2448b839d24f247f489840cd8f0a1e04233905c811b26cc04640cb85ce0004064c0f125ad031e01280048187005404e405180a2015a001c003018d01c600180708183000cb2e404d8006013202fc00300bd02fe001887e817b000c0c240b9800629ea02ec00300b902de001823e816b000c6d540b18006231a056c003016902ae00194988147000c46a40a18006255204ec0030f99026e0018b62811f000c671408380062c5203fc003161101f60018ac480f7000c57d407980062cb2039c00315d501b60018ad880d7000c59840618006256202bc003166900e60018cb8806f000c59340338006325a018c0031881009600183b0804701b413e8115072212242458315006d005600a836d23fe00c4011803301060c1409d88d307960d7c45186d910ba3cdc14d402380620db400a91ff051a0a6414382171f561ad43ad80230f060364001836d0eb61e0c8ee80a1004a19a41b6875b071e02c402b847d0071015e1ff852d016d00e61ff852f091a043c06181cd01ed008e018836d002a47fc146821704361ad41828577095e1cfc36f823917dd0056018833b08ea1efc10d86b50eb600e412b80230d3601fc17c914f054e02cc00a4023860a0db40ac835f00620cec10b821b0d6a1d6c12b80d900a61a3c34d878300461cfc42e94088073058404d4031800600c48ee836d0eb61e0c37f866b0cb6028c055830506861ad40ac835f22f2566c019838f048604240e1807b013a5312018c36d060a0d0c0b280bd10ba00e40938159006100e61b68305068605941a0868f0d6a1cfc2bb4033800600963ca80b48047116c98d401b861e5442008cac900c22ba2006c003014e01941d8800510fe3512004c7f723b9000e3ab93530012004401180030f2213bc1c74009814e01cc004800c802306fc06b925700ae002618b806b00664da40118049004a00e49b48a950046024c01280030f22002400d80bf162600445954033804a0fb40049369006501ae012806a80af495c006c02300920094001800d162e2aec1ca83b7138a04f2006ca95004601240498057001a161c559400d952a008c0498395076e27142c3800c80af008c54a8093004a161c56d4033804a00ca01ec3d1019203341ec83e3212900ce599812f158500962048226804717242e58e05014e000c54a936900461444004803d1625008e2e480230e8a1ce49a880250bd20c441878e05014e1afc3c88057020200cc05683f50195015e9b48a950082000c05c858501b900f601e8af88047172c01185290239008e7028003014e008c02b800926d22c4a035c0030075015e70280a726d200f40048af880730edc01c403d952a1614020403980122b0a011d3691c0a01cc0538023152a01042c3812480472a5400186bf0eda0eb40208abb162602e4567807d022e0fb2001c1bf0072008c03c80c10b86000a01cc1bf00464da42e18b06804706fc011936900723814556403981824da401181e715861eac1ca80de8047008c03580c0804700f401c802300f21714070803904fe029a01ec02300f21d5c2e2803d00ae4d4c55940578b8a030403c876523d624743ee803d09d607ac2ed855d001900f62d080608047008c060807926d2171404780e300ae07a4702803c81c7008c03c93690b8a167402b408f804601e49b485c5011e015a01cd3690b8a00e4564408f8b3216745644057801a168406e402381821d5c2e2934d0726) (q (ReplayFast.packedGroup 6 0xb9c045891f0fbe0f9c1b395f502a6246c46780a100c25544a6a84532c0100ae0328081002a0004022801c80270e4c8e48014800b0074002400d8026003200ac0a70005001e00a80068053019c00340278456001a012cbd5000d00860868006803b1bbc04e40198e16001a009c6d9000d00463598006801b1c64003400190620f0c0004007800e003457c4007800e165c008804d001a0d1402a4011809a003400885c7193100463d58013013a001caa580190021004e0068c71000e1e54aa58bd70ee62e5c182836d139e477431e834110163494646400d800e166c00680070b1e16cc026400d8082024c004c04b014d001e003803700d5001e00385250f2a009c0354007800e023c035859d0065001e2e883f900d500062e587b90dce02246a785bd000e000495f800d019226e40cd4007800e353c2e58009007216f465585c70b123282004c0070b9602242de82e701362d7c2e3858916b9001e2e587b90dce02246a785bd003a00a40178021006a001c2758427221e4afc01540078042003400e80891a9e001c173800101ce4b5a003cd4f01121ee437385cb003a00d400691dd004200a490585bd000e002487f80130aba0d4c3c28031059a2e22004c6e70d261a0c3c980251e020adc00092d7257e032412980ed00b2046c8218047001201a40d380ba804b032c015855d04461b9c34986830f264b5c95f825301da016408d804700120d4c0218f6b01b64fec7dd4007801a00a400e87b90dce02246a785bd02524afc0648007009e0aec0164021801a00bc014801d0b961ee437380891a9e00d402480212222109c01240498b12162c03540218052157401787b90dce353c0108427187d00866a780890f721b9c2e5801d006a43dc014800d003a172c3dc86e70112353c90585bd006a008400080c9257e40ec2ec910e806b482ca10843f087a00d40428f831b2604a2012c5c718a1003601485cb1a9e1fdc2e3800d244a074c99080a702ed003600685cb0b7a101c012400d8112482c104800c805f482c6a785cb005e1fdc64980288087150402181d306a63f4484385151fe5001e0038edc805f00a400e87b90dce02246a7920b0b7a00bc00080c9257e26e2017c2e7192500b684490870bb23fca014c5cb03350086373868305660adc8428efd19da033a00ec5bd0112171c05b40139f6a43da005c00b072644cc001400b801640b40cb81a907be3f7c7b293cf2199002e0058161036e3d92005c013003a0e4c8c580a71e760064147800b004201dca79400b814e385c005401d9d5e00740d681a1205a4a7c7ef4013872600bc0098029014e007419b82a08053004c0178393005200b2009c02f07262dec816816701d607dc00983931e7602f40014013814e01940538395072644cc009402f805e4332023c0cd1371008e0c58022806f01342c88597006500b604680028053537400140198ba2029c1a283f8802f0c641d2800280135104a078108800f3c042ec8efe8007000c003805b0022000c02085c70106161403d40078022001c02e806b002e172c004401780e2004a003c01300e2000c020801100ae004c1db80290eca1ec448d918f119e001c4e7806b0c7a00b40398019002e0fb200cc0110032015a016c4eb05b2266c351807908e200da014c00300960122001c011008e00a4035802d00ae022c48d88cf231e20bc001801300e21b1c360802900d647744e785730aea18f403d801707da09bc0828051006e087410f8087015e0a92028c6a30ea2276c30586f50416100c2708d7b138d005e00b94d504461a8c4cf8036805b0044023802900d6000c009837b0059011e0018011008e015c2dc805d00bd011e008806d0006004c02380830f2a01ec033807100d6022c48d882f139e470431e8050808f004401ec58d00f500b68ee8070800700443e5806b005a017c023803d0006012201ec0110f82015c045891b119e02e4a6a83ed0dd61b1c37b82e300da20bc01e80a30f2a499c03d80519eb200da023c7cb002200b402f87c100ae01ac045891b231e004c31e8003009200f476680370c7e01e437186350446005c09a403d802600443e0805700ca02fc181807a805b00443e080570f9601ac0458919109e004c016875900f600f431e8ecd04f6019405f820b05fe0c0c3aa832900920d94060403d80221f0402b87cb00d6004c045891b231e245c896802d008e0fb403d803d0eaa019423880790b7601cc4cd8098808f390400b804700c900f601680110f82015c360801304de00f404185ad2b8a0a7c0248079133601ca01ec7c100ae1f2c035808b122e246448d85bb00e601ec290912d116e0edc23b857b007a19d44e5806508e201e4b1980478446267a01ec78f012252cc03c402d80221f0402b87cb00d61b04045891b119e20bc36380610142004c01b85f50d4601ec3a8803d00e60afc1f6826f008e542437a89db0c160b8c270820b0806101401694af0546586c18b846d0726020c94380d504da09ac0fe817b0fad011e31e863f257201e201ec03700f61d4435191ef080634bc0fa860b00f218f4a9d402d80ca00943a992170545004601e802d0022010457e858f0b662c5a022c7c1022100f600983b7007a011406b8064808b01443ad80450da6004c1db8af90e9a0c1402980470b1e58545898765063a0122029c4711d9a267c0b18b2a80a3) (ReplayFast.packedGroup 4 0xa4005c0030782000c000802b002e015c363808b1236233c009800b0172535437b8a7707d9004e00a801700fe007c04180030002015c139807308ee0f12005c0150006000400b80570d82123c03f801f0106148c045891f0fbe2464904891b119e480c139876500561e5c00984b922da0b1403c83ed0da20b9c1dc84250df6002c4fd81bd07d5007e0118002802f005c0158003000253740328d0301022434467801f0b8a16cc576861d0081007e001801729ba01946818905116a020400f82792a4200540018001162e2c2c3cb802e803f00ac00183ed003e5374032402b80060004015802d04e653741c880650316020401d402f8b262b6c162936b08ee2bb2015c003061a0054001800100ae022c48f87df1232482448d88cf04e601fc3b280a100c21e5c0158391072605bc0c580830a46105401f867308ee01b403986c122da0b1403c83ed0c8e19141dc943b2aa227ec2eb9600805b0c34001402ba2a6000a009c01329c2000a00acf3f0005004e00a80010056015c00983ed003a16cc0458083122e22dc016807308ee01ec2908492805b16cc0418797058a00f40364013802a000400985d10039004e365801500260104022808b05ce0ee448d891f231e1f7c1f3830d06ca00b433a82bd044636f2016c04100ca004c02280810772))) (q (ReplayFast.packedGroup 3 0x2f4053800b001a0db4002801d079e2122002d1dd068e0d041128da103620012006c0a7014a002c00680a7060a004434c879506da009c5f7809f001e059401081a5020e12ca007c36d0eb6003a008c0a70eb60db41a0800f8f060db41828007168254040128a6a801b0044013400b814e0c140058687001a0ef4062801902e100360058687014e003400e83cf079100361de80a6801705840e2824502b2029c005800d26620072006c0a723164b4c78180b3054e1a6c1de400b814e003c8c5801b014e003c182918307960d7c45180250019000e001954b0026020c00580290155004e00182732a4a004c0a580408027) (q (ReplayFast.packedGroup 2 0x3cfc1e080a70002101a002c001014e00149698009140a4772002c00700020014053830506da002a003c001014e001ca2791dc800f000405391dd07160d02000c007000a029c182801d00020f3c1b6932107a6074c00680b51a7d0036003801d079e54cc0534007814e012c003400b816a478a002c0a71796) (ReplayFast.packedGroup 0 0x180bd000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35242 : (runProg 6 (evenMask 217) (s35242,get4 s35242 0) p35242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h91 h96 h106 h111 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35242 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,Z7429,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4546,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5661,Z1706,Z1706⟩,⟨Z2560,Z6550,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z171 68),Z3647,Z7606,(R u68 Z171 68)⟩,⟨(R u86 Z1103 86),Z4731,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1907 117),(R Z5767 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),(R Z6792 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R Z7796 u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z4869 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2064,Z5978,Z2064,Z2064⟩,⟨Z2891,(R Z7030 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z621 u15 15),Z4248,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1471,Z5352,Z1471,Z1471⟩,⟨(R u111 Z2336 111),(R Z6292 u64 64),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u124 (R Z3101 u123 123) 124),Z7192,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3443,(R Z7452 u64 64),(R u65 Z23 65)⟩,⟨Z914,(R Z4586 u106 106),Z914,Z914⟩,⟨Z1765,Z5685,Z1765,Z1765⟩,⟨Z2613,(R Z6626 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z225,Z3718,Z7655,Z225⟩,⟨(R u86 Z1123 86),(R (R Z4789 u78 78) u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1951,Z5792,Z1951,Z1951⟩,⟨Z2753,Z6837,Z2753,Z2753⟩⟩,⟨⟨Z464,Z3967,Z464,Z464⟩,⟨Z1302,(R Z4888 u78 78),Z1302,Z1302⟩,⟨(R u57 Z2089 57),Z6070,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),Z7070,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z660,Z4298,Z660,Z660⟩,⟨(R u32 Z1512 32),Z5390,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2363 46),(R Z6348 u64 64),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R Z3205 u110 110),Z7239,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,(R Z7478 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4642,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z5715 u106 106),Z1818,Z1818⟩,⟨Z2669,(R Z6712 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z315 79),Z3756,Z7692,(R u79 Z315 79)⟩,⟨Z1155,(R Z4821 u78 78),Z1155,Z1155⟩,⟨Z2000,Z5819,Z2000,Z2000⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6892,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4020 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1337,Z5233,Z1337,Z1337⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z7107,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4396,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5526,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u111 Z2439 111),Z6410,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u124 Z3296 124),Z7295,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3594,Z7534,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z4672,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5746,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2701 124),Z6754,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3806,(R Z7740 u64 64),(R u4 Z353 4)⟩,⟨Z1181,(R Z4851 u78 78),Z1181,Z1181⟩,⟨Z2030,Z5846,Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R Z6958 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4190,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5281,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2249,Z6206,Z2249,Z2249⟩,⟨(R u121 Z2981 121),Z7139,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4478,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1620 32),Z5559,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 Z2487 111),Z6474,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3341,Z7371,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7435,(R u1 Z9 1)⟩,⟨Z859,(R Z4553 u106 106),Z859,Z859⟩,⟨Z1729,(R Z5665 u106 106),Z1729,Z1729⟩,⟨Z2580,(R Z6568 u64 64),Z2580,Z2580⟩⟩,⟨⟨(R u1 Z176 1),Z3682,(R Z7626 u64 64),(R u1 Z176 1)⟩,⟨(R u86 Z1108 86),(R Z4772 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 Z1914 117),(R Z5772 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6800,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R Z7807 u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z4874 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z5998,Z2070,Z2070⟩,⟨Z2895,Z7042,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z640 79),Z4260,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1479,(R Z5363 u106 106),Z1479,Z1479⟩,⟨(R u46 Z2351 46),Z6306,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7200,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,Z7456,(R u65 Z27 65)⟩,⟨Z940,Z4591,Z940,Z940⟩,⟨Z1787,Z5691,Z1787,Z1787⟩,⟨Z2639,Z6646,Z2639,Z2639⟩⟩,⟨⟨(R Z254 u22 22),Z3725,Z7661,(R Z254 u22 22)⟩,⟨(R u86 Z1127 86),(R Z4793 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1963,Z5797,Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z6848,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3988 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1310,(R Z4893 u78 78),Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z6082,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z7074,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z664,Z4312,Z664,Z664⟩,⟨(R u86 Z1531 86),Z5399,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u46 Z2367 46),Z6362,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R Z3209 u110 110),Z7250,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,Z7495,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z4651,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),Z5719,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2678,Z6725,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z327 79),Z3763,Z7699,(R u79 Z327 79)⟩,⟨Z1161,(R Z4838 u78 78),Z1161,Z1161⟩,⟨Z2004,Z5826,Z2004,Z2004⟩,⟨(R u53 Z2809 53),Z6907,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4026 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1368 91),Z5251,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2216 111),Z6150,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z2946,Z7113,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z739 79),Z4404,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u79 Z1595 79),Z5535,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6422,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3304,Z7301,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3613,Z7540,(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),Z4686,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),(R Z5753 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2709 124),Z6769,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3828,Z7754,(R u68 Z367 68)⟩,⟨(R u32 Z1200 32),(R Z4855 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2036,Z5855,Z2036,Z2036⟩,⟨(R u117 Z2847 117),Z6976,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4210,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1406 32),Z5292,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2267 u60 60),(R Z6232 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3089 124),(R Z7151 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u32 Z772 32),Z4488,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5568,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2497,Z6494,Z2497,Z2497⟩,⟨Z3355,Z7403,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,Z7442,(R u1 Z14 1)⟩,⟨(R Z885 u22 22),(R Z4562 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1738,(R Z5670 u106 106),Z1738,Z1738⟩,⟨Z2598,Z6582,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z206 65),Z3689,Z7641,(R u65 Z206 65)⟩,⟨(R u86 Z1115 86),(R Z4777 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1925,(R Z5778 u106 106),Z1925,Z1925⟩,⟨(R u117 Z2744 117),Z6820,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R Z7826 u64 64),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4878 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2077,Z6022,Z2077,Z2077⟩,⟨Z2904,Z7053,Z2904,Z2904⟩⟩,⟨⟨(R Z650 u78 78),(R Z4275 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1499,(R Z5375 u106 106),Z1499,Z1499⟩,⟨(R u46 Z2355 46),Z6316,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7215,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7462,(R u65 Z31 65)⟩,⟨Z950,Z4614,Z950,Z950⟩,⟨Z1803,Z5697,Z1803,Z1803⟩,⟨Z2658,Z6666,Z2658,Z2658⟩⟩,⟨⟨(R Z276 u78 78),Z3730,Z7671,(R Z276 u78 78)⟩,⟨Z1132,(R Z4798 u78 78),Z1132,Z1132⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u117 Z2781 117),Z6857,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4005 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1322,(R Z4899 u78 78),Z1322,Z1322⟩,⟨(R u46 Z2141 46),Z6102,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2929 57),Z7080,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4382 u106 106),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5406,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2430 111),Z6377,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7256 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3569,Z7510,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),Z4655,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5728,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2691 u60 60),Z6734,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z339 4),Z3780,(R Z7711 u64 64),(R u4 Z339 4)⟩,⟨Z1165,(R Z4842 u78 78),Z1165,Z1165⟩,⟨Z2010,Z5834,Z2010,Z2010⟩,⟨(R u53 Z2819 53),Z6934,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4034 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1373 91),Z5266,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2224,Z6170,Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z7123,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4416,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1607 32),(R Z5544 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨Z3318,(R Z7331 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3617,Z7559,(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4702,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u53 Z1877 53),(R Z5757 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2722 53),Z6779,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3832,Z7770,(R u68 Z377 68)⟩,⟨(R u86 Z1211 86),(R (R Z4860 u78 78) u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2044,Z5868,Z2044,Z2044⟩,⟨Z2871,(R Z6991 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z605,Z4222,Z605,Z605⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5302,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u124 Z2278 124),Z6254,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3093 124),(R Z7166 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z780 u15 15),Z4506,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u1 Z1663 1),Z5576,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u110 110),Z6526,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3373,Z7418,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,Z7446,(R u1 Z18 1)⟩,⟨(R u86 Z897 86),(R Z4574 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨Z2608,Z6602,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z213 65),Z3696,Z7647,(R u65 Z213 65)⟩,⟨(R u86 Z1119 86),(R Z4783 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1937,(R Z5785 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z6827,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z456,Z3883,Z456,Z456⟩,⟨Z1290,(R Z4883 u78 78),Z1290,Z1290⟩,⟨Z2081,Z6042,Z2081,Z2081⟩,⟨Z2908,Z7062,Z2908,Z2908⟩⟩,⟨⟨(R u46 Z656 46),Z4287,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u32 Z1504 32),(R Z5380 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2359 46),Z6326,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3158,Z7229,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7469,Z35⟩,⟨Z966,Z4623,Z966,Z966⟩,⟨Z1814,(R Z5708 u106 106),Z1814,Z1814⟩,⟨(R Z2663 u123 123),Z6682,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z303 u15 15),Z3737,(R Z7681 u64 64),(R Z303 u15 15)⟩,⟨Z1143,(R Z4817 u78 78),Z1143,Z1143⟩,⟨Z1977,Z5812,Z1977,Z1977⟩,⟨(R u117 Z2785 117),(R Z6877 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z523,(R (R Z4011 u78 78) u106 106),Z523,Z523⟩,⟨Z1330,Z5201,Z1330,Z1330⟩,⟨Z2151,Z6122,Z2151,Z2151⟩,⟨(R u121 Z2934 121),Z7087,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 Z672 46),Z4392,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u32 Z1562 32),Z5521,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2435 111),Z6394,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3259 u123 123),Z7272,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,Z7520,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),Z4666,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z5736,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2696,Z6739,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z346 4),Z3795,Z7733,(R u4 Z346 4)⟩,⟨Z1177,(R Z4847 u78 78),Z1177,Z1177⟩,⟨(R u111 Z2014 111),Z5841,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2833 117),Z6940,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4043 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1384 91),(R Z5275 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2239 u123 123),Z6186,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7135,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4473 u106 106),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 Z1612 32),(R Z5549 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2472,Z6454,Z2472,Z2472⟩,⟨Z3327,Z7353,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3635,Z7586,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z4714,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1887 53),(R Z5762 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2728 53),Z6784,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z387,Z3839,Z7782,Z387⟩,⟨(R u86 Z1224 86),(R (R Z4864 u78 78) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2056,Z5962,Z2056,Z2056⟩,⟨(R Z2883 u64 64),Z7009,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z609,Z4234,Z609,Z609⟩,⟨Z1450,Z5334,Z1450,Z1450⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R u124 Z3097 124),Z7182,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z811,Z4520,Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5653 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6538,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,Z7425,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,Z7432,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4548,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨Z2575,Z6562,Z2575,Z2575⟩⟩,⟨⟨(R u68 Z172 68),Z3649,(R Z7611 u64 64),(R u68 Z172 68)⟩,⟨(R u86 Z1104 86),Z4732,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1909 117),(R Z5768 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z6794,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3868,Z7797,(R u1 Z405 1)⟩,⟨(R u57 Z1254 57),(R Z4870 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2065,Z5982,Z2065,Z2065⟩,⟨Z2892,(R Z7036 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u79 Z637 79),Z4250,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1472,(R Z5353 u106 106),Z1472,Z1472⟩,⟨(R Z2346 u110 110),Z6294,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7193,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3445,Z7453,(R u65 Z24 65)⟩,⟨Z917,(R Z4587 u106 106),Z917,Z917⟩,⟨Z1771,Z5686,Z1771,Z1771⟩,⟨Z2623,(R Z6628 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R Z249 u22 22),Z3719,Z7658,(R Z249 u22 22)⟩,⟨(R u86 Z1124 86),(R Z4790 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1954,Z5794,Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z6842,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z466,(R Z3982 u78 78),Z466,Z466⟩,⟨Z1304,(R Z4889 u78 78),Z1304,Z1304⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7071,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4306,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1513 32),Z5395,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2364 46),Z6350,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3206,Z7242,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,(R Z7482 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4644,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R Z5716 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2670,Z6716,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z316 79),Z3758,Z7695,(R u79 Z316 79)⟩,⟨Z1157,(R Z4822 u78 78),Z1157,Z1157⟩,⟨(R Z2001 u47 47),Z5821,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,Z6893,Z2806,Z2806⟩⟩,⟨⟨Z546,(R Z4021 u78 78),Z546,Z546⟩,⟨Z1338,Z5247,Z1338,Z1338⟩,⟨(R Z2210 u47 47),Z6142,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2943 121),Z7109,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4398,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u91 Z1592 91),Z5527,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6412,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3298,Z7296,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3595,Z7537,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),Z4674,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5748,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2703 124),Z6758,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3823,Z7743,(R u68 Z361 68)⟩,⟨Z1182,(R Z4852 u78 78),Z1182,Z1182⟩,⟨Z2032,Z5848,Z2032,Z2032⟩,⟨(R u117 Z2844 117),Z6965,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4192,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5283,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2253,Z6210,Z2253,Z2253⟩,⟨(R u57 Z3010 57),Z7143,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4482,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1623 32),Z5564,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 Z2488 111),Z6486,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3351,(R Z7387 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3415,Z7436,(R u1 Z11 1)⟩,⟨Z864,(R Z4554 u106 106),Z864,Z864⟩,⟨Z1734,(R Z5666 u106 106),Z1734,Z1734⟩,⟨Z2581,Z6570,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z180 1),Z3683,Z7633,(R u1 Z180 1)⟩,⟨(R u86 Z1110 86),(R (R Z4774 u78 78) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1917 117),(R Z5773 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z6805 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3876,(R Z7817 u64 64),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z4875 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z6002,Z2072,Z2072⟩,⟨Z2896,Z7043,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z641 79),Z4266,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1495,Z5366,Z1495,Z1495⟩,⟨(R u46 Z2352 46),Z6310,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,Z7459,(R u65 Z28 65)⟩,⟨(R Z941 u27 27),Z4598,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1788,Z5692,Z1788,Z1788⟩,⟨Z2645,(R Z6650 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u86 Z257 86),Z3726,Z7665,(R u86 Z257 86)⟩,⟨(R u86 Z1128 86),(R Z4794 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1966,Z5798,Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z6850,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z3994 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1311,(R Z4894 u78 78),Z1311,Z1311⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z7075,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 Z665 46),Z4374,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1533,Z5401,Z1533,Z1533⟩,⟨(R u46 Z2368 46),Z6366,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,Z7501,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),Z4652,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z5720,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2679,(R Z6730 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z330,Z3775,Z7703,Z330⟩,⟨Z1162,(R (R Z4839 u78 78) u106 106),Z1162,Z1162⟩,⟨Z2007,Z5827,Z2007,Z2007⟩,⟨(R u53 Z2810 53),Z6910,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4028 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1369 91),(R Z5258 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2217,Z6162,Z2217,Z2217⟩,⟨(R u57 Z2951 57),(R Z7117 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4406,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5538,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6425,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R u124 Z3307 124),Z7305,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3614,Z7544,(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z4688,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1865,(R Z5754 u106 106),Z1865,Z1865⟩,⟨(R u124 Z2710 124),Z6773,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3829,(R Z7758 u64 64),(R u68 Z371 68)⟩,⟨(R u32 Z1202 32),(R Z4857 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2038,Z5856,Z2038,Z2038⟩,⟨(R u117 Z2848 117),Z6977,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4214 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5294,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2268 u60 60),Z6234,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3090 124),(R Z7157 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u32 Z774 32),Z4490,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5570,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2498,Z6502,Z2498,Z2498⟩,⟨Z3357,Z7405,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R Z7443 u64 64),(R u1 Z15 1)⟩,⟨(R Z887 u22 22),(R Z4564 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1739,(R Z5671 u106 106),Z1739,Z1739⟩,⟨Z2600,Z6594,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z207 65),Z3690,(R Z7642 u64 64),(R u65 Z207 65)⟩,⟨(R u86 Z1116 86),(R Z4778 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u46 Z1929 46),(R Z5779 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2745 117),Z6821,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R Z7836 u64 64),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z4879 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R Z6028 u64 64),Z2078,Z2078⟩,⟨Z2905,Z7056,Z2905,Z2905⟩⟩,⟨⟨Z653,Z4282,Z653,Z653⟩,⟨Z1500,(R Z5376 u106 106),Z1500,Z1500⟩,⟨(R u46 Z2356 46),Z6318,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7217,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7463,(R u65 Z32 65)⟩,⟨(R u91 Z954 91),Z4616,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,Z5703,Z1805,Z1805⟩,⟨(R Z2660 u123 123),(R Z6669 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z281,Z3732,(R Z7672 u64 64),Z281⟩,⟨Z1134,(R Z4814 u78 78),Z1134,Z1134⟩,⟨(R Z1974 u110 110),Z5805,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2782 117),(R Z6868 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4007 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1325,(R Z4900 u78 78),Z1325,Z1325⟩,⟨(R u46 Z2143 46),Z6106,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2931 121),(R Z7081 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z669,(R Z4384 u106 106),Z669,Z669⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6378,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7259,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3581,(R Z7511 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),Z4658,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z5730,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2692 u60 60),Z6736,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z340 4),Z3787,Z7712,(R u4 Z340 4)⟩,⟨Z1172,(R Z4843 u78 78),Z1172,Z1172⟩,⟨(R u111 Z2011 111),Z5837,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2820 53),Z6935,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4036 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1375 91),(R Z5269 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 Z2226 111),Z6174,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2955 57),Z7128,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4418,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u32 Z1608 32),(R Z5545 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u46 Z2465 46),(R Z6446 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3319,Z7337,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3619,Z7567,(R u68 Z164 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4704,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u53 Z1879 53),(R Z5759 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z6781,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3833,Z7771,(R u68 Z378 68)⟩,⟨(R u86 Z1212 86),(R (R Z4861 u78 78) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2046,Z5871,Z2046,Z2046⟩,⟨Z2878,(R Z7000 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z606,Z4224,Z606,Z606⟩,⟨(R u124 Z1435 124),Z5312,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2285 124),Z6256,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3094 124),(R Z7172 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z791 79),Z4508,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u1 Z1668 1),Z5579,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,(R Z6530 u64 64),Z2507,Z2507⟩,⟨Z3375,(R Z7422 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,Z7447,(R u65 Z20 65)⟩,⟨(R u86 Z901 86),(R Z4582 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1762 u106 106),Z5678,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,Z6606,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z214 65),Z3707,(R Z7651 u64 64),(R u65 Z214 65)⟩,⟨(R u86 Z1120 86),(R Z4785 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u46 Z1939 46),(R Z5788 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2750 117),(R Z6828 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨Z1296,(R Z4884 u78 78),Z1296,Z1296⟩,⟨Z2082,Z6046,Z2082,Z2082⟩,⟨Z2909,Z7066,Z2909,Z2909⟩⟩,⟨⟨Z657,Z4290,Z657,Z657⟩,⟨Z1506,(R Z5381 u106 106),Z1506,Z1506⟩,⟨(R u46 Z2360 46),Z6330,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3180 u64 64),Z7232,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3498,(R Z7473 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z4626,Z970,Z970⟩,⟨Z1815,(R Z5709 u106 106),Z1815,Z1815⟩,⟨(R Z2665 u123 123),(R Z6686 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z306 u15 15),Z3738,(R Z7687 u64 64),(R Z306 u15 15)⟩,⟨Z1146,(R Z4818 u78 78),Z1146,Z1146⟩,⟨Z1981,Z5816,Z1981,Z1981⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6883 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4012 u78 78) u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1331,(R Z5225 u106 106),Z1331,Z1331⟩,⟨(R u46 Z2154 46),Z6126,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2939 121),Z7088,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4393,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1568,(R Z5522 u106 106),Z1568,Z1568⟩,⟨(R u111 (R u79 Z2436 79) 111),(R Z6398 u64 64),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R u124 Z3291 124),(R Z7277 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3589,(R Z7530 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),Z4668,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z5737,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2697 124),Z6742,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3799,Z7735,(R u4 Z347 4)⟩,⟨Z1178,(R Z4848 u78 78),Z1178,Z1178⟩,⟨(R u111 Z2021 111),Z5842,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2834 117),Z6941,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4044 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5276 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7136 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4474 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1614 32),(R Z5550 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6458,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3331,Z7357,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3637,(R Z7596 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),Z4718,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R Z5763 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),Z6787,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3841,Z7785,(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),(R (R Z4866 u78 78) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2058,Z5966,Z2058,Z2058⟩,⟨(R Z2884 u64 64),(R Z7015 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨Z1464,Z5336,Z1464,Z1464⟩,⟨(R Z2321 u47 47),Z6274,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3098 124),Z7188,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4526,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5655,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6542,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,Z7426,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R Z7433 u64 64),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4550,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,(R Z5663 u106 106),Z1720,Z1720⟩,⟨Z2576,Z6564,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z173 68),Z3651,(R Z7617 u64 64),(R u68 Z173 68)⟩,⟨(R u86 Z1105 86),(R Z4768 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1911 117),(R Z5769 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2738 117),Z6797,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3873,Z7801,(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4871 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2066,Z5990,Z2066,Z2066⟩,⟨Z2893,Z7038,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z638 79),Z4252,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1473,Z5355,Z1473,Z1473⟩,⟨(R u46 Z2349 46),Z6298,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7196,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,Z7454,(R u65 Z25 65)⟩,⟨Z924,(R Z4588 u106 106),Z924,Z924⟩,⟨Z1773,Z5687,Z1773,Z1773⟩,⟨Z2634,Z6630,Z2634,Z2634⟩⟩,⟨⟨Z250,Z3721,(R Z7659 u64 64),Z250⟩,⟨(R u86 Z1125 86),(R Z4791 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1957,Z5795,Z1957,Z1957⟩,⟨(R u53 Z2755 53),Z6843,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3984 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,(R Z4890 u78 78),Z1305,Z1305⟩,⟨(R u121 Z2121 121),Z6077,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z7072,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 Z662 46),Z4308,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u32 Z1516 32),Z5397,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u46 Z2365 46),Z6354,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3207 u110 110),Z7248,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3536,Z7492,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4646,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z5717,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,Z6719,Z2672,Z2672⟩⟩,⟨⟨Z317,Z3760,(R Z7696 u64 64),Z317⟩,⟨Z1158,(R Z4824 u78 78),Z1158,Z1158⟩,⟨(R Z2002 u47 47),Z5822,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2807 53),(R Z6900 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4023 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1339,(R Z5248 u106 106),Z1339,Z1339⟩,⟨(R Z2212 u47 47),Z6145,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2944 121),Z7110,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4400,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1593 79),Z5528,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6414,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u124 Z3301 124),Z7297,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3596,(R Z7538 u64 64),(R u4 Z157 4)⟩,⟨Z1018,Z4676,Z1018,Z1018⟩,⟨(R u68 Z1862 68),Z5749,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2706 124),Z6764,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3826,(R Z7747 u64 64),(R u68 Z365 68)⟩,⟨(R u32 Z1190 32),(R Z4853 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2033,Z5849,Z2033,Z2033⟩,⟨(R u117 Z2845 117),(R Z6970 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4198,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z5285,Z1394,Z1394⟩,⟨Z2264,Z6226,Z2264,Z2264⟩,⟨(R u57 Z3011 57),(R Z7144 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z758,Z4484,Z758,Z758⟩,⟨(R u32 Z1627 32),Z5566,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u111 Z2489 111),(R Z6490 u64 64),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3352,Z7399,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7438,(R u1 Z12 1)⟩,⟨Z873,(R Z4555 u106 106),Z873,Z873⟩,⟨Z1735,(R Z5667 u106 106),Z1735,Z1735⟩,⟨Z2582,Z6577,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z3684,Z7634,(R u1 Z186 1)⟩,⟨(R u86 Z1113 86),(R Z4775 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1919,(R Z5775 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2742 117),Z6812,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3877,Z7821,(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4876 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2073,Z6006,Z2073,Z2073⟩,⟨Z2902,Z7047,Z2902,Z2902⟩⟩,⟨⟨Z644,(R Z4273 u106 106),Z644,Z644⟩,⟨Z1497,(R Z5373 u106 106),Z1497,Z1497⟩,⟨(R u46 Z2353 46),Z6312,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7203,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R Z7460 u64 64),(R u65 Z29 65)⟩,⟨(R Z942 u27 27),Z4600,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨Z2646,(R Z6652 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u86 Z264 86),Z3727,(R Z7666 u64 64),(R u86 Z264 86)⟩,⟨Z1129,(R Z4795 u78 78),Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z5800,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2761 53),Z6851,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z3996 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1313,(R Z4896 u78 78),Z1313,Z1313⟩,⟨(R u121 Z2128 121),(R Z6098 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z7076,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z666,Z4376,Z666,Z666⟩,⟨(R u86 Z1535 86),Z5402,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u111 Z2428 111),Z6370,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7252,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3563,Z7504,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),Z4653,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z5723,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2688 u60 60),Z6732,(R Z2688 u60 60),(R Z2688 u60 60)⟩⟩,⟨⟨Z334,Z3776,(R Z7704 u64 64),Z334⟩,⟨Z1163,(R Z4840 u78 78),Z1163,Z1163⟩,⟨(R u111 Z2008 111),Z5830,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2817 53),(R Z6916 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4030 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1370 91),Z5261,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2220 111),(R Z6166 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2952 57),Z7119,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4408,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u91 Z1597 91),(R Z5542 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6426,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R Z3314 u96 96),(R Z7306 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3615,(R Z7545 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),Z4690,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,(R Z5755 u106 106),Z1871,Z1871⟩,⟨Z2715,Z6777,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z372 68),Z3830,(R Z7762 u64 64),(R u68 Z372 68)⟩,⟨(R Z1205 u22 22),(R Z4858 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2040,Z5862,Z2040,Z2040⟩,⟨Z2857,(R Z6981 u64 64),Z2857,Z2857⟩⟩,⟨⟨Z595,Z4218,Z595,Z595⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5296,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u124 Z2274 124),Z6236,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3091 124),Z7161,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u32 Z777 32),Z4494,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5571,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2499,Z6509,Z2499,Z2499⟩,⟨Z3359,(R Z7410 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,Z7444,(R u1 Z16 1)⟩,⟨Z888,(R Z4566 u106 106),Z888,Z888⟩,⟨Z1744,Z5672,Z1744,Z1744⟩,⟨Z2602,(R Z6598 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z208 65),Z3691,Z7643,(R u65 Z208 65)⟩,⟨(R u86 Z1117 86),(R Z4780 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1931,(R Z5782 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2747 117),Z6823,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z4881 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z6030,Z2079,Z2079⟩,⟨Z2906,Z7057,Z2906,Z2906⟩⟩,⟨⟨Z654,Z4285,Z654,Z654⟩,⟨(R u32 Z1501 32),(R Z5377 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2357 46),Z6319,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7227,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z7466,(R u65 Z33 65)⟩,⟨(R u91 Z958 91),Z4620,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨(R Z2661 u123 123),(R Z6670 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z291,Z3733,Z7676,Z291⟩,⟨Z1135,(R Z4815 u78 78),Z1135,Z1135⟩,⟨(R Z1975 u110 110),Z5806,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6872,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4008 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1326,(R Z4903 u78 78),Z1326,Z1326⟩,⟨(R u46 Z2147 46),Z6110,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2932 121),Z7082,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u46 Z670 46),Z4388,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u32 Z1555 32),Z5413,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2432 111),Z6379,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3237 u47 47),(R Z7264 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3582,Z7514,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z4659,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z5732,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,Z6737,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z341 4),Z3789,Z7721,(R u4 Z341 4)⟩,⟨Z1174,(R Z4844 u78 78),Z1174,Z1174⟩,⟨(R u111 Z2012 111),Z5838,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2821 53),Z6937,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4041 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1378 91),(R Z5270 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2228 111),Z6178,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2956 57),Z7129,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4420,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1609 32),(R Z5546 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u46 Z2467 46),(R Z6448 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3321,(R Z7342 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,Z7576,(R u68 Z165 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4706,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u53 Z1881 53),(R Z5760 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2725 53),Z6782,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R Z7775 u64 64),(R u68 Z379 68)⟩,⟨Z1218,(R (R Z4862 u78 78) u106 106),Z1218,Z1218⟩,⟨Z2052,Z5954,Z2052,Z2052⟩,⟨(R Z2880 u64 64),Z7003,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z607,Z4228,Z607,Z607⟩,⟨(R u124 Z1436 124),(R Z5330 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2287 124),Z6262,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3095 124),Z7176,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z793 79),Z4510,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u65 Z1689 65),Z5582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6532 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,Z7423,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,Z7448,(R u65 Z21 65)⟩,⟨(R u86 Z903 86),(R Z4584 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1763 u106 106),Z5680,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,Z6610,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z218 65),Z3710,Z7652,(R u65 Z218 65)⟩,⟨(R u86 Z1121 86),(R Z4787 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u46 Z1942 46),Z5789,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2751 117),Z6832,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z461,Z3885,Z461,Z461⟩,⟨Z1299,(R Z4885 u78 78),Z1299,Z1299⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨Z2910,(R Z7067 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z658,Z4291,Z658,Z658⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨(R u46 Z2361 46),Z6342,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3197,(R Z7237 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3500,Z7474,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4628,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,(R Z5710 u106 106),Z1816,Z1816⟩,⟨Z2666,(R Z6688 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z307 u15 15),Z3739,Z7688,(R Z307 u15 15)⟩,⟨Z1151,(R Z4819 u78 78),Z1151,Z1151⟩,⟨Z1984,Z5817,Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z6886,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4013 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1335,Z5228,Z1335,Z1335⟩,⟨Z2160,Z6130,Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z7093,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4394,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1579 u15 15) u27 27),Z5524,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z6400 u64 64),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3292,(R Z7282 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,Z7531,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),Z4670,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z5742,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z6746,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z351 4),Z3800,Z7736,(R u4 Z351 4)⟩,⟨Z1179,(R (R Z4849 u78 78) u106 106),Z1179,Z1179⟩,⟨Z2022,Z5843,Z2022,Z2022⟩,⟨(R u117 Z2835 117),(R Z6945 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4046 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5277,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2243,Z6196,Z2243,Z2243⟩,⟨(R u121 Z2977 121),Z7137,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4475 u106 106),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1617 32),Z5551,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2485 111),Z6462,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3337,(R Z7361 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3641,Z7597,(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z4729,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z5764 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z6788,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R Z7786 u64 64),(R u1 Z392 1)⟩,⟨Z1235,(R (R Z4867 u78 78) u106 106),Z1235,Z1235⟩,⟨Z2059,Z5970,Z2059,Z2059⟩,⟨(R Z2885 u64 64),(R Z7021 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z619,Z4238,Z619,Z619⟩,⟨Z1469,Z5338,Z1469,Z1469⟩,⟨(R u111 Z2332 111),Z6286,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7190,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u1 Z817 1),Z4532,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6544,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,Z7427,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z7434,(R u1 Z8 1)⟩,⟨(R u65 Z854 65),Z4552,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5664 u106 106),Z1726,Z1726⟩,⟨Z2579,(R Z6566 u64 64),Z2579,Z2579⟩⟩,⟨⟨(R u68 Z174 68),Z3675,(R Z7622 u64 64),(R u68 Z174 68)⟩,⟨(R u86 Z1107 86),(R Z4770 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 Z1913 117),(R Z5770 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),Z6798,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3874,Z7806,(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z4872 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,Z5994,Z2068,Z2068⟩,⟨Z2894,Z7041,Z2894,Z2894⟩⟩,⟨⟨(R u79 Z639 79),Z4258,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1476,Z5356,Z1476,Z1476⟩,⟨(R u46 Z2350 46),Z6302,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3105,Z7197,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,Z7455,(R u65 Z26 65)⟩,⟨(R Z938 u27 27),Z4589,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1782,Z5689,Z1782,Z1782⟩,⟨Z2635,Z6634,Z2635,Z2635⟩⟩,⟨⟨(R Z251 u22 22),Z3722,Z7660,(R Z251 u22 22)⟩,⟨(R u86 Z1126 86),(R Z4792 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1962,Z5796,Z1962,Z1962⟩,⟨(R u53 Z2756 53),(R Z6847 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3986 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1309,(R Z4892 u78 78),Z1309,Z1309⟩,⟨(R u121 Z2123 121),Z6078,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z7073,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z663,Z4310,Z663,Z663⟩,⟨Z1519,Z5398,Z1519,Z1519⟩,⟨(R u46 Z2366 46),Z6358,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R Z3208 u110 110),Z7249,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3538,Z7493,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z4650,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z5718,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2673,Z6723,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z321 79),Z3762,Z7697,(R u79 Z321 79)⟩,⟨Z1160,(R Z4825 u78 78),Z1160,Z1160⟩,⟨(R Z2003 u47 47),Z5823,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),Z6902,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4024 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1340,Z5250,Z1340,Z1340⟩,⟨(R Z2215 u47 47),Z6146,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7112,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4402,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1594,(R Z5532 u106 106),Z1594,Z1594⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6418,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R u124 Z3302 124),Z7298,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3611,Z7539,(R u4 Z158 4)⟩,⟨Z1023,Z4678,Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z5752,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2707 124),Z6767,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3827,(R Z7753 u64 64),(R u68 Z366 68)⟩,⟨(R u32 Z1191 32),(R Z4854 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2035,Z5852,Z2035,Z2035⟩,⟨(R u117 Z2846 117),Z6973,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4206,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1405 32),Z5290,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2266 u60 60),(R Z6230 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3013 57),Z7146,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 Z770 32),Z4486,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5567,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u111 Z2490 111),(R Z6492 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3353,Z7402,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,Z7439,(R u1 Z13 1)⟩,⟨Z879,(R Z4558 u106 106),Z879,Z879⟩,⟨Z1736,(R Z5668 u106 106),Z1736,Z1736⟩,⟨Z2585,Z6578,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3686,Z7637,(R u65 Z202 65)⟩,⟨(R u86 Z1114 86),(R Z4776 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1924,(R Z5777 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z6818,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3878,(R Z7822 u64 64),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4877 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2076,Z6010,Z2076,Z2076⟩,⟨Z2903,Z7048,Z2903,Z2903⟩⟩,⟨⟨Z645,(R Z4274 u106 106),Z645,Z645⟩,⟨Z1498,(R Z5374 u106 106),Z1498,Z1498⟩,⟨(R u46 Z2354 46),Z6314,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7205,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,Z7461,(R u65 Z30 65)⟩,⟨(R u91 Z948 91),Z4613,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1799,Z5696,Z1799,Z1799⟩,⟨Z2649,Z6654,Z2649,Z2649⟩⟩,⟨⟨(R u86 Z270 86),Z3729,Z7667,(R u86 Z270 86)⟩,⟨Z1130,(R Z4797 u78 78),Z1130,Z1130⟩,⟨(R Z1972 u110 110),Z5801,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2780 117),(R Z6855 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,(R Z4004 u78 78),Z493,Z493⟩,⟨Z1317,(R Z4897 u78 78),Z1317,Z1317⟩,⟨(R Z2131 u106 106),(R Z6100 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),Z7077,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4380,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u86 Z1544 86),Z5404,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u111 Z2429 111),Z6374,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3233 u64 64),Z7255,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3566,Z7506,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z4654,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z5725,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2690 u60 60),Z6733,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3778,Z7706,(R u4 Z335 4)⟩,⟨Z1164,(R Z4841 u78 78),Z1164,Z1164⟩,⟨Z2009,Z5833,Z2009,Z2009⟩,⟨(R u53 Z2818 53),Z6920,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4032 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1372 91),Z5264,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2222 111),(R Z6168 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2953 57),Z7122,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4414,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5543 u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u111 Z2448 111),Z6430,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3317,Z7308,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3616,Z7555,(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4692,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1874 53),(R Z5756 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R Z6778 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3831,(R Z7768 u64 64),(R u68 Z373 68)⟩,⟨(R u86 Z1209 86),(R (R Z4859 u78 78) u106 106),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2042,Z5864,Z2042,Z2042⟩,⟨Z2859,Z6986,Z2859,Z2859⟩⟩,⟨⟨Z599,Z4220,Z599,Z599⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5297,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u124 Z2276 124),Z6246,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),(R Z7162 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4498,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨Z2500,Z6514,Z2500,Z2500⟩,⟨Z3372,Z7414,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,Z7445,(R u1 Z17 1)⟩,⟨(R u86 Z895 86),(R Z4570 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1760 u106 106),Z5673,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,(R Z6600 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z212 65),Z3692,Z7646,(R u65 Z212 65)⟩,⟨(R u86 Z1118 86),(R Z4782 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u46 Z1935 46),(R Z5784 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2748 117),Z6824,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,⟨Z1288,(R Z4882 u78 78),Z1288,Z1288⟩,⟨Z2080,Z6034,Z2080,Z2080⟩,⟨Z2907,Z7058,Z2907,Z2907⟩⟩,⟨⟨Z655,Z4286,Z655,Z655⟩,⟨(R u32 Z1503 32),(R Z5378 u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u46 Z2358 46),Z6322,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7228,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7468,(R u65 Z34 65)⟩,⟨(R u91 Z961 91),Z4621,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1813,Z5707,Z1813,Z1813⟩,⟨Z2662,(R Z6672 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R Z302 u15 15),Z3735,(R Z7677 u64 64),(R Z302 u15 15)⟩,⟨Z1137,(R (R Z4816 u78 78) u106 106),Z1137,Z1137⟩,⟨(R Z1976 u110 110),Z5809,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2784 117),(R Z6873 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4010 u78 78) u106 106),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1328,(R Z5198 u106 106),Z1328,Z1328⟩,⟨(R u46 Z2149 46),Z6114,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2933 121),Z7086,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u46 Z671 46),Z4390,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u32 Z1557 32),Z5417,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6382,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u111 Z3247 111),Z7266,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,Z7516,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z4660,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z5734,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2694 124),Z6738,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3794,(R Z7722 u64 64),(R u4 Z345 4)⟩,⟨Z1176,(R Z4845 u78 78),Z1176,Z1176⟩,⟨Z2013,Z5839,Z2013,Z2013⟩,⟨(R u53 Z2822 53),Z6938,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4042 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),(R Z5273 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2233 111),Z6182,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7132,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4470,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1611 32),(R Z5547 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u46 Z2469 46),Z6450,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3325,Z7347,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,(R Z7577 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z4708,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R Z5761 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z6783,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z384,Z3837,(R Z7781 u64 64),Z384⟩,⟨(R u86 Z1221 86),(R (R Z4863 u78 78) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2055,Z5958,Z2055,Z2055⟩,⟨(R Z2881 u64 64),(R Z7008 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z608,Z4230,Z608,Z608⟩,⟨Z1447,Z5333,Z1447,Z1447⟩,⟨(R Z2290 u106 106),Z6266,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3096 124),Z7178,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4514 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6534,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,Z7424,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,Z7451,(R u65 Z22 65)⟩,⟨(R u86 Z908 86),(R Z4585 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1764 u106 106),Z5681,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,Z6622,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z219 65),Z3713,Z7654,(R u65 Z219 65)⟩,⟨(R u86 Z1122 86),(R Z4788 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1947,Z5791,Z1947,Z1947⟩,⟨(R u117 Z2752 117),Z6833,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,⟨Z1300,(R Z4887 u78 78),Z1300,Z1300⟩,⟨(R u57 Z2086 57),Z6054,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,Z7068,Z2911,Z2911⟩⟩,⟨⟨(R u46 Z659 46),Z4294,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1510,Z5383,Z1510,Z1510⟩,⟨(R u46 Z2362 46),(R Z6346 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3199,Z7238,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,Z7477,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4634,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,(R Z5713 u106 106),Z1817,Z1817⟩,⟨Z2667,(R Z6710 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z309 79),Z3741,Z7691,(R u79 Z309 79)⟩,⟨Z1153,(R Z4820 u78 78),Z1153,Z1153⟩,⟨(R Z1998 u47 47),Z5818,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6887,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4016 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1336,Z5231,Z1336,Z1336⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨(R u121 Z2941 121),(R Z7094 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4395,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 Z1590 91),Z5525,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 Z2438 111),Z6402,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u124 Z3295 124),(R Z7286 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3593,Z7533,(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),Z4671,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z5745,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,(R Z6747 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z352 4),Z3801,Z7739,(R u4 Z352 4)⟩,⟨Z1180,(R Z4850 u78 78),Z1180,Z1180⟩,⟨Z2026,Z5845,Z2026,Z2026⟩,⟨(R u117 Z2836 117),Z6953,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4048 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5278,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2247,Z6202,Z2247,Z2247⟩,⟨(R u121 Z2979 121),Z7138,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4476 u106 106),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1618 32),Z5552,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 Z2486 111),Z6470,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3339,(R Z7369 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3642,(R Z7604 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z4730,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),(R Z5766 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z6791,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3861,(R Z7790 u64 64),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R Z4868 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2060,Z5974,Z2060,Z2060⟩,⟨Z2890,(R Z7026 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z620 u15 15),Z4246,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1470,Z5339,Z1470,Z1470⟩,⟨(R u111 Z2334 111),(R Z6290 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7191,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4538,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5657,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6546,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z7428,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35242 ok35242)
