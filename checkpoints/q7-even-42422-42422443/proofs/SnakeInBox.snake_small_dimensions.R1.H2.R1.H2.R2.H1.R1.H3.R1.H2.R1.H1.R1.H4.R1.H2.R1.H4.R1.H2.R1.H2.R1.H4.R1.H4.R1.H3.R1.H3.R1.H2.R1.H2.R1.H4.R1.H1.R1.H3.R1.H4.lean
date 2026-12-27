import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s27626 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95668115906606) (lf 8560289158177139441734) (lf 90117)) (node (lf 12550758539) (lf 102265185501242) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 139646433460300) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859795) (lf 6936642382528994508814) (lf 1859795) (lf 1859795))) (node (node (lf 1646761) (lf 837765197128482862) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 1035930175722176556) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 1022418279878557708) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436586065756220) (lf 1153018271562596372) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1220755) (lf 113254932774919) (lf 1220755) (lf 1220755)) (node (lf 105016045559979) (lf 927837188266770478) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 7969786158045244817434) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 139646903238746) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 927843783054819386) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958115) (lf 999913473130086480) (lf 1958115) (lf 1958115)) (node (lf 3342681) (lf 8560145030894435418160) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1138823) (lf 117658348077063) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 113260301877326) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436448841) (lf 1026938369496268886) (lf 5436448841) (lf 5436448841)) (node (lf 2007221) (lf 7674593210272011567118) (lf 2007221) (lf 2007221))) (node (node (lf 13624369291) (lf 1116988374160179246) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995749) (lf 117653784674348) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401673) (lf 1022408384810631188) (lf 5973401673) (lf 5973401673)) (node (lf 140203773386943) (lf 1153030366190682132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14563877015) (lf 139646903238732) (lf 14563877015) (lf 14563877015)) (node (lf 4094074925) (lf 9371981913024715604014) (lf 4094074925) (lf 4094074925)) (node (lf 108203214782563297027211302) (lf 1044959919931719728) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 8560081973902582349860) (lf 3457325) (lf 3457325))) (node (node (lf 8412526037914533249156) (lf 126452897906790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 963872582355566650) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 1152999579327774732) (lf 8389501005) (lf 8389501005)) (node (lf 3457381) (lf 7674692312553558081592) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155205) (lf 10604306556) (lf 1155205) (lf 1155205)) (node (lf 7010555477762724118670) (lf 126454441312358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 125351842578522) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 1153029266276384782) (lf 2023655) (lf 2023655))) (node (node (lf 113811198828687) (lf 1026919680147488820) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416508055) (lf 1144039658134208556) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825607806998102042) (lf 1022425977131155478) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3547567) (lf 7674584207470803320854) (lf 3547567) (lf 3547567))) (node (node (lf 12684845205) (lf 113258758275150) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866527) (lf 98963563315252) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454227529) (lf 855787289937690684) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 6936768496512700645414) (lf 3506491) (lf 3506491))) (node (node (lf 2751782949) (lf 117658348077100) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1116994970491748410) (lf 14564335817) (lf 14564335817)) (node (lf 16040911055) (lf 1153006176397639692) (lf 16040911055) (lf 16040911055)) (node (lf 3359091) (lf 7969849227131725791292) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598057) (lf 8926216236) (lf 598057) (lf 598057)) (node (lf 97318457376912) (lf 1035923578652311596) (lf 97318457376912) (lf 97318457376912)) (node (lf 2007189) (lf 9372063007504822370404) (lf 2007189) (lf 2007189)) (node (lf 141303956185305) (lf 8559982885914686996500) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422740499) (lf 963872583899070522) (lf 3422740499) (lf 3422740499)) (node (lf 8120639541) (lf 7600896323561772761134) (lf 8120639541) (lf 8120639541)) (node (lf 139652943757518) (lf 1022408385884373028) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260687) (lf 8560136009401529499670) (lf 3260687) (lf 3260687))) (node (node (lf 105014031999119) (lf 117655261069319) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 98964368736308) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 936853182742134846) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 7010591507102250238000) (lf 3342663) (lf 3342663))) (node (node (lf 15637749925) (lf 95668115832878) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 1144031961552699468) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 7674674273965792755724) (lf 974931) (lf 974931)) (node (lf 3506557) (lf 7674737351848366751806) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548871) (lf 98966650789940) (lf 1153040265822011472) (lf 548871)) (node (lf 26941055082509) (lf 113260301500492) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439662223) (lf 963883578277150798) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 6124994650483552600078) (lf 2007157) (lf 2007157))) (node (node (lf 1812045835) (lf 927837189810274350) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286629) (lf 1144016568389681196) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 1022431474018287628) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975227967) (lf 8560117993903508357140) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1482901) (lf 117656804573260) (lf 1482901) (lf 1482901)) (node (lf 9224227824150620029098) (lf 8486466139891008454702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076771388835266596) (lf 140752723427366) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 1153022670011826202) (lf 3195173) (lf 3195173))) (node (node (lf 29140078338083) (lf 125353251962980) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 102262098198586) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 140752723771472) (lf 1859755) (lf 1859755)) (node (lf 3473755) (lf 1153029268558086192) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 10603937799) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 117658348290134) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027440328) (lf 117656066408534) (lf 14027440328) (lf 14027440328)) (node (lf 8121147479) (lf 1153018271159943182) (lf 8121147479) (lf 8121147479))) (node (node (lf 1207006482449645572) (lf 1144009971790233646) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 103915996881045) (lf 117656066375724) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 1022420479438716948) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099197104318) (lf 1153035863748902932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269787) (lf 963883579015348302) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 1116988373421981742) (lf 12685107381) (lf 12685107381)) (node (lf 131407143297191) (lf 140754334122032) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 8560118002699601379364) (lf 3457327) (lf 3457327))) (node (node (lf 10846892702916925472774) (lf 139646903238768) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286981) (lf 1035930175722438714) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 7674701319752812838968) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1105927) (lf 95660598984711) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 136350046027888) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352197) (lf 1144040757645852762) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466164312) (lf 8191327224318187470862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7600842271574581174406) (lf 1116991671687872517) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12013854871) (lf 136347495825452) (lf 12013854871) (lf 12013854871)) (node (lf 8523604059) (lf 140752723296278) (lf 8523604059) (lf 8523604059)) (node (lf 3227913) (lf 6936768487716607623190) (lf 3227913) (lf 3227913))) (node (node (lf 1548443) (lf 1144027563506122757) (lf 1548443) (lf 1548443)) (node (lf 140200551768223) (lf 8486430114392524308532) (lf 140200551768223) (lf 140200551768223)) (node (lf 108807751488355205353373736) (lf 891816086956720188) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408193) (lf 1153022670817132582) (lf 3408193) (lf 3408193))) (node (node (lf 3288670245) (lf 10604118060) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1026933971449659468) (lf 5302231115) (lf 5302231115)) (node (lf 16040714415) (lf 7674584201973245181964) (lf 16040714415) (lf 16040714415)) (node (lf 3375481) (lf 7674728343549600366652) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253511) (lf 125353251864620) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 837768490630152236) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 1144040757645934694) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360920) (lf 7231862348601457147924) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161191059) (lf 102263507779642) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 837765195719196718) (lf 12416622745) (lf 12416622745)) (node (lf 6376071249) (lf 1022420480512458788) (lf 6376071249) (lf 6376071249)) (node (lf 3195157) (lf 8560172038198548529174) (lf 3195157) (lf 3195157))) (node (node (lf 855771350710796430) (lf 117656670666838) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624729795) (lf 9150611980239078457396) (lf 13624729795) (lf 13624729795)) (node (lf 1007727) (lf 1022431477776384068) (lf 1007727) (lf 1007727)) (node (lf 3359055) (lf 1153022671488221232) (lf 3359055) (lf 3359055))) (node (node (lf 8560118009301034123428) (lf 927840489888661556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784527) (lf 8322236492) (lf 52232238784527) (lf 52232238784527)) (node (lf 679987) (lf 7674692288364302270476) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 1153035866567475262) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 10604290124) (lf 1153043564893814872) (lf 286739)) (node (lf 90673421238059478307651620) (lf 136350046027852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781587041621250719886) (lf 1144027563506221134) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 7305586271203111387150) (lf 8389566565) (lf 8389566565))) (node (node (lf 5033385995) (lf 95666572050478) (lf 5033385995) (lf 5033385995)) (node (lf 64324987297813) (lf 125351037075500) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 140754333827084) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902398014) (lf 7674692292762348781588) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 152837887811590) (lf 126452763508812) (lf 152837887811590) (lf 152837887811590)) (node (lf 9224227823600260169882) (lf 1035923578652672046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 1022420481317765168) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 1153029267081691162) (lf 3162407) (lf 3162407))) (node (node (lf 88253503491431971867082756) (lf 1144039658604183652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 7896134307331279798330) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 140752723837016) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 8191291214212866113584) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 126454441230343) (lf 1597587) (lf 1597587)) (node (lf 105015240155307) (lf 126454441230426) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912791167120) (lf 9150621006130030886998) (lf 114912791167120) (lf 114912791167120)) (node (lf 17114800375) (lf 1153022669206519822) (lf 17114800375) (lf 17114800375))) (node (node (lf 1215997189164187654) (lf 927840488210939956) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 7516930092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 1022431474555158548) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249059064) (lf 1153043560330412052) (lf 17249059064) (lf 17249059064))) (node (node (lf 1270064574753816586) (lf 113258758094926) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8523341883) (lf 837768492777685044) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 1022424879901212728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 7674701308757696561188) (lf 3473717) (lf 3473717))) (node (node (lf 11745435815) (lf 1144050653250650119) (lf 11745435815) (lf 11745435815)) (node (lf 7047159881) (lf 1144016568389943354) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 8559955859918876213260) (lf 7584210991) (lf 7584210991)) (node (lf 3506539) (lf 8560172056890246201400) (lf 3506539) (lf 3506539)))) (node (node (node (lf 581639) (lf 5100634117) (lf 581639) (lf 581639)) (node (lf 62125695688749) (lf 1144050655398183032) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 136347764326490) (lf 14161584277) (lf 14161584277)) (node (lf 141303956300009) (lf 1153049057485979662) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879456909) (lf 1144013270325116980) (lf 11879456909) (lf 11879456909)) (node (lf 855785096216887446) (lf 139646433460268) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232909938767) (lf 1022420479841370138) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 8560081966206000955414) (lf 3178765) (lf 3178765))) (node (node (lf 1548429) (lf 117656670388310) (lf 1548429) (lf 1548429)) (node (lf 4228325425) (lf 963869282344288308) (lf 4228325425) (lf 4228325425)) (node (lf 136904835899561) (lf 1022435875286089788) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 7674701309857208188966) (lf 3195205) (lf 3195205))) (node (node (lf 7046832169) (lf 837765198806204462) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 113258019799116) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510795824) (lf 6936768482219049484300) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3473785) (lf 7969930291925018607676) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1253509) (lf 126452763508780) (lf 1253509) (lf 1253509)) (node (lf 3959840787) (lf 98963563118636) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 136347764326512) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 6789149498030877360148) (lf 1024123) (lf 1024123))) (node (node (lf 12013756563) (lf 102262903357445) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424494424216) (lf 927837185985052718) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 193520355442768) (lf 1022435873675477028) (lf 193520355442768) (lf 193520355442768)) (node (lf 3326229) (lf 1153030366324899862) (lf 3326229) (lf 3326229))) (node (node (lf 999903581552427150) (lf 125353251864666) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 55530505150531) (lf 1035926878664048692) (lf 55530505150531) (lf 55530505150531)) (node (lf 811051) (lf 140752723673156) (lf 811051) (lf 811051)) (node (lf 3490127) (lf 7674692308155511570480) (lf 3490127) (lf 3490127))) (node (node (lf 3959791659) (lf 1116991674238566452) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 1144039658134208588) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 1153029266142167052) (lf 2007251) (lf 2007251)) (node (lf 3539327) (lf 1153030369411907652) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 113260301500423) (lf 1138821) (lf 1138821)) (node (lf 34637904994347) (lf 113260301598798) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 1117005965339525198) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 1153006176531857422) (lf 2040053) (lf 2040053))) (node (node (lf 13624254603) (lf 95666438012974) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 139646433067052) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076770979996205891734) (lf 936826794463068174) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953151) (lf 1153025968144105492) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14429708439) (lf 8322121733) (lf 14429708439) (lf 14429708439)) (node (lf 8389107771) (lf 1144009971320176686) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 1022425978875985968) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 6789194542823244169252) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 126452897808486) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 927843786141843514) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194605) (lf 140753059471464) (lf 7584194605) (lf 7584194605)) (node (lf 3490145) (lf 1153040263674527792) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106501) (lf 136350046134392) (lf 106501) (lf 106501)) (node (lf 105015240155279) (lf 139648580960346) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586627) (lf 117656066588758) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 1153024868229808142) (lf 17114783975) (lf 17114783975))) (node (node (lf 113811198713999) (lf 98964972716084) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416606359) (lf 1035953265466703916) (lf 12416606359) (lf 12416606359)) (node (lf 12765696389844703002698) (lf 140752723279892) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227907) (lf 1153006177068728342) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 1035941173053407310) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 9371783757939645825076) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642343) (lf 1022435875017654328) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 1153035864822644772) (lf 3359035) (lf 3359035))) (node (node (lf 15503515811) (lf 98966650126380) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 9371981919621785370682) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 6789077436038792790028) (lf 8523735119) (lf 8523735119)) (node (lf 3441009) (lf 1153035866164822072) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 113258757996588) (lf 1630343) (lf 1630343)) (node (lf 7583703081) (lf 927837185984806956) (lf 7583703081) (lf 7583703081)) (node (lf 16443449541) (lf 9371981942711529554020) (lf 16443449541) (lf 16443449541)) (node (lf 136905775325369) (lf 7231799298206673846292) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 102263641702458) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 810743597954924590) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140202699579599) (lf 1022435873004388378) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293453) (lf 8560117995003019984918) (lf 3293453) (lf 3293453))) (node (node (lf 122606218076311) (lf 1035945570965700694) (lf 122606218076311) (lf 122606218076311)) (node (lf 499769) (lf 963869284625989684) (lf 499769) (lf 499769)) (node (lf 9150634525732254580904) (lf 140750105632828) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 8560226090190170095654) (lf 3342661) (lf 3342661))) (node (node (lf 12416524455) (lf 95668115554350) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 1035945568885194828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958563) (lf 7969786150348663422988) (lf 958563) (lf 958563)) (node (lf 3391869) (lf 1153040264479834172) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384593) (lf 8926494764) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 102259682132012) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 138001326563388) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 7231916391796985692180) (lf 2089211) (lf 2089211))) (node (node (lf 151734014066692) (lf 1144016568860000314) (lf 151734014066692) (lf 151734014066692)) (node (lf 94905178124558541550665754) (lf 7896134300734210031662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811043) (lf 1022413883576811558) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 1153043560464629782) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 9060614234) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512800755716) (lf 1144013269855240244) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941731) (lf 1022439174492110918) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 1153024870511509552) (lf 3424599) (lf 3424599))) (node (node (lf 11745452195) (lf 927843788423544890) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300559) (lf 8322416716) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 1153040261258608652) (lf 2023603) (lf 2023603)) (node (lf 9060614149) (lf 8191291226307494019142) (lf 9060614149) (lf 9060614149)))))) (node (node (node (node (node (lf 90119) (lf 95668115193863) (lf 1153043563685855302) (lf 90119)) (node (lf 26941055131661) (lf 1116994972773449786) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609439695047) (lf 963883575995449422) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859763) (lf 8191020979543525720078) (lf 1859763) (lf 1859763))) (node (node (lf 7379454317793767374980) (lf 837765197262700590) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 102262098051116) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 846753702403866636) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065690684) (lf 6936804515414115024916) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12147925139) (lf 117653516156933) (lf 12147925139) (lf 12147925139)) (node (lf 105016045559963) (lf 927837189072076846) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 936839988602601510) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 1153018271965249562) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 139647037456474) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 963872580610654266) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 1022439175163199568) (lf 1958091) (lf 1958091)) (node (lf 3359067) (lf 1153025970023153712) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 117658348478550) (lf 1204359) (lf 1204359)) (node (lf 34637770743823) (lf 1144027565653999694) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965261) (lf 1035945568885227606) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 8191102044336818536462) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 95665833492485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 1026938369496236076) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120901719) (lf 1022413882368851988) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099734106334) (lf 7969930269934786052116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416393365) (lf 139646433067015) (lf 12416393365) (lf 12416393365)) (node (lf 8389107765) (lf 1116988373153480750) (lf 8389107765) (lf 8389107765)) (node (lf 135805324288199) (lf 140749300326448) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522861) (lf 1153018272636338212) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682161262724) (lf 1144040758115811430) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286983) (lf 9150548933142830039098) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 5534689831825006821388) (lf 8389500973) (lf 8389500973)) (node (lf 3424615) (lf 7969840217733447778360) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1220741) (lf 139648581017726) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651750) (lf 1117019162029260902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1144039658134208602) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 1153030365788028942) (lf 2023639) (lf 2023639))) (node (node (lf 6420178585566483398790) (lf 1035926879268028468) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405095) (lf 126451354222636) (lf 16577405095) (lf 16577405095)) (node (lf 1826911) (lf 1022431474689376278) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 8560027923010472411158) (lf 3383707) (lf 3383707))) (node (node (lf 1269909) (lf 1117005966212005966) (lf 1269909) (lf 1269909)) (node (lf 12819226783) (lf 1116991671688069172) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738633) (lf 1022421581634715708) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 8560081975002093977638) (lf 3522875) (lf 3522875))) (node (node (lf 3288670247) (lf 10603937836) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 1144016568390221882) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 6789140486433576091660) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 8191210156016643063868) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1188989886728814596) (lf 6040158215) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 11879694480) (lf 1116988373152940076) (lf 11879694480) (lf 11879694480)) (node (lf 16443285653) (lf 1144039658134405220) (lf 16443285653) (lf 16443285653)) (node (lf 141303956185273) (lf 1153006176934510612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659219) (lf 102263507599418) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 7896044228741662457902) (lf 8120639529) (lf 8120639529)) (node (lf 122609909481630) (lf 1022413883442593828) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293455) (lf 1153024868766679062) (lf 3293455) (lf 3293455))) (node (node (lf 122606218043535) (lf 117656804786262) (lf 122606218043535) (lf 122606218043535)) (node (lf 4765294659) (lf 1144013269855060020) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 140752723623998) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 7231952435987167510576) (lf 3375437) (lf 3375437))) (node (node (lf 12416589993) (lf 1144009973467955246) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139599) (lf 126450683035724) (lf 44535523139599) (lf 44535523139599)) (node (lf 974899) (lf 8560117989505461846028) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 1153030369009254462) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155659) (lf 98966650806324) (lf 8560289163674697580624) (lf 155659)) (node (lf 33538393350157) (lf 117658348077132) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405532684431) (lf 9371909873022863589454) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389599349) (lf 6493929531958414721038) (lf 8389599349) (lf 8389599349))) (node (node (lf 2885787659) (lf 963865986695086126) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286613) (lf 113254932774956) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 1022435872064864268) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438225983) (lf 1153022669609173012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 125353251864652) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 963865985285799982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132933) (lf 140754334040102) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 7010609509406131847194) (lf 3227941) (lf 3227941))) (node (node (lf 29140078370853) (lf 1117018060839911524) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393151171) (lf 1116994970222952506) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056395) (lf 140754334384208) (lf 2056395) (lf 2056395)) (node (lf 3490139) (lf 7674737344151785357360) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 10604306522) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 1117010365936238678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912791167120) (lf 1144031961552732246) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800679) (lf 7231952417295469838350) (lf 8523800679) (lf 8523800679))) (node (node (lf 1207006484530044932) (lf 837768495663366196) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 6936804533563976614036) (lf 1144031961552699436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885015) (lf 1022424877485293588) (lf 16711885015) (lf 16711885015)) (node (lf 9408965512754617893054) (lf 8560262109091584475156) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 50031738707987) (lf 113255738097669) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685099188) (lf 1144009971320455214) (lf 12685099188) (lf 12685099188)) (node (lf 135805189808295) (lf 846777891659677752) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 7010609514903689986084) (lf 3309873) (lf 3309873))) (node (node (lf 88859811084653856798556166) (lf 139647037456496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 102262098313274) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 7305577262904345001996) (lf 7584211047) (lf 7584211047)) (node (lf 3359083) (lf 7969849224932702535736) (lf 3359083) (lf 3359083)))) (node (node (node (lf 122887) (lf 95666571690028) (lf 122887) (lf 122887)) (node (lf 8781505959233624260750) (lf 10604216432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 136347495825498) (lf 14564352149) (lf 14564352149)) (node (lf 13872496543863466164280) (lf 1153040261392826382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956877) (lf 1116991672560844852) (lf 9731956877) (lf 9731956877)) (node (lf 12819161239) (lf 8322416684) (lf 12819161239) (lf 12819161239)) (node (lf 6376054863) (lf 140754333909014) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 7010555464011580047382) (lf 3260681) (lf 3260681))) (node (node (lf 12684796045) (lf 1144027563976278094) (lf 12684796045) (lf 12684796045)) (node (lf 4228358201) (lf 927840486801653812) (lf 4228358201) (lf 4228358201)) (node (lf 136904835916005) (lf 936852083230507068) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522881) (lf 7010609516003201613862) (lf 3522881) (lf 3522881))) (node (node (lf 3825541157) (lf 136350046027820) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1035941170838618188) (lf 6107537483) (lf 6107537483)) (node (lf 62129454063665) (lf 1153011673955860492) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408249) (lf 8560172059089269456956) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384583) (lf 125351036813319) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 98961147199532) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1117019159747559526) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812360888) (lf 7674584206371291693076) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403111059) (lf 102263641997370) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 9150422825756193669166) (lf 16711622837) (lf 16711622837)) (node (lf 778329) (lf 1022424878559035428) (lf 778329) (lf 778329)) (node (lf 3227925) (lf 1153029266813255702) (lf 3227925) (lf 3227925))) (node (node (lf 999886538786652302) (lf 117656804884566) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14161600707) (lf 1026919679409291316) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 1022435875822960708) (lf 909387) (lf 909387)) (node (lf 3408207) (lf 7010609521500759752752) (lf 3408207) (lf 3408207))) (node (node (lf 1400875) (lf 963869286907691060) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 139646433181772) (lf 43435743043599) (lf 43435743043599)) (node (lf 111830139851395718072385586) (lf 1153024868095590412) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441023) (lf 1153040264614051902) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 10604306508) (lf 1153049062854688862) (lf 548883)) (node (lf 90673421238059478307651596) (lf 10604216396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125297806) (lf 1035941171509903438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566517) (lf 7674521152677973508110) (lf 8389566517) (lf 8389566517))) (node (node (lf 9597722763) (lf 1026916381478387758) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 7516815404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 846754801915494414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544365527102) (lf 8560136008302017871892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1252047976952643590) (lf 8926396492) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1548349) (lf 95665028546606) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 1130506872374657072) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211559) (lf 1153035864151556122) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 1144039658738401380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 927843783860142138) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194661) (lf 1044959923018727518) (lf 7584194661) (lf 7584194661)) (node (lf 3408225) (lf 8560226095687728234544) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 126454441500774) (lf 1597603) (lf 1597603)) (node (lf 97318524510351) (lf 10604118106) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027391120) (lf 1035945570361720918) (lf 14027391120) (lf 14027391120)) (node (lf 16712130791) (lf 7010609502809062080526) (lf 16712130791) (lf 16712130791))) (node (node (lf 1216014781350232070) (lf 927840488345157684) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 9002857884217955877012) (lf 136347495645228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885001) (lf 1022435872601735188) (lf 16711885001) (lf 16711885001)) (node (lf 2105598) (lf 1153049057888632852) (lf 2105598) (lf 2105598))) (node (node (lf 10671579275) (lf 1026933973664432206) (lf 10671579275) (lf 10671579275)) (node (lf 8523341871) (lf 8412553066105004310580) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 936849884207251512) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 7674728330355460833316) (lf 3522869) (lf 3522869))) (node (node (lf 15503532199) (lf 139646903238780) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 1035930176393625658) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 1153002877862707212) (lf 8523735143) (lf 8523735143)) (node (lf 3285391) (lf 1153030368606601272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1171591) (lf 8926101548) (lf 1171591) (lf 1171591)) (node (lf 3288719401) (lf 139648580960380) (lf 3288719401) (lf 3288719401)) (node (lf 1777861) (lf 1144050653250650202) (lf 1777861) (lf 1777861)) (node (lf 141303956299993) (lf 6051207677487115059220) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14026940557) (lf 102259682131973) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287270054) (lf 6862999539014284247086) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825364451415) (lf 1022424877887946778) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 1153018271696814102) (lf 3195149) (lf 3195149))) (node (node (lf 103364428988556) (lf 117656804606038) (lf 103364428988556) (lf 103364428988556)) (node (lf 516153) (lf 8486466143189543338036) (lf 516153) (lf 516153)) (node (lf 1117020816129425608) (lf 999902478013808700) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227973) (lf 1153025969352065062) (lf 3227973) (lf 3227973))) (node (node (lf 7046897705) (lf 95668115439662) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921869) (lf 1144027563506122828) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488242360368) (lf 7010555458514021908492) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3187075) (lf 8191291220809935880252) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384581) (lf 8926396460) (lf 1384581) (lf 1384581)) (node (lf 1482931) (lf 1116991671687872556) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151174) (lf 1144050653250650224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 6789194534027151147028) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 102263507877946) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 963865983540887598) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 8191291199919214952470) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140077751713934) (lf 126452763508826) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55530505183301) (lf 9371981916323250487348) (lf 55530505183301) (lf 55530505183301)) (node (lf 614443) (lf 140754334285892) (lf 614443) (lf 614443)) (node (lf 3211601) (lf 7969840213335401267248) (lf 3211601) (lf 3211601))) (node (node (lf 3154468899) (lf 98966650716212) (lf 3154468899) (lf 3154468899)) (node (lf 100949364581849158054887438) (lf 1117019159478976588) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 1153030365653811212) (lf 2007219) (lf 2007219)) (node (lf 10604290055) (lf 1153035866970128452) (lf 10604290055) (lf 10604290055))))) (node (node (node (node (lf 1204357) (lf 113260301967438) (lf 1204357) (lf 1204357)) (node (lf 26941189349391) (lf 1035941174596911182) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465229) (lf 113258020077646) (lf 5436465229) (lf 5436465229)) (node (lf 16712114357) (lf 6789140487533087719438) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403045515) (lf 95666572230702) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447603) (lf 113255738097708) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061472918) (lf 140752723230734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358887647) (lf 7969876226739257507860) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7895918115861830975622) (lf 8926494796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 1026916380069101614) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731273252903) (lf 936845486160740400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 6936768495413189017636) (lf 3326247) (lf 3326247))) (node (node (lf 125906229469349) (lf 1117019160351539302) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 9371873833230728282170) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 140754334580840) (lf 8389501029) (lf 8389501029)) (node (lf 3514795) (lf 1153043562209460272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 10604216325) (lf 172037) (lf 172037)) (node (lf 131404458762415) (lf 1035953269224816740) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586579) (lf 1144031961552912470) (lf 6107586579) (lf 6107586579)) (node (lf 17114783959) (lf 7674701296663068655630) (lf 17114783959) (lf 17114783959))) (node (node (lf 96217938911371) (lf 98965106933812) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819308711) (lf 125351842578476) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844703002650) (lf 140754333892628) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260675) (lf 6789140491931134230550) (lf 3260675) (lf 3260675))) (node (node (lf 102815008776339) (lf 113257214492677) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 927840484519936052) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243913) (lf 1044959920468590648) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 1153040262869221412) (lf 3391803) (lf 3391803))) (node (node (lf 15503581351) (lf 102265185058860) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 1116994970223247418) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 7231799293808627335180) (lf 8523735087) (lf 8523735087)) (node (lf 3457393) (lf 1153043562746331192) (lf 3457393) (lf 3457393)))) (node (node (node (lf 335879) (lf 117656670355500) (lf 335879) (lf 335879)) (node (lf 11216124826914795126824) (lf 963865983540641836) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14564237461) (lf 125352647983204) (lf 14564237461) (lf 14564237461)) (node (lf 141303956283609) (lf 1153003977911222292) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1543675923) (lf 927843786745823290) (lf 1543675923) (lf 1543675923)) (node (lf 1107989973884518550) (lf 9150395804158429397038) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122609976598687) (lf 1022439171539320858) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162383) (lf 1153022669743390742) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031887) (lf 1035945571099918422) (lf 105014032031887) (lf 105014032031887)) (node (lf 499761) (lf 9371909858729212428340) (lf 499761) (lf 499761)) (node (lf 1117020816129196200) (lf 140752723607612) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162439) (lf 1153035864956862502) (lf 3162439) (lf 3162439))) (node (node (lf 15637749927) (lf 1035923582410866734) (lf 15637749927) (lf 15637749927)) (node (lf 12248998395249496195084) (lf 117655261069388) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958547) (lf 8560081960708442816524) (lf 958547) (lf 958547)) (node (lf 3416479) (lf 1153043563014766652) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 9060712492) (lf 1646737) (lf 1646737)) (node (lf 1532083) (lf 963872580610506796) (lf 1532083) (lf 1532083)) (node (lf 122610110882003) (lf 1022398488668962828) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056379) (lf 7674638249566820237332) (lf 2056379) (lf 2056379))) (node (node (lf 1243022085866012676) (lf 1144016568994218042) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 94905178124558541550600218) (lf 927837186790375470) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876195) (lf 846767996055027750) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 1153049058022850582) (lf 3293463) (lf 3293463))) (node (node (lf 3422871587) (lf 136348368306266) (lf 3422871587) (lf 3422871587)) (node (lf 15369543875) (lf 1116991671956865076) (lf 15369543875) (lf 15369543875)) (node (lf 2056429) (lf 1044959921408114758) (lf 2056429) (lf 2056429)) (node (lf 3473751) (lf 7231979457584931782704) (lf 3473751) (lf 3473751))) (node (node (lf 12550791339) (lf 963872585442574394) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945543) (lf 139646433361996) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056419) (lf 1153043559793541132) (lf 2056419) (lf 2056419)) (node (lf 10603560965) (lf 1153035867104346182) (lf 10603560965) (lf 10603560965)))))) (node (node (node (node (node (lf 155655) (lf 95668115922990) (lf 1153049061244076102) (lf 155655)) (node (lf 24741897609229) (lf 102265185599546) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 8486466157483194499150) (lf 113813078204559) (lf 113813078204559)) (node (lf 1728691) (lf 8559955861018387841038) (lf 1728691) (lf 1728691))) (node (node (lf 1138699) (lf 95666437718062) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 1116994970222805036) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1022420478901846028) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 7231952420594004721684) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147957909) (lf 117656670355532) (lf 12147957909) (lf 12147957909)) (node (lf 103916399648923) (lf 9371873826633658515502) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 1022431475763118118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 7674674281662374150170) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 102260621803578) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 1044959922079203408) (lf 1958059) (lf 1958059)) (node (lf 3391835) (lf 7674728336952530599984) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 10603937797) (lf 1335431) (lf 1335431)) (node (lf 34637770711055) (lf 117658348109910) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965257) (lf 117655261102166) (lf 7583965257) (lf 7583965257)) (node (lf 8523817079) (lf 1153012773601722382) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 95666438111278) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 1035945568885194796) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901705) (lf 1022418280415428628) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106302) (lf 8191291198819703324692) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14563877013) (lf 139647037456460) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 95665834033198) (lf 8389107757) (lf 8389107757)) (node (lf 135805324288167) (lf 140752723509296) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359023) (lf 7674674287159932289060) (lf 3359023) (lf 3359023))) (node (node (lf 1026919682362613892) (lf 8926494832) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028807) (lf 963872583160873018) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 6051198665889813790732) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 8560136028093227171896) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1351813) (lf 139648581034110) (lf 1351813) (lf 1351813)) (node (lf 8781442908838841073806) (lf 126454441410662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 126451354222682) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8560226076996030562318) (lf 2039929) (lf 2039929))) (node (node (lf 7600770206283894702214) (lf 1035926879402246196) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577405079) (lf 126452159529004) (lf 16577405079) (lf 16577405079)) (node (lf 6376087639) (lf 1022435872735952918) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 6789149499130388987926) (lf 3178761) (lf 3178761))) (node (node (lf 12684845197) (lf 113258624155726) (lf 12684845197) (lf 12684845197)) (node (lf 17114325167) (lf 98964368621620) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738601) (lf 882808887701962812) (lf 66527500738601) (lf 66527500738601)) (node (lf 3350935) (lf 1153018272770555942) (lf 3350935) (lf 3350935))) (node (node (lf 3825541159) (lf 125354929586220) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 963883575726948428) (lf 15638143177) (lf 15638143177)) (node (lf 17114718415) (lf 7010501415318493364236) (lf 17114718415) (lf 17114718415)) (node (lf 3424627) (lf 8560145037491505184828) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1106053) (lf 9060433964) (lf 1106053) (lf 1106053)) (node (lf 97318457376912) (lf 95665833492524) (lf 97318457376912) (lf 97318457376912)) (node (lf 1098997070428668052) (lf 1117019159479058534) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303956054201) (lf 6789140490831622602772) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403094675) (lf 102263641817146) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262892584) (lf 837765194242801710) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 139652943757470) (lf 1022418281489170468) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326223) (lf 1153025968278323222) (lf 3326223) (lf 3326223))) (node (node (lf 122608365592727) (lf 1117010364258517078) (lf 122608365592727) (lf 122608365592727)) (node (lf 5033746499) (lf 8486529193584326639668) (lf 5033746499) (lf 5033746499)) (node (lf 892971) (lf 140754334236734) (lf 892971) (lf 892971)) (node (lf 3391821) (lf 7674674293757002055728) (lf 3391821) (lf 3391821))) (node (node (lf 15637815465) (lf 837768497341087796) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 7516930124) (lf 52232238784583) (lf 52232238784583)) (node (lf 811091) (lf 1153022669072302092) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 8191291221909447508030) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 102265185673274) (lf 1153043564356943952) (lf 286731)) (node (lf 33538124849165) (lf 126454441230412) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 113257214591054) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131109) (lf 6789077437138304417806) (lf 8121131109) (lf 8121131109))) (node (node (lf 5033271307) (lf 963865986829303854) (lf 5033271307) (lf 5033271307)) (node (lf 31339638464533) (lf 117653516156972) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1022439170599796748) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529118) (lf 7010609506107596963860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 152833659912198) (lf 125351037075463) (lf 152833659912198) (lf 152833659912198)) (node (lf 9224227824150619963546) (lf 963865986091106350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132901) (lf 1022418282294476848) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260709) (lf 1153024869035114522) (lf 3260709) (lf 3260709))) (node (node (lf 55528894308389) (lf 1117018059967332359) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486173379) (lf 102262903504954) (lf 127007486173379) (lf 127007486173379)) (node (lf 1663147) (lf 1022439175700070488) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 1153030368069730352) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 125354929856612) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 117658348388438) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912791167120) (lf 9371972927815693402198) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800663) (lf 7674674275065304383502) (lf 8523800663) (lf 8523800663))) (node (node (lf 79174300680324) (lf 98964972601396) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424759972) (lf 125351037190188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 1022425976996937748) (lf 14564384921) (lf 14564384921)) (node (lf 17249059064) (lf 1153040261795479572) (lf 17249059064) (lf 17249059064))) (node (node (lf 50031738707979) (lf 113258623877198) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564735) (lf 837768491838160948) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 1022420481854636088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 7674692301558441803812) (lf 3375413) (lf 3375413))) (node (node (lf 10847144904496058220550) (lf 136348368339064) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 1116994970223067194) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 7674512144379207122956) (lf 8523751535) (lf 8523751535)) (node (lf 3391851) (lf 1153025970560024632) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 102263507337260) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 139648580960368) (lf 1450033) (lf 1450033)) (node (lf 1728709) (lf 8322416730) (lf 1728709) (lf 1728709)) (node (lf 13872496543863466033208) (lf 8560289127390813863950) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11879456911) (lf 1116991671687872519) (lf 11879456911) (lf 11879456911)) (node (lf 16577454231) (lf 139646433361964) (lf 16577454231) (lf 16577454231)) (node (lf 8523604055) (lf 1022408385213284378) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 7231916392896497319958) (lf 3293449) (lf 3293449))) (node (node (lf 1220749) (lf 1144027563506122759) (lf 1220749) (lf 1220749)) (node (lf 4228358193) (lf 9150512901047276126260) (lf 4228358193) (lf 4228358193)) (node (lf 128108608659625) (lf 1022431477239513148) (lf 128108608659625) (lf 128108608659625)) (node (lf 3547567) (lf 1153024869840420902) (lf 3547567) (lf 3547567))) (node (node (lf 7046766629) (lf 10604216364) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 113257214492748) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992464) (lf 7674593209172499939340) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3424633) (lf 1153029269363392572) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646727) (lf 125353386082348) (lf 1646727) (lf 1646727)) (node (lf 3557187603) (lf 98962086723628) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 9372063008604333998182) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302812229816) (lf 8560027921910960783380) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013723795) (lf 1116994971095728186) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 837765196524503086) (lf 16711622825) (lf 16711622825)) (node (lf 778321) (lf 936838889090973732) (lf 778321) (lf 778321)) (node (lf 3277077) (lf 7674737329858134196246) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459926) (lf 1144031962022789206) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8338874188302428700867) (lf 1035926877858742324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 1022439174357893188) (lf 909355) (lf 909355)) (node (lf 3440975) (lf 7231970450385677025328) (lf 3440975) (lf 3440975))) (node (node (lf 3154485291) (lf 1035926880945750068) (lf 3154485291) (lf 3154485291)) (node (lf 52232104534031) (lf 1035953265466703948) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023669) (lf 7674701295563557027852) (lf 2023669) (lf 2023669)) (node (lf 3473791) (lf 1153043563148984382) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548899) (lf 113260301500421) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 139648580960332) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1035941172315209806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564533) (lf 8191029986742780477454) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403029131) (lf 1035923580733145134) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337364) (lf 136347495530540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 1022424877082640398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457101795695841518534718) (lf 1153024868632461332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546515) (lf 9060614220) (lf 10671546515) (lf 10671546515)) (node (lf 4094124085) (lf 1116988373153300526) (lf 4094124085) (lf 4094124085)) (node (lf 9003056068993060733092) (lf 1022421580829409328) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 1153040262198132762) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414891845003001860) (lf 126451354222597) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 8486430117691059191866) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 140752723886174) (lf 8389533805) (lf 8389533805)) (node (lf 3440993) (lf 1153035865627951152) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 10604290160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 136350046027866) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 7674692289463813898254) (lf 16712130775) (lf 16712130775))) (node (node (lf 1216014783430647814) (lf 963869285229969460) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424645268) (lf 8322236460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711884953) (lf 1022439171136667668) (lf 16711884953) (lf 16711884953)) (node (lf 17249059064) (lf 6051225692985136201750) (lf 17249059064) (lf 17249059064))) (node (node (lf 12550660251) (lf 1035941172919189582) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 9150422829054728552500) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243941) (lf 1022431476971077688) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 1153029267752779812) (lf 3277113) (lf 3277113))) (node (node (lf 11745419427) (lf 139647037456508) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 9150620990736868098106) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 6051207673089068548108) (lf 7449927759) (lf 7449927759)) (node (lf 3375473) (lf 8191291218610912624696) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1237127) (lf 5100634119) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 810743593928343596) (lf 7583703087) (lf 7583703087)) (node (lf 2007257) (lf 139646433460314) (lf 2007257) (lf 2007257)) (node (lf 141303956299961) (lf 6789077440436839301140) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14027202705) (lf 102263507484730) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287270038) (lf 7600869301964008489006) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825364451407) (lf 1022425977399590938) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 7231952421693516349462) (lf 3244301) (lf 3244301))) (node (node (lf 87421577519247) (lf 1026938371710943318) (lf 87421577519247) (lf 87421577519247)) (node (lf 516145) (lf 963869283820683316) (lf 516145) (lf 516145)) (node (lf 1117020816129425576) (lf 1044938474623098940) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 1153030367398641702) (lf 3260741) (lf 3260741))) (node (node (lf 11342766245) (lf 927837191353778222) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 117653784674380) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312604388730732592) (lf 7231916387398939181068) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3219847) (lf 8560226102284798001212) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646725) (lf 9060614188) (lf 1646725) (lf 1646725)) (node (lf 12550840499) (lf 98964368425004) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 139646433460336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 6936768486617095995412) (lf 1007707) (lf 1007707))) (node (node (lf 7748434236364146507923) (lf 102262903357447) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 95665833738286) (lf 34638576050203) (lf 34638576050203)) (node (lf 843875) (lf 140752723410980) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 1153035863883120662) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 126452897726554) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 1116991671688364084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 109412288176133264657432618) (lf 1022431477910601798) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 8191201142220318539824) (lf 3244369) (lf 3244369))) (node (node (lf 3959808043) (lf 1144013272002838580) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 126452159529036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 8560226075896518934540) (lf 2023651) (lf 2023651)) (node (lf 8925839367) (lf 1153040265016705092) (lf 8925839367) (lf 8925839367))))) (node (node (node (node (lf 1335429) (lf 117658348077061) (lf 1335429) (lf 1335429)) (node (lf 34637904994343) (lf 113260301779022) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 1144027563506401358) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007269) (lf 7674584203072756809742) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 1116988374025961518) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 1026933971449659436) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 140754333843470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358887615) (lf 1153029266679037972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10268893333) (lf 9060712524) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 1035923579323858990) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798918) (lf 1022431476434206768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 7010555471708161441828) (lf 3375405) (lf 3375405))) (node (node (lf 810740302977712260) (lf 126452159528965) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1646665) (lf 963872580879171642) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 6789041407241773760524) (lf 7315693645) (lf 7315693645)) (node (lf 3391845) (lf 1153049059767681072) (lf 3391845) (lf 3391845)))) (node (node (node (lf 303109) (lf 10604290172) (lf 303109) (lf 303109)) (node (lf 105015105904783) (lf 1117018062517633124) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761491) (lf 9372062999808240975958) (lf 1761491) (lf 1761491)) (node (lf 2089207) (lf 1153025967741452302) (lf 2089207) (lf 2089207))) (node (node (lf 113810124955787) (lf 1026919680013271092) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819308695) (lf 1117018059967332396) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844702937114) (lf 846759199962005526) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3416479) (lf 6936714444521079078934) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776331) (lf 113258624057422) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911243935) (lf 963869282075770932) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500754985) (lf 140752723574840) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440955) (lf 1153049058962374692) (lf 3440955) (lf 3440955))) (node (node (lf 8486285992611741450374) (lf 10603823148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 102262903799866) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 7674521151578461880332) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 1153049060304551992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598023) (lf 117656804573228) (lf 598023) (lf 598023)) (node (lf 97318457376912) (lf 95663551791148) (lf 97318457376912) (lf 97318457376912)) (node (lf 16443449493) (lf 1144039658134306916) (lf 16443449493) (lf 16443449493)) (node (lf 141303956283577) (lf 6936669407425293664276) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1812111379) (lf 927843786880041018) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 810743598760230958) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 1044959918455324698) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211535) (lf 7010609507207108591638) (lf 3211535) (lf 3211535))) (node (node (lf 122606218076303) (lf 117655261069317) (lf 122606218076303) (lf 122606218076303)) (node (lf 466993) (lf 98963563429940) (lf 466993) (lf 466993)) (node (lf 1117020815994978472) (lf 140754334220348) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211591) (lf 1153049059096592422) (lf 3211591) (lf 3211591))) (node (node (lf 11879653541) (lf 95668115734574) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 1117010363385823308) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958515) (lf 1153018271025725452) (lf 958515) (lf 958515)) (node (lf 3441021) (lf 1153049060572987452) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1384601) (lf 139646903238700) (lf 1384601) (lf 1384601)) (node (lf 1466531) (lf 102260621656108) (lf 1466531) (lf 1466531)) (node (lf 119311441748119) (lf 1022407284762116108) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 7969786154746709934100) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 151736094466052) (lf 113254932774917) (lf 151736094466052) (lf 151736094466052)) (node (lf 94905178115550791936065562) (lf 8412643134799017001006) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 1022420480646676518) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 6936768489915630878746) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 8926494810) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9372062981116543303732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941707) (lf 140752723689542) (lf 1941707) (lf 1941707)) (node (lf 3211609) (lf 7674701315354766327856) (lf 3211609) (lf 3211609))) (node (node (lf 11745452171) (lf 102265185321018) (lf 11745452171) (lf 11745452171)) (node (lf 114912858267791) (lf 136347764326476) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056403) (lf 1153049057351761932) (lf 2056403) (lf 2056403)) (node (lf 10604290092) (lf 8191327255104513048646) (lf 10604290092) (lf 10604290092)))))) (node (node (node (node (node (lf 286727) (lf 98966650126341) (lf 8191327260602071187536) (lf 286727)) (node (lf 33538393350181) (lf 1144016570537721914) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439694991) (lf 963883577471844430) (lf 122609439694991) (lf 122609439694991)) (node (lf 9224480056518695862450) (lf 1153002877996924942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1006739467) (lf 927837189676056622) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 102262903357484) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 1022424876948422668) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 7674674278363839266836) (lf 2089087) (lf 2089087))) (node (node (lf 1253525) (lf 117653516156935) (lf 1253525) (lf 1253525)) (node (lf 105015911276699) (lf 963865983809404974) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 1044959919260631078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 8560117997202043240474) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1035930175722324026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 140751447810128) (lf 1859787) (lf 1859787)) (node (lf 3440987) (lf 8560172052492199690288) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 10604290138) (lf 1597575) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 1035945572643422294) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396716465226540220488) (lf 1117010363385856086) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121147495) (lf 7674638246268285353998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206988890263601156) (lf 95666572329006) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716973625493) (lf 117655261069356) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549304248486510664) (lf 846758100450377748) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 9445881521099733975230) (lf 8560226080294565445652) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14564139161) (lf 963883578881130574) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 1144009971320356910) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 140749300523056) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 7969822192339821985828) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 9060712560) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 9371909862027747311674) (lf 5436416069) (lf 5436416069)) (node (lf 1941732) (lf 6493920523659648335884) (lf 1941732) (lf 1941732)) (node (lf 3309929) (lf 1153024871048380472) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1613957) (lf 95666437472300) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651726) (lf 1144040759793533030) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777875) (lf 126452159529050) (lf 1777875) (lf 1777875)) (node (lf 66527500640313) (lf 1153035863346249742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600842263877932630150) (lf 98964972896308) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819259543) (lf 1144040757645852716) (lf 12819259543) (lf 12819259543)) (node (lf 6376087631) (lf 1022439171270885398) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 6789194535126662774806) (lf 3211529) (lf 3211529))) (node (node (lf 1269901) (lf 113258758373454) (lf 1269901) (lf 1269901)) (node (lf 17114325151) (lf 1144013269854945332) (lf 17114325151) (lf 17114325151)) (node (lf 108807751456828358694338600) (lf 1022424880169648188) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375425) (lf 8560118003799113007142) (lf 3375425) (lf 3375425))) (node (node (lf 7046766631) (lf 126454441230380) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 113255738097740) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7231862344203410636812) (lf 17114718383) (lf 17114718383)) (node (lf 3252619) (lf 1153025970828460092) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187975) (lf 125351036813317) (lf 1187975) (lf 1187975)) (node (lf 11879645328) (lf 1144009971319816236) (lf 11879645328) (lf 11879645328)) (node (lf 1761367) (lf 126452159610982) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 6936714443421567451156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013707411) (lf 1026922978548154426) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 8486340039101441851438) (lf 12416622761) (lf 12416622761)) (node (lf 139652943691934) (lf 846766896543399972) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178773) (lf 7674728322658879438870) (lf 3178773) (lf 3178773))) (node (node (lf 122608365592719) (lf 1117010364392734806) (lf 122608365592719) (lf 122608365592719)) (node (lf 13356277955) (lf 1026919678603984948) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 1022425980218163268) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 8560118009296671146032) (lf 3457357) (lf 3457357))) (node (node (lf 15637881001) (lf 98966650322996) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 136347495645260) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 7010609501709550452748) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 8560226103384309628990) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 102265185689658) (lf 1153049061915164752) (lf 548875)) (node (lf 59927477723149) (lf 10604118092) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 113258019897422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131061) (lf 7231799294908138962958) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812062219) (lf 95666437832750) (lf 1812062219) (lf 1812062219)) (node (lf 33538661720085) (lf 6040420396) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 140752723214348) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 7231970434992514236436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1252047976952643590) (lf 126450682920965) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9224218816401005428890) (lf 9371909855430677545006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705812644005) (lf 846773493613166640) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 1153025968546758682) (lf 3309861) (lf 3309861))) (node (node (lf 55528894341157) (lf 125353252061284) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 1144016568389828666) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 1044959922616074328) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3318163) (lf 7969930285327948841008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 126454441484390) (lf 1335443) (lf 1335443)) (node (lf 97318524510375) (lf 1144031963700510806) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027440272) (lf 1035945569556414550) (lf 14027440272) (lf 14027440272)) (node (lf 7986798679) (lf 8560117990604973473806) (lf 7986798679) (lf 7986798679))) (node (node (lf 1171471) (lf 98965106819124) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 126450683035692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043081) (lf 936830092997951508) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249059064) (lf 8560289130689348747284) (lf 17249059064) (lf 17249059064))) (node (node (lf 1270046982567772170) (lf 113255738097671) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228341807) (lf 7600896326860307644468) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 1022421581366280248) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 1153024869706203172) (lf 3424565) (lf 3424565))) (node (node (lf 10847144907794593103878) (lf 1144050653720461432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094345) (lf 102262903619642) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 7969660049559096819724) (lf 7584211023) (lf 7584211023)) (node (lf 3457387) (lf 7674728341350577111096) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 102263641554988) (lf 319495) (lf 319495)) (node (lf 3288719405) (lf 136350046060664) (lf 3288719405) (lf 3288719405)) (node (lf 1728661) (lf 139646433362010) (lf 1728661) (lf 1728661)) (node (lf 13872496543862660726840) (lf 1153043559927758862) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14026940559) (lf 98964972994612) (lf 14026940559) (lf 14026940559)) (node (lf 16577257623) (lf 1144050653250650156) (lf 16577257623) (lf 16577257623)) (node (lf 8523604047) (lf 846761398985261082) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 7674638250666331865110) (lf 3326217) (lf 3326217))) (node (node (lf 1548437) (lf 1144027564110495822) (lf 1548437) (lf 1548437)) (node (lf 516157) (lf 927840487606960180) (lf 516157) (lf 516157)) (node (lf 136904835915977) (lf 972880880249536572) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178821) (lf 7305766428382346068006) (lf 3178821) (lf 3178821))) (node (node (lf 3825606697) (lf 139648580960300) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 1117005965339246668) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992432) (lf 6789194529629104635916) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3449251) (lf 1153030368875036732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187973) (lf 126450682658821) (lf 1187973) (lf 1187973)) (node (lf 3959840803) (lf 1026919677798285356) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 1144040757646032998) (lf 48934106488855) (lf 48934106488855)) (node (lf 9187586568371679461560) (lf 1153011674492731412) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161207443) (lf 1116994971229945914) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 9371783754641110941742) (lf 16711622809) (lf 16711622809)) (node (lf 729169) (lf 1022431475628900388) (lf 729169) (lf 729169)) (node (lf 3293461) (lf 8191246163922941165590) (lf 3293461) (lf 3293461))) (node (node (lf 999903581552459918) (lf 1144031962157006934) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 9150620987438333214772) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 1044959921273897028) (lf 811083) (lf 811083)) (node (lf 3457359) (lf 7305757426680649449520) (lf 3457359) (lf 3457359))) (node (node (lf 3020251171) (lf 98966650617908) (lf 3020251171) (lf 3020251171)) (node (lf 52232104501263) (lf 1117018059967332428) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 7674728317161321299980) (lf 2007267) (lf 2007267)) (node (lf 3506559) (lf 1153049060707205182) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 113260301951054) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 963883580558852174) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 9371981930616901648462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 1153003977508569102) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476770955) (lf 1035923580867362862) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 8322121772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 1022425976594284558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358953183) (lf 7674701299961603538964) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14429642899) (lf 136348368306252) (lf 14429642899) (lf 14429642899)) (node (lf 4094124077) (lf 95665833852974) (lf 4094124077) (lf 4094124077)) (node (lf 9003074083391570215076) (lf 1022424879364341808) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 1153049058291286042) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414894044227608580) (lf 126452763590758) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466154191170060422) (lf 927843785336537146) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 140754334498910) (lf 7584194637) (lf 7584194637)) (node (lf 3473761) (lf 8191327243009885143088) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1089541) (lf 10604306544) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 10604216410) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1117010363386036310) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 7969840194643703595022) (lf 2040055) (lf 2040055))) (node (node (lf 9961593105863866925062) (lf 963869285364187188) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12819308723) (lf 139646433181740) (lf 12819308723) (lf 12819308723)) (node (lf 1117012018962432152) (lf 1044959918052671508) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2105592) (lf 6789095455934860443670) (lf 2105592) (lf 2105592))) (node (node (lf 12550627475) (lf 1035941170838618119) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 837768495059386420) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 1130517868027969592) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309881) (lf 8560226089090658467876) (lf 3309881) (lf 3309881))) (node (node (lf 127005338427555) (lf 95668115193900) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1035930177198932026) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 6493929530858903093260) (lf 7449927727) (lf 7449927727)) (node (lf 3408241) (lf 8560226100085774745656) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1368199) (lf 9060319276) (lf 1368199) (lf 1368199)) (node (lf 7583703085) (lf 95662612267052) (lf 7583703085) (lf 7583703085)) (node (lf 1777813) (lf 1035953266943115364) (lf 1777813) (lf 1777813)) (node (lf 136905775456473) (lf 6936651393026784149524) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 936845489248256140) (lf 102259682131975) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1107986675349635222) (lf 8486313017503677579310) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364418639) (lf 1022431474957811738) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 7674674279463350894614) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031895) (lf 1026938371845161046) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094107697) (lf 9150548929844295155764) (lf 4094107697) (lf 4094107697)) (node (lf 1049465172316979368) (lf 1044959920737026108) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 8191291208715307974694) (lf 3293509) (lf 3293509))) (node (node (lf 11879653543) (lf 963865988372807726) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1026938369496236108) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 7674638245168773726220) (lf 974965) (lf 974965)) (node (lf 3375485) (lf 1153035866433257532) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253521) (lf 136348368306220) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 1144013269854748716) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 1144050653250683000) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007675) (lf 7010555462912068419604) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 102263642095674) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1144009971320061998) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811075) (lf 140754334023716) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 1153040261929697302) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 8926396506) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 98964368916532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958125) (lf 1022435875957178438) (lf 1958125) (lf 1958125)) (node (lf 3359063) (lf 8560136023695180660784) (lf 3359063) (lf 3359063))) (node (node (lf 3154468875) (lf 102265185206330) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644899552838074382) (lf 1144040757645852748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 1153035863212032012) (lf 2023635) (lf 2023635)) (node (lf 98965106622469) (lf 1153049061109858372) (lf 98965106622469) (lf 98965106622469))))) (node (node (node (node (lf 1597573) (lf 117658348462166) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 1117005967889727566) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965263) (lf 1144027563506499662) (lf 7583965263) (lf 7583965263)) (node (lf 16443547829) (lf 1153011674090078222) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476885643) (lf 1116988373152940039) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740181) (lf 113258019799084) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1022407285298987028) (lf 1777753) (lf 1777753)) (node (lf 141304358756543) (lf 8191246162823429537812) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12416393367) (lf 139646433067013) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 1035923580129165358) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798886) (lf 936845487771353136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 7674638258362913259556) (lf 3440941) (lf 3440941))) (node (node (lf 1026913085091496068) (lf 126452763689062) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4899528773) (lf 8486466146488078221370) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 7674485122781442850828) (lf 7315693613) (lf 7315693613)) (node (lf 3424613) (lf 7010609525898806263864) (lf 3424613) (lf 3424613)))) (node (node (node (lf 565253) (lf 10604216327) (lf 565253) (lf 565253)) (node (lf 131403384938639) (lf 125354929782884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 1144031961553010774) (lf 1728707) (lf 1728707)) (node (lf 16577781975) (lf 7674728318260832927758) (lf 16577781975) (lf 16577781975))) (node (node (lf 113811198697611) (lf 1026919677798285319) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577454265) (lf 125352647884844) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388194831515674) (lf 1022424877619511318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 7231862349700968775702) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 113257214492679) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866543) (lf 98962086920244) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 140754334187576) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473723) (lf 6789194543922755797030) (lf 3473723) (lf 3473723))) (node (node (lf 1384489) (lf 113260301500460) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1144016568390123578) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 8559964867118130970636) (lf 17114718439) (lf 17114718439)) (node (lf 3506545) (lf 7674701321951836094524) (lf 3506545) (lf 3506545)))) (node (node (node (lf 335877) (lf 6040158213) (lf 335877) (lf 335877)) (node (lf 11879694504) (lf 1026916379263352876) (lf 11879694504) (lf 11879694504)) (node (lf 1613973) (lf 1117018060235931748) (lf 1613973) (lf 1613973)) (node (lf 136905641238745) (lf 7231817312605183361044) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1812127763) (lf 963872583764852794) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 837765193303277614) (lf 3825639465) (lf 3825639465)) (node (lf 140202699514015) (lf 140752723329050) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244303) (lf 7674692293861860409366) (lf 3244303) (lf 3244303))) (node (node (lf 122608365592731) (lf 117656670568534) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441185969646010416) (lf 1116991671688183860) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909421) (lf 1022424880303865918) (lf 909421) (lf 909421)) (node (lf 3227975) (lf 6936804530807277813808) (lf 3227975) (lf 3227975))) (node (node (lf 12416524453) (lf 1116988375703683118) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531337228) (lf 117656066375756) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974947) (lf 7231952416195958210572) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 1153029269497610302) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1646745) (lf 810743599364210734) (lf 1646745) (lf 1646745)) (node (lf 1466515) (lf 1026922976333217836) (lf 1466515) (lf 1466515)) (node (lf 122610110881991) (lf 1022413881831981068) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347516) (lf 8560081965106489327636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147925139) (lf 113258623778892) (lf 12147925139) (lf 12147925139)) (node (lf 105016045559987) (lf 8486430111093989425198) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 1022424878693253158) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 7674638252865355120666) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 9060712538) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1144013269855338548) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 1022435876628267088) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 8191210149419573297200) (lf 3277145) (lf 3277145))) (node (node (lf 12550758563) (lf 1035930179480633402) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 1144050653250650188) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056371) (lf 6789068429939049660430) (lf 2056371) (lf 2056371)) (node (lf 10603560967) (lf 1153040265150922822) (lf 10603560967) (lf 10603560967)))))))
set_option maxRecDepth 524288 in
private def p27626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x437c35247798f9e1de23b8c79b0ee11d0e3a687428f4b1ef43d25075849e08aa349c3310d251f963f287390d1f19cc34785e305ed406e81487d68f0b173c12682428f0710dc26284b88ed30354219808104cd1c963ed87928d871f5c35ec7e70ed10c0627a907484c7098c5a685b9215d098e18087850d7a1fa43c186c30fae2dec8738adb03f619cc131867b0e4a439481b831304f6406a872c32d13e2030487443018ce60c0413190f321ca15ac2dc8b4d16be12e421b8b5709b627c2879cb4316f6098c8458b5ea1e318ac2d9868ca1df033406250ed8706147284dc799213543ae0f182f0a1d316a42d9824b03762dba857c67316f642bc53950e796f6098c19985bb0ce61a4c5af908b16851bfe3e986fea0c3418403150e58ce61c92871c1e10ab51cde3c78736a1c310dc23a50cd8b5a433286fc5f9061143762d6868c8f5f1ebc2ba50db8c761a8a86cc6bd0fb1435e20e85d0a1ab09ec83f508b8cea0f2c2d0908aa15f168c19290af0e49434e0fd858ea1a319ec0fd833f0b8e1aac2fc8310a19f030420950cd8cea1e64866909aa17f04d485f50cd8f061a3436185d70fae19f2844c7e70f051c9613190890e49426e33a84bd097615ac84d472584c61a4c346832d0c5a27c43928b56a19719cc34950c987224062863c5b90d250c0618089f08e931f643ed87488f3319c43f287e90d861af43eb8785218d1afe35f8798a18f12f425d85630bb619f2862c43d092d430e100813d21390c0618090c1826a427619c867b213941be33d827b20dd0c0609a8301217f19ec13d833906150c0685f830116fa07ec56d826306661ac47f650bf8b0a19ec1a09016a17b168c857868ca17710fc2208034a12319ec1a086aa84c72d7c13184c916f91c9613d90688937418c39242638936161433d833b0986405a12fc26300f2097a834c64302320b6a24dc9f10cf642448344495893617dc24a50b987a20f3c01a50b78ce619f485ad07d216719cc31585b30d1d148627a8520a16313f42e083910c7e14c2857d07d0d0542b619f86a4a1570d1435250a989fa14040de47ab8d861eac2ba478b8d7e1e2a853c5a1214b135433990a30cfa1f5c36187830fca411a851c4d5079a16e433985d70bb61a3421784b8a1431f6c3c2442f885e1e1284fc2570b9d427613d8310a1371784346509989fe140401a50898ce61a34349862b066642245b750978c5a135c34647678f7a1d9a84ac5cf21271f643ed87b6a1230ce44f8508f887a1262846c3cb0ce6422e3f486bd0f0a1f9436187d70cfa176c25c508983762b6a843c6730d1d421612b85d0a0cf09ec33d833903f6419a841c0c103f60cf4123508183f6091a83fc64302320b5283ed0630fc941ee302849ca0f31f3c3d1507783ea08a2345c68b0ae941d61c18520a0e7034413250718aea1e243de87aea0df0ce4184506d8aca15cc2e8821b07e91a36339868c8ec712e41ee87830fce1d8a835c12705e141a613d9067826a0c42832c78320c71f9c3eb47298f7a1ca2830c7b30d95417e13f860701de0b5215ac36707290aae02281d502fa0682074c2ab0be60ad2073c0e901ce181a02fc05f0112029a82ec2750611416e321811aa0b309cc16a50198c82406223dc47b0902181a82bc17d033d100e31082ae86d3100c1b483928003003c0008374a0ab015c0ec8082a0a70ed41fd8430a0a301641dc8082a09f13f433c86390c0d41361e186630ab51c263ea8708a097003c001800100c60e14362875b8fa61d6a342c6c30fae1a12824c3c301051cf639e86850fae1b0c39c87c105ee15c42f5473d8ac215942f582f70f8a1f3c39e502b8b92105a814c7e70e71407682284f0885f1af43f44429885201ec2174c2f88360f241ee474b815e05a20b6c16d047205aa2b4cac30ad2319a289c4fb0a251a2632186068ad3168c63485690d861f5c339901c8ad3290463487390f061f943a586890ad2319c35983251fb51a262648c448ad331a45208c670e9619cc2b48c130b721a4c346832d0bc240ac35983310666365c5d98b1d04f640a22b4c3130e9619cc2b485e10c5a30bc08c86890d260cb4815817301820ccc58e502b825212ec62246898c5a30bc08c85e30ce615b42dd8689163a0bdc1a180c1176604d40b94569988a19cc346856b0d220cb425c902b086e2ecc2b48c2e8e9719cc2618c45208e304c26d8c2f0c5a10dc3a550478ce616e41e6868d0bc212e23a5c68d0ad612e2360c6c10e9541168108790a0871a0c2b282f6a08319cc34886930bae157c33e503f8c26168c193867ea07b19ec13d8308a06f19cc81e473b8ce640dc36187d720621cec35e87e9207b1a4434985d70abe19fa818c2f90bba40c281dc7e920731f6c39d50378ce61ce43f282f90bc61a4281ac26b05ed40ce20d84f0a0630bec2b2867ea05f0efc2ad502d8ce61e0c3c286c30d7a1f5c3f4867d0abe1a32815c67b0ce61a3413d856b0b7612f458e8129205307ec18847ad8a66192a345c7db0f5915a62f4856d0ad21a2c18c82f68d1716e460984db0b762c74060856b0ad20cb4345811902e604a425e5027894618a4812c60f05c21932811c24f0b760ccc1af868f0e8e40863f387e4a03f168c80ec3250d05406e19b8308a03313f42e181bb0a61405e31e86aaa02b132c1e4838307e1155603b807d04cd154e2a980810aa9) (q (ReplayFast.packedGroup 6 0x7ec184516d84d60be28b5d0650cfd08c60e981c5046145a630d82aea2cf18742895165813643ba8b1c09b018945862e386310d45457e1e58782a1b7171c86d515d8b4219f28add0650d011f1e20d87c6a2b3182c8abc5a1222e4556832867ca2a71dbc3c451518b8a436a892c4a32021448e35f84f0a22f10dc88ac3cb0971443e0f28556a1db0f3425c50df879612f285bc5a1216d42f62518648a15707942ad508d8c6241b62e286a28edb1db43bc8472a0c70334064504783da1e9a207c583081d410e1b38396a06b00e489150318ce24452811c5bd20d91d8e33a8762a03f19c485e473d8ce21cf280ac67120851f9e87e90de8fb719c481847d58ce6408a3e9c62f21d91e6e33c879a8f9f165484647cd89aa411a3e3c5b5202908c627a82308f8319e485547bd8cf644923ddc6772069043e026810e8f6713d488b47b180ae443a3d7c67320c51e0e33a87828f5319c480f479d81a2099a17dc67705f5147627a851c832700f40c94195807a06520c8c03d03210dd601f837486ef00fc1bb40a78072029a054c039015102ae01c80aa822701340894111809a0442086c04d021902c602580b08167012c05940b7809602da05ac04b016906ae02781aa835b013c0d641a9809e06a20d7c04f035d03f601d80fc86f300fc1bc4197807a065a07dc03b01f503e601d80f8870f01441c3438980a20e221c2c05107091a4633986908ecb1f6c3b247778fb61e722f5c7e70bd51d7e3f38776802f1ecc00b47558f661d5238bc7b30e2d1c363d9870c8daf1ecc36b46e18f661b8235cc7c70d711d4e3e387528e2b1f1c38a46f78f8e1bda375c7c70dd51d363e3875e8e671d3439947238e9a1c8a3d3c7bd0f5d1e7e3de87ba8f1f1f3c3e6472f8f9e1cba3acc7cf0f3d1d163a287588f031d143d447618e8a1e023a8c7450ec11cae3c787a68e331e3c39547118f1e1c62387c78f0e1d1c063ea87508d9f1f5438046cd8fa61c422f5c7c10bd515d63d8857480c71b3c03146c78d9a018a362c6c700c51aee3628062802f1aec00b46b98d72005a863c673218d0bde33b82f685f319dc17c42fd8cee0bf233ec6710cf91a0e33886828d2b19cc34a44bd8cea12f2260c675098112e633a84b8897719d425d44bf8cea12fa283c4f30a0d14262798508a1df014c87750db8cf2436a82dc05520b50ad602c82b4a107172484150978b72425a82ec67b20b90da602c8368a0af075482b504d83ce41320dec05703790e5e02c8396873701641cd439580b20e521c9c05907250e6602c83988d4f19e435346a58cf21a92354c6790d511a8e33c86a28d5719e435550178cf2405a0cfc045033d0c4633d8310830b14040c2436d89fe0db2063c053018d14c627e85308237015408d40c980a60322061c0530185031602980c4815b0104056451589f61452297c4fd0a5d14b627e852c833b01140ce41a5808a06920d0c0450341068e02281a286fb011c1be43098cf60c22185c67b06150c3633d830c861f19ec187503f8ce240fa28bc4fb0a2d45163389144a27f19c489f4e9f808a3a7a854c0572151372e10582071b95027604e858e94cb454412a825714c94546592824f1595453e1cb84ff06d6181a8a6c60701ea4522222c589040207fc30384438886111401a514b9fae13bc7ec51498b12161c0519098a1ef43dc169451f9f4e0d747bc42318b66147a117c231045e0b4a8a3c3551e35451633a8677175d450e2cf818f0421450613d833920d144fe33a867318a944de1e4841b07e93eee1ae8fba9ea738f410f8f5285df0bbc89b513d8c6a1864255866ca27716ec2d98b1ea27310f4232513785da020a74fc06b004a0682701cea51c060f9c74f47d98c3212cc33446858ce21a12392c7250fb11f9633887e4a26b18442cd867f8ce219fa899c32506322132898c7310e431ef439046818ce21a0281ac1f5206944be30c866aa0c710dc26984ba8fcb19fc83187e48edf1ef43b7473989a61a32342c6850e7144b63f186c106bd42d633890b50cfd1c7e0c7871ea257010c022827506520aca894c61b22511c7e30a84f30b3e093c0f683210a0e08443cf87cf0e3d447e127911ea253010c022827305d60ac2893c1c11a0d44168828062a24b08cc11c8310a247018c88280aa8e8f40a43a351218086011c232849f09e1447e0f682288f471e8c3e7876ca23b09ec169511b80de01cc12e51198956124a3d0c7bd0f4135ce6c58d7307ae324288bc5b30a391b263e386c900c51dd63ba8062a1d3018c8748190a22b18442cd84f305620abc0c383130a0e19fc889c79f0f9e1f72888c11f0105443e11a81bca21b11fc24381708de71f4c379510b8f4a1e223e1c7db0f8617aa365c6cb00c5442610f846f11191ba63ea86e8a20f018c05391058da61b1a881cd3f06ba34a2087c0db021d302e26284c70992302a87fd0ff220330ac2658c10a1ff13342678c02a1f30cc487c50fd80aa015c16d50fb8c2a1f163e787c50bd51b6e3e986daa1f30cbc59546d38faa1b4a87bc16505ad213e1928319109d43d61e0866896670c8c18c8b32a1e71b4c3ea86f4a1d31c2436346cb8d9603e43d986ec8eeb1b243e387748e171f1c38549939322264c04150e7819e020a872c1270105437e16d82d301d6047c08d50ad8cf2171c85650af8cf218e42df86a48d2719d426486928f37) (ReplayFast.packedGroup 6 0x468630f8516882b1d4437e440f881e105238cc5bf0d55096e363871904b5458696391611f36095412b83551fda1f0495c501189de40428b0d161010201ec3e08264a2c34b1c95991a122c24b5c80684ef20224b6425b92bb00fa01dc1338f9aa2c34b1c846916108524034277901125b6097c7cd52dba576199c7dd52d98ab64b4e03e84b6a58f4acc96382550f8218f483686a7068e4b4a96bc63d20da10a2969c9d50996275a964c63d068e1a9a963d2c7083e4b243e092d6a5934b1c1f092b323420e64964843101aa033c7c683ef1c514b26963841f1f2a3fec1f792c91c8d4b1e95992c708461f0496b92d304be3e52969c42925aa423496952d780f602041328f9509d60f047cc52d581aa10ca969cf9509d610cc7cc92cf80ee12da963d2b3258e13b427587c125a64b3c03d8081078209947ca52cfa59e01f403b826508663e52969c25f1f314b3e25b86190c6242349678f9525a3034c21852cf81a209940f281e30cd54b1e96592c6a43301f490c52cd821a00440d452cb8f82097a964c25f0b8e08e435452c79bba13b42758f951f320f049358e29258b033c21952c3883e108c57852c18e8a1bc295fc63d0d4d4af695e84c509962bea95ecb07098e2be295dd00d2027172c80952b3a566095c12a863b0d4e436c95cc347136d4ade040807908614ad6333855aa567454421490db256542562ca9094a567097c7cd92b189da3e52957c3a50d914ab60408264a557165430983230cfd41ee139925aa0d3190c08c907b20d14aa632085c3037614ba16cc1cb007a013483042d185b217e416852a783ce0f14333855ca54b11bc08952a38c8e0b92950c4b70c3218cc303529f8892116430352598196496294ec6eb0dbd03c60788606a5370ff4218529981b603e294bc6570ab218fc25b529583020682949c5110ab91b6603081910e1e1bbc36c929181f6002c0535287801a0044943528f80f2155a946c2c50572181a945c2c90c0d4a2636a80a6a50f029c90e80f8a50b05fc0cf5283819e10b2940c0dd01f149fe1fd848f072549f608786f524f71ba407c4707835a1b3438352798e1e1bba935c08724d549de36986dca4eb03ec9158112a4e7021c05b527181b602cc937d2490dbd49ae059926b0db949b606f813102261bdc381526b8da602a2368c089014e04c437f86d0a4d3024c06580c48d1f4084814868ea4cf19dc93387a70e7e1fb434752678bbe179c932d08724c740ec17b526183ba068284ad0950cf9497e3108109055e0acc92ec1df033d496e31b82d2966f492c06f86df0dee044a53acb37062e29d2543c321062a2a1a92cc0930159495e3c7864aa47b134c8d54a85a47a2a1292ac6290946131423952538c4242ec23252518abe421a927c5e305ed493606f810ca497023c05952498dee0432923c03b007e00f473452458c8214c2921c3ad1b091526363872b0a9149060f1825ca47f157c33e4a8586322a1291ec325062e2f0291dc1f50455410e1d99042a47305dc0c852378472033412e4a69864a0c641918a68a46b0dfc23c52338b461a0a344c67b04f61a22918d07d0d05485e13d9216a45f17040dc8530a45b03ec915c6e90de948a63978294a44f106c5ed522584f60b528f0c1fb23c1488e0e69060a443182c340521f84f60cec8fe91fe86170c2c18685f90b0a1a9290ec6d70dd9486e135831505f1486603b8264a42f0cdc90ac1fb06211dfe830877ea4271894348479b867e1e6a3bfc77f094d47a631b91e8a42309ec19b91d8a41f18b4348520d83760b6a905c5a10d054826075811aa40f17842b584b8a3b307ec8ec916ea2d30bac8b450418fde1f8482051b18bae19f2565d1b1159548165cb841b1711480e27192018b8a47fe31e833b0d4947f62c283108fb70c643ed51fb84f6181a8fcc49f232d47a630d91e8a3ef18948ea51f58c42181a8f9c5c10c7e0e4429651f1878a15728f7c18f0c2a141a8f6c31d0f7545a613991688f8318f42e387c0a3d709f40de51e985d619b28e2d1c505f9479e13982eb0559473619d827b0c7a47343524a938b422a4a8f2c59b0b462aea8f1c5c7067e1aaa8f0c32920b9477e5a0841b1695471e19491c6a3bb09d4222905ca3b7042420151d982920c428ebc61322b9475633e907d0d21474e222830ea34717048d151d18c3e144a8e7c56f097147362c2831102920c228e5c6310d4d47263198530a2d716848b54a938b462a4a8e3c27506151e663cc8690a38b15cc25e50478b7a411a8e1c621021211928e0c6130d0146fe37580faa37b17ac3eb51bb8d921b7a8dcc60b22b91e6e2e381fb0f3546de83284bca36b01dc21951b384ea0aba8d8c31703e20bea8d7c2750c0d46b61d781d30eeb1dd421351ab8c4a182c8ce51a98b36184433e51a783fe469610090baa3470e4420651a18c7216fc351519f8b460c9433f519da05a12e42b1856b0cfa41f434640b98172091a8cdc7930f224364810867d0abe1a328ccd021097215ac34651978a6619a28cac53306fe14b28c9c49f0c91464683e867ea31f06040ce518d819e091a8c5c367072546268ae841b2247448c3f0518783b615728c2d0a10971460e1ba874500c5460604d80c2a2ff1864259866ca2fb43643e5517b83ce155a8bcc60d0a6e192a8bbc329061d45d63638711035145ce23987790f0d45c60e386c8a2df))) (q (q (ReplayFast.packedGroup 6 0x182c33f5383866207c4347515189b24542205c4050816163a9c0c15924114dfe06e828d01f54a4e1df92928a1f143c155537d8242120c08d537b809e0e9428d86c70e2206b29bcc03d009a0ec49115377891603bc08d537587320e6c03d802d018d4dce0e0817703294dc621e84ab0c321192824c0d520914dbe1e1842ca6db00fc1d49060a6d7023c0584d439a5e0d4c6a1536986aa0d3c6885365a6ca34441ae8d2ca6cf32242778c8aa6cb0d641ad8d0c9a5f0d641a78d2ea6c700fc8304d939b1e13ac6c95361813642629afc46f166d4d7666c84ef19ad3296175852a993f327c6728d2d051e32929adc0db02194d661ac8d3aa6a31e7c3c44bf38a6a2fca5b3c4fb09fa2d965b28b690a722d9a893d3511ade0e9c6c24ce199c2449c6795357851e48e29a5c0cb0126030a930c089014d32a627d850124c12dbe9a58b6e993f4d5c6548289193d4d5e145828d19d14d566a684ef1aa133860e681c719c14d4e01f803d19d54d461d783ab1ad143a60bb90e8a1eb43d436252918d921b1436a86e9252143d637480fc994316042c3840d194232d26c6c2a70a55341e6c284ef1b1d33e667c8d210386341a67cc1d1038e33e265bc3b721e932b66568d7f09d6360a656c4ef09da3632651ccb309de32c2650c4fd196e32c46518ca10b9632b49a7c3e50a36304a03bc07900ee0bc29a6c07f01020bc29a5c53516e94d2636d80b0a68f1bcc086452b89f61404295534380a2013466052e18bea180c27e8501037a0d1416a52a387fe49a2945c4c5086e12ea8bfc4fb09fa45ec8878528a1eb13f427f847f072d35e616e835e998f36442778d8893630eec1be498d87761cda17cc7e920720be244fc4fb09fa01b403585568e6f034c21946ef8bea17bc1e190f48a57077c0d045299a7a0d7469244919af236342378cc6891b13ec27e807f00fa155a14fc5c509be405a0d9c5ad0c4a421a02dc04d1c2e01440278e431c4a123429385290a560a7c02d866925c219aa02dcc9b193a013c71280511c861234295829f0a4e016c24886ef1c960b240d9929f26821452377c04f1c4a0b04718848d059638f4857889e8923016c0278e25058238c464d8c9d00a2390c246852b053e149c72882ab1c3e124472586ef0c8e23341468e0708a24a2a248c04f1c4a016c1558e1f193632740288e43091a14ac14f85271ca20b24303929f0896124214fc0511c86013c712848d0a4e3944295805b193a326c2f9861d05820aac7188e1f053e392c94f845d092339049a38e06891b016c0278e2500a2390c02a8c9d19360b3c16482c11c621cdc243848d227a392c30e82ab0922387c14f8e508e6f38c40278e2500a2390c8218e410e6e186430e82ab1c3e1244728829f0a0a392c45f845d00b912460ed84908e6f014472190431c62013c7128c9d229e02041db83b922fe392c9a086ef9ca2390470f8515131912461dc8558853f187430c898d0c8e3904466846300bb0a34703405b809e38940288e43193a326c310805b0592123202dc621009e38940288e43193a326c14f805b023e04849a18e311c96149c3238e5080b70a7c02e805b0c42013c71280511c86015464e82cf05920b048a78e310a4e394432384b71c950a7e02e805b0c42013c71280511c86015464e82cb059e0b2471e914f037642bc248405d80b61884142804f1c4a01447218005193a326c322829f1c0e03ec378876113620144721805d08ce121c2538e4a853f18844d88621091a0a7c89e405b8212014472183b91ca20edc7258285009e3894002805b1c0e03ec377873705824a8c718498d8c8e14144c65347851a141445f49b180aa0b3c16482c10cd6149c8a7489f809e38940288e430a4e06ec7288647092326c4199889e891b12342488606a68b38a41ae8e30a68701fc1cb836b059e4a2a9a0c17d0339495621b9254a67f0a040ff8308a67b145c0f085128cab195432e860682e701540298172a67710dc26053398676405a99bc1df03494cd627e863f23eb10f48fa53338c5a10dc8ce533189821e2c3f79096a2d745ac88b532fa3221a32996c43726551f4e27a87d2a0cb419425f532b8cfa419487653298b8a137c8485327a33e424c84f53258c52128c991c67d22fa19227bfcf7f069e3dd2990c51d0c920dfc24f8492a63f1f7c3cf85cc8e7318b439c531d8c6e47ea98dc5330b994c6629f8648a3f719ec8fd5317837a0b4a98ac5ab213d4c4e32593118f1e1ee2987c2570421427e2cc909ea61b07840d2530ba1da4c263c587e10d051d1e3a3835ea60f19e431e930584e6181a981c25706bd4c062d6859725ff108c2e652fd83e20bda97dc533049a173a96cc6410c0d469630292d9234a0c3a97ad2f50fd9495e92b87ea8eef1ddc3e552f9a042421a3e7c5ad09921f3c34652f784f203fc15752f58f3e173a979c5f70cdd4bc631b82eb20b14bbe0849168a5db184c18e867ea3bb19ec8ee52eb868e046a974c4290866033c20b52e78cbe195c30352e5844a06a2971c28d03214b863338659058214ba96fc0ef01da181a372c7510dc94b76090848702354b6e06d80faa393155c8e4855ca5b30a040ff830ea5af0e7c1b180f925820dd2963c03901fa1bb436b9061000602a295dc0390d754ae601c804d01b61b2a95ac3c308654ace1e292b4831b1c04374806101f203f4009818d06ed) (ReplayFast.packedGroup 6 0x130ca2c54938b8e52461a486aaa91f0cbc4f142138b46467c12781ed04261f7a09ec7330fc504ee2fa827b0672427409e90fd02764262a46c135238d186e54c824f15ed15c68148570888b18d430d8275088a45daa45cb1903763122a44c5c10a5915c62b885e705ed521608581a705b54bee2999484836f06dc97d54878c6e186c175866ea90b0b743375315a62a3122979c5f125e545de13a9176a9070cf41864ac7958214d45635481a8b22c4aa3fd417183151f61e487a6a8f716f43d351bba376492aa3cc533255151de02b80590a611c5e0d487170df151d609484baa8e72ac41278b12a60704a490b4749a33e1d24981522da45a0432a38c5390c4e192aa37c27b067647f499c546d8a72427a981c325260540f619d903ca3770ebc8dd545d89ea5172a13c27d284d479e30d91e6a8d70d0c90642fb865e07d417d54698f4a1f4aa33c5b50f55519613f8034a8c706ec16954618b921032109c72104251d1e18b874725f9517e1978f6aa8bb18bc3e2545b8b7e18e429754598b8e0d1480b43d387a61742018c031027d515e078813ea8ab281418b89cca8a7034405654518b4a1e9aa27ca4b04aa278286bc5af21ad513619f81fb0619316e6388c5b0a6e319a635c53f18d5485619f92149f3f18d424b4f619f3e0d6c7b0544b8b62173aa24c54b0c6718cc297516f866e45baa21ca5105c227d2533d44314ce2b32a23c059071e00d283fc27b20fe45040ec81bca88b0794133544384ae093c593520d8c82483262cc53918b143be02a805302e1299e12a8a668487090c877824aa67b4cf42ad8512a07b40f42c29016a8830d3c7b9543f8b32084aa1ec24b287703341335439a672161486045218f4a1482867c5c9219d50de0fd833d0621461639c843709a646143f45435a13e50ce3d587b48a0f1e843cf8507040e173aa18c11f023550be0dd864125520b4c29982dd0c954bee2e1824325f614baa16c5330b9d4bd612a92f4a857038c08d54298a7e4f92a13c1f9036a0612a12c59b0c22141a9f2c5b127c946de1e591b72351495e92b81b2a847079c2ae52f58b5a164c0d9853f25e95086190824f03da450a9fdd1ff0b0a4fea3c2c5c3255206ec2998784a81f1f5c2b6940ea83f4064954941d87720e4a989d3130b9d504e39187e2a3234644843537ba5da406c8f652fd84d60c6c97e52a189fa4a828e9c67b23a502862c580a0a617071c9bd5297898e4c2a1dec3bd252d111633d8444a29f01648a7476387961d8aa06c31528254fa62ca93e8a7cb16549f25383862e4e0a93dd0a924f53ff63128ffca68f037c9a352b383ce4acaa05c63b28194ffe1dd93fea6af07049ab4d4385ba350a971c1cb25c545e63139178a4a70344a0541a183c20682081c10324a54e760ef939ca52707849495397877e4e5a91cc1c1247141ee175907a8fa716d43e9527f876a49fa917c641245d506e0ee819e846318ac1184a938b2a2a4a8f2c59523c91ece31587b28f63075c3d8541983c61e7202dc04b00b5505e1a3829e8e3318e438c518b8766462a15ac3b30569415e0229056a82b1724060824a814303c4050813ea7f70cec81e427984f24feaa09c32f0e8e4e22a08c7430fc61a02a07d02905ed49962af856524c950362df8719091e14c2872c1e321c9502e0ee8266a81307740ce54078c3a1452a02c45108c6181a8e8c19d23a2067a8b1c1c70a0a064e0bb8192847f07f411f809c8ea7033c1ff815d22c50dd62e48410834314440d04009807e1d4c364800906e9500e0669180a50f16142c684168db34a1c36c5401851a03f29ffc04701a6020c013837ca0930794824409f8142027c2c753fd81a602b29fdc27700694fe604b80aca7ef11fc27153f58066067a9f9c5a107960f628d7c67b235d4fc62e383490d4945f619182e1226a45f48bc53ef84ee09e485c53ed827204dc84c53eb87920f629f4c257233e4f9e84985d0a7cb09542e752cf8be217dc336526fa496037c937424980f64b3a120c2490b0a09029f1c5b104554f8619c91c6a7bf13d42d587aaa7bb31dc6378b2b18c64f6e2a592a8a2df09ec8b750078b2a4bb27fec60b265d3926724900707ce3ff282dd05b26ee181a9ecc48f02354f5e36993bca7ab13ac7b953d38dbe4daa079c39301320e5a078c0f301e14f4604380a8a79f05dc0d45393811e4e4a9a3c039009a4d1c35d52a382c64a8a9e6c3b507fa0e4a9e5d1bb2495196e32d865325bd4f2636f80b2a78f022488293bea78b014436552538052008c00d802f24a54b66031874506ed49ee01781bd04fe4b623bec4a724f61df29e1c127274d4f061e284b68a1f1884287527d81b6119c93e53bf87ae02a29dec08901514eee31d84d927154ee61d08384a76f079c04153b5810e02ca9d9c3c127630ffc94153af858e0b3430353ad81b603e437386f326b54eae1db8392857f0afc15b8606a0a3078482853a9908a210c04153a783ce0bc29d2c3c1096d4e8e225845d25194abe02892aea74300640108082a73305649cc539fa5be4df29cec29d03414e6e0f38558813317042974097812e02642c75399890648229cbc51106f94e5611280b083ab07549a0539387ce02ca365c03b0d954e460ad9180a4130484904538f887a1272200c0d504cd0fe61fc84010b1d4e361e08432a71717143555389862a4e1e19787baa70b)) (q (ReplayFast.packedGroup 6 0x13f427d85588fcb1f94ab185dd24c5558e84385d70fc955862ca867eaabf1e2c3f7878d0e86493a140c28103fe0c42180c5b5060155760ed82d0aab716ec1998694a81f07c4932c31705ed46462f485e10bb60c6419892652322503c33f55598c42011402182b0a203302c88055578846165ca4d55558b4a084220ac47321c20e1c20a810caaa748b4870470782ee1c1c91c50e9809e43a2aa8c5372179553e849950aaa9b1adc8a8554b8bd2130285ec62921795526189916eaa8f0ee41ca459f89e6167aa6dc67729b54c863139320845716c42c9804b045555160f5909caa873e242828f22aa8316b431287df0fba1f5c3cf878f2042173c3258351036554ae3cf952aa96718242f994b2a33342248cc553fa0662fa22cfc59f208d493e198924eaa7b16ec19990caaa7741f4865522fa9c60e448d1922f022e42e2927d0cb0d2215b492744058b1a10141255485a90a11e2a9cc1f528f554de26a90c6a7971c3439a45218a4211e291dc535148541de1aa85d0893716b4865422b83ea0c6412a9135093608aa80fd01f22b9164e12a85b10ce2164c2798319065e07d489a87df0fae1ca43cf87a7205241dc91d949b28960bec0e383e30a824f2aa9ac4df20d954ce20f949aa8d351a43c4501b86320bec80d9384a8c717cc2f69462aa570d5c2e753238c4e165429c9322a98b16e426a868c98bf14e429a8c5ea8af1ebc80ec42320394ede2069155876e0e5a820c5a10bc2175c8aa911493ff422c82086910f161784a724497892e27fa04fc09f28ad423690e9298a03f424ca4d4bb987ce3bd25dbc3c3276d2ed626f908c9767128c8124ba984ae435a5cfc4cd15cf18b486e4a818c6e19ba24bcbb715ce2ee424b8b9f0c5a13345d98a810b5a2e1e192901e8e4b107c2ca84f10e4a19f2573cbb715ce2e1c5cac34729892e1e5738bb50c16125c5cf86290946137c5ca8ba9284a1e1c3c5878f0fc219341ac868095cf2ecc2ca95332a6a0d24573952b0fbe1e7ca4d8423170d54d62ca86310d564e2c2e38b9515ce107ca4d87b721b254aaa99c497173e137c5ca8ba9086e4a5c1928a80aa5318943464497976e2e1c24b95291771125e24b90a71751125e5ca84db282e190c08c8bb92a622b9c5c3843d092e12ac5da8625296e1fa486c91b9176d54c608c84db01820d0c0b855298c7613741a3938b172a2ecc5c384290b2e0f2426e863b27162e5420f949115ce54a4a4d87b517521af433a84c71fca36041fa82230f5554be21e84ab092d54b62ed867caa571ea45405529976616b42d88bb929222b9aa93c6310d5543a60e090e8a59b1bdc38a92ccaa4b021c058530b82ee4c2a7d6c3551f59005e00b8705025d520e0fd813529050ace31082b2aa470b748d954dfa07e0c9c0c794df0fb946ce19481090c4246caa90c187280d509621b84d121d9444ea1291132351547e1d483ad27e554763cb84f0aa374414930551981b61b2aa8bc3cb0f4d4cfe2cf933ea9b313eca6c54af8cea52ba97ac33325e94cce2649332a95b18eca56413b8b1204ea8f7c59f23dd4e760c0939caa2b0f2c1ee47778b3e14dc8f7877722f1527631c949caa2749ac91d5511a1421e0a23bc051009a11daa87c0c120554c6620d93eaa623164c29f93192622542aa86c79309e1542e2d7841f0b9949b6047926caa13291429c8a4aa4eb036c93a5507a07254160fa82f6a1af165c86b54e38c7e538aa81c4c9189954061b3837c8f5b1eb48f954ff8bca4452a7ec41f0ba153ee21185970ba153e62d685cca9ef165c54b54f5883e2fe2928c7cb0f9243648109250a9e713248ea547d8b4251f298cc60d263153c620f8423179153be2118b3aa9db128c27854eb87621b22a74c7430fe21d043c5843709a61a542b584c0a9cf163412254e589924452819c4cf2065538e1c8849ca9c3133c20f84f0a5f30dfc1f85191a4ca46423e1c68505ed15863e185610ace4be433e54df8e5e0a4a848d4470a610c361868585212153762ca867ca37b13cc8de91a8a45348a43ee51cf879246562e6919507e11dee3ee87d70f8a42248e745218a421dea0dbc1f9036d536e0fa94cea8a30f24a2847c38ce21f0c3e287e90fba49423d7c62521b910be3d7842f0e71536627e85531b3152263209488a9af130c0b754d584a2173aa69c0af049553460fe824aa99f16f41e487aaa8f70f34a3d54cd8c7a532e35286a7299317142715251a4a219f2a33c4f528cd4cfe29b91ee8c3f45bc99f81bc8337187c0cd82b08f770c743dd54c784d646f497654c58c7a52eaa61c09f02a551960c0860684fb09f4a32473b86621ceaa60cfd91fba191c7d354bfa7061c723eac2e10c4a1f52a5ec2a10c0d52ee35b86a6a973011402182b2a8570474a1554b7866652d20cdc19b033206f2842c599210952d62dd9086a9670d0ca1754b18b5a16548c852f9a5f21f5a3eac3210fa95046194916e8f7750443dd4d3f86ba34fa9f0c13527c152be27a83cd28cd434e33c85c721a54ab603d92aca95b137435354ab868e52a631e86a4a94f1a7c18850918c76137484854a5868e405aa51c1690d3e05aa916c0db245952861a4949f89be4e2a174c10b08e90416139810505d20abaa4ec5bf0a59512e12a944aa92318ec2e39490a9370954a4d549189ba5242a4dc5b10ba1526602380450a2d525e1a0948ca92b) (ReplayFast.packedGroup 6 0x198c2a95353ab06071438f9175809e33ac9a9817722e9560e0e284fb09fa0e748879583197e0e746b79127074a03546b3843107c20ff464a80b5259a1b7aac1c4fb09fa0e74abc910f1add55e61ce9579074a45ec6b3523989f613f42a94d43841a48e2697c1c50351185630a8613157d34b66978d431a59560629b8535183155fe2e790932ac155f6aac88d08f8707c43e1557b82c203d2a22cc61288934166828d74a487490c1d883af1afd490e9218d8e936313ec27f89b09a0b361428d8d049afb35f46cc557987560ec46b54d7d9a12146c6be557383c61002ab5cd991ae2141467a430f8b12180c1875569878a551aaa6c1e72281551e0f29262aa830b84a0640ab8da602aa59cc32306322ce2a0cc6010bde11929e5cc851a8e0f5c6a652ff8c4e45f2947c1db03791d668f787590fba40fa8e4cad1062e2f0a0d8c1b103d1084e1928212a2f713f427f8487072d44b69f683109bdb44b489a4c9b99e22c9e2778cee861f4fb41874acd83c237b41e291c8958f058c9be429384d60c7414942ad8d662c9c27d84fd055a154c8bd86670786331a156cb27055a366456682ed158e095c692941904ce033464780d5193636248bfc423083e49aa593c5f509f613f42f78b270aa61acc8bf4c6d99ea34941048c8e98d333d469e828d1971318627d84fd00f64a3a62ec5ab25fd31662d59326977f0b949e5923896f313f427f9546959b13f45664ac789f613f45634b27855a1acc2fa84fd0bde19ac6cc8acd959a14fc29a8c6c959b13ec27e8c5918c11cb62e58d248e3f13ec280941a8d5f356c1ac8d3c855b1abc15686b30bea13ec27e85ef2ad2154c0f09540855b1abc38f8b790e5a2efc30185ef06520ab2357c71f16f213ec62e84fd18d20bac357471f850a1c7c29586b309f63174566818f19e91c7e359872d177e13ec62e85f50c0655a4299954d05a60cdc593871f15991cb627d84fd0bea17bc39686b32ad2154c8bfc66d078a45faab4c4fb18ba13f463485f50bde55a2396c72d049a0b74ab584fb18ba55cc1758b79159a44c6135861503e2063c8a19131052555de643951b19a555d600580f8aae713ec62e84fd18d21abe60c85370d5d1cb627d8c5d09fa31a43968553183214dcab9472d85ba55ac27d8c5d05d632945bc861504d62b340c78ce305261cb4814835525f955ce27d8c5d2ae614ac5bc8cf3031e2b32ab9c2eb0d5f1abca6c556b862e2b329b0c0eb26c155a63358c190a6e3662aa6c5f509f613f42f7855303b65506336952b878a155aa94c3c10861543e27d950ea2830f0c9314077a28241fc03b550f887a187434450e78782439aa86c5a32709534e26790f0a95f09547c15141a0fe04ec63250d59f2a3ce41048df698cb10f4632507f80e2010c0239141067243540ec93e126e20bc2100c24f04ae226203bc33921aa190c13d90fd02324f8409a8077286e0c4483f8201018e05a2a3fc4ab0cd14c8e18c8682a47b10dc91e53138b42182c29c931f22b9400e72383ef1ff523ee305932291ef403480183e71c9d019603288f691b310f446c406580ca239246cc6430939019646c806500b2014c24f88fb081e237480ec4c708361e5247dc065093e10643ca84c50992238447d884f8c7610f46394795a2165432032c49f09861e5446e88f711ca236482080650b8a407447d40658f2a237447b88e511b2130c02b802300420194012908b109e1f5c844911711c21364240909111f6495e8788496909f16844278682a217428486c91150bb6457280ec5a90d1a407447547958986127c92b88f72216176c2eb84ab28fe238427887950f221de48108473212e0e0c989510b8986127c885547f883e23aa989c8fb0c72125a92bc8ef24ae182c47b52578986127c47b910ba3122362828c5b92a5118e62df863928ed0d2e86795692a1d0a5e30585950b5a189414b905106960d349895051852e182c2ca85ad0c4a06cc92b952b0fd90a5e2ca860b2a824e1209ec13d052d37b602290509b9b37346f682bb1bc141fe08c84db06724274140820120fe110ca7150b3899a1324612507583da41d2639c05500b21272638c941127a00d2632c6190d11083e10780a698970d6c1aa8fc6986f28d42648a50983308b46254bbb834e534a5bac3cd0f06442c1804b23823e4e02564c7e92072292619892fc845b08b426484c7098a31cc60c954d186d08b6564822d16ea31c4193903f0fae422435b8b2317762924ab98341257d2eee35b832b1fb655cc5244b2398e642cc5918331177508b66388ac9045a2eec6329497149131966398b23064a42ca116cac918e251fc1168a4918e22b24a3f832d063e07c42d1956b0fae4224ab9871918ca52bc60c85c50d6e1aa2a3fc31f03e22924859956b0fae422481482f70bd243b4a3f50b398e642cc83e956aaae7137426f8c37284a3062116c33118e5089e116856d044d55c618f81f1066a16ec3f254e98c5a53a2ab5d56b0d0555be1e6942522a60fdaab6c63927e155ae2d18ac8964755ac1998b22aad7419c52450b3a1961a4485990c70b7618b46328c191646432461b5569876a0e5aab3c24d048155962ee867e860318bc18055638c561a5205ec3d1017a105aa1ac32f1f051a162cc94348ae319dc33f87df0fae15c4a9c45e78d0a0bf21efc5e50bb2177c2f3873c87b70f7c2b183daa4c7)))) (q (q (ReplayFast.packedGroup 6 0x140400981bf046e067c1574237802608dc04a89b109f6140423481d1039a1b8415d8b270a56506c15193691a291b860df84fb0a02067c6704469812a26c4683437d819a1b82157cd8f039a33c2009c2af012a26c492184fd195a11a464580132086123c22f8cc52572328a009c23705ba11a463d82af191602544d8924316d235dc04a89b1195a35fc27d84ff06fa117c03f8ca30d8a018c95c8cf30da61d443658cc526ba002c00993810152119c20d93b888d302544d88237248613ec27f845f19460df41d98b6919e6051c9ae42af89de08dc04a89b124860abc5b48cbf00761b1403186e90ea211a4679935d1986051c6444cc39aea03e495c801319860e241608d04997f02544d8845f194532ce9eb86c498fb55d40544c7b807600f401c8c7d18f52da65b782c1268511a62338095136235d4028846b08de360c661811f2702335c679845f19610abe65f8094846f02544d88d07012a26c411b8d3909de34d211bc09508be339411b85f50bde19bc4d8924309f613fc1be83b319fe0abc6598c8b028e1b2c06e8cd8855f180c27d85ef0c8e13ac2778ca3191235d40a3815126ba353415780dd05162d0c5b48b5f0efa1674234876299ff025427d84ff06fa0ecc4d880511aee13bc6ba4cf381ba1b2a672c4fb0a0206fc67981d3039a067c6724cf39a76073c0e58d210e3e33ca11bc0951362490c27e8cad1a0e33fc65182371a72074c68b8d772086123c95c8cc49a2f074c01c84fb0a02014436286e901fa500414281a319e108de04a89b11a0e33fc6518cad0072490c02384ef1a6a191c0e982371a2e35d402886c500c61ba43b085810b0e4a642538cc308ce01540ac93610822138a68bc09509fa410c24792b9198508de04a89b1195a029427e935d1a0235d415a8409046d340606e93c499ff117c04a4c818b02162427e850103b206f482a82bb01aa463263ecc7d1b1a32025b7c051009e34025b6c73505c92d9e27e8b6716de560429f8b6c99a70cc424b4b6f89fa2dbc5b34cc18dae029a65fc4fb09fe0ecc1be46e38e221b8a655c4fb09fa443a643c3a30d912b1e27d84ff077e0df2396c31f0cfd12460e686ca84bb36643968d88846f26c402385810b0e180430184fd00b20ad482191490826117c24780f4823b124408e846b08da330208ecd7708e23312072d277014d03261db917a812b025465584fd04ba03945638d6b023a123c6b380510746050c0a7814d19a6351c6438039046e498436a86c909de35a46b880c91a623634160904d19c12b1e072825d09060472072c09519560394a15811d997e02546558143158d039612e80951956010c2c3858901ca015408e80e3270205940b190991abe028c0a5834f1a8d039665f80e5158f2b1c66940e584ba025465580430bea180c072813302be43f484c4ac781be0254655814f029a351c643823724c2492436a434d81c62b1a12ec0951956115c6b684eb1ad508de106820b2b1903de0eb82372151025604a8d3109fa14041a9835d1abe345c3d88cff26a6085412f40c989f613f40df81d31ade0f0c2ab40959ae203dc30085ef08ca00ec1a68d1709fa02548268d6f03a2561c8c08cbf2af2018c3a8811f01921b4c12e86e9078219948bd84b71ace119c07c842b00260f841c25181819233ae3749298992b0744957425d81a6033c6438c9504ba2de604380a68dc308e49c8434daae6025212dc6e92501025607b803b0c02180c28084ff069a33fc02780951a2e070c1aa8d5f04b6085410f8c9500a62de437080410196024c01a957b01851b865bc834d19fe025468b81c3009e1b8401d8c8704ba55da5bcc0951a2e0d3467f803b009e03240e183551abe096c10f8c9500a60854374850109fe4e4404d806f006a036407c425b9ad22de437086c90dbe096c1ad825d1a8e321c0a2925919a64dac64a4b79a30235c212ec4fb0a02082492e409596f2325404a8c87010e03241a68cff009e1b846b486d300761c7c67593d103821b2436f841b016502565bc8c9503c60d3467f804f0dc200ec27d85012836034467581c1012a051412e8cd3042a023c36486df0161025628084fb283633ac06486e91a8e0a3ca29809519a645d606e80fa96f30d3467f8b790dc233ac0e080cd03c6097410a917496f3078c27d8501033d0d36370834d1ad11b861ce935a869b0d341608cbf2b0e54621a6c1d92152085427d85012b161be4370834d1a2e08dc64a80b507c20f9ca0d8d6719d62de40e68d6e869b0aec6af84fb039233ac15582a3069a351a064c6f52b1603229adc4fb09fa35a41d691271ad6199c9cd518189f613f42e595831add032667f871309f614049ad82bd019256146b781c72302564c0d451819abe17d42c086ab06660ab2652c1552301032615e8d5f0e2600ec27d8501194a563cac88d6f0192564e0bb925da4ba33aa064d2e5035a06a464a851b042a058c06484091acd564665282bd1abe047c02a804f0e26079cac98ceb02ee4b940d48c95042a058c06195912741564e0f38045010656461ce86c4ab1f071cac28d6e994b32940e081c32b1b33ac38f8d16994b01ec15e8d5f009e1c4c27d84fd0d8a55e46b7939b194a199c6758d6b02ee0eb49728d69019e32529adc6f526b5562e160935ba6b632faac4c04f038e1b12ac3c04f009a33fc1608cbeab0b13ec27e8d712b07) (q (ReplayFast.packedGroup 6 0x1d4a1b85f308ca12dc26d816e86e708141168917135a18448d487d720420dcc20d894312f613248ab90f112ca43244cd4373845a1a1c358822d040a26b448b91a90fae42243ef87a10c221674021804509d21424737837312f613248ab909b0f2a03743be44e9845a081443b89ad122e46a43f086bf0fae42240c788cb0c4225ec2648d6f29c90816416822d0d0e19cc0378041008a011c03a84e91316245c30e85170d5a164460c8433040a21da274c22d0c4a20b4343806f0082011402380750ffa187428b86ad0b2210cc46d891b10a6244c305919f0b5a42543ee87d7049a1e3c81090d50c9213a43d748db8ce60104022804711b624844d282058b5a108c6fb8f391fe6361c2e683d5040a50ca490c6250086011c30591b90fba1f5c3c790890c9242f424f8465086a10f4a72895091b721e443991b90b5a108c98f47fd905a08b4039807512161ff42ac898f0c1646e43ee87d70f1e408485e860912aa4324499483989921eba416c5330ffb011c02294071316242c4c791b90fae4084038806f00e601d40b8822d21e24aa44c24609899e41422a1c5330a7e14dc4af91f30ad108b61168921045a2604304822d1352150c4d789b30c161ff4038806f00e601d41e5915d0fba1f5c3c79089105a17840b884b8905b23443108043008e1924325849f05ba1194302957c8c1308b44d48543135e26cc30587fd00e201bc039807513020f2c8ae87dd0fae1e3c84486090c3a05c44c8855d09724aa42f0917d13451ff6038806f008a011c03980750a6614fca0389928c1308b42a189af0c1601c40378043008e01cc03a8171097210d42f08ca28a8708b4023804326e225b44c0912911a224848af878b0fc2475c4d9441589e643ea116c8db045a1054a508839045a236c20a94a10a8610f4413881f098a351a2a1c043008e1ff411688db082a528423286090c421874404882d107a166c33e87dd0f1e150c813881e8ffb08b446d807100ea12dc2a1c345277510560388043008e01d42f68d38845b236c022804712fa150c3fe843d082a25944a1897b284a1e243c5879f0fc246a44c594070a2e14cc2c8950b045910564be87fd087a1054493892d098a456447f44158ffa17dc20a84c3292633c220ac97d0a861ff421a8605087a011c46d89710c1617dc0228415280e145c29985910cfa4cacaa7897692e3182ca5c955906260b7434087dd0fae1e3c84490ed12a222e625186290c991ff62a1897d11b601c4021804700ea119424f84b7292220e440b860b19e24624408454392fa236c2f686090c4218743fe94912926130c20a89651286262c4bd859b265910563fe94930986524420a8971126625544a5932c882b19c427991a90fba1f5c3bc878f211222e4493892d094618a421b90bd24aa1e0c23a87c50a8614dc1b280e1082922e62cd807100ea12dc03982f111722184996885a917301145d488b912a2063c17084a31e4d2ea6192859b265635b42f48ba88ffb20e44138817101220b4678859b265617a43fe8ba985c2537a4bec8db107a25144d6949112d2128c31484cb134a0114023841f262213c44c78797280e187428b879f0a661644a8548db8b8e18c46a683492942524c023804326e2236c4b4897d128a269448d915f0f121e7c5d4887891b7236c49689771a6244a445c4d31883e16bc30993e910c1236e30c8d770986011c02193711a62236c6b48d711acd35de2c8859b0b2a52644c44d678036006400e801f1ada184c6b38c71265a257a6b8c1fb00de01cc13a943704ce05741234d678c264aac3f086bf1ace249c20f92971adf10d48904d67a2d6359a6b6c8b1116a35ae21b92969ad30c4ca4148db91b623a446f8595086e44cc94b4d31863234c46b3c8ff120a244c21b8d5f8b2a4a5a698c5a107964c8c3eb87e121121afc88b84b912be10d46984d4da8b2130c413804700864dc440f8d47907a351c3d487fc9a8f1f5c8449117102134ee2ca86829a7317dc31d84b708c934c621191209a2f0f5c9e84d15867e09ec8ec4d05839a33fe1d592b88fe71fcc2ca80370ffa095c987909f27d250fc0e683af220a02a2678c4c7104d33962118f9499b32344139957c998b16341254cc38656054a656c2732ab1252e2cd85a310d1236630593248f87168c3e14843810e0394a92417191b2020c421894b02e232b265fc0c10b920d0c12382410b1a06ec1a54cad8182007c2618cad03760e5c219840e995b03041a184c3282a09042c692d5219d05c6421894b01820d0c261811902e1252e46c8083195a236404184c328b2252c2638980995b1324267892c9957099c1204ca3a3261192421c8d90106209c46c80830992130ca2c884291b3130ca2c805300b22364651894f205632241a193a899470164261945911b2015c9d4834320d2132c4b74c8b80ae015430285f705b5322602b80530b1a160c12548d991b23224267892909a624c2644c05900ae01542618643093a181416d83431036135441548d980b2015c029805509861724943824b0686236441184d3105531f60678c7c87670ecca804c7d876a4a6a63dd2e324f24dfa593c44b08ba181a3a8c01306de506238bc3c319550e161b183848dc31c5c086452b8da61ba463e4095a50248749de4013812a114c009446987424182157c3a520c108de69a83591a99004e04a8ac709f6) (ReplayFast.packedGroup 6 0x52740de409187d601c431885c5065a549c9dd949f0986007c95587d721121f7c3cf87210646184c02f8801103e209c2d88437222e1e0c25d857301221fca1f5d417106901c600f805f00de01cc132807105e20fac2188c1887d701cc03882f1003e017c037826507d62274218c2e108610fae00f92ab0fae40a4039807105e2017c037826527120fac218c6b71ed10fae2e2801f05c223b435b91fe803f06cc4688809282e231c02f887f04aa01bc03982650b62233c2ca8671036623440218019003e011c03a80c7116210c420f949b1c4e3e5468d87b70d6e4dc445a839309963e2c7c883eb0d3e1a2c1118f7c803701c400d833b267209ec9ec82d48fcb18f419d911c8eb33de46ee820d1e45142602f820104aa211a10cc2e11f7906ce3ac805f00de011403981b304ca142479141b38366269412a82188eb306cc4d2821904aa06cc3ac9129119e21e43ac85090366269410c85bb0ce6017c0378041008e01cc0f68599031e09844c78f891bba348c30b85430f6e246c1ea868a8eb306cc4d688790c4a06cc4d282190b764bd43ea94b7131e233c3f686210f3e150e0228047293214542c8942c8a131a1c3594373851a3a0210cc05f114a06ce2a1805f0086011c10c83730fae40844428b9f120a4dc448b81b3066a204483f88d486e708642a185950b5a46a41b987ed0f3e017c0228047110a242ca03853329aa214a1b9c047008608642a194dd0c16245c9b885d706e6437210cc5430b2a1a1c0378041008a01d421984230eb21ab479c8df704321f7c8dc8683041a21da10cc06f00ea150c219804108461a1c3ac86ad1bee011c7f983d5008a3ce46c385ad0a121654339805f0f3e1e9c2e685d10a661414a03898b112608640d947598a8616b42848b9f0846165402f8043008e4dc44459129116a184c80f45098846165402f8045008e1fb43f4879f21b217342e885090a66501c449825110d1150e2a188c70c26017c44c85bb122645743eb902120521ae447487e512be18b43ac47e580ee20d22a1c7e51832182c312862100be22642dd89130d0e0114023915d12421f5c2999021280e1a343048989099a150c49e47e580be22642dd89130086011c9b8895f03de25da3e8c62d099a4cba3cac31f0fc91d66266868c8d730cd48f6460d8c4244aa283d0dd045b41f4a6e420585ba37b20b8c4c92abe539202fc05f045a010c0239371040a25a4316817110f2017c89488cf045a2b244799217026a20f20b8c07300e201bc03a8171045a1a342d689a4840b011c02f804326e2081443985950a0e44a4341831322de29a2283c07300e201bc03a8171045a1f5c81090f110e2141c573885a8a0f007ca0f807300e201bc03a8171045a257c3168691065a0cc43d788e8840b017c023804326e201cc038806f00ea05c41168507040a43c44ac8ae7132d0816023805f00864dc42839129045a01143f687e90f3e436481f88c30b66081445e94070a66427c46342058b46017c8948611226a552410245078b46017c894807300e201bc03a8171045a4f6c95485330c1a1fb43f490d9207e231c45e85ad0c22141c89a460d8c1a1d644638ae7116918364c48ae712a9156602695188a1318448ae4373899a13244a84205a07e19fc18f88aa83df0f2c8c2405f845a010c023807300ea081428183730c1a017c35c85330ab2214c48d81ef0c1223fc3ca919f22261f740c7878f115a42f431085088f2b01c403a882e8d73017c102822d00e201bc039807502e24aa448890f103de246a284d13912090dc616e8cac80bf0dcc10283710a6e14cc02f92a912e513a6304907d23710dc602f822d06e61894102837109d2182449644e980be08b41b98625040a01c4037807300ea05c41b890f10d220cb411689730f5e0cc447143718c1a1fac0f7878f217a21844a8843d102d07be3f490d92351017e1e582050b3a0dcc279822d0ce6085401b84c909d214243ca84a5128a16e420d90510fda1fa43b3876f0f4e428461793eb07e20fd404594e5097a0dc4028936b08761b7c36e86b90d921b4c0f7805e8f2b14241168373099213a44a29033208a4142284c509065a0cdc3f345098a1213a410283730c1a08b431285030086011c03980750f2a20b429985590fa21924325849f05ba1ff4a3184648ffb08b43128605285d1f4611684c906e6189410280710086011c03a87d10f921e848cc91ef086a1ff4232882fa19212da416c7e70a1208b426484e9105a53943c587ef21e24aa4417482d845a0dcc3128205086a4aa4416881721e220ba40bc7ed0fd61e843c78816905f334c116482d86e60814116853719a51f9e284822d040a0dcc26484e90c4a1a443f687eb0fd21e843c790a12072539421a85e9102e14cc29b92a90fcd205e3068043008e47bc324849f08ca1ff631088ce8fcf503c24b47958f2a08b426483cb0fd2428498184bc8f2b08b426490f10f291ebe0fd921704f643240dd8641282a1f9a3cac4e9045a13241e5820506e61834312921704f604a425e87870f1e50bc4cf450990f213a611684c922161f2c1b98625211643c485384e9126a205c95494b30a662482274c205045a13242ce83730c4a1834a79832d211643c48d5915709d2207c864882e89d308148db8129086a08b484590f106e618348ab84e92322125c86488de89d303040388043008e))) (q (q (ReplayFast.packedGroup 6 0x1fa481c88cba1b21a042ee9014918f0a0c440486fa9ce0dd21edc99d132a21bc4878595007200fc34187df0ece108c1ed486f864a21ba461c32306322cb245ec1c32a3522d69ab828f0e1a1bb496d476d8c5e0e0c2da84d1079a10dc3b683f08033006464048b18032439a456c01927d90c3e00c830e9157006491748a98032424213ec01904f9111600c84448277006409d48a58032511a44ec01927dd09e600c827891330064872489580324122449c019234d223e00c91a4911700648e944438032110a443c0192299221600c914885df00641774881803242e243fc019217521f600c9054806b006401a40838032020a383c2090e0d21e6579824f15191e666f582091e5d0c3609a834106190c2600c91a70c0a46941848129065a1e6243bd53b2ac121ce262932c84570cbc11548718b42407a234c05108d121a60288c8690c31344ab7485b807a43a2429c4c913fd213633a9538908f184ca6f481f8c22207a039c41d00e520f618d91308527184c149472d8b461cb2383c1c10e0d10162e48404818b033c0624385873e0e12022c3d1008920d6192950c8f5f0cdc3d7482f83824f3a416c621235d209e3109306903f19c48de477b8cea1dea40bc62120611eee30987ba902319d4a3d42a98b324c3a050c5870141006e264919c801f0aa40ea400987ae002436a80a90006003c00d480d87ae4ef2404d45506320c944dd480186a63e9a3fed0d9207209ac976856505ed1fd631e81190956137486247f38032186409d90c3026a4c7414090ba8fcf162418840ef85b60b4c07794308fcb00642c4912c820b006431b862105d60ca4a46810525ee4bc48ee811a8f47016402a86350956423a325c5770afa1042306c46f1c91164677783e71de515ce8af91530f8d150e16386068a3b05dc63d450982ca046a158c6210561139e04786e70db61bfc92584c7026110c608f937725190fae13983ea885b133c2638a3887e700645db43eb8c8647d21b8c03919650d8e1b1839f06ed0a461d3803f0d8903161fe80c484e353342724261887a18d488c42538c86124c24c811909cd088e1c1925480f701ec03c855a842f14743d183f0840b0b448f582d4836700642aa904881470f0496a40758b5e1e7c3b7841d239d01ce1e485af07e101c631a861928fd01be211915f098a42243c894ec80bf0d747d64047807a488a022c1fd017e028a021c5630d05010600c808321ca079433540378032035482490e50cd5007e00c80552221006e01f83d7074e460a00cc05f006e01bc00c8045008e2004894801b112646842bb86b72955006e00d803700be006400f888122522274139955905ba01bc4009417110e0c64310859b226a1f743c79179112a413c21a9297111d00de01b801f00e2213201bc071003200dc8948876806f010403887f5006d010600d8019008a011c2c891a1129500de00d860b065e0c640fa807100320a140218041006e01149c2901b0fba1f5c039878f2052094c17b82690bc609bc138955905ba192c32683b120c21b1c36286ed0e1e1b4c07d819124c23692038c01b064a007c00c807100ea0cbc473913522521f7c476879f285223a203ac071049e006c192801f003201d447383711bd901d603881ed049e006c19285a3003201cc9c291352252262a039c0190fae1f8c81486c105ee0d7c13482dd2ab101c6039832f00e101ce00c8621049e006c19285a3003e23a42d885430f6e436434140718032093c00d83250b4601c4039867f0fc609cc3608d792ab101ce00c801b0c1644a460c4071808a011c00c86210a2a14cc127801b064a01c2037c01f0036006431081b300be011402388a911f20c64197887d049e01bc4c88515135214cc038c5b10a864c9c3db85dd2a0d01be0d9805f1152007c47c832f00360c6400c8285040a336200fc60d0031006e00c91290036246c02f88a500de01d44d284330d6e108c12a8f948037017c88d40198032246c00c801b11fe244c02f88850b2a007c95587df0f3e54ca00ece511fde08947ae40198036017c00c8887127a16c44a285a1003e4aac12a87df0f3e108c2e840198032017c44c85af003e2294309841d27d2211a00cc01d083601bc02f807304c201d400d842d0032031c00f8041044609440388209042e367a111c5a503da01bc02f807304c216f41e48075003610b400f8043008a347c73d8f1f1a360a44147868b28a21edc3ef85d10cfe269200ec873003a21e210bc043008201146d68dc91bae0a34110821f1b9901c64d285a1003e184c33885bd00de01d400d842d00e2006402f80c7008a33b470e883522ba1f7c3eb947d29b6088c47483411e6108062cb82210446435ca6787b4803b165c00f86710c2619f420e85970b7a0f240378075003610b4038801900be031c00f801d00e61f7c3eb876f0f3e17442e6853304020fcc64c837f299e527410b81bd1c41080620e859700860114110821b043e533c6818d61195e33b415d828d1a650246740828f1ef1006e00d8071836626a44d9805f1152007c95587df0f3e4f942998045008e01c4a03899080e306cc02f88a913664aac3ef8721284221f200dc0710a12006a038c01b00be0804439401ba82e20f42e2801f064601c431883eb25561f8c360809106be0b74a0b92ab0fbe1e7c2ca805f003a01cc400937b27ca203429987e50036) (ReplayFast.packedGroup 6 0x16a42dd864f0a5a0dfc9d684788c9f2c449088496850f23a45ce426d84da063c143864f0a0a36a43688e5e8c9f36c43688e608c9b46a43ef87a10a6647bc55842318a9608c223ac38701c2111c23a86238d6647a229ec4c9208111d621e8435183211d423bc5d70c5a11cc61344758b5a11d46138ab3099a2e1a23ac4c923321f3c3eb87a9152911ce264919d266641045ee442f8652223a20ac26b08290e1e21e85f1086a17dc22380e108e60e1c5ef862d17f243743f687a517d216b48c2856323321ed45fe844d089e10bc57a8bf90d66465ca25442f97d22fe42d6842f230a0f345e88475123a48445c68a13025617ac1a18bf50d6619a474c8fdf0a664b5c3d9447586662bd49088331171911ce26684c918510e1e2f884350bee10f422380e1070e44543c4878b0f3e1fbc41890f1065a11cc64585f70c0a1ce45cf90970b7615a460d8b25037617ac07744739872165c21185ad20ed0e1e6148c51189a18b42cb842321ba1fb43cf8365a9f214cc118c6b30cd103860708435087a188c2668625088e113c32687ed0fd61fa43f787a50f3e1de43c790a10d7e128c278847308ee11d41d083650b660e1c88a8919152e51b43ba853d0462193a3afc4a3217a14e41f6438789460e1a23ad4252a7d0d963128645094613c4239847507420d941c3cbe928ae31321b2c78306ca0e1c3ae86b10dd24a64756464da12e189426690f10d1a16ec326897f181e311c58b85eb146d193631284cd0d1a15ac2518645233212e43e487870ef211d481286b1245a3ab2311c62512d630a45ef84c929ca1e2c3f794c50c4643c460485bb18662c342f58a2c81c3189489f843d0c0a182c40e80e117aa254c2d091b90fae408430488e918062e74a5b831906622c1c85a8c230bd62892070c447089a113c21a864d0c161894070464d8c161fa486c915d29ba2f92070c4cd01c21a343eb923e8bd706ec45540e18ebe182c31284a3099a11dc23a919b08e61a34278855f0ace0e8433e85eb0fba03843c793ad021a42f43268e9b0df2074c9b148e9944a04d4a1b94b7160d20763058625086a006a3fec4e122024492370c6430c82410a339c20924c11926044812e800b001400191bf2511188e31284c90d19111618e87fc87db19348d68648802b4eeca4f811a800f001c00a92d8844f13ec30b8606831318b4315818900ee30cc315862d031201dc19c83ed11d209ec31185d7154a467c3ef87d70fc61ca481086c1088a485c58485bb049e432c11394d6888b04d40c443ed864a2a920c4c27b0c5a18ac3118833144e23b4522818906460c4c3708621111506263158a4511da485c4ed85bb0c5a289c41988e90c4a20742ef85d70ce611144e386e10b46467c0f6824f04261f7c3eb87ab011a1c8439490210422447c83a90cb031606240d683ed0e2a4f22479c7e30d821f7c3cf825527ca4bec1af48ed8c5a18ac51388330c4a20744568c6491d318b431588e900ee0ccc8338b0891d318ac199921113b51b8637089ec91cf1324418869121961e2c90346e180ee2d4a058c1c3259a1b7c058800b001a1b82455c5c1248a0e340608343049607f40fc827d006a0454a35483189921fbc24d87e1106222ac86386912196175c2af85bb0cfa2c9460d90c9187122ae26487ef241d20c626487ef241e13243f790cb0fde1f84264855f106246c4348483189921fbc4188c3309921fbc418913b0b723054a988a44906316ccab1482183e216b412b94bf287d207652180771861127632286b687b70cbc1ed4493879641948ae440d8bba55821edc3190ae102f626184c5098e02f433c945907b613f42df8719294a4ce4196840d142e27544fc8a210f760fac4f4440d898616fca5284c507a228b426284c328b216fca5283d113ae4ce44fd881d10420ab451443db898602f426384c5081a171499c8497282e20c4a2c89db07b629041568a44881b0f6ca2c8c0515fe286c49b8077092e304c60a82ad865e0c641ef40bd881a13142648c35148e01dc24b80bd09860cbc63787bb16e6110c3588a4702320ab41f5810919964eb465d44438232105e321952e881b02f426384c9081a302c511807717360cbc4a68949183e0c641ef8c1c881b02f426484c509860f4461d8be10b2e108ca4d87b721b210343d48c3e881b0f445554405a76a021c07243c3881a0f0c97443d18c821704a3b90b1072247cc0dc81b308860f448d18417019e4ad20d9d1f32162076c0dc83910c821704a3b88ab0926538c08b8121110222c420b40bd898e132426284c311ce190447485c128ee06cc58789e321620e4408c81b9017a110c24e41b38c821704a3b92a9203206ec864838d145e0d0c65f80c1080a06cc20948e9898e13246058a23129e2c141a18119203206ec2e1920d071e09f405d94d091cf2c8461a8a472a62305a3a4c64511ce14cc305827311d20b7455b8835264e1d243ee85af0b620cb43c78c11163250bc8648629185523a647485b1264e2ada474c64104e6146458c948b05a60d0c51c48e798a6182c2998c4918b22ada471c5330a964c5462743e3a6d61b8c0d443df87be07d433885950b62095434187df0fae1ca43cf87a720524f8c114949b28960bec1f181c72375089e057835f044e0b740d382d702c20b4a46fc6752a2d236e2ca9231173d235698d866891a30c641989087119f)) (q (ReplayFast.packedGroup 6 0x1f7c479879f065a526c9dd841f15390f7e55d8abf07be516452f43df90ce21ac19783de87a72ab455f91e5086e4a5c54e85c507a64ce453f43d395762afc318886710d60ab452f949313890d9610a8abb04be52ba184ca6f157a09b617591b284870dbc0094231938a01dc5519333155907be13982eb056106d62cb84230ba903862d681f104ae0cc418b93831042499c3da83d2817b170c0fd83370376485c3d782430136092a03fc07f236901160f081e70561006e00d81b50462472405e80e1003608c4600915f0f1a1d0c3c387790f121e7c26281b5178607bc223844f0bee17c4022826d16fe188c63b86b10946554c756426d8a061e3c13693890c8a0c249ee4045817a038400d82311802457c3c381b5178607bc89f843518c6011420a8b7e808b006c1188a53003608c46008c630b3a02f4070915f0f1a1b043c48721036a2f0c227860515a207c40228b2b065e093c108836506bd0e1e16e82b0808b10fc21e913f003602f407082311802318c5688387036a2f0c0f8859d22be1e2439089b5089e18140608343085e0acca1381510292011443f442f830e415cab38210870f457c3c483cb183e15cc2cf8c6f283e2caa118c44f003602f40da80e1086a111c0f7844d04610d9616e8187056108c6262823106ca2ce41554365971e230c5a3861304d60d92118c4c504621ea419287dd0fae0aac3bc9089171e12ec095862317fe1ac425192551d5a4b5c7fa423195322a2418c82aa81c3006c89f81ef017a31540da8bb117d6168499187dd0fae40a41c38b630f1e1f7c3cf8447089e18141188c4901c2310c55b842f18a6238ca43442f894623ec62740e18c220384aa88c528463006c89f81ef017a31540da8bb117d6168499187dd0fae40a41c38b630f1e1f7c3908447089a10f422785f70c0a17c41188c430c2203843588c530ffa128c85e85c11fea14cc282852f20ae3cea118cc55063208c455b8c53189e07c43a4952105510e1e3c783190c0a10d4309826b2712207c39e945d1632310c1968c49285e4f6c62943658ef61a021a5c59718b90c2663a86b3084616ac2cb88d485571684984915e836b006c15581b5124a224c8608a148557006c4c18893218228e20dac01b0bee18140da90fd067221120dac0bd22be1e243cf9211003606d4595955718e90a6619c87f284db2ecc63b41b5817a457c3c587e1003616848dc91d7036a1ea456741b59126006c2278683062641bc8b489f4817b07bc00d913f087a10d45f08c2b187e25bc2d081b516b6184c05e8ba7112609b43c587e122b909b61e584bf0252427451740bd8c2609ac18e867f0fba1dec3e284f5017906d621e801b18562f841e58c3f0b4225bc89f843f088210d413687d72112445425f84c3181602f40948a2f0a3213d421781b5174e2c3c2db81f50f550a1e1d4837684db10f43d48aaa83df09b421e801b086a110421f81ef17c230ac61f85a112de177c2eb904122ba124c2618c0b017a1f7c3eb8129145e146481481b5050e2c3a0dac34b0686163444081b528290a1e2db938911be55145d3426d803618a41368c5317fe0a1c63b426d8c5e006c22385f70be209b44da8c0118aa31bc8af87890f3e1acc334853318ea165ca85944b183e2cac2f58a5284db18bc0f785e30036111c2fb85f10d6619b416e826d189208c46218847156d09b631784c50cda0b742f1904117ee08c41368bf0850f1314820426d908e2a620f7c01b088e10f413681ef18562d8c314862318a509b661f8b7f0c52188c63b41ef887a111c00d81ef168e2f84314862317fd07be2eb801b227e111c21e844f086a16841e5915d2082124c3eb84c502522d6c4b7842f174e07bc61e8627017907be2fb85f103de30b41188aab187630d40f893de83df1814070d48705d614cc40b401b887a0e1c23a826d003618b459e853d16a1006e136838708ea10f400d8b51167e16845ae85ad173e108c3f687e90f3e43642e8835b0d05006e21e838708ea09b426480e10f9e006c5aa40e1886a46643eb88af1682165434183130612230a00dc435070e13248cc87d700361844070847504da0a1c2d081ef0f9e1a0c2d985bb06260a64460830914d10a6656c93db0ad10a1e5af8b430f9e3062136c38701c244fc21e8605086a184c136847708e6309c5f384cd0b4245748ea87dd0fae0cb4810868d0ace16ec3e28b1504d647645d6426d870e44fc223843d087e17dc30284350be209b4143862b0c5a0a64264904117b208c45eb4299984608c461042878c26006c14384cd045a2f948ae87dd0fae4084878868d0ace16ec3e2826b0c9e31049ed8b12845b08b45cf42878c26006c5ea85a122ba1f7c3eb8c250f3e408481485ad21ba108c14384c3099e174435c8a251806093465f8b0684db0e1c8d487d7204209b45cf87df0f3e166c223843d0bee17c414c8bd508460d9214cc435087a0e1c8d487d7211240841368b9f0b5a53944738909065a1a4c50587f3170509b61c391a90fae422423a8447089a10f422785f70c0a10d42f8826d0c5a3094a728bda84db46a43eb90210fba1de428186130036207c135864d0cde0b7414384cd21e209b434685a90b76193c296852f06fe0aac23c93ad06463a3c74985051ccd09b68d487d720421334878859b0c26207c135801b0fba1de4397831302a2052413682990fa2) (ReplayFast.packedGroup 6 0xe7401d823d019e246c0a8842907c21f14151828501fa1bb436b8149126e11dc0e8805b20c20ec46fc8f3b0ce63c5223bc28501fa1b9c36d83b584aa02d4728439d847a033c084891b02a210a41f087c5054605241ce893703a2398c6d98ead1cde016c01c8673076244121cece611b6239b4702867324ee492a11ec90b0852042421983bb0c42119400d85c512361f1415194070b4e18042fb85fd02a211dc1ce868b050a03f437683b507fe0fe4355823d04ae095412c884920c10ed614280fd0dda0ed41ce890f03a20abc2ac906100963842487c937275a3bea2b0c2090ac1242e21983b502120eec31084650036527421485c512361f1415194070b4e18042fb85fd029205441ce868b07c2242c1ff83f90d5608f4184890f0a6a095c12a8a60921f243c755490b928a074449b89428d170424310811f12160eec23281030d16006ca0b811a928b36c47368e05128a039610480e5276924f6a4980c68613095c184491b8f8a0424142893d129a0f042298433019e25444a7891b007624b407e81d10dda016c83083ab1f9a37c4775894b1c81254633286b6929b24f42148109050a24dc4a6895112b2470c40e80cf12a925662fb906d0035255648d803b01fa1bb449681d100b641841d88df91fb23bdc4a58e4a92a324dc3e2894f857a312a4a6c937021224f4214828507fe0fec48d803b01fa1bb436b894d1bfa3f74728820b16f125360e8805b055e41841d88ffe9297082c4a4c08710d5251670280871b6124f621483e100fe042431081470e6e24241ce83b5078217f430285f70c02110400d893d2a6a41b482d83ff125a07444a1c05b128615646798eb89287398c72d8ead1d424d7c703493d8e6e0f0449bd4870d6d24d675988fb1df5212e12b8255109524ce9d093fc925b0d6c7ee491b86b63a52485c2e7003d1f161ae890b0b960424310828512363ee469a8d371d0e03f437686d7125a05240a886b30d6e3c146f086310cde19cc22387c51e4924b61ad8fa092370d7448581d102120a1448d842907c223fc0a4892d1d163794784803b22ea1b9c37686db0dae0abc9308fb304a231f49398e30925b188435986b70c6219bc2298447271a01e4493c827124b14042bc860323a20ac2157c051055d24861d880fd0e721bb40018cc0923704243108151121218148ed49198756156248bc8270d65244e34f8ea4922301ac0cf465b8cb6046a485c109050a242c1ae8e8901fa1bb436b825702923c1c93081511bc5243e2758eaf0d3e3aca485c35d06b63e92148c6e90521242639b898d07821192482c3591dc123fe13991da91f749f425b48f9821e48ac94c48f3876e121c476c121096d23a647486790d6523a66c588e389da365a46ac3a7278d233e34f86b091831aec36486db0daa4ed420d80a8916322c446081d103863d1a460c8b11e7e071c7b348b1838a074c0e78f42915f3d240e18f6891574b041b1486d9832108c20f8bce8163087c058454388fa150a435d08d014d0fa647b83e907ca390a433cda107ce37ca3ccc1cb039e3c8a3acc7591b961e62423c843185d211633b81f50b6250cca4d48218b4607b433883cd0b7a20843d387890fbe43b42ed919e904317942ec932a8d87107c2d783cd07e21b0ca6e481f8f72542a40ec3bb08651ff621b917328491fce18f81f10b46559417b47cf8a724c823e4c62109fa1904982479583e21e521a8c35122851f1631094bc8f67168cab8468b887a12a423245d18cea108c1e585d10f6e4284a7f868a8eeb014c458474982fe067239ec5870b02104239cc03b25211b4628893f5272d1ae60678053024e0fca349c0eb28610e4e1c9918b087e1192327c46f01b61df2326c671298d188ea7090450c11185630a84c9099a2a8230acab7098a2aaa2f8d2cf08c9178e06680828bbf144498645d780aa015c16841db80ae076c041459f8302068a2ced0112019159e10685618a0a041229ed2050a5b108c20f8b80897f3c0c78985cb1e2d12ee25d8a39098a28ba25dc4cd09922892249ce472a4a37da23cc4ed09d6402223bc03f007a00e46e34475981643fa239c4cf099228621e9c505075615220ffc5630bb612e2082caad157e0c245608105065a20c43c584c907a629fc84d812908e629bc13a81ff22ed11ce082832d06122b0447387e90c260c8c23944158bae1a021e9c3d3157d08c683d905703dd041655f8309158221b423a8abd07a629fc0828a6f0c2a08c21e9c30915820c6419884151546233c1848ac107a62ab223acabf06122b04312860b08ea29fc4689191066216cc2dd856124a22ae452f8269285d11d6305830904622b021b2c4c5217a172ca7641ff865207fc92f4309938a2ab455f830914fe04d4a4b8a6f0646185434087d721120d9426e84df1546509454e4365861251bc53f43098612191435b836486132ab423a8aa3157e0c648f28309086e4a5c54e84df138911d618484dd138911ce86c868086cb0d941a389c4885f1884175866a86cb1f0452f83650c7a1a942c287c114be0cbc4e290c114fd017602e8e1e882b10bc3f490d9082a1a0a217c9c5099a18b443690f1212e556c55c8a9d0bd6297a20ac5a115210f7e135831505ed0f4e4738331138a01dc53f4309957a2afc1e9831906460c2453f43d395760f7c53f83d3154618c48f18a5f157e479425586190d06))))) (q (q (q (ReplayFast.packedGroup 6 0xde2345c19702923e54336cf031bba20347c445ff800a054432b4513a74202b2249c24908a6001408484930a2619b46ee8f9d1f2a3da43458f888a27042400284530492124c2ab84470292144a2abce7b1cfe369c739868b1cf1144e14280fd0dda1b5c2898ddd097e02247ca93bf1f11144e35b86b3124e144c68e88268a2706fc25984ab050a03f4376803b08d2209c27f84fd072e3462249c15111fd092612f85550da2254412494450cce4acc9e083eb2032362c23f88e284931b444a885570f3a042424982670a2636cc65d82490212254465d8453088e188436c829d280e3a547598e9d0ace39ba289c95108a60424142803b01fa1ba42898249088e042438345138c4215ec2ff85130566415c6cd8d8b1a160ebcac447078c4209cc36cc2b30e3e181a124c5f50cb20922368c49311fd19ce0e989188bab1b9c37686db0dae175493944938aae50ec3ce825f0212052424989510292085422981090db225440a484530ce5124ea1d879d04be08542298493032e1b4436cce631d5236cc7038e9d26d649dc40646d1832e0854339c28501fa1b9c37686db0dae19cc9b58e471c8220346d046739e26370470c8d171e21124e3ce8453088e249424986731d163acc74e8ea91b661a2e0e983ab001119ce2238916892750ec3ce825f042a0a1433980fd0dce1bb436d86d70926107c05a8e411b42203470c4673924a245a336d1690d6d195e7bc83591ed1194637386ed0db61b5c9da85d5883a4f422e9c423083e28222aec3531ef9155e08483b584e60ed2217c637085d14961e08e811da601fc47d4523875e156228bce2d06a638ea285ce8706a63a5a248cf6706a63e0223bcec706a63b2a205c0db075e12421e7c6790236212431e905e877f21b429f94f0876b07740f182b081cb0eec07243959d023b4c6ee886b010e38a21bdc2d720ae152c0cd429b8baa157c2e942438b2a182cabf409d9ed20d4c7c14005813a0bac002423d84ae095452e40e581a624ca04bc3bf06ce0ecc2a58394800b025c07280050a66006c3e0843d14ca165412b825514c6236452d409784e6025c04e80e5000a114c11e4097812e001408491c306de4a4c13982b306260ed204bc005013a039404b845304e608f609383c5096e4a9c9598621266a15ec28b82a306b6357204bc005013a079c08491c3158e0efc81794230b86142c11e85ff0536090c04b94c2847b470c002809d03ce40bc28c929301ca042414282b302a21f240dd8c9119ee1c1c685409d847a111c04e42458b8e08fc122840b250903d612b825514c5027611e80e5000a042407a88ff01ca027453285950626001429994d90d061f7c3eb879f2042209c69f837a8727095c12a8a5886f753645339301173e0fac43c42798846107c545409d91fe001411e80e50212114c0a4809d01eb12d489e8d3f04e6195c1e280452542089c2ab409d84e60f14126862105620114931855d0ab614340cc904f0b8634fc99a8607096e149429180690242027407a803506da0f3c23b42438486154c1c9902e8487170c12140978bf217fc2ae855b06f6170c2a7809704f117c67458edb1bca25247184365849a0d922a7c5c328ed11de23a84e11f750d961ad851e847b039400281090c4208f433685f10bf20ac402286d0847b039411e8605087a476c189801b0f8229942ca82570d0609543ee87e114c6297452d878f0d7e182c1b2423d8212001411e91c2873b0d747dc423da52608f21c9c06b06f609e2121c5f9077e51dc13c836706f6461c29840e5800a03940bfc6630d6d0396002819711fe0c4c00286b30cf2090c15086b70ca2039421e817f14ca095c12a8a5714ba0aac52d417f91fe090c15086b30cf2001408486b70ca2039421e8441087e18040f083130a66093431085c7047e095c1ce840b033e04140bf8817048a0e4c54b8ab5158a2aa41a5c34b26a2457a205c50d0332027401a43938a9e152c29885a708160e4a11fc5c70cf2015c0be9057006a14340fe823f068a091a1daca650b2a1a0c3ef876704ae095452b8a5d08464fca1cec85d10ae21ec1558864813b07f404e82448487042411ec2730561065e33086b6828b169c9fc40e58c42470c1218606800b03943e2824d02120a14345839d000a12fc23b81530546114c33985cb03a23aa46fb8ff321aa1b62002c0e5073a1a2c3e2824d02120a140a283b50b9607447548df701fa1bb4386890b05463ce486a8197000a08f2485c1091d5237dc0e882851fae114c1058ff30db300141d58738876b0a141da82a30db10516072839d028a0ed236ccdfd1d66095c12c80050e721b6479e48498cf24bac34c92de84930fac124468b88ee03943e2824d02120a14173868b02a612fc15186730b9607447548df72012435449046739bfa3acc8ba86ed0dae19cc79e468b81ca1f1423b82e702120a140a4868b0b9607447548df71fae402410589208d171f140a482e712591506310810304864b7a23bc0e5073a05441dac92d0b960d6c7eb439d8f8a0b9e17586b6847b150439c40e5847a0f0496280e5050a03f437686d700760ed43e2891b085208f44a882a30292114c1ce81d100b641841d58f111be219cc79a40e5876a1f1448d8429047a049c4a883e1054604241738e6f1c0e36cc04380e4876b054448d439d81fa1b9c36d83e107690b9e1738774847b) (q (ReplayFast.packedGroup 6 0x3cb4145922c84930d647488edf051a48b2122c2d904be0d14168423f84be0cac2d390d121a62204271417d9faa37d4106817c8463097c19585a721a2485419f860321a60da41a98fe71ea24c2c7f0417d83963f547ac8289177d040e7608e6b1e6619cc79b407f851a09da031d2bb0db649ca003c4b50ca6199425984ab0cc218643228679000a115c223845305ce001c03181bf0586067c0be8231253201fc0e68e1b0ca2370a03fce2f0ca2378a031d24700fe040c1d38063001236e2031c3a70012018a03fd247280e001403f83a70012018c6d18db51b7e0a3428288bf01d1018e02685590d8e018c6d88da50e561d14282854706ee0d8c28c8361072e36aa03fc42500fe39646dd8ebf051a108c963407f8ab239a46d493471cbe052411f4007800a19e4223845305ce115c0a8814700fe034416c9247000e040c1d382451caa3b1475b804f19e5091602685590d8e3a247328e7106f63a0a081ce851f62148c76a400781a20b64923810324b20e9c12483b5120a001c7298cf31d69001e282800704890ed6027804b1c11091683086c70dda1c3ca0082450329092602685590d761b6c1ac841f1c02492c72e4103876a4964081423f9d1e0a2411f4103849215640818e0f009603a21bdc70f0a0a0dea1dac3af06b23f2a1bdd3730642458a173cca903ba51940ce42d980ae075c04142c385863a240e68e648587072c0e98e6c848b0a2472b423f85b22db2118ced9039a3aea0bec1cb03a64eb4761410385160a3475e408586060caa03fc1bf0f3900160008103000a188408482c3010a08fa002c6b30d6e19e40be8103000218843188541000a01fc21480cf256a005415e866e800b0214000800504623e3c1738f6509d63e4434f855c84630214000800502120914118814925dd0916084815122d105f600086210212040c0be8245058710a4067881d07fe2564232424582fa0214000823f800a0ed20bec001020605f406792b5126d05f635b81090db20a140028085000204240819259048a03f437686d702fa08fc9de8423275a3b3a122ce7d09de39ea11fcf0109de3bfa0bec2311bad040e122810302fa10a41f0807f010a00140848621050a0b0c00d8909047d0b0e1f0828522a23a0471480fd0dce1b6c8b0924b27023c0a122c10302fa10a41f08085000a0424142823f020605f421483e1010a00140a38e291da649bc781423f9d0238a46ee80fd0dce1b6c9da410382fa10a403f80010212188411f8465020617dc21e801b048a4bac00a424585ce1adc3108001021208fc232801b087e18042fb86050bfa040c0be808525e60ac495a804500ce09141bd423f82fa11344d8891682fb00040028085076a0b9c0be423189de108c73e8f01012a37620bec6b70c420004084823108ca006c21f86010bee18140818085000a476c33782b102920b0c0be823f20ae152c94742c38c42119430285f7050a0b4c34f82c31cf63bfc71386d11f2108c60028085000208c41dacf9909de3e52161c4ed09de3e5a118c36f0026113448b422f88f21672042c08503c650ec0429573045e0004084862104621194965801a8463097c10a836f002611341188109010a09cc1178621050a0ed43038827057e0fac37082c30a160dd42e48cc48a1711d4270900d1c9e45fc6fd43b59976324464e8d8b0baa03f2118c10904e6054492982b2845f0b9c0424199a58614f4211841f29e2164c5e840e9807643d2042c76911fe0004042810901d205240cc83b5287507be7dc83531fd1066612f8215050a06647898e471d5245d494e936a833306642928e068333097c10a828501fa1b9c36d841f09de02d4725408580021acc084822f010a3a8c28584eb1225021600086210d6e1acc318866f045e0794133806704be0854a22943b02120a141a2823103de209c0cc887f010a03f428b93490dcd14968bf84ef1b5d08be00086210d6e1acc318866f04be171ca2285550a6619e408491b3228a14949788541002a14f4139823103de08bc9ed850d0b1e0f1c20f842315162f2c0f884f50b561a12292c6b3068a097a074c15124a603a214dc09b02b604fa000c447000a042400083c125aa0a6c29286670b8114964a886210a4a09cc16283c28b830a6c4a8842e878734a46928606853700041e08433019e019c03c92d50852042403f8453000a0a142ff868b18c20a6c292855b278223cc2418d290c7e17048fa889d07850a6e00083c108660a14084800508a64b5406785ff0d160a6c36cc14922d10a6e29983c10866033c96a8419093e0a14714829b1e061efc35f84f11d021b4606e84e722e91a2e7ce8f691f123a0402d81d3007e0eac87a45ff878210cc03c8109088e114c3598197124d178e6e78da71bb637543398db6892739ec7c98f851eca19cc767437986b239d213bc0fd0dda1b5c13b80a7010e391471f8e1303a633fa13bcdf51bde19cc6de424986b23a3a0cfc0530bc5000622380050492067c4a88001256634a43e44001833e25441248453000a042414282771f2a3a0407e86ed0eaa1b5c6ee8f9d1f120ebc1eb8001277d09de740814724b212fc06e80fb0dce1b6c7ca84bf1c52107c925419f849200140848493032e3a04124800508a6124c0cb85ff02120a1407e86ed0dae1a2c8ed80e904ee07840cf8f950a0603f43768755032e37747c483a707ae) (ReplayFast.packedGroup 6 0xe5e1b28656872b089ca03829d03be463a1bdca110a7228321bccddd1bfa172c6fb436d8f82024a1b4c06d00d212da1b0c7c102050cfe7408eb30b963aa2181d5431f390b0e12a93e284f34b0c296820529e2095441e82788543339404a4299819a0102145c39d1f29094677a8ea910d637da120c35d1d1508c61ca835d0be1086e0038001243e0caa0f4ccf31d01075e150918e836316ac24b419782ae48220c0c08125a505be0f2819e80ff049c03f4145996e1cf208ac53f0a722fb2081d219255a12da080c33b2449030ea49825e816b26ec18e89cc80ff4d3425b400792a2001a014c03510fe0db2003c007000a01fc34f86970052075405a937d01da0b4a05ac005000e01fc24180290202186409080c327321a5c229869f03aa02d40ce810302c6137c12092b7022a459c2bf909d065602e419582050a7a4b0c099c255062a517a08ac005034500a6003812100fe120c01480c38cc24f02014c457005102e61188fa9069e3e82014c00700fe1a5c34d848308a61a7c09080550cf21adc30c84b3022a4df49cf9377005203b42c480c924b6138c09980c3010602e493d40c380f206c49c680c30e7904ce2c380f70146104208ac4df09661864241812100aa19e414c81150732111ca2d82c92541045608a84df02c6491ca0384832732048402a8679093e0014a4e81450302020c223842901ae05441618607059209040998251060629a40b7418180aa00140f492b70592111c303888502a20b0a0a2d399024201540028145010603446614145a80e001403c81d721ee180c0a28cc28203048425b808103aa067401792eb016b060431e82d280ff001c090821b032e01fc080824925d501fe124800500fe001c10d80b503aa516c34c869d024219e497580d9088203b419f86b70c3212cc32d82e7229e161c5b78cf925d20a2a19fc34704350a2e89386cb1941092625586b6843701fc38c821b0cc2092210dc07f000a114c0ea86b70ca6549c2bb91670b3e0b4a101c2030436210a03fc07f0d6d0946181825105160a24735430384623e8216ac5950b3253da13bc595263e09da0cccc5f18d6315a05ac36f0026116409086790d32150c424407f800e048430c84ab0ca6114c05a95270b020f3c22b807e826714b49618199065e01440278f4e80ff015414c84b309561c649c583992a4e16042c186190cf2001403f84470c0e0db413e8133198505be5a78b7116c21db45ac407fa71601fc0a3816e816b198422984b3095618640038121000a1a7442492eb0b0e032408080eb25d2449c05a8cef19ae32c46c28d75039a340205ac32d28b24ce4a5280b48587327c102823684ef184cab042519e4a3a1c1478fa084930f148714245807600fc01c8da8847f067494a824484630d4c1ac8fbe840b107ca774031805a00c20c1c01318fe3444690856719c505f60be8a3d0a7228ea0bec53f247502d621189d313ee279c3dd8a12812718f4102407f8196024c49e926880130b6416840078d6e00143308665000e114c0be80b500fe002205ac1d10392073c11f8f2880131994330800903060e9c1d58231271a033c1ae8de3016a38ba118c35d1f6d060e118938d019e0d746ef8e2b016b095c12a88428013060c00480b5271a10a406783e104920d741288e0c84930d746dc40b586ba3b642e58ed6801300fc026855900124e3421480cf07c202d4053835d08ae37fa05ac04d0d921b7c1ae8255016a3672004c559049200241ae84571d0d09261ae8de10b96378a0c1c18304923ba42e58ee7271a10a406783e11c1e094602580a684930134118938d0852033c1f080a706ba38aa118c35d1f5e172c7d8418386ba377a053c08700721b2403186d504a2029a0bec45708a6001c3328661000a05f47398f631d8e3d9c94c83ab009a1bb42ac8047047e3c620bec00700fe114c32986650cc200140c182490462124c9c680cf04ee0de40be8ed11d9a382c76483ab00960a2c074417d8ab20d640be83ab1ed909de195830506060b52124c6190cc219940c186530cf2054c11885e3088e124c9c68067019e221c1a9824905fe0caa124c49108ee3dec67f8e768463106411885e30492155a0c1c23f030509262ac80091d9901fe0a6807e848b1404303423f837e4d044584231874e0ebc7c341838396074c790407f800e1994259866108a601fc0c182310e6e3a1a118c35d0e6e39ea0c1c18304621cdc7d78ed71f6e0eac0e8855884631cdc7b2418382a21cdc0c1407f88a6001c32986650cc21864002807f046208fc2e58ed91f62013406d83a70d9606fc0e488b126823ca211fc6791d8e3d8c11f8d0d009a036c1d384470d96181c0df918e80ff01fc1ae815106f101fe0a8807e847f3b1c78c8f67009a102a118ce730b963a2203fc17d0b960ebc0e9807e83070d641ae8f7082fb0d741ac8f7680ff15641ac8ec8800f194c30c8005000e040c03f845702fa186433086530206199422980a31dae3a1c7db8faf1e4a34146f0417d896612d433280d10489040e33c844705cd01fe00384b50ca6199425984ab0cc218643228679000a115c22384530146501c9238249020605f40eb92e1033e181c0c182771d4e3f546fa820d00fd060e0c180570292528c1958283047d05f6002823102fa09de0e583591d223b7c6f48cff1f9108c60a48230849305441248ec11cd6))) (q (q (ReplayFast.packedGroup 6 0xa868b2906304930cac13d87bc843305b425586b7095a12ac2548227093e053c0a8851f090e040c124842d1446515c50f416d800a089c120816c83df0cf412f416d89561adc2268041095a12a40cf81dd02de12ac00290eb08a6501c02081ef02da097a0f7c16103de08141df821910d908ee11d82350a610a2e2ca90cc8493040c216836c844f028c02042218182097a10ecefb08e63c5a064c59527ce34ea053c5950143448c341404184920104050825d07821cdc053814908ce337c64784411991029e02080a104ba0f042c085870906032497440a18292010427e848d078a31840ed84fb0b022b34959814f02a234f46848cf519be32e4636851c80bf3d4c10e82211c4901060a4824902a212ac02083c5087a12b422980a100be0a8422b8467014d017e02084ab00be0a84229843d08aa122414582270af6181c002827b06550a2e241843d03660a2a150c041000a12cc02083c50956115c1848429086601ec21e94e300f20cfc22a8467000a440c23d918f05420dca184c4ab008210f41e28483086610a40d9807a814f029c211837908ee0134053842504ae09641ae90351bc9017e0a88453095a10f408c84ab00820f1402f80a183ce4e9c151830880bf12b41e284570a2e119c1bc805f01410de67698f031bba3a042968f94867f033c9c641d783c2075a150c25704aa102a099c88128c1029e6fb8ef51f2a0f3c7894041826610a41f0938d019e029c229824909560f0422b873708ce052428b88f30081029e099842923e609241f0938d019e114c256845509560f0422b873708ce0014150833f11e605f4053433f87821462150d38d00f210f41e09167280e15dc2bd857d231e11ec303848525d104ce0a8839506f204cc241837d08ae0cfc244845308aa052425f8095054235cc1aa84ed0a863fa2099c15104920de40a48132848b54245274041814e01046ee8f8d1f12150471440a79bfa40147fb85411ca10106122804103a214fc0534541870a021c37280b28a7f016c364904b0d761b7c3ad80b3070a3902053c05b1be6029c7214517a71a10a406784db02d511061e7938d0852033c1f08516879f037c08986f50da6095c930413388ce12fc220813301be044c37a86d3079e4982220c13301be1104089452d821e110621184408a4b037c0894523a21a103a28fc42d1d6223ec77c451982fa24d228bcb371c5111ce59b8e50885b10b42398a228a1716b443b40ef8c0a03ba070c59701c10e762ca950a828b05141ce41018c7a0402259c6672785064e0e081928927180c3f24037878200da10bc5b5042d12462d5931288f318fc45443cf84ae3e52145c5d305150dce79183cf06e63da2120c1350655017e02f824102c223ec23bc35d1db5113608c816a867b0cf41954441a1e64ef2205d34506ba210c6f243e982ae027602f809c879f3b4c93a8e80876b033ca94439d8b0e160420943958956001c35a437da01a404c7cd436d9c9e49ac6fd423186660cc456f4115822a08c21b2c4ff09fa161c2c093b6861347c42ad91a10af61f22183cfd306b23ed214dc25504ae296a118cbf317dd089e1e2933d0aa506f61e290aa82070fa480188f681af05241cb409f8d4e1aa42fc91fc812716549f3956080830eac1d28ff0800300040039160800301040a1800080631f040de40018062000403f80d7013e010400381490f82040c0494181a2ce05f206bc031000206040209399000e057c857807f06d9027e06b8007240500c601883c10e6e027a050c2570461027e050829b000e01043188031044e532c35086190cf20c1c95a85a718c2027a183c007008218c411380a1299619e4183429b8062089c3188041000e0284a658551080219e4333830700020cac049425184f23b4a113c007006209441ca86310c3219acab98679271a01e4000844708a60adc1e78227047e060cab5830884f34eb4740425184f2028601884df085100c612880308127202428f40318cf201040508365060e197c3338631000e00c41be829b0a5203c2018c679008218c4050809306ca1a8418380310cbe138c0a2839c8063197c27d854b01e20a6c0184307860e111c973889f11590e762d3809e8063138c018809f22aa192a1b2c0a10cce001c0209399215e55741b640d7826a0102049c63101420104003815f215e4fc4333939901260104050815f096a057433383c52732035c0ed82d0812707940494251828e0102050c00706ca094402084e3088e02840a2837d04b9028630c86310cf203c4303830701410e560a48040814318c430c866b0fb21a84271829b014200c420882bb01e50d9612882798c62001ca6542518082051c020815d0c62001c0af86a50b02137c9f893990cf21864335844708a60e54303939d026a052400082dd04f2097c3ac8e471bee021c12843618c62532a185c9f313720c7c4f240d181a23e7210dc5ef0c06180444341339df63b4c2e58ef481a33d1428d8f8c8083010400383610082000403f821b000e0e5a020c1330966115c10d81530e6e12d431884550002001c18580d1008201ac289430b873a487c18585cb06ca199c496430b9ef2108c4618a12826712cc22b821b02a61cdc25a863108aa00040038bb527e20ed4003839d040a0d1c00393f1073a4b0c18581330a590f3e15f866a876b0344839806b00810e767eb835b1f29) (ReplayFast.packedGroup 6 0xa842fa85ef0032086433584ab22aa004c1b7912709f605240a8829100020a8c82b8cf916de0c441b28ca1012a33cc66b8ccd19aa4d3c66e43118c061a7c92d42a38bea17bc00c82190cd60a4415084ab000205440a485890c060ac4195851706220d041b2818101290a4610c85f50bde0064359866a84330a84148814904310a4627d84fd0919086600c82a10cc2086427e84ff0956455415180131b1233d465c8cdf1a7a072c148937e8433006415086610a5100660a48018820b004c1b784fb020900661508667047e049c33284fd09fe08641e08019095645545b481b919c2097665c8cf319bd08661508667047e199427e84ff095645545b48151043212a46708013007e362466f88d5191d08665b482a10cce19943228013007e097467a82191b310a8e25680f716dd0a8628a82a3288a0a8228ac51505464d9228bc5890c060caca5386b285471d440a187510546053c0a68d8d0a2e198c27d85188a2f1d44151814d1b1a053c09185f50bde19a43778717003234941ad85168a3355cc0c14517802600fc6a88cd1190a33a46888cfd0752082402788bc85470a8c3a88d8d002613ec663866326ce053c9aa8d070ace326a28ac14f0ea10a8e0a68750847f17d430085fb09f617bc0ef82a3047d060e0c1835b002613ec6428ce90ac2355a25fcd2506b6356a258c01306de15e428081df23a112be5348a8714e912b6028804b192d12a62fa85fb00ae03dc160821a891b0784a9544858b9221ba219c06d00ce10ca082d56b18da0412240c06d00d6498a23dc165285508c61188af7065e2e3a23bc6430466122c82c43bf9fd213bc7f543818c160efa10bc1cf115d03b61c0821680130024000402f823600bc0769316855f071c1574475807600fc74e447382ca0272226d4d918d22d9a02fc05f1f063d141128e28888319940ee4425a14243b207ac0f51831106e53b84c914d9104e26386c2840b08148ef440b97ca106c60642e789c20b9a203c06b00d20bc42eb4401a0f2158c40f43398c0a10d41c1862f0ef241e419c43d387a62f142118c0687a7107c91343cf83e219dca3343bf8a725374849839c872b42f446c87cb0ac654421c8c619232d0e36299837f293a125a1c5c41b29e90df621b84c50ef50dee90b8b0a86f3093c5534185834e512204cc641291202641c68184863709ec18d41ed849e07b410843018b6a0e0c3b787a507ee2eec180430989a219d42da830885d347a4978849f05d10be626a83cd05f106660cc8c5a858707d419782c2864f19042a785ea8637406418d920c86130e0c27a843721da21841938789015e07ac3d2830904950be6aaf954b05f10dd631294b486e71cfc053436d8c2e19a219ec25701910ce6a428300864f0f3483894248637042c91a42d1867209ec09d82d10c6e43f203ac59700e90c2e1c182168613069c18042438a72090a182c6130c990be619882f921950bfe197937a85df20047e342e788ea3f6a16cc2d10c061f9a031c04b00c5073e0e281cf1e890b4630c931d04f6224c18841e5880255cc0f2866e854317bc2fa866e85330c5c930428399160bba05ac0b5061503161398402805b031401693cc8503035495a4249a8a600aca04424598963de41a78f82848309047e083531f4509061a783591f5502d605a831b064e281211dc437079a4cc211ac79f29f502360dd82d08117023404587a68467188498242278c1647da110d05721ed087681c90d90fe508660e683d283ff457c3c5883083df004c1b78cf51a1231a4ab5937283bb049c87541bd8b4607c42f341b980260eac1cf8d7a812b004c6468cb519b6360c1eb8094833f014c02c840e830b06e401a41819466131c50e417d868252b20b6c34525e104ce198833313a1045634181ff0d01010e8c883310992239caaf87e90972436402140bfa052029e19795048137428c34087d7211240843e640418fd2239a014c4c914650026004822700821c7c27d802909561adca6c9151077e3622014c4fb09fa1acc6c48029022a5362014cd8900260dbc2fa84fb09fa17bc25784b10052443c0a2956b29e102166be89868053014c14c400980820024042809b090211fc25484ad000a029c02980cd080e067c16c81dd04be08cc05f832b0cf604cc09b8305030a4a7c014413380a61ef4140828308a600a2053c009013611fc0428041044e0524002825f06ea1634644832b0502231c188409b801202149dd86b3008205b411384a9095a00140538053019a067c16c81dd02fa026ca018233065604dc182818502660e2c01a417d80824eec35980a7000a092412f8040814f0014256843d095612a41f0804108ce103c2438485072206f4053893502820872053c1bd02fa187447482e708a61452042c04102da00241f08313093e119c0c084c30906120423f84d90d66097c11c823b095600140de8085043a0dec1228423014d0606020816d00120f8411384670956001435b825f0b9208e411a840f082642c424384850afa162c0de832b010a0bfc10e929f030105b60048041044205b208ac423022905b600484db044e148c020800503dd0026113816d0012120c25584ad09521adc2e98ef511f6053c7544009890612ac2568041000a43ac2548219019a059c0044219800a09042418041000a07bc0b4416d800a12ac35b804102da0a8410c90db04bd)) (q (ReplayFast.packedGroup 6 0x95452b809329222a6426785af04b210a454783cd087a1acc0388a950c121fb43b783f106fe094c24f862280e3024c21e885110aa191425580712012094c04b8ff307521dfa04cd48900b202620c4c60b0c4a52c20c2c15925e1024e2568b3d17be184c0c28be10312282c09a8a8d0456024c579422ba1a2137c5e28bdb07a616bc9f44189967a2f7c30983230456282c2e38907120652943e09417098612745e286810fbe2f6c1e9879f0b2a16bca85872501920ec412c877e830b2f7c0c28b8300862f520c2cbdf167a282c546903f0fae40843ef87290e4248448608af310f207ac2c2833306ea52dc2dd942117ba0624114818517ad024e10a826f0c622f7c1158093095a2cf2049cbdb0b620954191861301260f4c9948a0a84df103413786b727f510361378bdd17b616c412a831317be1adc305809324020f4a137c21504572e0c579890317be09bc5eb822b17b509be5ef8af3170610345ee887904de550459e426f97be2f74305850317060c6419781f5050a2a3441a85a304261f7c3eb87e320364ef439090290d821b5410880a706be1c2c0e5826f032910365798879081a12a416e82eb281a2cf2206c3190a662f6c9f287b72072436420680a68953185c54084b109522f82258c00117b512b60028bda895316ec19a80351519124e8788568891b18d430c843d0431120618c915b097111de2ca88728817102c211841f178d11361358613063a48a4803413d8c260c74803826b027910c637195248807168c33f43f98b5e1eaa1f5c333136d0f0ea15815286e30e0c04242c3855a012c1614365a07a0524a37423d847a51ca1abcc1b04aa2c0a185c62f0615004e00984768467004c119431180261952187c01308610b9600983ea857f004c94642b380262c9a158c01327450a8e00994048543004c416429180260fe2078c01301e1097600982be848f004c96f423f802647ea11cc013104d08de009931c8443004c94f421b80261a22073c01301cd08660098606840b004c63241ef8b46168454c4145a41605120eed469284906e63e98b10834728b42698a36833328c405e89d883071f3c24b4145a442284209dc013275d047618c873a80870c6402140ef8bee03ba07fc04b118103de2cb85d0814700ec46a40958c5e1482042c4d10ff900d62d18794805f071417240198746193a009c013005e00d42fa860300321a7c87e40198032004c35880358032120402c805709f600d40028e9f010900d600c848100b2015c27e821a805f0064240805900aa17d430084fb09fa31cc1b4811d12ce255c4ad85371b25004e01780130032115c35b80a280270254009803500321adc0c1871f0431004e01780350e3e180c07b82b1030600642c084fd0a020cac24987b100264ce43584013802600fc6cc8d0903de0eac384958881ef00d438f802f012a060c0a48221095233842fa85810d56006400986b11b3234241d5804f04b9028e6ca84eb1b21025601a815109f61404a0d81830c060acc00c81b9193e2d9c9ac8d56806b03fc0178035012a028c07b813a814717bc00c85f50c02180caa683c31ab60d5c69e4095812a05441028528812b00bc01a80190c0655348a0804503c205442c085f50d4636546348c6d083500d66ca84ed1b1100be01780ff006a053c3574035805e025438f8034805f0254ab9802f028a0c3c00c8095014606644678d2c8277366400c801306de180c27d84fd2ad60acc09d8b64805f02540a281a3037205340a1802e83731c7c00c8603056607743a84199803213ec27e85011ab636640cc8cc7046e0c6465b87b11afa125a0d1c0192ad2551c00c801306de18048e1934c828b02540a2814f0e3e052430182b10a2e00d20c1c0192ad21d420a2c14902a202540a784a90442078c2c08589287a097a082c0d50782226204ac10526ca0254082814d014613ec6c68182820b053c04a40f78c0613ec28081450345025607f80f726ca041407b830f0962180c1598094820b03dc3a8801909f613f41e2939b26c903de051875101ee03fe00c86b681ef05440a48cb7037213ec082905719f22dbc12e40a3803248e201ac0190c060ac4226402f861e006428084ff1b1a048c87580ff006a221407b80cd19c2490405d880900260dbc27d93cb014624340174237869e358a110c1e30bea180430185fb0bde0af491b8886840b08fc08241458962100a061c31f0f85028e0098ce90a0a355a00cc2a108ae0062017c0131aae321466883ab06e10066150802f0146030c017871f0032327c30182b10542097c6968239028a081411b408580260dbc27d84fd2ad60212061c0c30542006433286671b1a053410c40c385d6030a10dcd7d1331086600984fb1ab63664647856719e904ee6ad8cb9051e33d2061c02f0542199c33280191952097c8b7801306de13ec6ad8cb919ea55ac599828f16d502562578d5a805f0a8401780190cca4d92017c4bf0033053c1508095014613f427f82a1012a12ac8aa83c10b02161c97481510292030c1508095095600642fa85810b1217ec27e813b0d3e4ecc12384b508524e3421984df00f200bc10d413b89ca17d430184fb0442180c158813b0655030e00c8528812b0a842fa84ab05460a44000814902a208641b280950186060210cc2190bea17bc00c866b05461c7c30182b10292145a151c4fd09fe) (ReplayFast.packedGroup 6 0x3c0c3228079001e053c74080dd09de3e5494086e70de21b6c37987610056119c016c4e307c20ffc9258e28805701e42538113093a3b4a008c02d1c51003e0088e2900563e64007807d1e05003e0088e29013a3e5406780911bba00e40158f9900963b4c02680df18fa3e341d192a50df213ac8308f9b02ce0ffc122936f1f3a4eb402381c71d023c8c0078f44813b00ac2778f988123004425a407d82ba01e62758f9a8057012c76980111c5200ac7ca84ed1f36057478180df00f21bd4086407980f2053403c86d3002238a40158f9509da3e6c0ae845b0cd901e637480111c5200ac7ca84ed1f3605740f08f028057004471480790eea04940938f69013a3a040088e2902ce3e6c63e80111c52033c0258ed300f234a47c68471021e49d437d8285051a1c4479181d5034a06743a48f45039e00ac0ba81ad1a5e034410a850d0522031a025c0111c52058c7cd816100f2027427584ed023e3e643ba8f9480230044781814900223c0c02581571da6057c7cd81351ef2050c0a38e811bba021c938886b062e0c942638bae80970044781814904890046008810900f9004604880a31da604a4057816b00220d1c93783e109c1004609480af014605ac26e8ed301be023c23385250dea1b3c0978091002249b426d807d00f234a407f8f69072e0d6432181f51da6119c2928b37079a16f437c84c3065a10f4025826905ee1cfc3b784571f32094c27792f880973da40258d2905ae0a8c10c800f1f1211743cc936d1f3103fe09182f1056e1232051c09100fa34a4230844f027502460088129015e3e0c25f816880fb00440478e8101ba01f476981e10dce139c37f8f9b025e0594a1a407d9d02493412d86f480234dac36f86f7002249347694011802201f404882c11ed102461ac814f1ef101f69b58e810dbe1bac94040119e8a4dac36f87150dee4934769807d002203740d48e81042e0af40a7824480fb4dac36f86eb00fa0cb4122814f03c101f69b586df0dee493476987151e8a20bc7c182bd1ed2085c1ac83e302f205ec7bc936b0dba1b3c369808f025e0bdc0a8873f1bba1c849de955524c101e603c807d1da501e603c80911e0501f603e82dd00f23c0c1cb814104f101e607f807d05ba01e404083031bba028c7cd815b18fa4ac20f0d2811d01056e71484ed1f2a10ac1f093b50dba0e5c0a7825b1d01028e05183031bba03fc0df8c7d02c63e5476984ad268d028e1818ddd00fa03fc16e80a309fa11cc76940a39c52016c1cb814f1d02028c1f083fb24d610847ca40a3837e01e4040842b1f2a028c1d78f891f3a0ecc2a682b4822301440df825120c103fe0408079037e01f47c681111e060c0c6ee80ff1c5201440ad8f9d03c23c8c128803905ba41841cb86ed26fe13020adc07d05ba06fc1d28397013a053c0b0836681ff00e407f815b1f2903fe1d080fe82b7014421583e124961b7c364886902b50c0e03e82dd02a20e5a088c0911f1a051c08842518746056e1cf84fb1f3104466ee815b1f36057c088415b9da611c4088815b1c520fbc9da86df0dee043c0f4c1431d01044603e82dd0139024603e82dd07d101f67b481e7022209440ef8f23007a01e4040807d10fa3d1402781bf0d8a1c240a38f030122117c0f440919e460c0c9b98151029a0242128cf9d075e0eac7ca898d1f1104467b481e71f3a377408882511f3605940af8ed31e0613f41d783b107560e947ca8f991f123e3423f84b089fb06fc9a342519ed2079c7ce84eb1f3209441d584fb88a63e22128c1bf1ed201e4040807d10fa3d1402781df1e4600f4088832d20c21b1437687050da60944781815702860d9e76985591d0109466ee808924c21d640a78e8101ba45d43a3812e822337740ef8f23007a01e4040807d10fa3d140bb81e71f3a06fc7c184fb1c52044476981631f3613ac7cc8251075e0eac1d28f951f123e341fe8367090e4eaa128c4fb1c523d1402786bb0d9a13b40d68f9518fa0342088c1bf00f2020403e887d03ce077c7918f4502ee37747c184fb1c523e741288f9926f21be4088924d08da3c0c0ae8f9a84a3042c0f38f9d00f2020403e887d1e8a077c0df82511e4600f4027845b1f120eac83086c50df21c2492691631e0605043ac44fb9e8a021c9ca86df0e2a4b92260c14f1d0112fe1128f450582027225cc1471e0512d692c8e2889630fec8c542bb838e0aec7a244ad875a0e841d38f991f1a3e24204847f231512a61658216893b0ea41d18f891f1a0d9c93f440d857a09121edc5911c290f4e0028c1886eb171c35242998532192207fc087007203fa09ec03b007a20ec09e880686e7128c60c42118b46100ca09821084df0c640fa83db0bb21774408837284870f342d183cf0fae1cb2115cccb24ea042465d40978b56090a038c25700e22a6404b941704ae093412a8a5700e22a6404b826f02520dd453c949101262a2c54b82d5063208aa1bad4910126420ca268a8f15160c4c21b8d5f152d09be12b825514ae01c454c80972922024c1a485c7049a09bc53c908121062a3c0578a8b086e16bc26883cd09821e243b7841f07e909be12b825514ae01c454c80972922024c54b82d50632505c545822b9ad62a3a04bc257137901c612b89bd04ae025c049825514ae54c4545841f00e1025e12b8b9f0fd243640028a97255629aa038c2571516)))) (q (q (q (ReplayFast.packedGroup 6 0x18e44ad83db083e0e047fc896701ea00640758e030cc6053c183411180a6016402a83db08ce044420f80010c1a3fe2088c639133215cc48a410f8c764e3a07fc34702e503d602b80530a36388c1f38f5681d7016402990011c9a0f9c805407d80ce01ac10a825500f9035e2ca910b1ad61edc1ad80d18b5e53f2067c3cd0bba17a426384808197131c87640c784be299c00740a395c62b940518ade81672e2c5d18bc105562eb2057c379161502ae22287cb204d02a69ea8f74814713148ac409f8ede01d43e38496813b16bc1e4841d07e902464618b44811f143c10c408996f6020e5af808916fa020c59a86b713e2023c5ab915129222d3460c8adb0b2a09ba047c9f101062cd418c808916fa23244668c19055a34ec56d87d70692422414f9425169902260448adb01062cd435b8319066227c41a1832b1f8d02260418b350f6629ca041c6b701062b6c1318b7d0f3642b4189863b16be2dec5ab82ab1685020e0418b7d06662dec5af88e70fd243643d48a7281071adc5bd89f102fa0d0409a8b5716be29cc04f84c51042137c5a64047859a011a03cc0f5001d012e2558000807b190c3c281bb2032170c0db81fd071e11e413e8117241900be01e8e39005e38c402c8e4300ae389402a8e1700b601e470382a5029605046d08e190112493401c804b0df2387c0e0906080f301549d68e1680cb2994007405d915603e201ec02500d6017401e8064809701ac012819c807b015470b80591c86015c712806900d600f40e080791c82020c0a68e0700961bb407284691c8d020e03c8e4100ae389402a8e171b42083445a845f1c0d01e602b8e25038200f402a8e1700b2390c02d839f00f2368410686c5116a1b4c70392610286386203cc06900ce01ac036851280bb0a1402a8e170212381c96d86ed0eaa1ba401d802f1c62016472180571c4a009402d82af1ca2017470f829d01061b140e1800f011e390403c80251221023e288941a81070164721806900d632741cf83a31c82392c28883bd0441017614280551c2e042470392db0dda1c3401d80591c86015c712806900d6016c0e081771a86065423490611b42140c723839f27fe3902017c0551c2e00bc02e808324ea381a044c39f0746390422d8e4a8107042402e802f00aa016445b8643087a115c24c405d804a01ac142805d00cb067470f405d851a0a24703814f1c7100be041802f050a015470b80591c8611bc725846705ba00941b486450c6e44bc0328e4108b6068402e402f8106015470b80591c8611bc725846700d201b472384b700b2390c02a805705ba38940e286450c6e00bc16b873504e61fdc23440659c8e015c02c8e431c4a071401f8065005e11a439a406580b2390c02a8e1708de392c16e805705ae09ec03283151c7202240eb8e1e8113015470b80591c8611bc725828d08ae381a041c0551c2e0164721846f1c96019c9c6407d84ca003a03cc50306c5012e14792da805b0c8419189cc8057013c8b8401188c2054a007c02b1f32000c78181431d0200447ca802d1bba003c2298f89074e0f5c29584ed0ee63e6c02584e309ca0f8400084268023000c78180d700563e640088ed300063c0c007920908fa34a422a82be802301f40018f0302863a040168ddd001e020c7bc80791f360224233847109963e3493580108113036c08992750dea0c84055407980563e641e080031e06050c740807d005a37749d880791c51020e00181491e0501f603e8e2900560cfc7cc407d805a37740018f0300563e64007807d1da64e6490480eb25ba3e6c2338f8d07de4ed436f874d070a13ea03ec02d1bba021c0158f9900063c0c0a18e810832349c6918453253223e44358f890dce16941ea86db0166549426590472a3901e6043908d0151011e16382b2805b12e4001c02b1f32115c0158f991d0200ec06e92810dce1bb437f80031f36139c2768e291f2a014c06783c125060ff47c692591bba022409884c5022223e404181211da5000e74080dd25021b9c36d86f30dfe1bb436b803b00563e640168f950096011c0018089011e377471480cb00a612b40a88cf3048a0e5c0df81270576020c1e28f9c808f003c0238e2909c610247c68469249a3b4c13882bd0951012e0158f9908ce120c051404780563e64007939301663e341f093f6805b130c0158f991a4610641e084f127621e5c3c98e29214240e404780b326d604bc09883e121da0cbc42692d10bd254141078ddc8057011c03e802b09de3e54016898d02a500b60238f0300fa3a0406e804b1f120ea43be84670059011e02384ef1f2a01e403e8e8101220274051c8f91da50276015840c8123003c233869309c63b4c1fd846f1f1901f603e81431e0501f6084814d1bba01f40158397057a3b4c06f809105e61924924870281233de400780b4809700ac023804b1e060244122404b809607a2048c2bd1da6037c0258e8100563de42518113029a1bd46ee86d30d9e0a62025c04b00fb00ac122404b808e0af40254047872e00ae0a78e8100560c4c007804702923c0c5278a35142203740a282ab0fbe1df43b3951e808f011c025ced3094623e2023c07909de12947ca81491e064a040168047091e01447c6404782a2377401c802b00f2003c69486ed20c206fc1718f69061e047c31082f0805b01e400792810dce1b6c016402b8292) (ReplayFast.packedGroup 6 0x350467d8131035a1c4c38a86e90dbe4a0407c8ccf001605549ca8c928263070c68784411ab104be0238ca709f213dc27a84f3050a03141608cfb01fa1b9c37686cd0eaa06b40308376824f4a0466741238276044208bc2cb02230d4c6a04047822234ac63c8353008e3502088cc790561043e30c830f2279004e1758012820b132c1e684370901040e2d685af183d03fea3c81b481770f242d785970ece1dbc3cf87a707ba44dc10180d0804b170c0dd901900ce092c1c780bb004903ae3e492a92032019c193836b2839035e2448637274902ce06887b50cea0f341fc409f8d66031a00ec21b0c8610d4a3a801c80eb516404f8bbd013e2ebc03a8ba52922281203ac09f0b2e1f0434f86970986171c8af8789140a505c5cc80750612125a04fd495016614f404f80d71742524450040d781ae52444fc89fd0b5e442c3db90851375035e04f8b910b5e2e7488587b7210a29ea059c09f282e516426c89fa813f027c4fe88090555027e2e38349282e02cc31895270986027c5cb8b9305560c8c0028b2e813f035c155920b1756027c3ef40d786460c9407580d7150503ae5d58005166102cea0b80eb08ce2a1405940eba37203ac3eb908922be2e4a075c60b094603aa041c6130c160f4c04140f18d6e1f02075c4cb2311028e07880eb01462bb2078caed15d21654075860b087a2b9433e87df0fba1f5c3d2879f0f1e408441c8aef01fe2b8426c80f1036606c207fc60b08260e041c6839c81e318ec26c81b3030503ae5748ae5000a2b4c5768aeb01d62bbc26480ff15c603c42ca90a50c262b8428384db0c560f4424b40ff95d603ac5778ae9173e1fa48508ae522be2b7a07bc25700ad03d6191850a81e32bac57280eb15de04cc5778aed10a62b7a073c43d01cd03ae0758ae1282e2742075c9d115d2107c2d78ae5098e0f3407584dd04c20dfc57683f108261dac2ed842481d72ba45728ae3086e00145698aed0b2a0c8c94b40e78c3204ec20b40ad839a33ca046c0e701e2054a00bc5970846526c3db90a104aa16c41e580f7222a12f40f981f7087210ec00b4085a552198c046407d93ba27bc9c48a0080db190c119406ba166313c2628c3a80d30c7c0f8821080cf0464a3540598c261f4202bc25f001d0156305839480a70954007403da4d641d2001c003007901260018104806f000c16c402f800600da013c00307e50096001827c8047000c44a40218006223a00ec0031115001e2668687173e124a001c433000e000c00e807d00a600bc033805900ae00840358267015a003c4258257090a2164421805900a6219c6fb401d934e26ac0118021004a009c00e8c7112f2026c1928874803b067c00e84db106d00760cf89ab12c613944bc8043247a23ac60c8009826a0b42001c0070006002400e80491282044441b4049a2c2012426c84dd10350126000863900b2015c029822f0092015440d88331046171420885ab00fa20ac1e3880510261e0c2428789049a08d202ac05300aa137c0b4834900d9012611780eb02be0efa001c007003a0164029802f010a01240298059020603d4034841f000601f43e08804800701647fd8053005e019c035815f09ba0d24789800104ca000c884900880db01f44444049868e20da004c63d0676002200ec32d003a01246458239080d012619686310011007631c805900a601ac03680ff009219142ad801d1136225c29c802f200a403c1f38805282e222200ec06b0c7201b402486450ab6014c087801d005e0894034410f865e23aa024c10f01fe0cb408b8805114218c435285c51112472c2618639112e52b444680491121045e087832f065a18e424b88ef0c62472c35284c30b8a237440794ad11ca0124470401d8c72007429c8939022220ca00ec32d00ae014c00e411189be067a087c0ff021e220c03e88ea821f03fc19788a681ff0cb4033805700a601ac65540f580a600bc02c805517723bc2042cfe907ce3f8a034c053005e016402b8f5507ce3d6a003c0070d65002613d90fc800f001c34d869f001201a4042883700b2014c3d1800509c61044644880b10262014309842310e10216034800700121a7c26e85d70cba505c34b863900ce01540368085128224c449c89290b2a4bc4141823f09ea18bc21b88b3060a2372042c069000e130c004869f09ba175c32e82dd0d2e18e4033805900aa01b4042897912ea254c07a92f1050608fc1c188bb11ca3bb49d6844c810b18e402a80851332256c23b92f10c262312042c0550b6a02144b1841f25e222dc30993e910b902163228049870618bc2da83cd00922dd4a1280850f121e2c250876f0f4a1f841f887d32352107c0e387f90a9103d620f897880d3001c34b869f0cf2175c034806b05e2322c11940eb8046008409f40198f6a53ea004c0070d6618e44d0897f1082505c26e894712d615cc48e4007800e00240298059081e206a004c05300b2103c00389470d66213c494943911ba24c407f812925161e343c587430fc243bc19687da800f1acc02c8055003200242658007092a254a003c00712f100263598019105625e420f80eb000200241868fd312fe0c6447240eb80b23fe4029805507b61254724846f12a5006626386b300b2014c08880191c92001c02c8055021e258a00cc6b30222016402a849f092a258c02c805300aa127c24a896b0d66)) (q (ReplayFast.packedGroup 6 0x277a06dc03f001d03662dc82f881af16bc84240d580ea028a069cf61069e0d547af40cd81a23254a8540c5975e131c5cc40678d6e42ba012c02500ce40640fc81fd04fe2292058c595079a16bc263839d083e0344a1283f109e207441d2877e815f523c50340ad815a30342628c06815b132c2638c24811f068c529407b939e270c26989c080cb136c1e840618c5a10dc8cc87d70d06157c2b1918480bb18c41b6405b84be0192028c32b095e0042024c531283a14ba023c62104ba031201fc29b015d00ee18c924e804b0d0c012402f84e603aa015c6270ebd009e19b831a804717dc19c401f887a03ba008c0111dc6007c9d68e94803f113c230801f001e0d747d38d5d04ba091200fc45722963f6401380111dc6035400f846f20a63f3a00fc1431e1a004477184571fb2117c7e683a9009a149437c86fd26da1d84253864505c63e9c084810721d5004600f80111fb6357427684eb1fae3f641e0812111da186422380d7057e00ac7d3401f803e3f6400884eb1fb5007e01184871f9e014423e848908ce007c6ae845708a6115474a8fcd08ea08641c2875d0eb61ba438086bb01fa0d8c0df818d050a140c94a8f2e8047121c7e7839f004500ae090802f00b9007e00f803b00560f840088fdb09da13ac7eb8fd907824b449048152807700447ed803b09d63f6201dc3e100223f6c2438fcf07ca0fbc7eb83b51c71007e1f080110232007a015c011004f3f6c27584571fb1008e2298fcc803f4b2417340118022009c7ec914b00c200ec59182bd1e1a3f1c00f816325460f0a00fc11f1c720d547bc801f00463f347ee803f011e4dac36f802b008d00ee03d803b1e1a3e9c013914b1fb20184008942b1d2a054c951805b06ba3de41408fdd03a633ca01dc01102b24e0427283970f824862013c0112732009c1a6816302a64d2c3e084e4804f4e647868e39015a3f3c0138e950076037405882bd1f8e0d547bc80491fae0e849c986df0dd603ec14284b305823f740158f4c816304846ae88011f8e05949bb8455027502b60088d5d11e6186405686370c3204840088d5d048e142417740ad876e199c32c82c1057e0dac079408f844a011a02ec35d001d009e0088d5d08f63f1c15888008023119c241848f1f9e023c0088fd9074601448a583971f4e3a5401d8fd905023f74a6081d30efd00466ae8119061e1884008811f011e3a542418fd9091e3f3c1d180512296034c01381471fba3c3406e805d001e0744365405d823e034c0138fdd1d2a09240568f2e8023047c0478e9509063f642478fcf07460144233801102b205947868fc701ba0d548a58f79003e008c7e68fdd00ba33cc2a2877c802337ac2418d5d061e452c008811f011e3a5401d84831fb2123c7e783a3057a1d4c7e382c11c723d34043939506aa1b7c7bc802b00463f72047cd5d011e0464230830e811f122c6ae880108c204ec7e3407b82ca0bba030c3a309d63f3c7ed83fb0851011e1608f4c8017002c65e8047194e036c0308d4f00f6044c37a800b197a011c6758ca6808f011c22f8d4480f7119c03d80471a8a002c65e846d08de354c2588d4880f703346a78061808e114c6a24047808e353c27984f7011e0a1a023c047194e002c9d68cbc808f023c27b84f3008e35541d58376808f023c27b84f306ee01841d3839f1a96352409280231a1e01ec64986b9008d01ee09280231a1e0f140058cbd00f6076c0588cfa80f713e427a80d3190601ec67d821f086206aa03dc52700f619846ac408f8e8a1bc40058cbd011e4a64653408f8e9e023c0a18cce811f1bcc005924d1979011e1ae8d2a803f078c00f400b8016353c06c8cfb011e047c02381c7038635546878023019b13bc6a54047819a329c01d80471a8a023c06c8cfb009e002c6a784f909ea06b438880e303be0394687801f1a960eb4363401f8776035400f40e5811e0af41aa8d4081c713e427a80d919f606b43898709008e3514047811f0016353c2798ce70326038c1d683b11a96355401181e71a1e03941048c8281c713e427a80d919f606b40668711194e00ec02786c6819b011c6a2808f058a0ae463c82a2808f023c15e8d41023e036467d800b1a9e13e427b84f509e60ea40238ca701c604440e381c31aaa343c1bb87570e9e1c443ad81af044a324c0b783b91a920e2423584671aa6058c08d40478016353c1d4808f057a350406c8cfb09f213d402387570e8a1c4437881ad035e070c10a82251a1e324c0668ca5024d023e06c8cfb0016353c27c84f51a5607140d687130e02023c07c8d44811f34ac06c8cfb038a13e427a81ad0e261c2408b8ca70246339c062800b1a9e1c6c3c0808f0bbe3552091c4f909e60a340ca41179a56036467d81c518f204446a2845108c6048a088c4f909ea036467d81ad0e261c040058d4f01f313dc279828681b30b2c6a082c106a634aa047c4f509e6191c0e983b10a8d011e27b84f306ed002e63c800b08b2112415f813b022234aa005c047194e13e427a84f31a8a04bc04782c1001633ec09881ad0e261ba438080f906c6036496e8d48811f35142238047194e13e427a84f31a56023c09f85ed0be6045c67d82d3035a1c4c374870125020d8c6678d49090e065a09fc44718f2048a047cc79038a074c0e58cfb1aaa339c16482cf011d002e0978047194e13e427a82bd0582) (ReplayFast.packedGroup 6 0x1341ad8011001a02fc0e8817f1f8900366f381171e56072400640e986b6004414280d301da045c795810710b603a2076c0d306b6004408a80ed020e02fa08ac1c301d1041e35b86630cca3f141d88fc0817f0d6c05f40ed809e03a61608f4a817f0a1415380e91d19003601c8285220e1b1c39c800d0e1e3a340c882a71e5501a62d1801d00d207b42ee80bf0e39022e00e80108027004ca27808b0f3e292c4f085b129f6284a045c73f00262784525809901162812073c0e70d6d022e002938913e5004e04c8a050cee292c50987c10846516426183450cf220ec41f86b70c8a022c23384d90026052c51b803713e602d452283cb04d613d405d87310f121e5c88a84f10bb6178421d80ef0a7603b2077c77f0efa0b7c14a408b8f821adc04c8a051496284c211945909860d142cb883b107e28b40008a37086e0f2c8af87630f12422430c87670f220f64278836f0752022c5228085037650ac07784648117457c3c4879f079619dc2cb84f50b56041c1a5808b024a53ea083c6770b2e041a061c2e513e500de0618099143a04545108a1929ba1f5c81080c3144610b4145883911ce04a450f832d006d045650e81151441030e4fc8819102a288406189d5055a2872061c1391446030c2719458818704e45118679144200744fc80c3065a0cbc4ea82e528b227a450c84c30c2609ac03d86810e861f7c3eb9089238a0bd40a28a1d0b2a052c50d84f50b56237c504414b8f8206eca058084828b27e4061813914460cbc07889d4818704e451189f90cf20514510826b0c26030c4df414984d60b848b692810529051617289e8827327e4510804314310456309813881fb0074264813f00861fa492b40af8d0e02bc02089fd028a2762020c01d027e0102079c9d7017a289a064c7e30fe240da03dc78d0fc60452023c9bd00f6270402389cf0042025e00e82aa80f701ec4e48047139e00843fd801d0d061f7c3eb876f0f3e422404b89bf079a131c2d7841f097a526c06640979392011c4e785c509b2011c4e787ff0ff6516499c89b7055a26ea03dc5951391011e03d89bd008e270c85389bf019203cc4e3862b11a2543c4dd4047808e025c4df40479386132402340f380f647cc299854b13920a5c4e540c98b5a2722023c07b23ca011c2dd85b3136e43244e3404780f600747fe80471395025e00e809b138501ee4e189c1003a1a1c03d8060808f270c0218205137500864e194171536217c431801d156203f42ca85af083e1adc0108d3b014203243ef87d7093e0d541ae82590f3e40a41ce80990a660ec453e948720c229b4376921b25021132010c9c301fa1adca0b8a9b09961fd4550401d804203cc1918325062605340238a6b151e2a5454c862104ea182c3129333099240b400e8092808f03cc0a491b3064a03cc0a4814d00420c4c16e8047238e52348f0812902a2025c1f5814a82a30544264809e82a3422c86f878b0fc245743058acf2a7a298a0a5c5a1012e2acc305862509d2089c85b9251153618543d68aae808f19ec084801b008d05260798313217e052a010c14901e60c8c1928a6d14e2053453b841b051604a41898619004208da0a6c09901e5052e19183251371052613680f3895e0c9418c80f2828f428486c952d0195051618c85bb028223443eb8414828307d419a85bb0d1d04fe85090d9022904e600289e8826f16fc85786630c65026668a80990d6e473204cc33b013204c695f8205026102661b280990676097c01b833b0cf204d40a480d302031974187409986ca081400481010262198c19d863d05da00dc271827b05b604e409b80990292187a098c33b243e52a409a94c880f31adc03c40db8d6e036a08dcb8902362e3c5c68595028227dc5c2813f012604c48528b80827f046c5c7862d171a001459686130b5a1654269813e82832e3408d8b8f171618943058b850992141a09fc8c3265d046e4fb811b1709015621b80cb0f0e1de402a925504460e3208dc13f171a2e2c3058b89282e2e0408d84770125046e5c6860b2922046c051413f971200145c6864511a6235c59692ab0fbe1f5c3f0876f0f3e422435f80b11702505c4fb4097812e2d8c19490bf1471025e04b828502771acc0284097812e002451c409798aa0c8c6278ab704ae314c35b809701ee31240fd90c1017904ce0c7832303e24bf41a882928263136c221412f964a2c4c308859b10e5049e6268bf91872306c2b98c66824b0744883412389de3efa090d2f9211d047e0028050823753743ef879f0ede1654263841f2656408c2f2881081eb184c19980f4822f045c08d8dd3040e371208dc20d04163c7208bcf2b1ed608246f341118d66016a03cc25f00f103ee0f88317066205c447385e901f5036e12f80da820f095c0f8801881fb1f0404440fba0764992066c41f07ea0fc406693d281f30d54a2040d381a60d641a9835d1ed503ce0028a82815f04cc05740eb8d6218eca5d40e5863240e486c80a70bba1a0200cc5ab27be0062071c071001d022612f823d001d014e12f8052810718bc1b84003949e02240418c370112294452785950cfa1f5c81087df0f3e08b451585ad21e254f424d8a4313be0cb40014089800a022206ec3250679022635b8a4f0b2a022406e841f143e17143e091ff13be0bfc50140dd949e022495587df0f3e1adc2ca949b0f82))) (q (q (ReplayFast.packedGroup 6 0x8c09480470fae40a417d8b13007628cca40815902d900ee0178c4f00d60472011c02f003a011c51987df0e521f7401d863d184a505c1a38c0d015a02645d58045087e008c62285bf283e012458981a70b7a07d4197823d045101165d59417181a0d1c3eb90290fba1e3c3ef876f0ece00bc11c8b5d0c264e248138b1318321f0430c8be5081610a42d083c90f8e46241ec8c45093e0dbc95484650cc6053c05c403b805e007462786b300d6011c3eb9021205200ec0228baa808f00bc9058be4808b485c044403d807a084a01fc01d005f00bc525403381ce4542017c02f068e00bc1a18110805f015c5258047183200fc5de8033189a00bc23386b7008a52b47f68d6518ea136c909811918361fac3f48ee501b21cbc81c80df02260b9437a8b770dd2183c0a440579496011c01f8bbd005e1adc18a804516ee359417240479496011c01784ab087a00bc26e81191f3d011e01f8bbd006600bc63a86b306623fb452584ab09b610a41df4045807e2ef40178331065e31d4a488b24807f292c03b802e8067313401984c7183500ce01f950318e900be019802f007e31d2017cc4d008a2ef4017812918720cc4a748aca808b292c09a802e806700bc0948c39183600cc63a84d704763132019c099183600bc0948c39177a292c62684d1079a4cec3c487870f1a1e2c3c787430fde00cc63a863d068e01145bb826b062a4e2481382fd164a30640f593f10b8e51641808159010a319a022c347005e30e411c802318ce1c640c28066806718b42dc83310d2900be626804518ea292c1a39417005e42bc093402f808a31d4525941718360d1c61c84c5086e19e435b8057008e4bc483d802f0216069c0198c66808f1adc023804518ea505c60d8347024e0e2c21481bb026e0cac05c40578d6e011463a8a4b282e306c5928047177a015c5bb93890e821e2ca128c3880af011463a941718362c942de8047177a07d41978347187210dc83d81a714ca08a439390a10195011e022809918e901165258c4d0d0e015c5de8c390c5a133402386910fd61de4359804507c210dc02e8215068603047878e3d025604b405b80510dbe0ba437b8373021a438202bd2170221011661c862d1836135c02385b90d2a017c592804500ae1fb43b7838b07e1017e10a805d8d0e0442023c6870662011a02bc3c917f1011661c837f07064064633403fa82e292a019c3830b6a0252018c687003a00b2007c3cb079a2f4a000c63106ea015c00080870c620dd401f40018c620dd402e80530c620dd435285c5010e0174018800f23d200042d491cb098600cc0228fe300be2dd4112886080bf306c00e82ab179901161c18c1b1696007404c807b172e1d0c9c340338c620dd40444031a15e4dd41cd839900660204956803100bd003e31886a50b0a003c860863106ea42bc33c8051046609cc21782eb20f6112c022819b2a55003e0438360800342bc043808300020174318837504be003c1278ac2810747a404c805080bb021c04180010c621a942d491cb09860dd4857805d0146024405a80d3072202c2069c41f163e2b5c18e839104ed02d6048863106ea021c04180012396130c85786210cd214cc05880f714c102c620f830b08021f4a048c63106ea017405180870106000435285c5215e2bfc04891e915a902463178b0304d6401c309837d15f501760438083000218c435285c50b5216148e584c306ea42bc048841f16062bec57f859500ba02c43db83930b9d02c605a8b028123021c04180010c621a942e285a90b0a472c2618375215e02442ca80b115f62bfc02e85cd0f6e02d686c813f25560c4c82e8ad480bb14cc29a805d15f902c61c88595073a1ee43db9079028e06e2048cb1f16062c5c1e683910615020e31886a50b8a0dd48578b1d16022c4c0978b1b0106077430b91f8810f472c26e8687005a18c435285c5239613740988087012228042d484c30b2a00dc4fe83cd083e051c3b5804b024102468e584dd0c621a942e284c306ea1a1c048802d006e277451988211391024604891cb09ba18c41ba8687005a209441482ad13b10246322863106ea472c26186a50b8a137409880910d0e00b401b80b5027a165409f868304de1dac3c987b70fae200c84480b081234bc4043d1cb09ba19e40874047808e485c5de407f803a4882027c423083e2f42014c0291499013687c80a306662f0a023cc7506662c9201cc091062a046a016c01314a5004602389cc801b00341aa834f0022034c01c8d13057200b4332831101f213ac7bf810102b2113c0a94039809e00341a783551ba23b2401c834f00220d54069804d1ee61994259807f20d603ac7bb81df03b211fc8a38f4126163dba026c34f00220d5406980871dfa05fc7bb83b10099021e1aa834f02864eb473a404d809a00e41aa834f010e4de48308f1b038e07547a040878df24932027c0d305d600b6006834f01d10036016835b0022034c00689511f810036069800d005a0d6c0278de70072004407686450cc63f140e883b1010e095c08b85490a064cda043c1d1007253ac36a83b106b6441c93084ef09d6021c7858fbf1f861d4c719404f809e01347a582c11db903b6016835b01d31adc008402d9ed6003401690bf095d00b600e802d13e5003600682eb01a5003600680bf8d6e003a006c0d306b600440748edd020e) (ReplayFast.packedGroup 6 0x2f4c5fb85b517d6003c26384ab211e12f41bf81290e960fda01ac02b0fbe1ca4019800d123e2bdc161800680570034019801d03de1a0a00fc003001a00cc5ff860b003a00ac1978035012602ac5a38a99003e100a01ac033001a00d45fb806517a600ac5f5800d003a00cc1978bff0c1607bc2b8403580560cbc006803317fe182c00e85b717d601fc07287d70e4e40a40538a99019e00f2015c00d00662bdc006803317d600340198bff006a024c251860b123e248c00e8105098a2f4c09f83270f261f2c5fb802b09e100d6006803317fe182c012953117ee2f4c5f582431531003600380030132046c2ca801d282e00d4006949101262f1c21b84c5264601ec3ee87230e661d0c3e086b7006e001459d40378ce2184c135945d17964f6c5e48133151500d62ca801d006a176c3098005252e2cfa01ad4dd0fbe1e7c2ca807101a100ce0038033000600d4833825e806b1a1c35980e28067046c1988035023600cc00e80c90e86493c46587e8806b130c01b8093023600cc26484cf00762f8c2d98035151d00ee1e88bc6806f133408d80330c5a1a443f4821d00862a3a019c68702221a1c359802f0006419c02840018d361a84000401f8212007a018c41f0b5e1dbc3cf9194805b03c403c401b80a2484407b401397262bec495892f0559003608d88fd12020ab45784003800e004c017800d0132000c4fa92ab0fba1e3c309801b14a21adc016401b801a186411b8099003500b6a219471148e02f40634003801a026433d80130b2a00bc00e85ad000609ec24680312ac21f443eb89eb204212ec00980f5005900c60098003001a19ec13d848d005e007430988db13d500b68788ae701e5000e009801d0b2a16b40018ffd001a062419982970a7213240cc400d80261654017800d003a27943098031140e16b43e8802d13f500c6006803101aa046a018c013005e00344f292ab0fbe1e7c2d8825529f6046a016c00d0026007450389fd0992026c07e80af219200da008c8432a290036008802f001a00a6179813a803f07c400e824f00d2061c00f400d801a001a00fc7e30d821f5c81482f706be09a41c3400d85e6003400ac00506550036009801d2466095c3ef81f10e420bcc08f86b7287e029402586310c3219e4046801501521a7c00640158026007491985a304ae1f7c3cf80d1006e07c439082a9030e1adc8f3943f0c62097c2aa81e5068a0054042801f1fa209048bf82ed287638da00fc013003a048c277835301ba3b7c2d593ad089a27b2009c02d003e293c3128013006600a4843832d006252dc4f080bd148a47844e689f305c21ddc01d4031805a007c5278625006600a48438331140900a60098029140a19ec061803f13c200b400f8031149d00fe020803f13e501060149411140900fe4e68029140a02f452287ed0f42004c00f8a4f267e00eea878a3e8067004c01685bb0b7216cc4f0803721922912009c02d002616b40034013945a284c016801f149e1894009808f0d1a1fa4850915f146d00c63ea89cc803f001c00f802d1426273407082051409007e5098619139a28b451b802d01f60f2c0ff8a05230a0cb419982370b66007c4f081bb148900a63f49039005227cc017c005000d00a60168a490021002603b8099005e00a4004402f81322cac0148099022100a69f08099003a001c2ca85ad0d6603dc52a805914b5008e5948b17161a01bc57a4021842a014a004c00904be299c05f40078042001c011802789ba1fd45ca40238042001c011802700ee1ab40284027804210f414280230d5a001c2338119045601b2011c02100460bac359913c8047001c01080770275001e0108007098600a40c0867900664eea003c02f000e008421e803f00f61d0c011832d0082293419d8239068a01f2011c02f000e04fc3f48023006e026c526863b0ed601ec3a1843d047227bc30991c10fbe1d9c04c8a01271227741ba86b7029629042da8243141e44dc2d088468047001c01793bb149a010c878953d140229043d789dc8043001c0178023145213140108a01004e2934030831f1391009e0118a29005e001c01882ab141d00860118a29005e001c262809900422932011c0270132008a013c023282e02b40138023000e505c056802f007625844ae8c0717420074067807b0e66024c2d0920b203a4a5c3ef849f086a176c21d87672632547c1b780ef23862d5201dc0070046505c017801d05562f340178007003a2a4c6b54027a82e009c01d84a3000e00bc8ac8629086e182c00e8105090204fc49f893b0ac61f2c1f680a08077191435b87c101b5009e003802f174201545cb4023800e01ac01780231876010c0208ba1066604d41bd4023800e00bc04b800700d600bc5fd8021803a0182003c007005e190c00e8023175628cc0108c4f068e1fd426e94ba804700bc321843d040a543c03b82a118321adc6208b5d25fe311405e80888043011c3eb902102822c4c0129531188a534c6064007984a00bc00e80470fba1f5c3bc878f204201145ae9027183218640108bab046e10d404c8c4f00d618b400394b7004e2c4a010c023005e0074094804516ba184c135803b037a0082022c02f003a008c09480470fae40a4612804518321adc0248bab05f600ec3e08b12809300bc00e80470fba1e3c305952311710116175804523662eaa022c02f003a)) (q (ReplayFast.packedGroup 5 0x2c00b800c800b505c00586b300b6505c0044001800a0004004c6b320ce047a002c00b0002040c007800516562c0c56e80090026228c18a826b009a2c5ca9b84d501b21fb43f4876f0f3e40e417b85650199003e000821500160442000c00b01320002005c005001e002c008801320ce002c09d40138012028a008c6b30041003e002802900170034a0b84290846001404c801d0016458435b86312926003c12b832b04be3dc2007c00b22c21adc31894930846165400e86830fbe1e7ca4d9417001e110c95e400f8016458435b86312926108c2ca801d0d061f7c3cf949b0ede1d9ca0b80990022110c007400b8846165400e86830fbe1e7ca4d876f0ece0014a0b84c309ba028400586b7005a006c24884a300222be4ab68c048017108c00e85950d06130c05084dd0fbe1e7ca4d87210ece505c2148005013219c4009808b00161a7c05d8fbf0172003c1aa866329f606d47b8856d0ad616ac1d881e307ba50ec71a92a9080a018c5a4818b0551004e04c8014802330bc421809c801f108c2ca801d0d061f7c3cf949b00260aac57c40018006003400f9417009e10a40138019002e130c31e8597001e00440118b17005e000401580310f11003e006801f282e013c2148019001e005c2618597004900be586915f162d00ae5868573163d009619780248023003400f9417009e10a40138019002e130c03a8011001a165ca8585332552505c02780d7156a2aa42b98ac4802308542cb87b70f6a42843b286bd00e602741bf9019005630cc61483cf002100ae8af87c7188d009ea0b859718122e64607915f0f121e343cf8743293600145818b4f004e15b42d583df182a0d5407f4027a82e421454f4019868e505c80b94590e3216a40138c1517322c0c0fa86770b2e005c1ab8018804f1c640138ba5092e15cc5d7402787921c642cb8027161a30cc27a8844804f1c642658d811fca009c58f8573162d009e33b83c90b2e07d410085750ee20272012c8451b0e358434f8d80801f505c00780d4803f009c001401787920f2c607400f91ea23c45d780c5002d0036019800d1802001c04c8003282e2f445f480050072046c007824d152e0cac16a81f1001602ca007c00d0066300400380990006505c00280390852013c19580711ee10036001800d0066003c08d9067013d003e00f800d00660bcc00e800f04622bdc5f584c50056039403d87d70e4e1d0c84480a70f06509454c861b0bba15aca898212801f000c00f800d00662fac21b802b0fae42243c185630ade003c1938bf70c5e0c140178b46803f00340198003003e024c31a802b0fbe1f5c3b79089023200d4a988343004a) (ReplayFast.packedGroup 0 0x1c00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27626 : (runProg 6 (evenMask 217) (s27626,get4 s27626 0) p27626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27626 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4054 u15 15),Z7830,(R u1 Z4 1)⟩,⟨(R u117 Z1069 117),(R (R Z4975 u15 15) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,(R (R Z5707 u102 102) u126 126),Z2013,Z2013⟩,⟨(R u121 Z2942 121),Z6891,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4198,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),(R Z5110 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,Z5986,Z2221,Z2221⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7117 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4471 u102 102),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1475,(R Z5264 u120 120),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,Z7338,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R Z4646 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z5521 u102 102),Z1771,Z1771⟩,⟨(R u117 Z2742 117),Z6661,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3732,Z7658,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4087 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R (R Z5010 u15 15) u126 126),Z1137,Z1137⟩,⟨(R u48 Z2041 48),(R Z5790 u109 109),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6965,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4244,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1319,(R (R Z5157 u86 86) u109 109),Z1319,Z1319⟩,⟨(R u48 Z2247 48),Z6118,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3257,(R Z7157 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z581 68),(R Z4510 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1511 32),Z5306,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2639,Z6486,Z2639,Z2639⟩,⟨Z3531,Z7510,Z3531,Z3531⟩⟩,⟨⟨Z914,(R Z4704 u126 126),Z914,Z914⟩,⟨(R u4 Z1825 4),(R Z5555 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R Z6730 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3780,Z7691,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4116 u15 15) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1176,(R (R Z5047 u15 15) u120 120),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5824 u109 109) u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7015 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z327,Z4292,Z327,Z327⟩,⟨(R u91 Z1375 91),(R Z5182 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2321,Z6206,Z2321,Z2321⟩,⟨Z3339,Z7209,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z684 78),(R Z4540 u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1595,(R (R Z5359 u102 102) u120 120),Z1595,Z1595⟩,⟨Z2678,Z6533,Z2678,Z2678⟩,⟨Z3595,Z7568,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4912 u15 15) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R Z5584 u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2844 117),(R Z6778 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3833,Z7736,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4158 u86 86) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5068 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5861,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3095,Z7066,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z401 1),Z4388,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1407 32),Z5224,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6350,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3386,Z7255,Z3386,Z3386⟩⟩,⟨⟨Z748,(R Z4607 u120 120),Z748,Z748⟩,⟨Z1659,(R (R Z5395 u109 109) u126 126),Z1659,Z1659⟩,⟨(R u53 Z2722 53),Z6577,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,Z7634,Z3651,Z3651⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4935 u15 15) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,(R Z5679 u102 102),Z1977,Z1977⟩,⟨(R u57 Z2921 57),Z6833,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3878,Z7776,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4058 u15 15),(R Z7836 u64 64),(R u1 Z11 1)⟩,⟨Z1088,(R (R Z4991 u15 15) u102 102),Z1088,Z1088⟩,⟨Z2021,(R Z5723 u126 126),Z2021,Z2021⟩,⟨Z2946,Z6904,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z180 1),Z4212,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1299,(R Z5114 u86 86),Z1299,Z1299⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨Z3229,Z7126,Z3229,Z3229⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4480 u102 102),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1495,Z5280,Z1495,Z1495⟩,⟨Z2585,(R Z6446 u64 64),Z2585,Z2585⟩,⟨Z3489,(R Z7352 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z869,(R Z4678 u120 120),Z869,Z869⟩,⟨Z1789,(R (R Z5528 u102 102) u120 120),Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R Z6670 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3738,(R Z7666 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4091 u15 15) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,(R (R Z5025 u15 15) u120 120),Z1151,Z1151⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z5794 u109 109) u126 126),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z3002 57),(R Z6981 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),Z4250,(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1331,(R (R Z5163 u86 86) u126 126),Z1331,Z1331⟩,⟨(R u106 Z2270 106),Z6130,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3261,(R Z7162 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z599,Z4520,Z599,Z599⟩,⟨(R u78 Z1532 78),(R Z5310 u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2658,(R Z6492 u64 64),Z2658,Z2658⟩,⟨Z3540,Z7520,Z3540,Z3540⟩⟩,⟨⟨(R Z938 u27 27),(R Z4718 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1833 4),(R Z5561 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,Z6740,Z2806,Z2806⟩,⟨Z3800,Z7699,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z88,(R Z4123 u86 86),Z88,Z88⟩,⟨Z1180,(R (R Z5051 u15 15) u120 120),Z1180,Z1180⟩,⟨(R u106 Z2164 106),(R Z5831 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3073 u64 64),Z7028,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z332,Z4301,Z332,Z332⟩,⟨(R u91 Z1381 91),(R (R Z5187 u86 86) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2404 48),(R Z6230 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3353,Z7228,Z3353,Z3353⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4549,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1599,Z5368,Z1599,Z1599⟩,⟨Z2692,Z6541,Z2692,Z2692⟩,⟨Z3615,(R Z7587 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z5657 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2848 117),Z6800,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3858,Z7742,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4166 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,(R Z5074 u86 86),Z1235,Z1235⟩,⟨Z2191,(R Z5865 u120 120),Z2191,Z2191⟩,⟨Z3099,Z7087,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z422 65),(R Z4406 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1423 91),(R Z5231 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u48 Z2459 48),Z6362,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3413,Z7270,Z3413,Z3413⟩⟩,⟨⟨(R Z752 u80 80),(R Z4614 u126 126),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1698 65),Z5405,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2727 53),Z6606,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3680,(R Z7642 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z1018,(R Z4941 u15 15),Z1018,Z1018⟩,⟨Z1986,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1986,Z1986⟩,⟨(R u57 Z2928 57),Z6842,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3882,(R Z7786 u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4074 u15 15) u102 102),(R Z7847 u64 64),(R u1 Z15 1)⟩,⟨Z1098,(R (R Z4999 u15 15) u102 102),Z1098,Z1098⟩,⟨Z2026,(R Z5731 u109 109),Z2026,Z2026⟩,⟨(R u57 Z2951 57),Z6910,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4224 u109 109),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1308,(R (R Z5132 u86 86) u102 102),Z1308,Z1308⟩,⟨Z2235,(R Z6028 u64 64),Z2235,Z2235⟩,⟨(R Z3234 u64 64),Z7131,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),(R Z4494 u102 102),(R (R (R Z518 u12 12) u15 15) u27 27),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨Z1499,(R Z5287 u109 109),Z1499,Z1499⟩,⟨Z2602,Z6454,Z2602,Z2602⟩,⟨Z3498,(R Z7376 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z885,Z4690,Z885,Z885⟩,⟨Z1808,Z5533,Z1808,Z1808⟩,⟨Z2753,(R Z6686 u64 64),Z2753,Z2753⟩,⟨Z3758,Z7675,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4103 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1157,(R (R Z5031 u15 15) u109 109),Z1157,Z1157⟩,⟨(R (R Z2081 u112 112) u120 120),Z5808,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z3026 121),(R Z6991 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z4270,(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1338,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1338,Z1338⟩,⟨Z2278,Z6146,Z2278,Z2278⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7171 u64 64),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4524 u109 109),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R Z5332 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2665,Z6502,Z2665,Z2665⟩,⟨Z3568,Z7533,Z3568,Z3568⟩⟩,⟨⟨(R u91 Z948 91),Z4727,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1838 4),(R Z5565 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z6746,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3808,Z7710,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4141 u86 86) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,(R Z5055 u15 15),Z1186,Z1186⟩,⟨(R u106 Z2171 106),(R (R Z5835 u109 109) u126 126),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3083,(R Z7036 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z372 68),Z4310,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1388 91),(R (R Z5192 u86 86) u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2412,Z6254,Z2412,Z2412⟩,⟨Z3372,Z7236,Z3372,Z3372⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4590 u109 109),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1611 32),(R Z5382 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2707,Z6550,Z2707,Z2707⟩,⟨Z3633,Z7599,Z3633,Z3633⟩⟩,⟨⟨(R u4 Z989 4),(R Z4923 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R (R Z5661 u102 102) u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2883 u64 64),Z6819,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3862,Z7754,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4170 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1254 57),(R (R Z5084 u86 86) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,(R (R Z5869 u120 120) u126 126),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7096,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4413 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1446 u96 96),(R Z5247 u102 102),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6382,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3420,(R Z7277 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z756 u80 80),(R Z4626 u109 109),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1718,(R Z5410 u126 126),Z1718,Z1718⟩,⟨(R u53 Z2732 53),(R Z6626 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3686,Z7646,Z3686,Z3686⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4949 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1998,(R Z5697 u102 102),Z1998,Z1998⟩,⟨(R u121 Z2933 121),(R Z6862 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3886,(R Z7802 u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4079 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1131,(R (R Z5004 u15 15) u109 109),Z1131,Z1131⟩,⟨Z2030,(R Z5747 u120 120),Z2030,Z2030⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6931 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4238 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1314,(R (R Z5137 u86 86) u102 102),Z1314,Z1314⟩,⟨Z2239,Z6077,Z2239,Z2239⟩,⟨Z3244,(R Z7144 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4505 u102 102) u126 126),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u32 Z1504 32),(R Z5291 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2613,Z6466,Z2613,Z2613⟩,⟨Z3505,Z7501,Z3505,Z3505⟩⟩,⟨⟨Z899,(R Z4696 u120 120),Z899,Z899⟩,⟨Z1816,(R Z5540 u126 126),Z1816,Z1816⟩,⟨(R u53 Z2757 53),(R Z6710 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3762,(R Z7681 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4110 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1163,(R (R Z5035 u15 15) u109 109),Z1163,Z1163⟩,⟨(R u57 Z2100 57),(R (R Z5812 u120 120) u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3036 121),(R Z7000 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z317,(R Z4282 u109 109),Z317,Z317⟩,⟨(R u91 Z1370 91),(R Z5178 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2316 u46 46),(R Z6166 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3321,(R Z7187 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z633 78),Z4536,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1591 91),Z5339,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2671,Z6514,Z2671,Z2671⟩,⟨Z3589,(R Z7556 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4905 u15 15) u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1854 68),Z5580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),Z6753,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3828,(R Z7722 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4148 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1200 32),(R Z5062 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2176 106),Z5856,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3088,Z7045,Z3088,Z3088⟩⟩,⟨⟨Z387,(R Z4376 u102 102),Z387,Z387⟩,⟨(R u91 Z1392 91),(R Z5204 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2444,Z6274,Z2444,Z2444⟩,⟨Z3378,Z7246,Z3378,Z3378⟩⟩,⟨⟨Z744,Z4602,Z744,Z744⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5388 u126 126),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2716,(R Z6565 u64 64),Z2716,Z2716⟩,⟨Z3641,Z7621,Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4929 u15 15) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),(R Z5675 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2916 57),Z6824,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3874,(R Z7762 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4182 u86 86) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),(R (R Z5103 u86 86) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z5914,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7110,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z4418,(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1470,Z5259,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6402,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,(R Z7291 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4636 u109 109) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u42 42),(R Z5414 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2738 117),Z6642,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,(R Z7651 u64 64),Z3719,Z3719⟩⟩,⟨⟨(R u117 Z1062 117),(R Z4968 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2007,(R (R (R Z5703 u102 102) u120 120) u126 126),Z2007,Z2007⟩,⟨(R u121 Z2938 121),(R Z6877 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z3958 u120 120),Z7820,(R Z3958 u120 120),(R Z3958 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4055 u15 15),(R Z7831 u64 64),(R u1 Z8 1)⟩,⟨Z1079,(R Z4976 u15 15),Z1079,Z1079⟩,⟨Z2014,(R Z5717 u109 109),Z2014,Z2014⟩,⟨(R u121 Z2943 121),Z6898,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4200,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),(R (R Z5111 u86 86) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z5989,Z2222,Z2222⟩,⟨(R (R Z3182 u46 46) u64 64),Z7118,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4477 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1476,(R Z5266 u126 126),Z1476,Z1476⟩,⟨Z2560,Z6425,Z2560,Z2560⟩,⟨Z3445,(R Z7342 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R Z4648 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R Z5523 u102 102),Z1782,Z1782⟩,⟨(R u117 Z2744 117),Z6662,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3733,(R Z7659 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4088 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,(R Z5011 u15 15),Z1143,Z1143⟩,⟨(R u48 Z2044 48),(R Z5791 u109 109),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,Z6968,Z2999,Z2999⟩⟩,⟨⟨Z225,(R Z4245 u126 126),Z225,Z225⟩,⟨Z1325,(R Z5159 u86 86),Z1325,Z1325⟩,⟨(R u48 Z2248 48),Z6122,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3258,Z7158,Z3258,Z3258⟩⟩,⟨⟨(R u68 Z586 68),(R Z4511 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1513 32),(R Z5307 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2647,(R Z6489 u64 64),Z2647,Z2647⟩,⟨Z3534,(R Z7511 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z915 u86 86),Z4706,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1827 4),Z5556,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),Z6731,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3787,Z7692,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4118 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1177,(R Z5048 u15 15),Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R Z5827 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7021 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z328,Z4294,Z328,Z328⟩,⟨(R u91 Z1376 91),(R (R Z5183 u86 86) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2401,Z6210,Z2401,Z2401⟩,⟨Z3341,Z7213,Z3341,Z3341⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4542,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u91 Z1596 91),(R Z5360 u102 102),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2680,Z6534,Z2680,Z2680⟩,⟨Z3596,Z7576,Z3596,Z3596⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z5586 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),Z6795,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3835,Z7738,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R Z4159 u86 86) u109 109),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5070 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2182 106),(R Z5862 u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3096,(R Z7067 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z415 65),(R Z4390 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1412 32),Z5226,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6354,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3388,(R Z7256 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z749,(R Z4608 u120 120),Z749,Z749⟩,⟨(R u1 Z1663 1),(R Z5396 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),(R Z6598 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,Z7635,Z3671,Z3671⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4936 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1981,(R (R Z5682 u102 102) u109 109),Z1981,Z1981⟩,⟨(R u57 Z2922 57),Z6837,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3879,(R Z7781 u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4060 u15 15),Z7840,(R u1 Z12 1)⟩,⟨Z1090,(R (R Z4993 u15 15) u102 102),Z1090,Z1090⟩,⟨Z2022,Z5724,Z2022,Z2022⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4218,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1300,(R (R Z5127 u86 86) u102 102),Z1300,Z1300⟩,⟨Z2228,Z6010,Z2228,Z2228⟩,⟨Z3231,(R Z7127 u64 64),Z3231,Z3231⟩⟩,⟨⟨Z493,(R Z4490 u102 102),Z493,Z493⟩,⟨Z1496,(R Z5281 u120 120),Z1496,Z1496⟩,⟨Z2598,(R Z6448 u64 64),Z2598,Z2598⟩,⟨Z3491,Z7353,Z3491,Z3491⟩⟩,⟨⟨Z875,Z4682,Z875,Z875⟩,⟨Z1802,(R Z5529 u102 102),Z1802,Z1802⟩,⟨(R u117 Z2749 117),(R Z6672 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3739,Z7667,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4092 u15 15) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1153,(R Z5026 u15 15),Z1153,Z1153⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5795 u109 109),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z3010 57),Z6984,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),Z4258,(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨Z1335,(R Z5164 u86 86),Z1335,Z1335⟩,⟨(R u106 Z2271 106),Z6138,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩,⟨⟨Z618,(R Z4521 u109 109),Z618,Z618⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5312 u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2659,Z6493,Z2659,Z2659⟩,⟨Z3550,Z7522,Z3550,Z3550⟩⟩,⟨⟨Z940,(R Z4720 u120 120),Z940,Z940⟩,⟨(R u4 Z1834 4),(R (R Z5562 u109 109) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),Z6741,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3801,Z7700,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4124 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1181,(R (R (R Z5052 u15 15) u120 120) u126 126),Z1181,Z1181⟩,⟨(R u106 Z2166 106),(R (R Z5832 u109 109) u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3074 u64 64),(R Z7030 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4302,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1384 91),(R (R (R Z5188 u86 86) u120 120) u126 126),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2406 48),(R Z6232 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3355,Z7229,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z695 78),Z4550,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1607 32),(R Z5369 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2694,Z6545,Z2694,Z2694⟩,⟨Z3619,Z7588,Z3619,Z3619⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4918 u15 15) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z5658 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2878,(R Z6805 u64 64),Z2878,Z2878⟩,⟨Z3859,Z7746,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4167 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),(R (R Z5076 u86 86) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z5866 u126 126),Z2194,Z2194⟩,⟨Z3100,Z7089,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z424 65),(R Z4408 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1424 91),Z5232,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6370,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3415,(R Z7271 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z753 u80 80),(R Z4616 u126 126),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5406 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z6610,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3682,Z7643,Z3682,Z3682⟩⟩,⟨⟨Z1023,(R Z4943 u15 15),Z1023,Z1023⟩,⟨Z1990,(R (R Z5686 u102 102) u109 109),Z1990,Z1990⟩,⟨(R u57 Z2929 57),(R Z6847 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3883,(R Z7790 u64 64),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4076 u15 15) u102 102),(R Z7852 u64 64),(R u1 Z16 1)⟩,⟨Z1100,(R (R (R Z5000 u15 15) u102 102) u126 126),Z1100,Z1100⟩,⟨Z2027,(R Z5743 u120 120),Z2027,Z2027⟩,⟨(R u57 Z2953 57),Z6911,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4230,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1310,(R (R (R Z5134 u86 86) u102 102) u120 120),Z1310,Z1310⟩,⟨Z2236,Z6061,Z2236,Z2236⟩,⟨(R Z3235 u64 64),Z7135,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4498 u102 102) u120 120),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1500,(R (R Z5288 u109 109) u120 120),Z1500,Z1500⟩,⟨Z2607,Z6456,Z2607,Z2607⟩,⟨Z3500,(R Z7387 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z887,Z4692,Z887,Z887⟩,⟨Z1813,(R Z5534 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2754 53),Z6702,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3759,Z7676,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4104 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1158,Z1158⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z5809 u126 126),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z3027 121),Z6992,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z4272,(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1339,(R (R Z5169 u86 86) u109 109),Z1339,Z1339⟩,⟨(R u106 Z2282 106),Z6150,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R Z7172 u64 64),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z627 78),Z4530,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1562 32),Z5334,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2666,Z6509,Z2666,Z2666⟩,⟨Z3570,Z7540,Z3570,Z3570⟩⟩,⟨⟨(R u91 Z952 91),(R Z4730 u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1848 68),(R Z5577 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z6747 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3823,(R Z7717 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4142 u86 86) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1187 32),(R (R Z5056 u15 15) u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5836 u109 109),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3084,Z7039,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z373 68),(R Z4373 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1389 91),Z5194,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2413,Z6262,Z2413,Z2413⟩,⟨Z3373,(R Z7237 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4592 u109 109),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5385,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R Z2713 u120 120),Z6557,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3635,(R Z7604 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4925 u15 15) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1928,(R Z5662 u102 102),Z1928,Z1928⟩,⟨(R Z2884 u64 64),Z6820,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3866,Z7756,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4174 u86 86) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5085 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2210,(R Z5870 u120 120),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7107,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5249 u102 102),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z7280,Z3422,Z3422⟩⟩,⟨⟨Z757,(R Z4630 u109 109),Z757,Z757⟩,⟨Z1724,Z5411,Z1724,Z1724⟩,⟨(R u53 Z2735 53),(R Z6628 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3690,Z7647,Z3690,Z3690⟩⟩,⟨⟨(R u53 Z1036 53),(R (R Z4950 u15 15) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2000,(R Z5699 u102 102),Z2000,Z2000⟩,⟨(R u121 Z2934 121),(R Z6868 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z3899 u15 15),(R Z7807 u64 64),(R Z3899 u15 15),(R Z3899 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,(R Z5007 u15 15),Z1132,Z1132⟩,⟨(R u48 Z2032 48),(R (R Z5748 u120 120) u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2976 121),Z6948,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4240 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1315,(R (R Z5140 u86 86) u109 109),Z1315,Z1315⟩,⟨Z2240,(R Z6098 u64 64),Z2240,Z2240⟩,⟨Z3245,Z7147,Z3245,Z3245⟩⟩,⟨⟨Z541,(R (R Z4506 u102 102) u126 126),Z541,Z541⟩,⟨Z1505,(R Z5299 u120 120),Z1505,Z1505⟩,⟨Z2623,Z6469,Z2623,Z2623⟩,⟨Z3506,Z7502,Z3506,Z3506⟩⟩,⟨⟨Z905,Z4698,Z905,Z905⟩,⟨Z1817,Z5541,Z1817,Z1817⟩,⟨(R u53 Z2758 53),(R Z6712 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3763,(R Z7686 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4113 u15 15) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1164,(R Z5042 u15 15),Z1164,Z1164⟩,⟨(R u57 Z2102 57),(R Z5813 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3037 121),Z7003,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z321,(R Z4284 u109 109),Z321,Z321⟩,⟨(R u91 Z1372 91),(R (R Z5179 u86 86) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2318 u46 46),(R Z6168 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3323,Z7204,Z3323,Z3323⟩⟩,⟨⟨Z637,(R Z4537 u120 120),Z637,Z637⟩,⟨(R u91 Z1592 91),(R Z5352 u102 102),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2672,Z6526,Z2672,Z2672⟩,⟨Z3591,(R Z7560 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4907 u15 15) u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1857 68),(R Z5581 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),Z6756,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3829,(R Z7731 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4154 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1205 u8 8),(R Z5064 u86 86),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u106 Z2177 106),(R (R Z5858 u120 120) u126 126),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3090,(R Z7052 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u1 Z389 1),Z4378,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1393 91),Z5205,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2445,Z6282,Z2445,Z2445⟩,⟨Z3382,(R Z7247 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z745,Z4604,Z745,Z745⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5389,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R Z2717 u120 120),(R Z6566 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3642,(R Z7622 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4932 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1946 u46 46),(R (R Z5676 u102 102) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2917 57),Z6827,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3875,(R Z7767 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4184 u86 86) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5106 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2216,Z5958,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7112,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4420,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1471,(R Z5260 u109 109),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6409,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7292 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z825 1),(R Z4638 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1746 106),(R Z5415 u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2739 117),Z6646,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3721,Z7652,Z3721,Z3721⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4970 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2008,(R (R Z5704 u102 102) u120 120),Z2008,Z2008⟩,⟨(R u121 Z2939 121),(R Z6882 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R Z4049 u15 15) u86 86),(R Z7822 u64 64),(R (R Z4049 u15 15) u86 86),(R (R Z4049 u15 15) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4056 u15 15),(R Z7832 u64 64),(R u1 Z9 1)⟩,⟨Z1082,(R (R Z4977 u15 15) u126 126),Z1082,Z1082⟩,⟨Z2016,Z5720,Z2016,Z2016⟩,⟨(R u121 Z2944 121),Z6899,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z175,(R Z4206 u102 102),Z175,Z175⟩,⟨Z1288,(R Z5112 u86 86),Z1288,Z1288⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨(R Z3183 u46 46),Z7120,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4478 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1479,Z5267,Z1479,Z1479⟩,⟨Z2576,Z6426,Z2576,Z2576⟩,⟨Z3446,Z7347,Z3446,Z3446⟩⟩,⟨⟨Z859,Z4674,Z859,Z859⟩,⟨Z1787,(R (R Z5524 u102 102) u109 109),Z1787,Z1787⟩,⟨(R u117 Z2745 117),Z6666,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3735,Z7661,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4089 u15 15) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,(R (R Z5021 u15 15) u109 109),Z1146,Z1146⟩,⟨(R u48 Z2047 48),(R (R Z5792 u109 109) u120 120),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3000 57),(R Z6970 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z228,(R Z4246 u126 126),Z228,Z228⟩,⟨Z1326,(R Z5160 u86 86),Z1326,Z1326⟩,⟨(R u48 Z2259 48),Z6126,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3259,Z7160,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z587 68),(R Z4512 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1515 32),(R (R Z5308 u120 120) u126 126),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2648,(R Z6490 u64 64),Z2648,Z2648⟩,⟨Z3536,Z7516,Z3536,Z3536⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4714 u120 120) u126 126),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1828 4),(R Z5557 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),Z6734,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3789,Z7695,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4120 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1178,(R (R Z5049 u15 15) u126 126),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R (R Z5828 u109 109) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,Z7025,Z3052,Z3052⟩⟩,⟨⟨Z329,Z4296,Z329,Z329⟩,⟨(R u91 Z1377 91),(R (R Z5185 u86 86) u126 126),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u48 Z2402 48),Z6214,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3351,Z7216,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z686 78),(R Z4546 u126 126),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1597 91),(R (R Z5361 u102 102) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2681,Z6537,Z2681,Z2681⟩,⟨Z3613,(R Z7577 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4915 u15 15) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5654 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2846 117),Z6797,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3837,Z7739,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4160 u86 86) u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5071 u86 86) u126 126),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2186 106),(R Z5863 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3097,Z7084,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z418 65),(R Z4392 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1418 u12 12) u27 27),(R Z5227 u109 109),(R (R Z1418 u12 12) u27 27),(R (R Z1418 u12 12) u27 27)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6358,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3390,(R Z7264 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z750,Z4610,Z750,Z750⟩,⟨(R u1 Z1672 1),Z5403,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2725 53),(R Z6600 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3672,Z7637,Z3672,Z3672⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4938 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,(R (R (R Z5683 u102 102) u109 109) u120 120),Z1982,Z1982⟩,⟨(R u57 Z2926 57),(R Z6838 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3880,Z7784,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4066 u15 15),(R Z7841 u64 64),(R u1 Z13 1)⟩,⟨Z1093,(R (R Z4997 u15 15) u102 102),Z1093,Z1093⟩,⟨Z2024,(R (R Z5728 u109 109) u120 120),Z2024,Z2024⟩,⟨(R u57 Z2948 57),Z6906,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z182 1),Z4220,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1302,(R (R Z5129 u86 86) u102 102),Z1302,Z1302⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨(R Z3232 u64 64),Z7128,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),(R Z4491 u102 102),(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1497,(R Z5283 u126 126),Z1497,Z1497⟩,⟨Z2599,Z6450,Z2599,Z2599⟩,⟨Z3493,(R Z7361 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z879,Z4683,Z879,Z879⟩,⟨Z1803,(R (R Z5530 u102 102) u126 126),Z1803,Z1803⟩,⟨(R u117 Z2751 117),Z6678,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,(R Z7672 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4098 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,(R (R Z5027 u15 15) u126 126),Z1154,Z1154⟩,⟨(R (R Z2079 u102 102) u120 120),Z5806,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z3011 57),Z6986,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R Z4266 u102 102),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨Z1336,(R (R Z5166 u86 86) u109 109),Z1336,Z1336⟩,⟨(R u106 Z2272 106),Z6142,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),(R Z7166 u64 64),(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z619,(R Z4522 u109 109),Z619,Z619⟩,⟨Z1553,(R Z5328 u102 102),Z1553,Z1553⟩,⟨Z2660,Z6494,Z2660,Z2660⟩,⟨Z3563,Z7525,Z3563,Z3563⟩⟩,⟨⟨(R Z941 u27 27),(R Z4722 u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1836 4),(R Z5563 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),Z6742,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3803,(R Z7704 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,(R (R Z5053 u15 15) u120 120),Z1182,Z1182⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3075 u64 64),Z7034,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4303,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1386 91),(R (R Z5189 u86 86) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u48 Z2407 48),Z6242,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,Z7230,Z3357,Z3357⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4551,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u32 Z1608 32),Z5370,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2696,Z6546,Z2696,Z2696⟩,⟨Z3620,(R Z7596 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4919 u15 15) u86 86) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R (R Z5659 u102 102) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2880 u64 64),Z6812,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3860,(R Z7747 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4168 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1245 57),(R (R Z5080 u86 86) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z5867,Z2196,Z2196⟩,⟨Z3101,Z7093,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z427 65),Z4410,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1429 91),(R Z5233 u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6377,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3417,Z7272,Z3417,Z3417⟩⟩,⟨⟨(R Z754 u80 80),Z4618,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1706,(R Z5408 u120 120),Z1706,Z1706⟩,⟨(R u53 Z2729 53),Z6618,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3683,Z7644,Z3683,Z3683⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4947 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1992,(R Z5693 u102 102),Z1992,Z1992⟩,⟨(R u121 Z2930 121),Z6850,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3884,(R Z7795 u64 64),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4077 u15 15),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,(R (R Z5001 u15 15) u102 102),Z1129,Z1129⟩,⟨Z2028,(R Z5745 u126 126),Z2028,Z2028⟩,⟨(R u57 Z2955 57),Z6914,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4234,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1311,(R (R Z5135 u86 86) u102 102),Z1311,Z1311⟩,⟨Z2237,Z6070,Z2237,Z2237⟩,⟨Z3237,(R Z7136 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4500 u102 102) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u32 Z1501 32),(R Z5289 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2610,Z6458,Z2610,Z2610⟩,⟨Z3501,(R Z7391 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z888,(R Z4693 u120 120),Z888,Z888⟩,⟨Z1814,Z5537,Z1814,Z1814⟩,⟨(R u53 Z2755 53),(R Z6706 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3760,(R Z7677 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4106 u15 15) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R (R Z5033 u15 15) u109 109),Z1160,Z1160⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R u121 Z3028 121),Z6995,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),Z4278,(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1340,(R (R (R Z5170 u86 86) u109 109) u126 126),Z1340,Z1340⟩,⟨(R u106 Z2284 106),Z6158,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7174,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z628 78),Z4534,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1568,Z5337,Z1568,Z1568⟩,⟨Z2667,Z6510,Z2667,Z2667⟩,⟨Z3585,(R Z7545 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u91 Z954 91),(R Z4732 u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1851 68),Z5578,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),Z6750,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3826,Z7720,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4143 u86 86) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1191 32),(R Z5057 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R (R Z5837 u109 109) u126 126),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3085,Z7042,Z3085,Z3085⟩⟩,⟨⟨(R u68 Z379 68),(R Z4374 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1390 91),Z5197,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z6266,Z2415,Z2415⟩,⟨Z3375,Z7240,Z3375,Z3375⟩⟩,⟨⟨Z742,Z4598,Z742,Z742⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5386 u120 120),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R Z2714 u120 120),Z6561,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3637,(R Z7617 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u68 Z999 68),(R Z4926 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,(R (R Z5672 u102 102) u109 109),Z1931,Z1931⟩,⟨(R Z2885 u64 64),Z6821,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3868,Z7757,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4176 u86 86) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),(R (R Z5086 u86 86) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R (R Z5871 u120 120) u126 126),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7108,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z436,(R Z4415 u126 126),Z436,Z436⟩,⟨Z1461,(R (R Z5256 u102 102) u126 126),Z1461,Z1461⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z7282 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z811,(R Z4632 u109 109),Z811,Z811⟩,⟨(R Z1734 u42 42),(R Z5412 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2736 53),Z6630,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,Z7649,Z3691,Z3691⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4951 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,(R (R Z5700 u102 102) u126 126),Z2001,Z2001⟩,⟨(R u121 Z2936 121),Z6872,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z3903 u86 86),(R Z7811 u64 64),(R Z3903 u86 86),(R Z3903 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4085 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R (R Z5008 u15 15) u120 120),Z1134,Z1134⟩,⟨Z2033,(R Z5749 u120 120),Z2033,Z2033⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6953,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4242,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1316,(R Z5142 u86 86),Z1316,Z1316⟩,⟨Z2241,(R Z6100 u64 64),Z2241,Z2241⟩,⟨Z3246,(R Z7151 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4508 u102 102) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,(R Z5303 u120 120),Z1507,Z1507⟩,⟨Z2634,Z6470,Z2634,Z2634⟩,⟨Z3527,Z7503,Z3527,Z3527⟩⟩,⟨⟨(R Z911 u86 86),(R Z4701 u126 126),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1818,(R Z5551 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2759 53),Z6720,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3776,(R Z7687 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4114 u15 15) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1169,(R Z5044 u15 15),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5815,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7008 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z322,Z4290,Z322,Z322⟩,⟨(R u91 Z1373 91),(R Z5180 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2319 u46 46),Z6193,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3331,Z7205,Z3331,Z3331⟩⟩,⟨⟨Z639,(R Z4538 u120 120),Z639,Z639⟩,⟨Z1593,(R Z5354 u102 102),Z1593,Z1593⟩,⟨Z2675,(R Z6530 u64 64),Z2675,Z2675⟩,⟨Z3593,(R Z7566 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z966,(R (R (R Z4909 u15 15) u86 86) u102 102),Z966,Z966⟩,⟨(R u68 Z1859 68),(R (R Z5582 u120 120) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),Z6758,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3830,(R Z7732 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4156 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5065 u86 86) u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u106 Z2178 106),(R Z5859 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3091,Z7058,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z392 1),Z4380,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z5206 u126 126),Z1394,Z1394⟩,⟨Z2446,Z6286,Z2446,Z2446⟩,⟨Z3384,Z7248,Z3384,Z3384⟩⟩,⟨⟨Z746,(R Z4605 u120 120),Z746,Z746⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5393 u109 109) u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R Z2718 u120 120),(R Z6568 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3644,(R Z7632 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4933 u15 15) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),(R Z5677 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2918 57),(R Z6828 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3876,(R Z7768 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4186 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5107 u86 86) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨(R (R Z3179 u46 46) u64 64),Z7113,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),(R Z4469 u102 102),(R (R (R Z466 u12 12) u14 14) u42 42),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨Z1472,Z5262,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6410,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,Z7333,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4642 u109 109) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u102 102),Z5416,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2740 117),(R Z6650 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3726,Z7654,Z3726,Z3726⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z4971 u15 15) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2010,(R (R Z5705 u102 102) u126 126),Z2010,Z2010⟩,⟨(R u121 Z2940 121),(R Z6883 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z4050 u15 15) u86 86),Z7824,(R (R Z4050 u15 15) u86 86),(R (R Z4050 u15 15) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4057 u15 15),Z7834,(R u1 Z10 1)⟩,⟨Z1087,(R Z4978 u15 15),Z1087,Z1087⟩,⟨Z2018,(R Z5721 u120 120),Z2018,Z2018⟩,⟨(R u121 Z2945 121),(R Z6900 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4210,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1296,(R (R Z5113 u86 86) u126 126),Z1296,Z1296⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3211,Z7122,Z3211,Z3211⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4479 u102 102),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1485,(R Z5277 u109 109),Z1485,Z1485⟩,⟨Z2582,Z6442,Z2582,Z2582⟩,⟨Z3488,Z7351,Z3488,Z3488⟩⟩,⟨⟨Z864,Z4676,Z864,Z864⟩,⟨Z1788,(R Z5527 u102 102),Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R Z6669 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3737,Z7665,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4090 u15 15) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1150,(R Z5024 u15 15),Z1150,Z1150⟩,⟨(R Z2053 u8 8),(R Z5793 u109 109),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z3001 57),Z6976,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R Z4248 u126 126),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1328,(R (R Z5161 u86 86) u120 120),Z1328,Z1328⟩,⟨(R (R Z2266 u12 12) u42 42),Z6129,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3260,Z7161,Z3260,Z3260⟩⟩,⟨⟨(R u68 Z592 68),Z4518,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,(R Z5309 u120 120),Z1518,Z1518⟩,⟨Z2649,(R Z6491 u64 64),Z2649,Z2649⟩,⟨Z3538,Z7517,Z3538,Z3538⟩⟩,⟨⟨Z917,(R (R Z4716 u120 120) u126 126),Z917,Z917⟩,⟨(R u4 Z1831 4),Z5558,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),Z6736,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126)⟩,⟨Z3799,(R Z7696 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4122 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1179,(R Z5050 u15 15),Z1179,Z1179⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z5830 u109 109) u126 126),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3072,(R Z7026 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z330,(R Z4298 u120 120),Z330,Z330⟩,⟨(R u91 Z1379 91),(R Z5186 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2403 48),Z6222,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4548 u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 Z1598 91),(R Z5362 u102 102),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2690,Z6538,Z2690,Z2690⟩,⟨Z3614,Z7586,Z3614,Z3614⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4916 u15 15) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R (R Z5655 u102 102) u109 109),Z1871,Z1871⟩,⟨(R u117 Z2847 117),Z6798,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3854,(R Z7740 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4165 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5072 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2189,(R (R Z5864 u120 120) u126 126),Z2189,Z2189⟩,⟨Z3098,Z7085,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z421 65),Z4398,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1422 91),Z5230,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6361,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3412,Z7266,Z3412,Z3412⟩⟩,⟨⟨Z751,Z4612,Z751,Z751⟩,⟨(R u65 Z1689 65),(R Z5404 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),Z6602,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,Z7641,Z3675,Z3675⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4940 u15 15) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R (R Z5684 u102 102) u109 109),Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z6839,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3881,Z7785,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4068 u15 15),(R Z7842 u64 64),(R u1 Z14 1)⟩,⟨Z1096,(R (R (R Z4998 u15 15) u102 102) u120 120),Z1096,Z1096⟩,⟨Z2025,(R (R Z5730 u109 109) u126 126),Z2025,Z2025⟩,⟨(R u57 Z2950 57),Z6909,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4222 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1305,(R (R (R Z5130 u86 86) u102 102) u109 109),Z1305,Z1305⟩,⟨Z2233,(R Z6026 u64 64),Z2233,Z2233⟩,⟨(R Z3233 u64 64),Z7129,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z4493 u102 102),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1498,Z5284,Z1498,Z1498⟩,⟨Z2601,Z6453,Z2601,Z2601⟩,⟨Z3495,(R Z7369 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z882,(R Z4686 u126 126),Z882,Z882⟩,⟨Z1805,(R Z5531 u102 102),Z1805,Z1805⟩,⟨(R u117 Z2752 117),Z6682,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3756,Z7673,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4102 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1156,(R Z5028 u15 15),Z1156,Z1156⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5807 u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z6990,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z281,(R Z4268 u102 102),Z281,Z281⟩,⟨Z1337,(R (R Z5167 u86 86) u109 109),Z1337,Z1337⟩,⟨Z2276,Z6145,Z2276,Z2276⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),Z7170,(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4523 u109 109),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),Z5329,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2661,Z6498,Z2661,Z2661⟩,⟨Z3566,(R Z7530 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z943 u27 27),Z4726,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1837 4),(R (R Z5564 u109 109) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z6743,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3806,Z7706,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4136 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1184 32),(R (R Z5054 u15 15) u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z5834 u109 109) u120 120),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z3077 u64 64),(R Z7035 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4306 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1387 91),(R Z5191 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 Z2409 48),Z6253,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3359,Z7232,Z3359,Z3359⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4552,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5371 u126 126),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2700,Z6549,Z2700,Z2700⟩,⟨Z3632,Z7598,Z3632,Z3632⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4920 u15 15) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z5660 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2881 u64 64),Z6818,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3861,(R Z7753 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4169 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1253 57),(R Z5082 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,(R Z5868 u126 126),Z2198,Z2198⟩,⟨Z3102,(R Z7094 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z428 65),Z4412,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1430 91),Z5234,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6378,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3418,Z7275,Z3418,Z3418⟩⟩,⟨⟨(R Z755 u80 80),Z4620,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1712,Z5409,Z1712,Z1712⟩,⟨(R u53 Z2731 53),Z6622,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3684,Z7645,Z3684,Z3684⟩⟩,⟨⟨(R u53 Z1030 53),(R (R Z4948 u15 15) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1995,(R Z5695 u102 102),Z1995,Z1995⟩,⟨(R u121 Z2932 121),Z6857,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3885,(R Z7796 u64 64),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4078 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,(R Z5003 u15 15),Z1130,Z1130⟩,⟨Z2029,Z5746,Z2029,Z2029⟩,⟨(R u121 Z2974 121),(R Z6916 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4236,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1313,(R (R (R Z5136 u86 86) u102 102) u126 126),Z1313,Z1313⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨Z3243,Z7139,Z3243,Z3243⟩⟩,⟨⟨(R u91 Z535 91),(R Z4502 u102 102),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1502 32),(R (R Z5290 u109 109) u126 126),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2611,Z6462,Z2611,Z2611⟩,⟨Z3503,(R Z7397 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z890,(R Z4694 u120 120),Z890,Z890⟩,⟨Z1815,(R Z5538 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2756 53),(R Z6708 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3761,Z7679,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4108 u15 15) u120 120),Z35,Z35⟩,⟨Z1161,(R (R (R Z5034 u15 15) u109 109) u126 126),Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R Z5811 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6996,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z307 u15 15),Z4280,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u91 Z1368 91),(R (R Z5171 u86 86) u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2293 u112 112),Z6162,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),Z7177,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z631 78),Z4535,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1590 91),(R Z5338 u126 126),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2668,Z6512,Z2668,Z2668⟩,⟨Z3586,Z7555,Z3586,Z3586⟩⟩,⟨⟨Z956,(R (R Z4904 u15 15) u86 86),Z956,Z956⟩,⟨(R u68 Z1853 68),(R Z5579 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),Z6752,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3827,Z7721,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4144 u86 86) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1197 32),(R (R Z5061 u86 86) u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5855 u126 126),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3086,Z7043,Z3086,Z3086⟩⟩,⟨⟨(R Z384 u80 80),(R Z4375 u102 102),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u91 Z1391 91),Z5203,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,Z6270,Z2418,Z2418⟩,⟨Z3376,Z7242,Z3376,Z3376⟩⟩,⟨⟨Z743,Z4600,Z743,Z743⟩,⟨(R u32 Z1617 32),Z5387,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2715 u120 120),Z6562,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3639,Z7620,Z3639,Z3639⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4928 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R Z5674 u102 102),Z1937,Z1937⟩,⟨(R u57 Z2914 57),Z6823,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3873,(R Z7758 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4178 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),(R Z5087 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R Z5872 u126 126),Z2213,Z2213⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7109,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z440,(R Z4416 u126 126),Z440,Z440⟩,⟨Z1469,(R Z5257 u102 102),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6400 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,(R Z7286 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4634 u109 109) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),(R (R Z5413 u120 120) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2737 117),Z6634,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3716,Z7650,Z3716,Z3716⟩⟩,⟨⟨(R u53 Z1039 53),(R (R Z4967 u15 15) u102 102),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2003,(R Z5701 u102 102),Z2003,Z2003⟩,⟨(R u121 Z2937 121),(R Z6873 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3910,(R Z7817 u64 64),Z3910,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4086 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R Z5009 u15 15),Z1135,Z1135⟩,⟨(R u48 Z2038 48),(R Z5752 u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2981 121),(R Z6958 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4243,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1317,(R (R Z5146 u86 86) u126 126),Z1317,Z1317⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3247,Z7155,Z3247,Z3247⟩⟩,⟨⟨(R u68 Z580 68),(R Z4509 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,(R Z5305 u126 126),Z1509,Z1509⟩,⟨Z2635,Z6471,Z2635,Z2635⟩,⟨Z3530,Z7506,Z3530,Z3530⟩⟩,⟨⟨(R Z913 u86 86),(R Z4702 u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1822 4),Z5554,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),Z6725,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3778,Z7688,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4115 u15 15) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1174,(R (R Z5045 u15 15) u126 126),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5816 u126 126),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3039 121),Z7010,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z323,Z4291,Z323,Z323⟩,⟨(R u91 Z1374 91),(R (R Z5181 u86 86) u126 126),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2320 u46 46),Z6202,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,Z7207,Z3337,Z3337⟩⟩,⟨⟨(R Z651 u109 109),(R Z4539 u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1594,(R (R Z5355 u102 102) u109 109),Z1594,Z1594⟩,⟨Z2677,(R Z6532 u64 64),Z2677,Z2677⟩,⟨Z3594,Z7567,Z3594,Z3594⟩⟩,⟨⟨Z970,(R (R Z4910 u15 15) u86 86),Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z5583 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),Z6762,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3831,Z7735,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4157 u86 86) u109 109),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5067 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5860 u126 126),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3092,Z7060,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z398 1),Z4386,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1405 32),(R Z5223 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2447,(R Z6290 u64 64),Z2447,Z2447⟩,⟨Z3385,Z7251,Z3385,Z3385⟩⟩,⟨⟨Z747,(R Z4606 u120 120),Z747,Z747⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5394 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2721 53),Z6570,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3645,Z7633,Z3645,Z3645⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4934 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1950 u46 46),(R (R Z5678 u102 102) u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2920 57),Z6831,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3877,(R Z7775 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4190,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5109 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨(R Z3180 u64 64),Z7116,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4470 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1474,Z5263,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,Z7337,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4644 u109 109) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5417 u126 126),Z1765,Z1765⟩,⟨(R u117 Z2741 117),Z6654,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,Z7657,Z3729,Z3729⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4974 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,(R Z5706 u102 102),Z2012,Z2012⟩,⟨(R u121 Z2941 121),Z6890,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4051 u15 15) u86 86),(R Z7826 u64 64),(R (R Z4051 u15 15) u86 86),(R (R Z4051 u15 15) u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27626 ok27626)
