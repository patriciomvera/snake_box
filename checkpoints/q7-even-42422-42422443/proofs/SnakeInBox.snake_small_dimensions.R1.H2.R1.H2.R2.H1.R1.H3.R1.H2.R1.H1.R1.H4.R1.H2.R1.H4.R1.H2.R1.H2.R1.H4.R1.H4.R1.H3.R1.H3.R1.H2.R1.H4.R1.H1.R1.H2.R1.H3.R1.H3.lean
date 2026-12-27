import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s28287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 1297089471455625232) (lf 1144016568389681206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 1130517868296405052) (lf 14161584323) (lf 14161584323)) (node (lf 1612349146650951718) (lf 999920073890840602) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 1384593) (lf 1080976068271767559) (lf 1384593) (lf 1384593)) (node (lf 7046897705) (lf 139654083887216) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 8191075021639542636556) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 8191201135623248773156) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 1867934) (lf 14027202705) (lf 14027202705)) (node (lf 131403519221903) (lf 1022421578950361108) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 6936768483318561112078) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884026638398) (lf 8191210153817619808312) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1270064576834265106) (lf 837765192095285294) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 136901614280873) (lf 1130517866417356832) (lf 136901614280873) (lf 136901614280873)) (node (lf 123160135155916) (lf 7969714098252183502870) (lf 123160135155916) (lf 123160135155916)) (lf 3457327))) (node (node (node (lf 1138823) (lf 119857371734106) (lf 1138823) (lf 1138823)) (node (lf 1843361) (lf 119859250413626) (lf 1843361) (lf 1843361)) (node (lf 12027664485213765386246) (lf 1022425980218163268) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835915977) (lf 7010555469509138186272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 125359358738439) (lf 13624270987) (lf 13624270987)) (node (lf 3959808043) (lf 1144040764491153510) (lf 3959808043) (lf 3959808043)) (node (lf 14027415751) (lf 8191147079233580695564) (lf 14027415751) (lf 14027415751)) (node (lf 13577312605488510992432) (lf 7674674288259443916838) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 16644866206) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 1022408384944848918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 999920073085534222) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 990900782289698876) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539877081226) (lf 123156980039726) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227823600260169882) (lf 1022431475628900388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967038111) (lf 8560081966206000955414) (lf 14967038111) (lf 14967038111)) (lf 3440955))) (node (node (node (lf 1220741) (lf 1144008872412823596) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 1144039662160953402) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 138003474939984) (lf 7047028807) (lf 7047028807)) (node (lf 1630363545496010794) (lf 8191201133424225517600) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 13758734477) (lf 11678236718) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651620) (lf 1022431474018287628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978771065159878) (lf 990910674673270796) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023603) (lf 8191327237512327004198) (lf 2023603) (lf 2023603))) (node (node (lf 118208171532435) (lf 963864884029079596) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 1044959918186889238) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438467608) (lf 7231862348601457147924) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293455) (lf 8191327250706466537534) (lf 3293455) (lf 3293455))) (node (node (lf 14832607393) (lf 963872586918969402) (lf 14832607393) (lf 14832607393)) (node (lf 69823216705591) (lf 1130525563401519142) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 8191246163922941165590) (lf 123710025179345) (lf 123710025179345)) (lf 3342673))) (node (node (node (lf 598023) (lf 123157382692871) (lf 598023) (lf 598023)) (node (lf 127005338427555) (lf 126458467762266) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 6051171644292049518604) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 8560226086891635212320) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 15302115382) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 1022420479036063758) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078722576) (lf 7010456380421731205134) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16712130777) (lf 8560172052492199690288) (lf 16712130777) (lf 16712130777))) (node (node (lf 5973155865) (lf 16644407340) (lf 5973155865) (lf 5973155865)) (node (lf 828761849185206420) (lf 1022439171539320858) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350227) (lf 990900779605344276) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178785) (lf 8560262142076933308496) (lf 3178785) (lf 3178785))) (node (node (lf 105014032031895) (lf 1144031965176905814) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 1022421581366280248) (lf 1564857) (lf 1564857)) (node (lf 1892579) (lf 6494001596149522546714) (lf 1892579) (lf 1892579)) (lf 3424615)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 1297089471455625232) (lf 15033172022) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1613893) (lf 1130525564877914172) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 7674584212968361459744) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646761) (lf 15033491552) (lf 1646761) (lf 1646761)) (node (lf 15637749927) (lf 1026943874704867414) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 990882087370522636) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194343) (lf 990906278237306916) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 17046945918) (lf 1812111379) (lf 1812111379)) (node (lf 105015105872015) (lf 1022431474555158548) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 7674674275065304383502) (lf 1761367) (lf 1761367)) (node (lf 2089201) (lf 8191246182614638837816) (lf 2089201) (lf 2089201))) (node (node (lf 12550660251) (lf 1035923578652377134) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 138003474546720) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 6789140491931134230550) (lf 69825498701911) (lf 69825498701911)) (lf 3244337))) (node (node (node (lf 1204363) (lf 139648580960263) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504384708614) (lf 138003474841668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063176) (lf 8191147090228696973344) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 139654620831870) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 1022399588180606988) (lf 11611234443) (lf 11611234443)) (node (lf 16040730823) (lf 990895281510252556) (lf 16040730823) (lf 16040730823)) (node (lf 16175177961) (lf 7010609516003201613862) (lf 16175177961) (lf 16175177961))) (node (node (lf 12147925139) (lf 783720896786710572) (lf 12147925139) (lf 12147925139)) (node (lf 97318524526761) (lf 1022420479572934678) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976533143) (lf 7674521155976508391444) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 8191291220809935880252) (lf 3293449) (lf 3293449))) (node (node (lf 14832378011) (lf 139649654702126) (lf 14832378011) (lf 14832378011)) (node (lf 12685107381) (lf 1044959919126413348) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 990893083158052886) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 122887) (lf 981880385338818606) (lf 122887) (lf 122887)) (node (lf 6641602578041397330052) (lf 15302492236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 124809335472216) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 7969849211738563002400) (lf 1941707) (lf 1941707))) (node (node (lf 9961448974183116652550) (lf 1144009973467955246) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318390292621) (lf 138003474382860) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065127054) (lf 5903624714399380570126) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1859795) (lf 7674674293757002055728) (lf 1859795) (lf 1859795))) (node (node (lf 963857191877664902) (lf 102266124582956) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 837768498751226002) (lf 1022407285701640218) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043081) (lf 8560036929110215540756) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277077) (lf 7674737355146901635140) (lf 3277077) (lf 3277077))) (node (node (lf 14832607373) (lf 13691682892) (lf 14832607373) (lf 14832607373)) (node (lf 12819325103) (lf 1022421580829409328) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 8560226081394077073430) (lf 123710025113761) (lf 123710025113761)) (lf 3211609))) (node (node (node (lf 335897) (lf 139650057429118) (lf 335897) (lf 335897)) (node (lf 1035923583082487942) (lf 15302656096) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 990869992742436876) (lf 13758980291) (lf 13758980291)) (node (lf 893005) (lf 1044956070567280672) (lf 893005) (lf 893005))) (node (node (lf 3288473613) (lf 12483543098) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994343) (lf 1022435872199081998) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948557) (lf 6789122473134578204686) (lf 16174948557) (lf 16174948557)) (node (lf 16712016057) (lf 7969930285327948841008) (lf 16712016057) (lf 16712016057))) (node (node (lf 14563877015) (lf 9371909854331165917228) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 1130494776672829472) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439131) (lf 8560226080294565445652) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326241) (lf 1044956074325377112) (lf 3326241) (lf 3326241))) (node (node (lf 122608365592731) (lf 1080987067951743072) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548473) (lf 1130517868027969592) (lf 1548473) (lf 1548473)) (node (lf 130307766132901) (lf 7010555466210603302938) (lf 130307766132901) (lf 130307766132901)) (lf 3342697)))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 15100813471) (lf 17046683702) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311491) (lf 1022431477373730878) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 6789149504627947126816) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812045835) (lf 15436144742) (lf 1812045835) (lf 1812045835)) (node (lf 12416589993) (lf 9372026971011221946454) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 7305658327697637818380) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 999920074561929252) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 1144031963700510806) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 138003474448404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 7969840194643703595022) (lf 52232641372183) (lf 52232641372183)) (node (lf 1974497) (lf 990910677626060856) (lf 1974497) (lf 1974497))) (node (node (lf 12550627467) (lf 102266258800686) (lf 12550627467) (lf 12550627467)) (node (lf 1414164371814563866) (lf 1130531060557086752) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025162911) (lf 7305658333195195957270) (lf 123710025162911) (lf 123710025162911)) (lf 3424567))) (node (node (node (lf 1597587) (lf 11543085061) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 8265105217603160948794) (lf 12013887651) (lf 12013887651)) (node (lf 14430036163) (lf 1022435875957178438) (lf 14430036163) (lf 14430036163)) (node (lf 9150666052579047833768) (lf 7969822190140798730272) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81000834017446539126980612) (lf 11544018988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 1022407284762116108) (lf 12550758563) (lf 12550758563)) (node (lf 16040730767) (lf 8191210129628363997196) (lf 16040730767) (lf 16040730767)) (node (lf 16175145169) (lf 990896382766727206) (lf 16175145169) (lf 16175145169))) (node (node (lf 47832447000599) (lf 9371729710346070769708) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686383) (lf 1022425977131155478) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571222) (lf 6493974571253223391252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 1044956072446328892) (lf 3244301) (lf 3244301))) (node (node (lf 12684845197) (lf 1144039661355647022) (lf 12684845197) (lf 12684845197)) (node (lf 12685107381) (lf 1022421580158320678) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 8191201127926667378710) (lf 53332287299617) (lf 53332287299617)) (lf 3342661))) (node (node (node (lf 1171591) (lf 1144009971319816199) (lf 1171591) (lf 1171591)) (node (lf 8412526040113757855876) (lf 139651667968076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 1044959922616074328) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 7305793446681575456800) (lf 1958091) (lf 1958091))) (node (node (lf 11745239183) (lf 119858848317530) (lf 11745239183) (lf 11745239183)) (node (lf 130304007577765) (lf 1022398488803180558) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 5903633721598635327502) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114800375) (lf 7969840213335401267248) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 112161729380396) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995733) (lf 1022421579353014298) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867454570648) (lf 990893083023835156) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211543) (lf 8560226106682844512324) (lf 3211543) (lf 3211543))) (node (node (lf 990895282853200012) (lf 1867956) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325151) (lf 1022431476434206768) (lf 17114325151) (lf 17114325151)) (node (lf 123709890896033) (lf 1044956069896192022) (lf 123709890896033) (lf 123709890896033)) (lf 3391835))) (node (node (node (lf 1187975) (lf 139646432886791) (lf 1187975) (lf 1187975)) (node (lf 3288670247) (lf 139653010145376) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 7305586270103599759372) (lf 1794251) (lf 1794251)) (node (lf 16175177901) (lf 6789194542823244169252) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 125356809109562) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169894) (lf 1044959917650018318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206673) (lf 8560009904213916385294) (lf 15101206673) (lf 15101206673)) (node (lf 2089211) (lf 990910677089189936) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 1144050656337707052) (lf 12416458905) (lf 12416458905)) (node (lf 1396149973036613654) (lf 1130504672277626912) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 9224371956933029675210) (lf 1044956069761974292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260709)) (node (node (lf 7010483411371519295630) (lf 139653279023230) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515697) (lf 1022439173552586808) (lf 1515697) (lf 1515697)) (node (lf 1062977070778040484) (lf 990895282449776666) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 95668115193863) (lf 548899) (lf 548899)) (node (lf 1319065) (lf 1144046255204073526) (lf 1319065) (lf 1319065)) (node (lf 1026930679425286276) (lf 124809335259198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621357445551554600) (lf 8191102054232423186464) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 11476770955) (lf 17046757502) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 1035953273251348570) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 7231916387398939181068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958063) (lf 7674638259462424887334) (lf 1958063) (lf 1958063))) (node (node (lf 14161207443) (lf 125359359246432) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1130531059751780372) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 990900779202691086) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326211) (lf 7674701321951836094524) (lf 3326211) (lf 3326211))) (node (node (lf 102815008776331) (lf 9371783754641110941742) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 1022420480512458788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587355) (lf 6789194535126662774806) (lf 17114587355) (lf 17114587355)) (lf 3277113))) (node (node (node (lf 172037) (lf 1080958476085460999) (lf 172037) (lf 172037)) (node (lf 1315073083908046852) (lf 9371927876426256826426) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1646665) (lf 1044959921408114758) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 7010609512704666730528) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 98967724736558) (lf 13758472331) (lf 13758472331)) (node (lf 33538393350181) (lf 1022420478901846028) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845511) (lf 8191246158425383026700) (lf 16040845511) (lf 16040845511)) (node (lf 8892402629997261095088) (lf 8191246172719034187814) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777044238889312262) (lf 1008905284121002028) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16174686377) (lf 124809334931478) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 7969714097152671875092) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 7969930293024530235454) (lf 3162383) (lf 3162383))) (node (node (lf 12684894357) (lf 1474614) (lf 12684894357) (lf 12684894357)) (node (lf 1548461) (lf 1022435873809694758) (lf 1548461) (lf 1548461)) (node (lf 12986944728738332016672) (lf 7305793441184017317910) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293511))) (node (node (node (lf 57349) (lf 102266661453831) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 16644751446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 138004280344680) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 8191246169420499304480) (lf 2056395) (lf 2056395))) (node (node (lf 11745353871) (lf 112160789856310) (lf 11745353871) (lf 11745353871)) (node (lf 130303739076749) (lf 1022408384407977998) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078755400) (lf 990874390923231246) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114783959) (lf 7969849220534656024624) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 123156845821996) (lf 3825410069) (lf 3825410069)) (node (lf 101716973625493) (lf 1130517866014703642) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 7969849205141493235732) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 990910678565584966) (lf 3326231) (lf 3326231))) (node (node (lf 88521357615247) (lf 17047126142) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819341489) (lf 138003474677808) (lf 12819341489) (lf 12819341489)) (node (lf 15101272225) (lf 7674566195271317061658) (lf 15101272225) (lf 15101272225)) (lf 3408225))) (node (node (node (lf 1187973) (lf 1144016568389681157) (lf 1187973) (lf 1187973)) (node (lf 3825541157) (lf 17047519358) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 6493974566855176880140) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 8560081973902582349860) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14026940559) (lf 1144026466142371916) (lf 14026940559) (lf 14026940559)) (node (lf 97318524510351) (lf 1022413882368851988) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 7674593210272011567118) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089087) (lf 7969840217733447778360) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 963869287981432878) (lf 1269787) (lf 1269787)) (node (lf 171527639466008) (lf 1022424878290599968) (lf 171527639466008) (lf 171527639466008)) (node (lf 9224371956382669815962) (lf 6493974572352735019030) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260711)) (node (node (lf 8191210140627843072142) (lf 981886979388424246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 1130507972691607612) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 990906277566218266) (lf 1892455) (lf 1892455)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 158336117121048) (lf 13690830902) (lf 158336117121048) (lf 158336117121048)) (node (lf 14161600707) (lf 1022435875286089788) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 1044956070164627482) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646737) (lf 136353133158476) (lf 1646737) (lf 1646737)) (node (lf 11342766245) (lf 17047683198) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 7231862344203410636812) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 8191210142822503530532) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 15436333158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015105904807) (lf 1130507970007253012) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698569923) (lf 7674638246268285353998) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884026638398) (lf 990899682509619256) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1270064576834265098) (lf 11677384750) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 16711622825) (lf 1022435873407041568) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 990879889018322966) (lf 1826911) (lf 1826911)) (lf 3522863))) (node (node (node (lf 1204359) (lf 126454441230343) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 1022431477776384068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915945) (lf 7674638256163890004000) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 126459139104870) (lf 11476885643) (lf 11476885643)) (node (lf 11745468587) (lf 139654621593726) (lf 11745468587) (lf 11745468587)) (node (lf 14966989003) (lf 990893082486964236) (lf 14966989003) (lf 14966989003)) (node (lf 13577312605488510795824) (lf 990893084231794726) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243006692703223812) (lf 139653278843006) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 91882494582086001678942224) (lf 1022413882503069718) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 1044956069359321102) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 8191246184813662093372) (lf 3211529) (lf 3211529))) (node (node (lf 10805797013) (lf 15302246446) (lf 10805797013) (lf 10805797013)) (node (lf 1548349) (lf 1022435873675477028) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 7305739397988488773654) (lf 140202699579551) (lf 140202699579551)) (lf 3522875))) (node (node (node (lf 1351813) (lf 95661135872007) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 9372026955618059157562) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416069) (lf 1022439175163199568) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 7231979448788838760480) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 1035923582410866734) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 1130517865075179532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 999913480043151502) (lf 8191327223218675843084) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056419) (lf 999920074696146982) (lf 2056419) (lf 2056419))) (node (node (lf 711652314142883974) (lf 1008900880973873196) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170899) (lf 1130531059885998102) (lf 12148170899) (lf 12148170899)) (node (lf 1549291054346862616) (lf 990882087907393556) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3178773) (lf 999920076306759742) (lf 3178773) (lf 3178773))) (node (node (lf 12684796045) (lf 1008908583192756282) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705583) (lf 1044959919260631078) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321433) (lf 8560181045397803286550) (lf 15101321433) (lf 15101321433)) (lf 3424599))) (node (node (node (lf 204817) (lf 123157383012448) (lf 204817) (lf 204817)) (node (lf 783718705347707014) (lf 131956025983066) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 6493893502061884063756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 925805) (lf 990910676015448096) (lf 925805) (lf 925805))) (node (node (lf 3288473615) (lf 126454441230390) (lf 3288473615) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 1022424877082640398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461164236816) (lf 990876589946519566) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712130745) (lf 7674737344151785357360) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893333) (lf 139649520484396) (lf 10268893333) (lf 10268893333)) (node (lf 846776247694688404) (lf 1130525562596212762) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610379350219) (lf 8191246162823429537812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211553) (lf 999920077514719312) (lf 3211553) (lf 3211553))) (node (node (lf 122606218076311) (lf 1008926175378800730) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 1130507972423172152) (lf 1564849) (lf 1564849)) (node (lf 1859779) (lf 7010510430214329516058) (lf 1859779) (lf 1859779)) (lf 3457383)))) (node (node (node (node (lf 286727) (lf 3359103) (lf 286727) (lf 286727)) (node (lf 10805829785) (lf 1867830) (lf 10805829785) (lf 10805829785)) (node (lf 11953832472922519257092) (lf 1044959920737026108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 990882088712699936) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767374980) (lf 1867781) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 8855446079352376918102) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 8191093036038052151308) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114734831) (lf 8560226089090658467876) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 981902377114878038) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 1130517865612050452) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775721031) (lf 990893082621181966) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089185) (lf 7969930289725995352120) (lf 2089185) (lf 2089185))) (node (node (lf 14698143899) (lf 1080959575597170734) (lf 14698143899) (lf 14698143899)) (node (lf 34638710399003) (lf 1022439171941974048) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451415) (lf 7674584207470803320854) (lf 69825364451415) (lf 69825364451415)) (lf 3260721))) (node (node (node (lf 1335435) (lf 98967589584901) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 16644522042) (lf 12013838499) (lf 12013838499)) (node (lf 13490512067) (lf 1022439174357893188) (lf 13490512067) (lf 13490512067)) (node (lf 9150666052579048063144) (lf 8560081971703559094304) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42334217707533) (lf 783720903766032428) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452195) (lf 1022401787203895308) (lf 11745452195) (lf 11745452195)) (node (lf 14027382927) (lf 8191201122429109239820) (lf 14027382927) (lf 14027382927)) (node (lf 16175177937) (lf 8191201136722760400934) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147957909) (lf 6862972516317008347180) (lf 12147957909) (lf 12147957909)) (node (lf 11879702701) (lf 1022421579084578838) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 7969669061156398088212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 990910677894496316) (lf 3326217) (lf 3326217))) (node (node (lf 10403094669) (lf 1026943872020512814) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 1022413883576811558) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 8191183113528157863958) (lf 53332690018385) (lf 53332690018385)) (lf 3547567))) (node (node (node (lf 188423) (lf 1080959575597105159) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 126457528238156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 138003475005528) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 990896382364074016) (lf 1941675) (lf 1941675))) (node (node (lf 1215997189231337478) (lf 12080889910) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 95119232770189) (lf 1022439170599796748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770662473870) (lf 6493920524759159963662) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1859763) (lf 990893084902883376) (lf 1859763) (lf 1859763))) (node (node (lf 963857191810515078) (lf 7896044227642150830124) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973740197) (lf 1022408385213284378) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043033) (lf 6789194534027151147028) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293461) (lf 990900782826569796) (lf 3293461) (lf 3293461))) (node (node (lf 846764701211852940) (lf 14362771542) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819325087) (lf 1130507971886301232) (lf 12819325087) (lf 12819325087)) (node (lf 123709890961617) (lf 990910675344359446) (lf 123709890961617) (lf 123709890961617)) (lf 3227993))) (node (node (node (lf 598041) (lf 102258474139655) (lf 598041) (lf 598041)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 5903624713299868942348) (lf 14698520779) (lf 14698520779)) (node (lf 892973) (lf 990883188492779556) (lf 892973) (lf 892973))) (node (node (lf 5435957261) (lf 963872585442574394) (lf 5435957261) (lf 5435957261)) (node (lf 26941189316623) (lf 124809334865934) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 7010483402019495477262) (lf 14027432081) (lf 14027432081)) (node (lf 16711884985) (lf 990906279042613296) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805780629) (lf 8265123224305089069100) (lf 10805780629) (lf 10805780629)) (node (lf 31339772698647) (lf 1022413883174158368) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 990910675210141716) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178789) (lf 8560289168072744091736) (lf 3178789) (lf 3178789))) (node (node (lf 105014031999119) (lf 1144037462735044704) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548465) (lf 1022435875017654328) (lf 1548465) (lf 1548465)) (node (lf 128108474179749) (lf 7674638252865355120666) (lf 128108474179749) (lf 128108474179749)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 10805829785) (lf 1144037459110920246) (lf 10805829785) (lf 10805829785)) (node (lf 125907840344261) (lf 1130517868430622782) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 7010510433512864399392) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 16107233392) (lf 1812062219) (lf 1812062219)) (node (lf 15637815465) (lf 1144050659156279382) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 990883186882166796) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958119) (lf 1044956070835716132) (lf 1958119) (lf 1958119))) (node (node (lf 14161191059) (lf 1008926173902405722) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 1022439171136667668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1540282755513507910) (lf 990895281644470286) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 139654621692128) (lf 8191327247407931654200) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 14698111115) (lf 8264979110216524578862) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 1022408385884373028) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321375) (lf 7674593214670058078230) (lf 15101321375) (lf 15101321375)) (lf 3178809))) (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 8855401027962940342330) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 124809335324742) (lf 15503777987) (lf 15503777987)) (node (lf 9150666052578913616040) (lf 990893083829141536) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887797121270128132100) (lf 125355869585452) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550758539) (lf 1022408384273760268) (lf 12550758539) (lf 12550758539)) (node (lf 14966939847) (lf 7674728317161321299980) (lf 14966939847) (lf 14966939847)) (node (lf 16175145137) (lf 8191210143922015158310) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256632912558071889926) (lf 98967589666860) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11879686313) (lf 1022431474689376278) (lf 11879686313) (lf 11879686313)) (node (lf 9076770979996205891734) (lf 6789122476433113088020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260685) (lf 990900782423916606) (lf 3260685) (lf 3260685))) (node (node (lf 14832328845) (lf 8855473078959908634670) (lf 14832328845) (lf 14832328845)) (node (lf 12685107373) (lf 1022424878693253158) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315920) (lf 7674701301061115166742) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162439))) (node (node (node (lf 1237127) (lf 1144009971924451374) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 124809469722718) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 990899680899006496) (lf 1958059) (lf 1958059))) (node (node (lf 96217938911371) (lf 123157383200864) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511117) (lf 1022399588314824718) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 6124994650483552600078) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 990895283926171696) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 8486421102795223040044) (lf 3825410071) (lf 3825410071)) (node (lf 99517816152213) (lf 1022424877887946778) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117012018962432152) (lf 8560117993903508357140) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227927) (lf 8560262135479863541828) (lf 3227927) (lf 3227927))) (node (node (lf 990895282450497676) (lf 15436513382) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911243935) (lf 1130517867491098672) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101304993) (lf 8560289131788860375062) (lf 15101304993) (lf 15101304993)) (lf 3490139))) (node (node (node (lf 1253511) (lf 12483354682) (lf 1253511) (lf 1253511)) (node (lf 3825541159) (lf 15436906598) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 7674521151578461880332) (lf 1663115) (lf 1663115)) (node (lf 15906676941) (lf 7969786163542802956324) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 1080966175754420282) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 1022405086275698708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 6936714440123032567822) (lf 16174948497) (lf 16174948497)) (node (lf 2056411) (lf 8191327243009885143088) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 98967723884590) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 1022420480244023328) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 7010456384819777716246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309861)) (node (node (lf 8191075032088930599054) (lf 1144046258828066928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 1130525564609478712) (lf 1515681) (lf 1515681)) (node (lf 8707908163813707907236) (lf 990896381961420826) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10603642887) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 139654620758070) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878448541828) (lf 138003474792510) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 8560036935707285307424) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624254603) (lf 981902375571374166) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 1144039664308437082) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 7674638245168773726220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 990888686185218086) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 1035951070201561184) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 1022401787874983958) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 990906276760911886) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 7969849227131725791292) (lf 3416479) (lf 3416479))) (node (node (lf 120409073901723) (lf 112161863598126) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 1022421580024102948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070879) (lf 7674638250666331865110) (lf 14967070879) (lf 14967070879)) (lf 3309881))) (node (node (node (lf 303109) (lf 136350984929287) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 9371954898024021098554) (lf 125905424130211) (lf 125905424130211)) (node (lf 4899528773) (lf 1022435876628267088) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 7674692299359418548256) (lf 909387) (lf 909387))) (node (node (lf 112711552835723) (lf 95668115259438) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 1022421578413490188) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907023) (lf 990906276626694156) (lf 14966907023) (lf 14966907023)) (node (lf 2056439) (lf 990906278371524646) (lf 2056439) (lf 2056439))) (node (node (lf 87421443301523) (lf 1144013272942362668) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686353) (lf 138003474464790) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 990879888884105236) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 990906279982137406) (lf 3211535) (lf 3211535))) (node (node (lf 14832378005) (lf 131953475846198) (lf 14832378005) (lf 14832378005)) (node (lf 12685058221) (lf 124809335062566) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401054597152) (lf 8191237156723686408214) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342663))) (node (node (node (lf 139271) (lf 1474693) (lf 139271) (lf 139271)) (node (lf 88859811120682653817520134) (lf 139652339056726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 1044959923018727518) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 8560181050895361425440) (lf 2056363) (lf 2056363))) (node (node (lf 6420178585566483398790) (lf 1294390) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 1022413881966198798) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632368042000) (lf 8191029986742780477454) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781975) (lf 990896383437815856) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 15302230060) (lf 5972893717) (lf 5972893717)) (node (lf 103915996881045) (lf 1022435873004388378) (lf 103915996881045) (lf 103915996881045)) (node (lf 190221820584010) (lf 990896381558767636) (lf 190221820584010) (lf 190221820584010)) (node (lf 3162395) (lf 8191327255104513048646) (lf 3162395) (lf 3162395))) (node (node (lf 88521357582479) (lf 981902378591273046) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564861) (lf 1130525564072607792) (lf 1564861) (lf 1564861)) (node (lf 15101206689) (lf 990879889286758426) (lf 15101206689) (lf 15101206689)) (lf 3490145))) (node (node (node (lf 1253509) (lf 1144016568389681159) (lf 1253509) (lf 1253509)) (node (lf 7046766629) (lf 131956831289446) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 7010483400919983849484) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 990893084097576996) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 14362591318) (lf 11879456909) (lf 11879456909)) (node (lf 97318524477583) (lf 1130500273425743892) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609772716176) (lf 7969741115451901263886) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 210015244632158) (lf 990895284463042616) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 50031738707979) (lf 125356406587438) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 1022425977802244128) (lf 12416622761) (lf 12416622761)) (node (lf 15101305051) (lf 6789122477532624715798) (lf 15101305051) (lf 15101305051)) (lf 3309863)) (node (node (lf 8191210140077751713934) (lf 1008908577555300406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4765294659) (lf 1022424880169648188) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 8191291202118238208026) (lf 57731273252903) (lf 57731273252903)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 158336117121040) (lf 1144026463994478646) (lf 158336117121040) (lf 158336117121040)) (node (lf 14161633475) (lf 1130522266342981692) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 6125057710773940551712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1384601) (lf 14362402902) (lf 1384601) (lf 1384601)) (node (lf 11879653543) (lf 1026940576169934934) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 7305649320498383061004) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 8560145024297365651492) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 16107421808) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 1022424877485293588) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 990888684574605326) (lf 14698569875) (lf 14698569875)) (node (lf 9408965512754617893054) (lf 8560172056890246201400) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579283) (lf 981880382318624814) (lf 10671579283) (lf 10671579283)) (node (lf 16711622809) (lf 1130522264463933472) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 8191075027137100775446) (lf 53332690034775) (lf 53332690034775)) (lf 3178801))) (node (node (node (lf 1335431) (lf 131951999451143) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 15302344762) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1022435875822960708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 7969786161343779700768) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624369291) (lf 131956697071623) (lf 13624369291) (lf 13624369291)) (node (lf 11611234467) (lf 1022395190134030348) (lf 11611234467) (lf 11611234467)) (node (lf 14027415695) (lf 7010609501709550452748) (lf 14027415695) (lf 14027415695)) (node (lf 16175194321) (lf 8191183122324250886182) (lf 16175194321) (lf 16175194321))) (node (node (lf 151734215417860) (lf 1144046257351671920) (lf 151734215417860) (lf 151734215417860)) (node (lf 11216124826914795094032) (lf 1130500273559961622) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 5903633724897170210836) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 7969930291925018607676) (lf 3227913) (lf 3227913))) (node (node (lf 10805797005) (lf 131953073193006) (lf 10805797005) (lf 10805797005)) (node (lf 4094124077) (lf 124809335046180) (lf 4094124077) (lf 4094124077)) (node (lf 17114587295) (lf 7674674279463350894614) (lf 17114587295) (lf 17114587295)) (lf 3309885))) (node (node (node (lf 1613957) (lf 95666571755566) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 1144050657277231162) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 1130525566220091472) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 7305766425083811184672) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 1080959578684653614) (lf 1171471) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 1022435872064864268) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071971074081079438) (lf 999920072951316492) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056403) (lf 1044956070969933862) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 1144008871808253996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 1022405086678351898) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 990883187419037716) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195157) (lf 1044956072580546622) (lf 3195157) (lf 3195157))) (node (node (lf 14832279693) (lf 1080966177230815290) (lf 14832279693) (lf 14832279693)) (node (lf 69823216672815) (lf 1022418282294476848) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 990906277297782806) (lf 123710025179297) (lf 123710025179297)) (lf 3490135))) (node (node (node (lf 335889) (lf 15302295559) (lf 335889) (lf 335889)) (node (lf 8486285992611741450374) (lf 16644784218) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 6936615359831718608908) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 8191327234213792120864) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 131951999451190) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488437388) (lf 1022425976594284558) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432137) (lf 6125039686479826386958) (lf 14027432137) (lf 14027432137)) (node (lf 136905775456473) (lf 990900781484392496) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805780631) (lf 8043744281021662281772) (lf 10805780631) (lf 10805780631)) (node (lf 846777897163456660) (lf 1022407286104293408) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610379350171) (lf 990906277163565076) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244321) (lf 1044956073788506192) (lf 3244321) (lf 3244321))) (node (node (lf 105014032031887) (lf 1144034164200161370) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 1022424879901212728) (lf 1564833) (lf 1564833)) (node (lf 1859747) (lf 990883187821690906) (lf 1859747) (lf 1859747)) (lf 3539303)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 10805829777) (lf 16107044918) (lf 10805829777) (lf 10805829777)) (node (lf 112713432342723) (lf 1022424880303865918) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 8191093047033168429088) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 1867911) (lf 1138699) (lf 1138699)) (node (lf 12416524453) (lf 1035953272982913110) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 6494001588452941152268) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974511) (lf 990910676283883556) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 1008923974879150166) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 1022435872601735188) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 7010609502809062080526) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040049) (lf 990906279579484216) (lf 2040049) (lf 2040049))) (node (node (lf 12550627475) (lf 136351119228974) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371881812010) (lf 1130525562998865952) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 15101321435) (lf 990882088041611286) (lf 15101321435) (lf 15101321435)) (lf 3309873))) (node (node (node (lf 1597579) (lf 98967589584903) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (node (lf 14430052551) (lf 1044959921273897028) (lf 14430052551) (lf 14430052551)) (node (lf 8855486620552901755048) (lf 7010591498306157215776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887652990688889487364) (lf 98967590518828) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550791339) (lf 1022405085738827788) (lf 12550791339) (lf 12550791339)) (node (lf 16040845521) (lf 7674701295563557027852) (lf 16040845521) (lf 16040845521)) (node (lf 16175177905) (lf 7674701309857208188966) (lf 16175177905) (lf 16175177905))) (node (node (lf 810731505810817156) (lf 95669054717996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702697) (lf 1130507970141470742) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 990874391325884436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178765) (lf 8191327249606954909756) (lf 3178765) (lf 3178765))) (node (node (lf 12684845205) (lf 9371954891426951331886) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 1022418281623388198) (lf 1548475) (lf 1548475)) (node (lf 53332690018337) (lf 8560117995003019984918) (lf 53332690018337) (lf 53332690018337)) (lf 3227973))) (node (node (node (lf 319495) (lf 136351119892526) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 131955086458956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 1022439175700070488) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 8191210140623480274976) (lf 1958115) (lf 1958115))) (node (node (lf 96217938927759) (lf 102266662273082) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511141) (lf 1130525561656688652) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 7674512145478718750734) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8560118009296671146032) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 8264979109117012951084) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 1022413882771505178) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454570696) (lf 990888684977258516) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326229) (lf 8560181070686570725444) (lf 3326229) (lf 3326229))) (node (node (lf 990879889287708812) (lf 14631207002) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325179) (lf 1022424879364341808) (lf 17114325179) (lf 17114325179)) (node (lf 15101305049) (lf 8191327228716233981974) (lf 15101305049) (lf 15101305049)) (lf 3277145))) (node (node (node (lf 598057) (lf 119855827861558) (lf 598057) (lf 598057)) (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 6051198665889813790732) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 8191102056431446442020) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 981886983952089146) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994319) (lf 138003474399246) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 7674566188674247294990) (lf 15101206729) (lf 15101206729)) (node (lf 136904835801273) (lf 8191291214212866113584) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416393365) (lf 9371927868729675431980) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 1130500274231050272) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 8191327227616722354196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 1044957174105440350) (lf 3195173) (lf 3195173))) (node (node (lf 122606218043535) (lf 126459139489894) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548449) (lf 124809335210040) (lf 1548449) (lf 1548449)) (node (lf 130307497435301) (lf 990888685379911706) (lf 130307497435301) (lf 130307497435301)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 10805829777) (lf 126459138850870) (lf 10805829777) (lf 10805829777)) (node (lf 918844288368394372) (lf 1022435875420307518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 7305658338692754096160) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 2031749) (lf 9597722763) (lf 9597722763)) (node (lf 15637881001) (lf 1026943874973302874) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 8191102043237306908684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 6789194543922755797030) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 125358956593242) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1130525562193559572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1540282755446259734) (lf 7674701296663068655630) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 3195139) (lf 999920075904106552) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 8855274920576303972398) (lf 14698373275) (lf 14698373275)) (node (lf 105015911211163) (lf 1022413883442593828) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 990883187553255446) (lf 14967070935) (lf 14967070935)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 125355868651527) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 9371909862027747311674) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 138003474858054) (lf 15503909063) (lf 15503909063)) (node (lf 909421) (lf 8191183119025716002848) (lf 909421) (lf 909421))) (node (node (lf 9887797121270329483268) (lf 136350985863212) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6862972516324592599178) (lf 1022413881831981068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13624729743) (lf 8560172032700990390284) (lf 13624729743) (lf 13624729743)) (node (lf 132506789224625) (lf 8560145025396877279270) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777027746147745798) (lf 918833291573428268) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11879686289) (lf 1130517865746268182) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 7010483405318030360596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293453) (lf 8191246185913173721150) (lf 3293453) (lf 3293453))) (node (node (lf 14832607387) (lf 1144050656471924782) (lf 14832607387) (lf 14832607387)) (node (lf 12685058221) (lf 1022425978204897318) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315872) (lf 990896381692985366) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211591))) (node (node (node (lf 1368199) (lf 12080037895) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 15302574166) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 138003609256030) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 8560172043696106668064) (lf 1859787) (lf 1859787))) (node (node (lf 10671480971) (lf 139650057617534) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577741) (lf 1022405085873045518) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 7305586271203111387150) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130775) (lf 8191201142220318539824) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 117659287601196) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447589) (lf 1022425977399590938) (lf 103916265447589) (lf 103916265447589)) (node (lf 9150593986187843141784) (lf 990895282047123476) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3277079) (lf 999920076709412932) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853150860) (lf 16107602032) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551866527) (lf 1022435874480783408) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272273) (lf 6493974574551758274586) (lf 15101272273) (lf 15101272273)) (lf 3318163))) (node (node (node (lf 1384583) (lf 981886982408585274) (lf 1384583) (lf 1384583)) (node (lf 7046766631) (lf 16107995248) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 990874390789013516) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 990888686051000356) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715087) (lf 1144016570537721914) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 1130491477332590612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579145) (lf 990882087504740366) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056379) (lf 999920075367235632) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 837768498414829614) (lf 14564139161) (lf 14564139161)) (node (lf 1405154423445192728) (lf 1022421579755667488) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224371956933029609626) (lf 7674539171474529533974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407)) (node (node (lf 8191210140627843104918) (lf 139654621200510) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 1044959920468590648) (lf 1450145) (lf 1450145)) (node (lf 1044961022799544484) (lf 8191210137324945391642) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 102265185058823) (lf 1138821) (lf 1138821)) (node (lf 1319057) (lf 112162668904506) (lf 1319057) (lf 1319057)) (node (lf 1026932878649892996) (lf 1130525565012131902) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835916005) (lf 6789194540624220913696) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403045515) (lf 1035947770123173978) (lf 10403045515) (lf 10403045515)) (node (lf 3959791659) (lf 9372026973210245202010) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 7969786150348663422988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 8191147093527231856678) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 1144037461258649696) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 1022405086409916438) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881991) (lf 8191291195521168441358) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 8191210156016643063868) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 9371864819434403758126) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 1022424878559035428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612319) (lf 990888685111476246) (lf 140202699612319) (lf 140202699612319)) (lf 3359035))) (node (node (node (lf 565253) (lf 1144008872278605868) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 1035953271103864890) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 1130522267685158992) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 7969840204539308245024) (lf 909355) (lf 909355))) (node (node (lf 11611021453) (lf 837765198806204462) (lf 11611021453) (lf 11611021453)) (node (lf 33538393350157) (lf 1022424876948422668) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040648847) (lf 8191291194421656813580) (lf 16040648847) (lf 16040648847)) (node (lf 2023651) (lf 8191291208715307974694) (lf 2023651) (lf 2023651))) (node (node (lf 118207768879251) (lf 837764092583657516) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 1022439171270885398) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12691792317210438467608) (lf 8191075026037589147668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244303) (lf 8191291221909447508030) (lf 3244303) (lf 3244303))) (node (node (lf 12684894349) (lf 918836590645182522) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 138003474595878) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 7674737329858134196246) (lf 15101321437) (lf 15101321437)) (lf 3244369))) (node (node (node (lf 204807) (lf 1474567) (lf 204807) (lf 204807)) (node (lf 96218610196643) (lf 123159932829786) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564335817) (lf 1130531064717836382) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 990906277968871456) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 119857371365430) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 1130500273023090702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226405969936) (lf 6125012664882062114830) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1144050661371723990) (lf 8191210149419573297200) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3825475609) (lf 126455380754476) (lf 3825475609) (lf 3825475609)) (node (lf 846777897163571364) (lf 1130522264061280282) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 190221820583962) (lf 8191210134026410508308) (lf 190221820583962) (lf 190221820583962)) (node (lf 3195163) (lf 999920076843630662) (lf 3195163) (lf 3195163))) (node (node (lf 105014166282391) (lf 1008923976355545174) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819308721) (lf 1044959919931719728) (lf 12819308721) (lf 12819308721)) (node (lf 8302034753247350751392) (lf 8191075029336124031002) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3514795))) (node (node (node (lf 1384581) (lf 125358016397319) (lf 1384581) (lf 1384581)) (node (lf 3825606697) (lf 16644882534) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 7674566187574735667212) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 8560118002699601379364) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 14631026778) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221927) (lf 1022418280415428628) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 990883187016384526) (lf 14698602707) (lf 14698602707)) (node (lf 210015244632126) (lf 7674701319752812838968) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1270046982567772170) (lf 1080962878293278766) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416622745) (lf 1130512368859136032) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 7010483406417541988374) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 1318945) (lf 1080966172666970166) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1022425979681292348) (lf 13356277955) (lf 13356277955)) (node (lf 1612349146718330950) (lf 8560226083593100328986) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 1297089471455625232) (lf 14630469686) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8338874188302428700867) (lf 124809335242812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 7010501426313609642016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646745) (lf 14630838362) (lf 1646745) (lf 1646745)) (node (lf 12416524455) (lf 8855419057754612645974) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 7969732107153134878732) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 8191246171619522560036) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 2031774) (lf 1543675923) (lf 1543675923)) (node (lf 105015105904783) (lf 1022425976996937748) (lf 105015105904783) (lf 105015105904783)) (node (lf 981902380672499858) (lf 8191147080333092323342) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089209) (lf 990900782021263416) (lf 2089209) (lf 2089209))) (node (node (lf 10671579275) (lf 1008901980485500974) (lf 10671579275) (lf 10671579275)) (node (lf 1116994424494424216) (lf 124809335013408) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701915) (lf 8560009908611962896406) (lf 69825498701915) (lf 69825498701915)) (lf 3211569))) (node (node (node (lf 1597575) (lf 16644292743) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504451858438) (lf 124809335308356) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136904835899561) (lf 990888685782564896) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 1144046255204073479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 1022398488668962828) (lf 12550774955) (lf 12550774955)) (node (lf 14966988999) (lf 7969840193544191967244) (lf 14966988999) (lf 14966988999)) (node (lf 16175194289) (lf 8560118003799113007142) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268876947) (lf 139654621020286) (lf 10268876947) (lf 10268876947)) (node (lf 11216124826914660876304) (lf 1022418280549646358) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415255) (lf 6789077440436839301140) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 990906279847919676) (lf 3260681) (lf 3260681))) (node (node (lf 12684894363) (lf 16644423726) (lf 12684894363) (lf 12684894363)) (node (lf 173726931304492) (lf 1022439172210409508) (lf 173726931304492) (lf 173726931304492)) (node (lf 9371954918371161194654) (lf 7969822184643240591382) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309887))) (node (node (node (lf 1105927) (lf 837765192095219719) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 119860458373196) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 1044959922079203408) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 7674701306558673305632) (lf 2056429) (lf 2056429))) (node (node (lf 1215980696489771014) (lf 136351120080942) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 97318390292645) (lf 124809334849548) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065159822) (lf 1044956069225103372) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056371) (lf 7231952435987167510576) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 7527109346167288709164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824083) (lf 1130491477735243802) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 8191102047635353419796) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227925) (lf 8560289153779092930622) (lf 3227925) (lf 3227925))) (node (node (lf 14832607381) (lf 1144016572014116922) (lf 14832607381) (lf 14832607381)) (node (lf 1432179320012849198) (lf 1022420481317765168) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101321425) (lf 8191291199919214952470) (lf 15101321425) (lf 15101321425)) (lf 3178841))) (node (node (node (lf 598033) (lf 15302295687) (lf 598033) (lf 598033)) (node (lf 1035920284480454790) (lf 139652607492186) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679563) (lf 7674485122781442850828) (lf 1679563) (lf 1679563)) (node (lf 7584194605) (lf 999920074293493792) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 139648580960310) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 1022431474152505358) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 6493974567954688507918) (lf 15101206733) (lf 15101206733)) (node (lf 16712016089) (lf 8560181059691454447664) (lf 16712016089) (lf 16712016089))) (node (node (lf 12416393367) (lf 8265105209906579554348) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 1022408385615937568) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733439179) (lf 8191291198819703324692) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277089) (lf 999920078051590232) (lf 3277089) (lf 3277089))) (node (node (lf 122606218076303) (lf 125359359426656) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685090993) (lf 1022431476971077688) (lf 12685090993) (lf 12685090993)) (node (lf 130307766132933) (lf 8191102050933888303130) (lf 130307766132933) (lf 130307766132933)) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 1319071) (lf 2031670) (lf 1319071) (lf 1319071)) (node (lf 125907571876035) (lf 1130512370872401982) (lf 125907571876035) (lf 125907571876035)) (node (lf 8781695141208057757862) (lf 8560027928508030550048) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1006739467) (lf 15435874309) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 1144039664040001622) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 7010510422517748121612) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 8191327236412815376420) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 125358688157782) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 124809334915092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 7674692289463813898254) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040033) (lf 8191291218610912624696) (lf 2040033) (lf 2040033))) (node (node (lf 14698111123) (lf 1144009971319881774) (lf 14698111123) (lf 14698111123)) (node (lf 1414164371881811994) (lf 1044959918857977888) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 15101321431) (lf 8191093041535610290198) (lf 15101321431) (lf 15101321431)) (lf 3326257))) (node (node (node (lf 1335443) (lf 918828887084204039) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 8043744288718243676218) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 1022431477910601798) (lf 15503794375) (lf 15503794375)) (node (lf 9150634525732254580904) (lf 7674674284960909033504) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887797105876965343236) (lf 94568603631660) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11745452171) (lf 1130491476795719692) (lf 11745452171) (lf 11745452171)) (node (lf 14966988943) (lf 990896381021896716) (lf 14966988943) (lf 14966988943)) (node (lf 132507057660081) (lf 7969849215037097885734) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 8043564137036567134252) (lf 1237015) (lf 1237015)) (node (lf 11879702673) (lf 1022424877619511318) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 8559964871516177481748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 999920076172542012) (lf 3195149) (lf 3195149))) (node (node (lf 14832328853) (lf 1035953270298558510) (lf 14832328853) (lf 14832328853)) (node (lf 103916399665325) (lf 1022420480646676518) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332689952801) (lf 990895282181341206) (lf 53332689952801) (lf 53332689952801)) (lf 3260741))) (node (node (node (lf 581639) (lf 1144009971790233646) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 16644669516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 1130525566756962392) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 8560145022098342395936) (lf 2056431) (lf 2056431))) (node (node (lf 10671497359) (lf 1474718) (lf 10671497359) (lf 10671497359)) (node (lf 97318390243469) (lf 1044959917515800588) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 990873291411587086) (lf 53331750395977) (lf 53331750395977)) (node (lf 1126035161941164210) (lf 7010609521500759752752) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1677910037) (lf 9371783753541599313964) (lf 1677910037) (lf 1677910037)) (node (lf 103915996995749) (lf 1022420479841370138) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 7674674278363839266836) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 7969930296323065118788) (lf 3162391) (lf 3162391))) (node (node (lf 990895282853200020) (lf 15033860192) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819226783) (lf 1022425978875985968) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 999920073622405142) (lf 15101305041) (lf 15101305041)) (lf 3359067))) (node (node (node (lf 79791760605869320014184452) (lf 131948911968263) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 16644833376) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 7231790286609372577804) (lf 1663171) (lf 1663171)) (node (lf 16175177933) (lf 8560036937906308562980) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 1008908581716361274) (lf 5436088337) (lf 5436088337)) (node (lf 34637770711055) (lf 1022439170734014478) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948553) (lf 990879888481452046) (lf 16174948553) (lf 16174948553)) (node (lf 1121531562716496056) (lf 8560226095687728234544) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563877013) (lf 9371954890327439704108) (lf 14563877013) (lf 14563877013)) (node (lf 1396149973103861798) (lf 1022418281220735008) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 122610245001371) (lf 999920073488187412) (lf 122610245001371) (lf 122610245001371)) (lf 3227941)) (node (node (lf 122608365592719) (lf 16644866228) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416589985) (lf 138003474743352) (lf 12416589985) (lf 12416589985)) (node (lf 1062977070778040516) (lf 990893083426488346) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 94568603549703) (lf 548883) (lf 548883)) (node (lf 15100813471) (lf 139653278580790) (lf 15100813471) (lf 15100813471)) (node (lf 8412634141899923931268) (lf 1130522266477199422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 990883188224344096) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403029131) (lf 2031751) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123428) (lf 8855446081551400173658) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 7010555458514021908492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2089199) (lf 6936768496512700645414) (lf 2089199) (lf 2089199))) (node (node (lf 12013723795) (lf 1144034162723766362) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 1044959918052671508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110882003) (lf 990896381156114446) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227907) (lf 1044956072177893432) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776339) (lf 1116994973846683694) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816351084699) (lf 1022418281489170468) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245099679) (lf 8191102048734865047574) (lf 122610245099679) (lf 122610245099679)) (lf 3227961))) (node (node (node (lf 106501) (lf 1035922479140667399) (lf 106501) (lf 106501)) (node (lf 10773096719422698307588) (lf 8265123232001670463546) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466154191170060422) (lf 1022439174492110918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 8560118000500578123808) (lf 893003) (lf 893003))) (node (node (lf 11610988683) (lf 1144008873956327468) (lf 11610988683) (lf 11610988683)) (node (lf 1417261) (lf 1022418279878557708) (lf 1417261) (lf 1417261)) (node (lf 14966939791) (lf 990900779068473356) (lf 14966939791) (lf 14966939791)) (node (lf 16174948529) (lf 8191237165519779430438) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517546404981246148614) (lf 12081004588) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16174686381) (lf 1022435872735952918) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 7674566191972782178324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326221) (lf 8560181067388035842110) (lf 3326221) (lf 3326221))) (node (node (lf 10805747853) (lf 102266661453878) (lf 10805747853) (lf 10805747853)) (node (lf 1548469) (lf 1022431475763118118) (lf 1548469) (lf 1548469)) (node (lf 1585320401457250336) (lf 8191210135125922136086) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260743))) (node (node (node (lf 1630343) (lf 102266661453829) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 131955757547606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 127558584336488) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 990900780410650656) (lf 1859755) (lf 1859755))) (node (node (lf 11745222795) (lf 102265185058870) (lf 11745222795) (lf 11745222795)) (node (lf 103915460010125) (lf 1022407284896333838) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192721) (lf 7674521152677973508110) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114783975) (lf 7674701315354766327856) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 119858310889516) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447573) (lf 1022431474957811738) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867454455960) (lf 7674701299961603538964) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293463) (lf 7969930297422576746566) (lf 3293463) (lf 3293463))) (node (node (lf 88521357615255) (lf 2031796) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019321196232862) (lf 124809335144496) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709622460577) (lf 7010483408616565243930) (lf 123709622460577) (lf 123709622460577)) (lf 3375457))) (node (node (node (lf 1646727) (lf 1080966172666970119) (lf 1646727) (lf 1646727)) (node (lf 3288670245) (lf 2031844) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 8191029985643268849676) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 8191147092427720228900) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456911) (lf 13691502668) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510375) (lf 1022408384810631188) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556881) (lf 6936723447322287325198) (lf 123709085556881) (lf 123709085556881)) (node (lf 25502253116) (lf 1044956071641022512) (lf 25502253116) (lf 25502253116))) (node (node (lf 7969822190145161576596) (lf 12081020974) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405154423445192728) (lf 1130507970812559392) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224362949183415074970) (lf 990876590483390486) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227943)) (node (node (lf 8191210140627843104910) (lf 12482723894) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 855787295642878112) (lf 1022421581634715708) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1062975421309026468) (lf 990900780007997466) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 1294471) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 9371864826031473524794) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1044959920871243838) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 6936768493214165762080) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 136354072682586) (lf 11476787339) (lf 11476787339)) (node (lf 3020251147) (lf 1144039664711090272) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898083468) (lf 990888684440387596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992464) (lf 8560081975002093977638) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 126459139309670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 1130491477466808342) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653084887) (lf 990910674807488526) (lf 135804653084887) (lf 135804653084887)) (node (lf 3547567) (lf 7969885255928744820796) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868939) (lf 119858445107246) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 1022425978070679588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587351) (lf 8191147084731138834454) (lf 17114587351) (lf 17114587351)) (lf 3391803))) (node (node (node (lf 1155205) (lf 1144008871808172039) (lf 1155205) (lf 1155205)) (node (lf 125906229436579) (lf 1080989267377651770) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 124809335406672) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 990895282852429856) (lf 614443) (lf 614443))) (node (node (lf 13758505101) (lf 918829992099020846) (lf 13758505101) (lf 13758505101)) (node (lf 33538124849165) (lf 1022425976460066828) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845455) (lf 8560226075896518934540) (lf 16040845455) (lf 16040845455)) (node (lf 2023635) (lf 990910676418101286) (lf 2023635) (lf 2023635))) (node (node (lf 118208171548823) (lf 11543167020) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 1130525562327777302) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205854838808) (lf 8560009907512451268628) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3260687) (lf 990910678028714046) (lf 3260687) (lf 3260687))) (node (node (lf 14832377997) (lf 12483723322) (lf 14832377997) (lf 14832377997)) (node (lf 34638576148527) (lf 1022439172344627238) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212065) (lf 990900779739562006) (lf 123710025212065) (lf 123710025212065)) (lf 3260753))) (node (node (node (lf 335879) (lf 1474695) (lf 335879) (lf 335879)) (node (lf 127004935774371) (lf 15302606938) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638077641) (lf 5903597691702104670220) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 8191291205416773091360) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 123155906297910) (lf 1140973581) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 1022418280012775438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078755344) (lf 6493947546356924235790) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16712130793) (lf 7305793455477668479024) (lf 16712130793) (lf 16712130793))) (node (node (lf 5972959257) (lf 131952938975276) (lf 5972959257) (lf 5972959257)) (node (lf 846777897163571348) (lf 124809334964250) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1558297154224209946) (lf 8560145015501272629268) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 990910679236673616) (lf 3244315) (lf 3244315))) (node (node (lf 87421577519247) (lf 125358688338006) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819308705) (lf 1022420481854636088) (lf 12819308705) (lf 12819308705)) (node (lf 1876195) (lf 8560009910810986151962) (lf 1876195) (lf 1876195)) (lf 3408231))) (node (node (node (lf 1253521) (lf 1035940073541779532) (lf 1253521) (lf 1253521)) (node (lf 7046832169) (lf 16644964464) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 990879888347234316) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 7010609514903689986084) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 15033679968) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155279) (lf 1022420479438716948) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 6789194530728616263694) (lf 14430134467) (lf 14430134467)) (node (lf 210015244501054) (lf 990896383974686776) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1270064574753816586) (lf 1144013273076580398) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16711622837) (lf 1022431475360464928) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 7674566193072293806102) (lf 15101305037) (lf 15101305037)) (lf 3522861)) (node (node (lf 158331889188880) (lf 136351924568118) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624713411) (lf 1022431477239513148) (lf 13624713411) (lf 13624713411)) (node (lf 1612349146718330918) (lf 990910675612794906) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p28287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc2bc45718de615c22bbc6f30aed08ce2f28232880f178c20346138bc2184a0a2c0530289051e02981468297014c0a5414980a6052206dc05101b5030e01f80c2825b0104096414380a6050a2f8c5df0be117d62ef85f48c231784308460f8bc2183a306c5e10c19182e2f0860a8493010c124425180860942126c0430499093e021824e882f011420b4415808a105220dc045083510660228418883b011420e43998dea0e621cdc6f507350e7637a839c873f1bd41cf45f38bbe17ca2fbc5df0bed428602190a0a0871bcc821501580aa4052050c0db013e028432f50b7886e178c20186cea16b1b3c08f90aea167195c15982b10d9e42c627f8501006942be32b90ae9f7b056c01e8fbca15f1954053900ca15b07540e78097018542ae02b852ea153179432b824d05bd429e23980d5014d42963468467098d428e2a5852ea14301d4012824c8bff1a1412a85fea13f0cdc172509d82b23f923bec7f50ef9426e3ad817ca133162c2ae50978b161bea84ac3490d9d424e15083bf07194246020804306fe0edc1b2508f84de2f0a83ed07d00dd4236037907d01691ce602487fb0e72031a845c767040d17f634185fca1131da427047258fee1c9403747698f8208043d48768a10f138482fd05f00dd41860379061046d42160b3808aa107147429281f88f8f1f1c3a7c7fb0e9d1c9e393806ea1030804836d06d0ea53ef683f81230f921d163fe87448e5f1cbc7de8326a0ff11142a1507da0d21c8a83dc76504111d063c687d50e8141e60838134a0ef05a40a147f983fe060e0c1872e8f231fe43c850758b0207523e5c7f70f9541ce3b090718ff61ce2837c2010f9641b63fb8764a0d71a0c26384c50b06107c38187e10bf941a63fe872ea0cf0dac7f2506581fe022a831c72f0ffa1d42542c587150941863b687228e4f1c9c09187ed0e91417e39287f70f79417602883168edf1fdc3b7505b81f2022a82cc1750115415e19d83390115415613b8236a0a7410c2bb865f0a0a140c1549051854a00d27c8c1891f21413e0d381b51c9541361e086fe8f871fe43e1504b8202022a3d1c7ab0f451f8e3fa87e2a0930f041c650478b0a156a822c6830df5410e32a86c90aed4106238865ea07f1a6432f503d89d2131281dc46709293dc622d808a9edf1bd47b7839f1ee20d141a39012a07305f481bc7610eb71fec3ad50358ece180e301806e9edf1bd432e82b105663dba819c7650f2f1fdc3cb479b8faa1e6a815c67f20551fae33f86fa8c831fac32050118ce211c481048018dea1b341a28347202215e238dc71b100140c62329004a05f1bd415683c9073940b606c84c6a0571f4437d47db8cee1f6a406c2a707661f6e06082e08f9f20343e747d1901e1c6c3e8855c8e3b1c743ed4fe380de3f8c1bc5029822a052a2a8c31907ed15362a680870aa1409e37a83d50e09409637a819b201514d63f786a28a5f14d435f852ea0471a1c1e286fca0431a3432f501f88e611bc01a501d8d061bf280dc5e10d2610d436d8612a0331e0c37b501785120a0c2f850158bc2179413247d38e3a1f4a401c8030fa1404e23b901188ea00d2807c46d08d200d27cbcf970fa11f863f08810a01b178c2f28034a01713f42cb8578a0133dcc3f750078cee3f1a802c80f0e361f442ad50038cfe1bf2800c22f04d53fce06c82ad07a60c4a405c5df0cea3f1a3c1cff310151c7e38f87828fc31fe43f04fff85420bc27fec29b06360bc27fdc7031fdb3fb41784ff987720b727fbc0c105c53fd615083909fe720343ff47818fea1e027f8c2a107863fbe17a87031fdb1e043fa88129fd7098c34a82669fd304340964fe780aa098c34a8fac9fcb0ddc0378fe38f32180e3f6872685fb015430182fd04c93f860218283044e09327efc74503071ff43b141818306003c0c04fdd81ce07fa088c11302221b3a7edc007001205f27ecc33f07313f5e28b851f0d9d3f567ea8e1d050238aa7eac27d04fe38da7e9c04102da022a7e8c60508aa3ee27e7c22704950e3e1d2838e9cb739142208e4e9cab0a1414182dc9ca319cc337862c872b0e5472d843b1ca90e5622084471ca10c0e18183951f9b08b415a4fcb89663f2421b84a707fa12527e4c44f08a212527e3c6f5054e197a7e2c4670cbd381613882771c09383e7e28e1b04de383a7e2c27504f638127dcc0551f713f0e02a828701153f062b7865e9f7f11ac32f4fbd8ffa1e1a7ddc083010201c47dcc267006610da2e1c5c31f6f1ac427d4fb580ae11540454fb3836e06f41b14fb187c20fc47104faf88be1ba435886308edb1ff43b64fad8506015411382669f57015414282689f53004c003800100de108439087b38ff61eca7d3c383070a022a7d2c45f01153e8e1e58f929f4301fc2a74f9f8d32132a3cec80d0f393e761c88f9b9ef21bf27cccf810b653e5e38d880e8c5718ac2bc4f95886200d27c9c6f51f230a9c1d5839c9f1f03641894f8d8de615f40c5859b08e215d22f7c5df0bdd3e2e3a987f70e793e26379846b0aed3e1e06c81f69f0b1bec31d855a9f070dfc1af4f819ee61f5a7bfc41100693df637984fd0b2a11c42b84f7b8de613f42ca84710af10e3e1c7879f8f3e1c6c40786fe9ef3203c7bbc8030f3d3dd631a86fa9ee720344054f718aee1b341cf4f6f8aee18ae2818505006918a631480890c55) (ReplayFast.packedGroup 6 0x45ac23c848709d631ec7b8808f05120a3c1498e131c0e388417582bb22c61cec058516b887e39142228e4322d310e48abc3fd0829006600c8e49088a390c21f8e4507fa10e420a80191c92111472184491c8e120c7254729895633aa2fcc74502450066036843902d205d46be8e2d0032455c723843d0886112c7228e431c9e3f2c21986050bf2384c1b584190bd6381c112823904b61ca43b551678eba1d2a8abc5d522ae0064373854ca2cb0ff47e5861d0831455e03384391c9e396c22384ab1c8633ac1fe841508f2121c63d9133811e455a39dd0690e7510a609191330269006603f854722ca152c28481691afa05bc69a8107010a01ac033847922d2390c8b58e47090e31ec00c8e5b095633ac04791590fe50066274850900d601b421c91670c6218cc72285f90bd6381c09187430e921ecc3b88429003208e28b5c46722d2390c2a581751c5a05a46be807300f6021421c8b7516ee10f42258e451c9e1464291851d07fa10d472886310d9e1a34852865f013e08c401a811b068607d41338e1306d6232a8b4c54b010a10e4223843b0886393c7228e4722cf10d42748630a2cb10e48b391651f6e391a8b2c439087a110c8b28e44a2cf10e47278e5b088e459621884151c85458e04780c8a2c3122c2418c7b1c8610ec72284ab19d611e48afc08f00ce455e06391570e7545763738630a2b7042c0bf81350ea61d7a8acc75122af41a405751558dfa3de41c6501d88e2166c2bc4f95a162407429681411f29454e145824ca2a30a3412551098b0e44227b8c0451ee1453e301806f0eaa1e9c09b80170841421e22485b101de421a8a6c5eb08393cb604a80c29e4b13f42984e3d9e5a3c942d78e3c952b16242c58a94a29730242d58c00a293038c0708e22a28f024c063514581de039467344df807200f401d8d4089b3136403384dea28711246235141a1fe032a3d2c7230f4a186289fce27227b3bc42d88eeaa03b42c429845fda03a1f842fe4fcb889e3f2a547c225046d2a26167824a950b2a3c5428a88a27717bc2098fcaa2730a9c1ce513782ca052289ac12322671d143a8513184f6180a897c7330e9144b608a81449ff71a1c7fd512b8d261b6c21a860aa25311843195127875643b2892c2a30625448e07380b4a243091c1b1511f8762442a88ed01f0cbd446e3c491198f2e0de288bc46721cb1a4c8725115812a00d2889c6d30c2526ce34389b2a20b0f24882511182c6050a887c2470be144363f085fea2170cfc1cd51098fa21bfa883c2b3073944161568fd8a207030433b82a306560b82880c0ef206b40d40ff50ff8e4a1cf287ec65d05c143ee0b48148a1f30a1c13450f78d2e1c1287ac07f09f5431e19f835e87670ecc86350f382ca050a878c2470cea17da877c46b21bd43b61538398a1d711ac2be8576a0bf0cfc36744dda0be1372874c2a71fb1439e11e82dc8c231b4c30850e5886a13027ecc3a91fb1438e2008414a1c30f2485f50df8cee030424d4f859ee63e12289c539083e144a308c61d0c161844321869521af405c86b8262a1bb1a5430550db8456092286cc195075a3dba86bc2270be143561448262a1a708bc13150d188161ea403750cf81421312209c673082617ba866c09d01b5432e0b38142a19305d42ab50c7854e0e7a862c3b1073d430e18983150556099a860c7750e4542fe1568398a17b1c8c3ba8324a177091c1ae50b98e9e1c62854c4e708ce130284fc32f065a022a846c465208d41e6232855aa0ab0a2c1285053852618b219ac3350666022a7fec11502853fde3918775064d3fd6297852d0a02050a7f8c4fd0ae1130e32884c29f970ff421b4fb1806e42327cec6f320a5028602880a08ffb177c854462b8de618aa3fdc6871fe1170e22e85c28fef015c7e547f587823e723f9c04b20f11fb6338909e8fd300ec82a47e78d023ff23eec6771fed1f561df8ff48f7f0fcc7d84239807608e211bc03b046d102e01e840a816300dc05840b3806e02ca056c037015902be01b80ae816b00dc05a4137809604da09ac04b026904e602581388267012c09940c980920322063c049018d032e02480ca84b3013412c425b809a096a12bc04d04ad049601c8124824700e40914423809e108a212c04f0849108602784208853013c2144427809e109a3d7c7ed0f5d1de63f687788ee31fb43b847338fda1cca3c5c7ed0f151cfe3f6873e8f6f1fb43df47ad8fda1eda38bc7f70e2d1eae3fb87ac8eef1fdc3bb47538fee1d4a3a3c7f70e8d1dfe3d5877e8f8b1f743e246418fea19023d8c7f50fe51ea63d487b08f831ea43f447bb8f521f023d3c7a90f751e963ea87e68f1b1f543d3477b8faa1e923bac7d50f191dce3ea877a8ebb1f543b947158ffa1c52395c7fd0eb91ca63fd877480df1cac03747238e5201ba390c72300dd1c66390806e80371c6400d47178e2e006a38ac715003541de0299076a14b13a4852480d8cee20327c8c6f51f21400602a900085fb0a1417e4fe785063f9a7f5c0551fd5405e2ef90169fd301047f44ff38d323fca814c0532051402e379900a9fb31bd47ec4fcf85063f3a181c0a306053f461448fd09f5f0a547d7426380aa098a132c05504c9099e02a826684d70154135443780ae10da382c6f10e0909a602a82688497010c12545758de615d22b9c6f30ae50e8637a83a08af3)) (q (ReplayFast.packedGroup 6 0x192c18951e3845e0d228f0cfe123a2477e33a85eea3bb05a42928146a3b70ff420c51d988e2131a8ebc2070bf21d8a8eac28704cd474e0868163028d3fa60b18fe8a3a3089c1244e9785de3a5a8e7c34505620e6286ac61321aa182a8e6c5f7051e17ba8e5c673082217da0cfc19f220d3a0636986ce995732ac74082bb1da9472637186cea38f19bc27a840d0931471635b83f69edf06542be8f6ea38703d486641fb80a601440fd51bf833620048df51c1a37a0e7a8dfc19b237a0e82400c6cd100146f632e82b1056618aa8ddc46b0ae146e61468250a36f00bc12650278d2e169481351b5805e098a8d9c167029146c603f8142900315e423b8800a35f10d436d852ca0f71c9483d51ad8cea0b82812d025033619741d051ab88d6402a8d4c0e9064202b483487868c7b1bf431e838ca34f0a3c12851a588b610728d1c61d0ddd468633f866509a61a7a8cfc61506321a828cec6c106b9466e123867505b946661a1812906bd465e3398495093a17bc07e86270c4a022a8cac2e505c208f41548034a3271afc3775191a0121bea887c675221d434e31190d30c25463e27d80f90995463607081fea317051c8c4c119022e1b3a8c3c02f03b643ca8c1d0ef0e3145f60b48525028945be32186510931127e31691130c65124e24f8649092d120624984810cbd1da6077876909b545ae1a282b1073d45a6091837522c31e6c3a5474d88760fec091874d081509662fd8258a2bf19d42f8515982ce0a1c1c34fc5883210543398fc4a1df1d3c0994e51806e03ac38c4dc18c96197424d485186b204b2423c4550c0a39447e247598f4e1d62264c12106c22742261c4c309911dd6027804b1b811a46348870486471c8c3ba83229087214442383c110851ea620587a90e6d3cb604285549cb7040427d4e45891613ea721c133002a095a716c57d21dd31ee321865109351d363d4874c8ebb024c39c472988821c92372c6490cba0b722e1c37b07ed154e23e848d0cbd0d6e13c803b0096054c301406b82b6041c2878136803310e40358e2100320404723843d0886391472183fd06b61052250c46709350d6e23c806b1c42006407d8c7b01ee457c675401980d6388400c843906b6390c223843b0886393c7228e4705261ad47da803f0aa612a425584a122c212743258e510cee181418b833c8aa70d6c72184471c9e01ac71084431c8e1ad48b58e49087213de2ea84fa86b701ac7108019008a0d6c723843d0896391472782931f690d6e022806b1c42006421c835b0526022c21c916b1c92009c00c841509ce45ba1adc04500d6388400c84391cb6015c1fe808b051645a424285f1083101ae2a98e45087a391c0358c7b0876390c24380fd06b645ac72485c309ee154c722843d1c8e01ac63d843b1c86121c07e835b22d6392400c84390dca014c7b8841d0c4e45f2372c43922d639240358c7b06b6154c722843b1c8610f472384870dca00648be46e58dca438c29b4553887201ac63d85531c8e110c72183fd082a123c7254553803245ac724843922fa01ac63d835b22d61b9c72444f780d631ec1ad916b1c92006421c86e70aa513660798f2c86b710e47278e5b0896111c7238e43090e455a035d16b1c92006421c835b1a6a13647278e5b0896111c7238e4307fa105423c8e2d0e52019c047915922d6392403585090a4a1fcc6be44d989b2381c021916b1c92006421c828f0eba390c8a69179004e0ff427b808a8ebb45ac72486e722d6392400c84390eba155a8bcc5eb0831046e08d86ce9baf041c0914523845609321add17909b2381c054916b1c92006421c8b7516ee375c72184470876110c7278e451c8e148c088812d06a60d6c36781d10a32172c2a745238dca148c2a94dd789b2381c8b58e49003210e45ba8b771bae38e41ad812d0062106420a85eb1c9e396c088844b0a46391c716c4e70a9d375e8bc84d91c0e02a400c84390746375c7168359025a07440188419082a17ac2418e4f0896391a6ebd1791bae024403382bd015a1cc43cb806b00da0de28bfc28304c545e626c8e0706320064087812d035a0d641fb44d9a2fe0aec26c91831a6a45e41448e13044a0a5418c806700da08dc3b78731015a02446eb81ad07ed45e602080190872022c02a8e13044a45e28c1c2bb00d6019c8c18011002a02b439891858e8e048a8c1c2bb0e691d768b58e490886391c2e58e4a8e6b01ac033806d046e1d743a587352303048c00780aca2f3019c036805119d6023c8bc517f9cb6393c2238e4307fa08d421c9172a2fb17542ab44d9846a10e426c8e4f1cb6111c72183fd22e7106420a91718ce617c226cc08109b2390c2218e4701f233ac047843b1c8a0aec033806d015a1cc4396876f20e208dc11182251c26181413282e722c54576284854e89b30aec033806d08721364008808f19d603e4723843d1c8a0ff420a8479046e1dbc39880b489ef391421e8e4709ee45ba26cc081057645ac724806700da10e48b9847901621cc439b876f0f7608dc1128e1322e216a427b8e47087a1364722869b0c0a45728b9c439082a0ff47229173087a33ac07c8e46a2f71d7439a5179846e45de3b791758e6202b28b9c3190152031408184f122e345ac7248019087245be3738556a2db0424091516b887e391402b84451c861124723844d1c9e006403384ab19d6) (ReplayFast.packedGroup 6 0x463289dc67322754cae0ac8124a0cb014c832532982b245b2993c0e5228d49ce0749272a507111c941527582aa49d293ec0e524f94c960ab812284b309d412c532384f208da8b2c45b22c94b8e23692e286970a341a54a8f84de2a3a8e3c469238d01e63228078a0cf1914833485182da2142909c0df22c52a261458a88a29303948a4514581e24512881c3b922051fce0a787f28f0b038c19292130f09490e0799242a3b7113c8ed46d788b21ff2348c6d70d213f9e1138fe69f9f010c7e750498d32036418b4f9b87823e6c8245321853a4122978c34325e1414606085df08d63e7424e865f031e064c208905084170834105808aa63f091c3ee91cb05520a9401a834302520d8a98ec46b0afa15d231cc6350c72455298dc66314da4c663868a6ea62f0624817531588c2155a535c5ff14d541661489058a29f1a54307400585160922001d14f000a000c3aa8136a627012c0aa8724a62317bc125530f8b4214ba986c6990989453622d914ca6170a04984c1610e494c1e33886b88f5700f43d58725001a102a982c0f721994c0e329865d09954c060c18fdca5ff41a496952fd8c86194c16e52fb864e4be63c58766a5ef1b5429b52d781fa4b5a7d2c2931f49029605280a30cbd4bd608082930d6a0cf2979c0ff09f54bc61a080348e731ce4100517f844e45fa977c68d08ce19bc32f506582ca419282fc6f520bd4bb61a08343203d3f1e1d98fc725d706440c6900ca5d303dc0504315a0e21d3c063800f02650c3618a865306190bce34082f2a5cf0cfc1d48f82892f125c24d867323b54b963f58f810b714b8e05d82a9014d4b8615087f4a5bf165c7f852dd82fe1d6c3a14dd7829e375a96dc41525720ffc26052d9a0d24aca96bc48701854b562438414823b4a2c21b411b823a046a969c08f01be02ba165c2cb0cbd4b4601e84430c051d763ae8760a4cf499c3aa52cfa41e02ba966c45301154b2e01b80ef2527054494952c988f202ba87fd0ff228d4b1e370918885cb024495a42db85b6192c17252c58eb21092961c7550f931eb4210453f8a7e17e43e452c18b62475a95fc3fb08414af622d8418a57709248ef824ca41b48340ff52b987fa113c20a52b788b2153a95ac0eb08f602ba959c091015d4a6e0ab929a8b3f1b642cf90f6a10305448408134a5630a5404552af82a60a04956c13325570ddc954c79b0ead44ce06f9132a54f192426552a5811e037c06352a383fe40cc1bb52a182461d1494fc76303fd4a763b18208a537041c8eb5299851e3ed239cc7390ec11ca60278728803f007c011808aa52f08ac1a4401d803a00840455295887a136a8c0d069230145868b08124a527012c81a529187fe105a7dbc45f0b9e3eda1a5c34b04994a3e14a862e869b04b41a686cea51b3f2c945c6930c19026e0ab916c8133026404d865ea51300e410487630eca1d143928009024545e622d9178a3a30a0c8e852878eca07fa942c0390e4d4a0e1fd85fb08454a060f290cca4ff122435584f6a4fb023c23d80b0a4f71294258865e89ef117427b52798986119c2608c7b24871a649215277896a12f432f430185f20c0432f512d83c644b293ac50f026945ee07e847d0136030a059c0b322f62a3a939c2bb01610996019843304c948c6139923084b7013422085fb0e461dcc12d5271883200c40965077822a41da937c27906d20dd27d0c0831f4149b62388576a4d700ac06d423984de089411c5269852a0a342f840058f5a180c00284209f4b04047d25267807a11143015265958216c45625263982a16c46085261813a403292bcb5b0b622d5a833c65724ad2cae60f8abb17c22ec45958281006e039c0ae9066a4bf014c08a900d030e050a92ecbe724b716c45f5525981c22b9a92bc2e322a60b8292ac69d16fd494e579815b1705494623d80eb0169493e0ac8122a49b053c0838132a4630d9c1ba522f823e4032623d22f185a110c623508fa462423c5d4524b802a08da924c6b30c51491e0af81571619395672a8266a48b03cc921c09501b54906021803f05c548fe073923d812202b28a9c5df0bca454a91dc16f0aad48e607880e315cd48de2ef89eea46b173c722523397fe16c4601523184f609d45c9522f8896111c6115061844a4182916c47b1f6148ae07380ef158146063a29180a453123c20d522786b247aa912cc470b623142911c04d00922b62191c69d06452f769118bdd04e22f0a911c27f04ea2eaa8fec45323f948866268b83171616ac5bf4c4d989a30ec2d68c42989b16c42d78c4ca43f2c342d88b08a43b1d5409a521b82123ef290cd1fb0ec5485e61f92158d3a2f5a3e3c1350f8e14f2909d071019148460738091015a483e0c18200a41b43bc3b051eb8bbe17948f5520b97ce2f9423d8ab6a413054409a4b31809e012c59852078d7a1b2429984a70a61481606784c6a4072e1c900cc3f0b6231228ffc5df0bca0a3c12647fd8bbe178c20c407980f2020407e81010ff947f62f085e30a3a10da191c2eb064547ee83480aca3f3120c22b8416a3d301048f451f788ae10628fac45701fa121c27d51f38bbe178403b80750c5947c62ef88a0a3df099c1874e4581fa3912860d0c1064147b67f0830ea3d70a3412651e9821e025c80651e7810e02143164a378326063c01a4a318b16161c5184a2f945e162451b51e58c86))) (q (q (ReplayFast.packedGroup 6 0x460a264c373099151561bd9454a8b3083c1fb503782ae4a120bfc17f206e3f72a2bc4e9098151561478364a8a708b413553e1886643529b7d36f0de615f49f0545181b23e7a3ecc7d90b6519f633e869ea89f0efc4bf515b8126456aa26c0c105b5512e1e8859e8853041c21454238db6508a3d0c7910f41105e1fe8416a893033c08154478d1a1312a22c3cf288703640f84f87841e0f3c2d08f86a8830c6ca1fc4d30cca1a8aa1ec67f0d3d50ee04882bd23514f16233849c8d131a249e25417841e505aa1cc0ed064e50de97c81fea23b1a3488e543588e215e23c6c6f30f191f1e0aa87c6a86701340258370a8631bcc238878d0aee063c806542f841e062c0e746518ca21272a16c68705421902a15c0ed206950a626c936708e6131aa13c0d9079e0cac34c91248abf18ec2af542581b20c42a11c4350a6d507e14e941ea84301ec0959354a83f19fc7cd541d810201fc1c3541b858e0b4432f5419821e4d32a0bc13f02560df40bb541587e20b72970c68725c1504e0c2814103e9504605c818703a1503e05c846d09351046339900f082200d28d6c2a7235950362bd8f7c8823104424a540b848e43c424782da8047008ca0553af825a021412647d582f21f52998d3af26614f869f09050a75b052c81493ac9edf15f47b7540b80e604b2a04c07f0679103627a840d0929501e2188406833b0d1c0ce839aa80b014c02881f0a3370cac8cd4f799ef21bfa102c3b706bd080e1018063040940760c5901ca807062c7bd5401a312052a8cfc2ab233d4ffe27e85951ef6062c9ff519b8546466a7bccf7907214ffe36d8435235e41dc29b5099851209a2812c19b0b2e20048124f97a1323e5c84b53fd9fd207d29fdc3c30d0e0a848aa53f98d1e1bcc33793c2a7ef062c9fac59b1f0d4fce198830ca7e341b409c53ef9efa06a47bd53ed8ca60b828ddc57d23754fae33685eea7d3062c2ba53e78822101a9f2c19308ee15e29f1c67105c14f8632987daa68b0eb49a246018d061802486c58b12194f7e7f481caa66b15f499a53dd850a0cf29edc5df26a73f3c1ae51a5a34a107422b86b88aeb11c42cd8574882b4d4c20a53d9869e1b3a9ebc571036a15e299cc16326714f5621a86db0d2643529e9c6c10e094f4606c830ca79f095430053cd8d1a13a435c53cba0e2032a9c1d043270615da9e4c0d903f11e863d088110c7902c604780df01614c7e347931ea78f11642ab4f6f818207421d8c3b11edd4d8e2ce83d503364d8a9e2c61b0d714f0e235857d21d6410c9c1c5030a0a4e0c32f53c18cde13a425053bf89d2119c24c53bd88ae10729ddc107029e44d285cd0b902694ee62d290f6a76f33048998d1ea76b4dd424e53b38b4a1a429a9c045008617da20ad35308294ec60fe81caa75f0b6c0e28364a75b141487553ab88d6126a9d4c16d02594e9e0fb8fe9274b13640e553a38312447a862c6550d9d42ce36a833f21664312809c341202516360c5857b0b1908462bf83bb04214d862c99360a7434bc4367539f82be48429cec4710ae93d1e34e8f46a7371b54792519f84c2467a862c33f21894e662258724a72f1a64263536189ce4d829cac43327271b4c30553918d821bba9c7c05500ae184a9c6c2570ef21d529c5c2550fcd4e261558232a70f19d42f95073a0e60802967c09101ce4b3a9c2c6730bdd44d689a81328b1b11c42c68574a12b00c40199094a7070abc1558034a70311dc23a92f1006a4dfe11e835ca6fb02fc08140cd819a040a9bdc0c11b821f6a934c4fd0d9d44861dd90f1221e091c89090bb24d2116c16d80bd1fa541060198411267d1e3634c90408c67021c04286328eaf1e343ab53798c2a443a999c34126654dde087812ca6670a9499953758c921974171537388024db29b8c2ab04c208ca24bc493089e125a9a1d34303414dbe021803f05b510562fb84150be14db6878910f082b116c20a536b806206829b4c2db03560d927dfc66f1f7d4d9e07d80c2a6cb0ab41ce51bda37a20041cf53638742194c32e87050d7e15e223fc47f0922197a9b0c46720594d7e321865109294d7622c8418a6b71a0435053598c3a4d5e369860ca6ab075407d90ac9eff19cc2f78f7f0be14d4e11f803487ff0ffc20a53518c3a18449a7c5f10bea113c1fe867308294d360b7812ca69719442bc53498d320c3a867c6530cae197486753478d2a098411991a70c194736029805103f1101620285068c63473431885eea68b06241cd42c38cce0b0a9a1c02d0a0d4d068de880107413dfe11f8f7ea67f17dc8e68248a05b1a64816533d855a0f4c1d05005a12e162c80250e7854a439a8cfc695061e467c306533b819e130a8e0c19b23814ce608681448423030410881d0a0271b341a190130af115ce99b8a370ae615d4282847700694cde28184750ae14cd623580c10cee1272999c23d04650ece19f83b2a65f4cbc3668570a6630d9437282db035615da997c5750ae2140c1ae823d146d4cb67bb8390a63f0a8c338865e8eff1dfc404528982ae4a22423c289108d000e02580029f2b16847ca453f82b614fa059c26f0165096e13a825a869b05b41a64e818bc23a028ebc15723ad45a60ac9168a1a71b04869508782be421a859c6f5216542de02b90b6a6170eec98f526f889a4c2a840c10b210128c60a8926e945f28c4517518d82ba) (ReplayFast.packedGroup 6 0x2664a714a4187d62eba4ccc1dd077a25fc4cc49f18bbe248a4ccc9990cae19141958ff89363193432b805100aa0c5a4ccc64d0cae17847d69153061d25fe4bf81dd077a195c2ef8fd91362285c0ee85df077e29024bfc1dd077a2a8c32686570d9617844bf830f1f5a0edc1ae497f83ba0ef4551832b07d6193432b86cb27b60d74a70830e83bb077450b42f5a4c62dd20eec1dd07d60bd249dc5e10bca0a14133486990d20154326865707a64174434c6cb29c90bd617a864d0cae21a41e78f8e90d307741db88d490a701042f285e3013a043c01a483d812246a217ac2f503ba0edc4bf47e583d6047a38fc5e10bca17fe144826683bb0bd438f8bf715462f7c2ff86cb0fca2ca441e949706be444408681dd03d640345b98ae1011a0574070884f8fbe032241ec97f079e23523f2caa317be1b2c2ef85e106d62ebc7d6835d13e11f7e838876103fd17fe02980550bfd1c7e38f82f50cae19142f0875d12fe0cac16e8fad0fca23523aec6570d965374870884f073d1c7e17a8aa30d960d7438f8aa30d960d743ae94e10fbe178455186cb06ba3eb4a4b864d0cae533c8cc8999201a035c18847df8eba1f7c55186cb06ba53842f08fad0fca0e9449847e58c9a195ca1247df8eba0e9445b475d9546195c322875d05c21b2ca4b94b88ebb177c19589b08e3f17847d6864d0cae177c2f2807500a2214c125832b06210bd617a85e10bca0b9c13585df29de09545d883e307b629045d78bab0cae1b2c1cf871f0eba2acc15e883c8ebb2ebc55186cb0bbe17940d5835f049e24ec15c8b928e3f195c32282b724820b843658657073e2a8c43481ab218d17fe594836b175d0bd6a778aa1054217842f282e704d62a8c34282550bfe2eb45d887df0fca0f8c1f28f770e3e2eac5b3839105ea03b43ae918c95430b9c2ef85e129e2095455054f18bc217941358aa3175a2ec414083e307ca2eac5b380ed206705741bc903303fd53be2ef85e11541532e2ef8a4095472a8c1bf94ca942f177c50b54ed944e09544cc54eba9d62dea8a1d143089a112c61d5143a28631428fcc5df0bc647e2a75cb670bf62e3aa74c447089a3092a73c5e10bca4752a72d33d032e066480654cf8cae1b2ca6754e3a89e271aa70c5df0bca5302a6fcb6b05722dcaa6ec93b074a271a7e3c64d0c8a1ba435c48698c9a19543658645138e21a47e3893aa9b72ae45fd847b17fd52f62ef85e30ffa106c2bf94bc909f213c42992ea90832ab45b582bb16c920f6420883d25d553665e28b9705762adaa6bc27904fa2e52a6ac6bd0d621bbaa69c27d01da0c9aa68c5e10bc6149421b46698cd21bdaa67d2eb073d53369198b72a997177c4f842058d960812a64c03b04f241eaa52c6550c8a5292821c5e50bc6410aa63cc2f184211ec55f5215a42a315aa62c1bf0929530e04180810c59410e51b90429537161454d4aa38bbe2a8a166c5df0bca0b34a60c28b0495485e90b8c56a4ab2e3c92a8b6aa97f0b8412554bd8caa177c32285e308ae52ee24d841a9fbf2de455e8b5301ce055c7ef54b9a33202dc8065261822a4982a5bc45f0c5d52d60ab81fea0b7117482d47e1a08a1f8430054b39c16389c15d8c7ea5d306240f852db8cea18742f852a788b64b6a10ac215019941e632192a68fb31f644019078a53301dc039854ea07b1a3402b805108ce40f254bc68d08e21bcc26086b9098a166c9744a8b80864a62543ca870b12162c54b4a879516161c54354b1833615ec2ba54af80a6015c29b50d7a6b219d430e90d6a95b16ac72353638d7e43da9a5c19b26c61b04366934a8e73023c39c5111821a4442966c057259952ae233848707fa1312a0ec0f5283a0fda83bc1e120ed52a61d2829d07861a1c8aa5317875a4c5a9d0c0db219a441a9cbc467272d4316228843688ef1bcc32a8477274115e637990c50af1529e23980d50995529605c849ca9471ffc37b4fb781fa3eda317c5e10bbe18baa50c0bd05b5527e1e09002870f0a541c3549d851e092aa4dc34505620e8284bc4790b01157e7b987cf0b16157c84b4f9187963e42a4cc097006949a63799268a92f010c0208360a40b13ac9024f398b5e3ce2890c67522411c5e3a3871700ba048aa4ac3db0b3d515e2339456a92709dc19087890ede1c94a48c00b046d390e0268e42a89b0eeca26534ba6961c129dac6772769523e2538406a91b28b41d28962a91708a415a5489892a072424c54878cba12527c2c7cf1f093fee1e18ffaa113057c0779088a8b310c42604ffb85423fea4cbc3cf28b11e0e3c18700931b26341e08996a1d7062c87554858cfe1c02a41c1092903055c950547f8b3250d27dfc68f1f7d51f6027804d0c01426e84d8742a8f71a3c19886b88dfb402437e547988a610daa3bc6d50ddd51d681886fea8e70454a38c09d03414ac622f92b0a8df16243f5546d850251ae0ae9034a8d3115c8c7546785561e32a32c3d121ed518e26084c501b2169a17bc285045a0bdc13150618da21c12721c26f20c11dde3a987771c8551860a481430daa4622a2fc459008a014407b9058a8bb056c0848726a8b7119c2748494a07f0ab481f4fdfa0fa48fa092cfdf024919062328640881b11a420653db8d964f6a820c67320813efe3798fbe8d1319b4344519b876a466a9a2c3cb26894efe33793be869708ac1a55183809a)) (q (ReplayFast.packedGroup 6 0x1af432686450c06013c026804918422ecc57185c10112114c22a9015185a1bbc17d8bcd0d721a7453f45c180720c9461183b500862f940ac860300922b8c0278c2129a212ec6128c2b0b5601345d9804317ca05642e0826f10c208241108b788b83048436585e11f5a0d821dac439089210f45708c24864b010c1928b5302122f940ac81230e961e6c1da837887cf024407480ac864b0c9450b8b78864b010c5f28159064a039c0708abd15c600fc02884af24c230ac5978bdf08510c960218be502b20c940ff43b58bbe1784136828104fa30b45e686b508be18b2192c04317ca09be3b18745265501ae2ef85e5293a0ed48ff40438bc209bc0218bcd00d62de40ab89990eca0c947d78c2c864b010c5e6827f00d62de40768157064a00e43a98725175627c20b8c08f015901ae50b8170808705c4035874500862af401f8097034a2de40ab8123020a041c8068053165d010e03590690b82010c571808f015a0adca7083e71739010e2e0806b00862e741f78b7902ae46041f3c2bf07cd170607385c0884f0bfc94041718bf22de4035906916a605c455e842707de2f32213c0e9084e48f22fccb5302ae17e20b8cb53021201ac3a28171264a2de2192c04d064905c63de8bcd02e217e608485f900d505c60b8826f01fa00fc035876d02b6053c6128b2f08ba3f0c8328bb3051a2e740de8bfb05722a3a3dec26f007e042403587450522048c0ad814f184a2cbc22e9064864b539c5d9426f80d61db409080390d921b2c2f285e318460c94a738bb3009a1e1c1378bcd04e22a845bc8157175e30348a882e705d62b8c02887bd1fbe00fc0798095006a1f9406d4fdf8f7a2a84a738bb304de2f34138804d064a00e455e84271fbd1ef61378bcd29ce2ecc01c804d00d61db43c3827115422de40ab8c23064a2ebc606915105d62b8c173905d0e4a1ef4940808300fe421c2708c250b521bac2ab51519846417419290bc975f09c402682e920ba42f2550c26f179a01ac3b694e717661e1c8348aa1157a06fc6134aa1884e48f45a98a178352309a213c5df0bca0adc15d9151173909be035876d29ce2ecc3c39069084e2b8c5d78abd011e09bc5bc80ad056e53845508b9c84df109c5718baf157a023c035876d29ce2ecc3c3804d064a41a401c8157142e2e7413787250e7a031a5d7c5e50bbe2a245ce94e7176601ac3b68745151e0adc5d7809716a6042409181570b812ebe32a864526ce12540d981bf16a6026c5bc442780d61db4a738bb30f0e1d140288043084e2de40ab8baf1ff300fc04a900d020a048a169c6550c8a0b4c0e4849509b12ebea738bb300d61db43c38043173a2af45d783e787ce2fea7c7c1b5184d010e028829100d641a42ef85e50086092c54482b7157a460491e814f16a64984597442780d61db4a738bb3173a109c55e8aa195422fec5d7c2bf151d2a860e08c26884f109c55047879846177c2f280f101ca03ac0778bcd15c62af45bc8a8915422e74213c2b7151d0c9621c878680d7539c3a88039176601341928b2f029e2ebc4f8872100d63fe4611406b97660c94597814f175e00e4026875113e21c84213806b157a03a40738f8e884f1ed422e845108be30946108c2d0a1e17ec2134ff981e203bc7c7cbcd0b830fbc5bc406b807e2ecc1928b2f029e2ebc01c804d0ea227c439081210d7a1b2436586c30bc217046129207216e3084035836d181a0f745e680ed01c62de45718051012a069491745c197660c94597814f175e00e4026875113e21c840ba8f8f0a122f7c61585c10a9d3e3e083814f026e0db460683dd1f1e2f324f8cb2f0bc2178c21c878713e23fe46168441184210dc863c5090fe53fe614a86ed296d27c621c86bd0d961b0c2f08c25087e481c4f847878bbe17843c38c22864b0c946068ff907ba2f327fcc325181a3fe47c7c0ed1f1d3fe65d98271064a30340268039218e46347fc8720a31b2eac3748c2ca18f0c946068bb3009a00e42ef85e11ff21c8421c8bab251e30b27fcc1571f1f0f7c5bc47878892311c61286ed251d0c965d98f8f17661e1c1f88bcd04e23fe461180f1064a41762ef85e10d361a7461686e90c513fe65d983f1179a09c402680390bc23ebc6168bab20ba1c840768ff8a0bb055c7fcc3f316f13e3e17483f117992fde0ef90cc975f09c413a8bcd175e30b25efc5090bc2178c2868511184a51e46104bb1809a09d43904baf8bbe17843749248975710e4a74844115c353446104aa38d960b341af91528e4f041c3934aa18caa1914a6284d894830a4c359862c942f538415b80ac93e342dc610425784e60dac12b49c7830e40324bfc5e10bca0b9c177826b176521a6076943706411d7607080ed15b50776591810d15f101f62f085e512fe27c45508ae103ba1d74520826700fa21a44e3499981da07fa3aecaa105ce26644bf83a30eb907765708aa113e2285c0ee83bd1546193432b86cb04a60db41b3831729962c9c0ef83a095c32a844cc897f142e07741de8aa30c9a195c1c494dd15c2094c1b3830f07d62f7a570c99912fe0e24a6e81dd077a2a844f8864d0cae290449d8f8e94832a840ee83bd0c9a195c520830e954325fc50b81dd289e2a844bf8a1703ba0eb4a714aa18bc21794135899912fe285c0ee83bd0cae1b2c1cc94dd29da2eba4ccc97f142e07741de86cb224e) (ReplayFast.packedGroup 6 0x1ca461885b1185d3e3e7c7828124b518be2ef85e11fbe18ba80ac27f04ee09f45d4922717e93dc614a8f709fbf53543164faf9562489c55b4f8f850209ec5f3922717412de62ef8a54864b014c19249e9802a177c2f192bd002a2de44f44c2d81da039c55a4c2b82be054459b4c2187d20742520c04f009a2ed24f4c355240230845378a4106fe0fc438689e89847057c3b449e9987e48544f44b2f965e30ca610c5df0e1e29da582cb0500292ec6a73908e975f057c5c7c15d17d52b8e077925894831af437787c78bbe29da1aac7c706aa005452086d70d7a1b2c1f683f306be1bbc91b4a4196f22b8a3e3cb5300291dbe08587c686ab2ebc00a85df0bc62b5495e83548bf3177c2f08a4086ab2de45c7835516ca09ec01d8051008a17842f28b7f08962ec436b8b8318422dac2fc80f118461dbc9898b1d021a403404a884123aa2a3c5b34c238b822d143988b870bbe178c914841b155a11e4048927298432dfc2ef85e3184603ac6108aac98470d545b287bd16ce2ec436b8b830b822e3c5bf844b04f600ec02880450bca178c6118aad012a00d4082810d163a05548c1836d06d62dd41f08b6e98472d9c0268b45171e2dfc2258b6504f600ec2ef85e30122308c3909069184f4b2420d4c238dae2e0c0b083f116dd2ec65c78b7f08962bcc6118aad01d62ec4613815902b62dbca2f8b82984f0d545b287bd16ce01345c7827b007601142ef85e30e4241a46138b4517ca4aca613c7bd16ce03dc02885e50bc602749308035163a04148c1836d084e2dd25d8cb7f18462ab40758af3171e112c1aa8b6504f600ec02880450c9a195c32292550d72210416f88391762498458e814f0bbe178c5f28fb0976320e45568af3168a48f4398872502b62ec2612cb750f7a2d9c0828af3163a0db489a4c238bc6177c610c41b091e2e1a5d8c6d7170517e635e85390dde17e21aacb8f06aa2dbc1408b7916fe112c35e85df0bca178c36b8b830dde05842fc8a8929c22ab415b841b23b603ac23c8b7b009e3ec22fcc64d0c8a495435c8a7e86ab2e3c5bc8b7f0bbe17942f1828d23d6489c125835515e61b5c5c1815b184248a401c82b70896195c3228aad05c203ac8c08bb10bf22d9a610c65521be2c12606c2951fa52fee29084c097cb11e420d4bdf878201f25e6c14f08512ece1b591688f0b023c3c24baf802a2de45d749c7830a271a5d7c015018a193432a8ae109892b8e0db81bb15c52eae326865509891ad62ef85e10d692e7621f930896f3115c3fe46b58d6a414a5a9c5df0bc64af2597cc490a1e2ce2582c5df0bc6106a571c6550bbe19142f194ba95c3177c8ed4abd86d24aba550cc531866144459c4a17878601f24f8c053022a26624bfc6e70c511cee39d80ac908b195432684c68f0f114ca684015802a309a03dc50f2101010e97f8762802b010c00a8b0503762de403d815f0b9a309203dc015160a06ec5bc81c5157a06bc5a981c700f62fea021c015160a0104021884512fe26c43c38163021a309c0d781c5215e07b40a149b18d7a1b2402980570a6525fe42280430a421e1a422c015160a211499c8787965e309c00a8b05035e06ec5a9878716f121160218015160a010432a8657108a014c0b1810d225a07b480680a7038a309a422cb2f108a27c45a94845808600545828041021e17040c381e9201a2b8c606805513622ecc4bf836d108927c600a8b0513e206ec61349f196f21e1c613485380a244523f2c151021648323c3c151002a2c140e381c517f62af403dc0e700f61fe491f477988ba153a38fc6b71cb50c96086900c84af054c1b5825706ee1de43cc413783da14ca021cc27002a2c1402181c51579010e0218015160a04dc22e816f0aae06ec5bc80e70dce1bac6168be5050240ca191d1190ec904de09b8c2b002a2c1461285ad064504de00a8b05064a30940d781c7037607145a98bfb16f22af40af81368b83014442943b58bc2178c86243258086005458286bd0d9211740b7854f295e0c8c00a8b05038a2af40b7845d0a9e14240d78b530aae010436580e721022cbc0868fe9215e071c82d8bfb07022f941ae815d0516484415e8bcc8087010c6118c2b002a2c142d78322808700545828043064706ec5bc40439846005458280ef00862d4c191815d17ca489c5ce81c7038a080c5fd8abd0ec60afc834923c8647010c5a98015160a071c0e28bfb157a04de908807b856e0afc15e8b9d29c22f32021c015035e2c1200ac01500862f94090827d04f22f345518b9c802b0c94611804317ca056400a8b2f020e048c3a4807b0ee21e1a03dc1070096308c0218be502b200e42f085e30e861d243a786030872311c21e8c21086e142409b836b0e3e2eca00ac3251846010c5f281590072014c1da85c10e921f9403d8ae300921c843b68323173a4ca40918b53020a005411b8999157a0afc7c78bfa933317942f1803f29310c8e1928c230fca0ed40218be502b201ec57185c10e920484365832306be048c0848f8f16a50c8e021812115462f340248be502b200e42ef85e51fc247fc1278bb3185a0adc191407b8b821d24029804317ca0564994812316a6041493081df00f6050a3f2c0f101de2f341fa8b788b830c9461187710b821e1e07880e50f0e2f345718bb30f7b0a142fcc2fb202917061928c23076a010c5f281590072)))) (q (q (q (ReplayFast.packedGroup 6 0xc9409e80e703ba038455287bd156648ac35a8acf09562afc2fd83d90d7a193432b86cb0bbe178455d83a1144e247c0f680d30e0a285c4d7401b81ce04f455581dd01c22a943de8ab324561ad456784ab157e17ec06e86bd0c9a195c36585df0bc24ec4166801b0e2a2aec1d08a27123e07b43828bdf1429006e09e80e703ba038455287bd15662ac4112801524561ad45678aa7021212ac55f83fb00b600f4046801b0f4e4a0a09ec0ef0bca07742ef8a89027a2e8457187bd176e014401f8095201a0414031817b182208e43b587710e920964599832502462c2212cc06306da43ba0bdc1dd07ba04f407781dd15c61ef45db801508120b4c2f285df15122e8403180650d9617845f3835d13da08e43b6879506ea48c412a8c1105fe25ea09ec13d0bca07742ef8a8901c22b5c0bd8ae5002a1ad4578825929ce2b6494187b50eda08e212cc0e1027a07742f285df15121b2c56f84c915a2071457541fd80c6019c4f4417b83ba038409e86bd0d920ed422884a715d605ec29885cb0d6e39120bdc0e1027a11442538aeb15de534457485ad0bbe173c534413d827a06cc02889f1007e025480681050eba2ce209ecaa100a200fc04a900d020a07743de86b50bca177c5448063027a2d045e18ba9064a142c58b413d8bca07742ef8a89012a2a8425784ab01ba04f43de80150d7a193432b86cb0bc22d2c5a48b1b16aa4a0c11287150bf61ee438283a116a2289c3b9807d0786096209ec5e503ba177c54486b5012a014401f900d020a2a8425784ab147a1b2c35e86c90af2037432681fd0e2a1c140bd807d01b612ac2578051007e025480686bd0d92177c48a858b0b0e243c48c852d027a139c82d832909b11c560f582ff01b507f636486cb023e071459c417b81b217940ee85df15121ad404a8051007e40340828aa1095e12ac51e86cb0d7a1b242bc87bd03fa018c32686570e0a07d41d0807d064a05ec5838bb5173e142e11c87710e92048a0bdc051007e0254806810503ba1ef42f285df1512016c0318067002a0fec0bd8af70e2a1d0c3d984210a162a542ea8bb88e2b01447fc417b802a0fec2f085fb2506289c3da817b17360f0c1e0898882f7005401e85df0bc2089438a817b153128f636586bd0d9215e40ee87bd00b6005401e86570bbe17845df8ba716c22cf461b8c5b044a0fec2fd9283123e2a643da81eb0e2a0e840bd8a3c8d6b117c35a4aa1812a014401f900d0d921b2c097811f020a07143ae49e9a58604d24bfd38d02651d76097806300ce005425784ab154230cc09a83fb2585077607680ef0d921b2c3ae8c2d17a2014404a803f201a07740978bd703661eee0e2811e83bb014401f8095201a077459189f1169a1eec04d87450ec6080a3ddcb23095e27c436586bd0d9215e42d48bd709161602271c5df0bc21ac44bf44db81da0822213c4ab15a50d56073809b225e4aca034c43d0c0501162208602802b005436b801516a62ebc022806918a209d4a738bb880d300544f485df0bc648a403440b58bbe17945ee8a89211d01a602284db04ea02d400a89e923f20d542138bb70b6201a2213d4e7175d01a6034806504da177c2f28af71566423c12582b7084d136e05a804500d201941368baf002a27a48fc83550bbe17949128b171762092c15b8fdf159e109e8c0929c883703dc21340b5808a2ebc9138bb0808b2ebc00a89e923f2450c1aa85df0bc6011461d8c5101de02d426d922908362b140d7847916b64acc39b87bb09c61a741f88bd489b701145708c31016a0d5400a89e923f230ec0778c51248e2c3401c872909b502d600a85df23b62ebc1b98fdf1f5e01145628355002a27a48fc8c4d187603bc8a1905d160a11e43fe80b516b64b2c9598b370e621cb43929071248e4c9c57481ed222102d600a89e923f2450c0228fdf158a2ebc1b98faf20ba2c1423c8355187603bc2ef85e5011206bc923872120d202d415b824b17460afc0da9232808b2ebc00a89e923f20d5402285b1184e03b41f88bd0984f0d540228baf002a27a48fc914315c241740af85df0bc6309c01c872120d21d1420d801513d247e41aa85b108f2123c56080af001e4c92613c355008a16c45d7801513d247e48a18ae120ba057c1b985df0bc648a420d8c271f5e2b0423c8be5a5b21c82022c0150bbe178c5f289e9002a47e48a18baf15c2011226dc76504120d52022d05d06aa057c1b9801523f201142ef85e30ffa106c03b848f24563ebc390806f20d21eec26d8c2f15824acc5ab80af25a63ea4573850f24c22cca7d7c039007600dc7d78aa6a0bb539c5204fdf802a27a42ef85e324513e3e0849284975f00544f48baf0d7a1bbc1aa91f90bbe178c20d848f158a2b042d8857f14dd309e58481af16ad2ebe5d780a90d7a1bbc00a94bd14dd2ebe1aa8baf002a27a48fc91430bbe48947c7921f184e2fac7ef91db18613f7e140835501ce00dc00a804f0e521cc401b87210e8a177c2f1841b08f202bc0078122984f0d5400a89e923f248947c7921f01ce00dc5d79143008a16c45f38281184e2b84617804f0e421d1432686551bae2ccc029926109892b865708014984f0d5400a89e923f2039c92b8c2715c230ba613c091006e177c2f187290e62309a7c7c35501ce00dc5d7801513d247e42ef85e30836476c23c81af24ae024405787311f1e) (ReplayFast.packedGroup 6 0xdd463b847b10f90b4e0268d9707ba08e40fe866d1f9e363c1ba8c770d5e09661948d9e83fb012466d877505a60dd463b877507de374c0fe888104b2105a1f7c3ef07ba0dd463b80590472012466d804d1b2e0a242f385e91b76363c23d882f0576367c07b833c882f0dd463b8775110211ec8ab8dba87df01346cb83ef0ee90f761ba8c77047201346cb87750cee19c433a83dd1ba6105c22882591b8e07f44404417847219d433b804919b61dd420b8dbb05a61dd40268d97047219c433a83dd1ba619dc1ba8c7703fa11ec44043758472012466d804d1b2e1dd42558dc706ea19c433a83ef87ba374c0fe88a487bb0a2422a86050c590dd60248cdb0472192c3218b3f167a13642408dce84b311442278dc708f636ea02cc04919b601346cb82fb1b3e0b9c02c805b00ba018412c8fad1b1e0dd415b949286eb01346cb82591f5a363c0248cdb05f6367c1ba82bb057231dc6d881c91b9d0dd612c804919b601346cb83090472190c41b8375107e418441d4375809a013c3f04259809a365c0248cdb05f6367c11c8649167e2cf412c931f0cde19b47e784d91b1e31dc194c2bb10690bde6dd82df889e105a12cc775009a365c3028dd30092336c18486911b6e0bec6cf82590d3a0b4e2558dc684b321bc45383c110ee3fcc41242398092336c11c80d10092336c11c80f91b8e03cc63b80f71b3e02040268d970eea098c134917f045a181c3028d8f05be374c35c82bb03fa20e211cc04919b601346cb8775167e2cf411c9277045a096413142cd80b200340058009000e016c38b917483fb07f434e8d9e84b31dd40268d9704b218146e98b3f0092336c11c8609167a49dc14c84bd014212ac6e382851b3e1ae434e884b10de0b34a3288a6859b012402683c50d0e3fba12cc775009a365c11c8b3f0092336c59e945324ed08e60248cdb009a365c3ba8b3f167a0c1493b4237832e0d1c99e41fd809a365c0248cdb167a2cfc3ba81fd05ee49da0fec69b009a365c0248cdb05f60a1407b833d05aa31dc0248cdb056e001c02d805f22ee1dd40058b3f167a0adc11b9277058e07f211bc2b705a207f611b8d8e82d74c8c8b3932880cf1a7422590bc80833fac8928262807f006c020803f163a06fc59c406397ae038c575403f8082006c01f81b7038a2e1a01fc041003600fc0d281b3170d00fe020801b00c61b2436585df0bca047c055803f15e62b5408380e316d62a2449d8b650a162d9a01fc6c90d96047c01f804100c605cc0df806701ca30fc2eb845d0a9e14242148b0e80cf06fc0558aea807f1b2c0208067007e05ac2f285df15123ecc0eec5df13a105ae00d806317062bcc56a810701ca048c5bf8743240e0ed43a7813da4ea2dea01fc041007e006c03180dd0d921b2c02880ab023e06944e390cd05fe3092033c01b00ce2dac5c180e301e22b545bf84ab240e2dec2878b7880cf010436486cb037e069408f80ab027a05ac574850f00cd05ae28480e501c62f445ea83b50a1e2f3a09ec13d00ce038c5eb406795b62b940339238827b1b2435e841f0a662de2055c03f0bca178c42940418036018c00a86570c8a0104074813d02d6481c1da81dd179e2dac5918bd50a1e2f5c0dd81c115f20b84083874d015625520eec1fd02d705ac020413d808204f40b5c0eb00362dfc07483f517a104f60fe804101d2037c56d84ab02d605cc22e813d03b907f61fa816a83bb1af436484af0a6e153a0b5c04101d2037c00d8ad516d612bc255801b0d6a1ef4a758b7b163a1af436485df0bc22e2c29b8511151904f6020801b027a05ac2eb85cb170d05ae075801b0bb22dfa09ec6bd0d9204f42c78530827b010400d813d02d607f40ee8b1d0ba22ce20fecb830ba231220eec0e901be006c2ef85e10bb62b545b58b7b0d6a1ef428794eb151905ae09e804101d6006c326865516fe30fc2df84c0827b010406f80eb076a2ccc5738c3b0976310c2868b7880cf481c1da404180362ab402081bb158d01060208abf00ce2b2c09e83b502d504f6553813d155105ae25d8ac101ca2a9209ec50902d5019e5538041157e2aa40318067027a1424214417b8e9e04d209ecaa7020e1af436586c30bc242dc2298ac50a1a14fa020caa900822a9c083813d0a2200541fd81fc827b0104554813d154a05ec56080f1156a1ef45598aa7020e006c556806507de2ecc55b417b959604f42578aa4827b0104554813d154e05ae0318428827b03945608acb00362ab42e485090a1e2b140b9877880832aa400d8aad02d6010428485110a1e2b2c56285c5027a2a940728779158104f600d8aad02f62b0407883f5156901060208ac101e22ad400d83f51559010600d8aad002a0fec554806300ce010455280e3156a1ad456781a31556042c09a87550f5a10942fd893b1565010600a83fb15521704555810b03f9006e033801501ce03840ee813d24562a9435a87bd159e2acc2558abf07f617ec00d8aa900822aac085817b084a1d64904417b89562afc28884af1595010600a84ab157e0fec2e084af154e2b2c28892c50fe5006e073813d03ba48ac35a8acf01c22a943de8ab309562afc2fd804100a2498400d40418bbe1784451401b827a039c0ee80e1154a1ef4559922b0d6a2b3c2558abf0bf6195c36585df0bc22aac00d8ab9073e289c1c58abb03d6247a00dc01b0082)) (q (ReplayFast.packedGroup 6 0x150a486c90b121a2472679c4670d26131249ec3c3127932ae11882b500520d22645ca6312ae507c5034c8380aa0a240454c6581b2430a559c293067927ae7cc948493cb08ac12749e3834200ac1a449dd83d2169a4b3c29d072113c62c5896689db13c4276808a93b727742c3858913b527764f1858b13b9244e4f589e50b0a2782486c90d122528ee65582f785ee0ae415f8ca085ef0bdc64549bb938a0f044dd4a13927e0f044a449ad857e256a4c1c107157925160418089067924f61e08982922f2acc67982bb18c9244606c91e49217242c48b85851221242e2c48587121523e647c891c925724ac1e2893c925324a44a24993807a00ec01b8c82930f261c51d8a13077e26b24c3c98713260f144fd498787860f044c34fb39f863ebc7d98fc59f5e235a7e1c8bd12e63ed61e088c89f670f1447a4faf87860efc4734d738212041c6b94fa9811202142a74fa7860e129432f4945928a0efc498492987860f044944fa58c6e156a7cec68d23b111de1a0824a88eb11d423b4f958b362eba0cbc347032e0e6a7c5c3cb27453dfe34293ce91f323e426989249e9b0ee40e5467d810e43d214ac28f052a0d82332c66509a619f273bc3b71f0526ce341867f1365390e0858151071640e40ff4dbb857648fa6d8c45b08021062089c577022604b24bad4e307820f144ba4d9785220a3416d4d8f821245a2553c35d0682098a429c853250d25fe083924e840f0da4103906d154d1ea695a847b0f511dde0ca8bb480cf09fc033401184e21ddc39e80c9001e00444bf4d4382de4ada6a0c0df20e6484a69ec1b31ef933f6145835c855b0ab41e4831299b72054649c5870dfd31ae341870298c33e2c9524c518132030a626c2a9016e061c853473b88be13ea1d7c3af0e75310e7e584c4986f0c6c9ad4c2d81824dd486f4c2788d2101a42bc36b0fc920ae370878e8cd719cc37a865f200e0acc8208034891f00dc01d803d0072350c636848f1a810b161d183ad076e0ee44158037007619ac16288568eff198c80c946e858b0a7416286f68bf732dc64985fb198d0b163bf82c4984b0d1c56b47c181f60cf23c7c1112699186630c87c10f1d1cee19f873b217530461b593ba97cb03b43f24a8f951e1dc43a48dd6938f05540ad8d2c86eb0dd44e3432586ea0c925efc37520b52f561ba92ea979f0dd4a674bb986ea410a23bc37508ed082e1ba820a976f0dd49664bb586ea4d025d9c37528612ec61ba911c88230dd42084baf86ea46fa5d4c37523792e7e1ba9024973b0dd49c14b9b86ea4fe25c5c37527852de61ba90b287630dd41d84b5b86ea4e025aac3751efd2d4e1ba93548ae70dd42b94b4b86ea404a5a4c37523812d061ba932e967b0dd49764b2386ea4c2a58dc37525e12c5e1ba905896130dd48284b0786ea436251bc375146d2c161ba8fa495f30dd492f4af786ea4652578c375232d20061ba880095df0dd47ca4ae986ea42c2573c375213d2b8e1ba90ac95c30dd485a4adf86ea42ba19ac37506692b6e1ba8f9c95b30dd482b4ad786ea407a569c375201d2b461ba900c8c570dd43154ac186ea3f0a55bc3751f6900d61ba803481170dd40454ab3857a0ae4630498d931a0f141e189fe956304fc0fc4aab8d921afc362940095530dd422e904a954f054c0994aa581ee5072550c449211101a6027806890a70db44294a99809e2e7212bc27304ad2a3601d8e42947b161ca3a490f8cb6243a3b5c04f0ed520de2d08836942f1bd481f462f88be18ba10ac32f04292856233920493d310ec95f46af88a61aba169c2fb05a50b3615f82cc87ab0f549a549af89fe501a206c66f081901660258058931307648e149198ce64dba48ac2ab268d243e32590ce8ffb0eec99847ab8ffa3f122e2c3bb26d1004e23d87ab0e6202bc00380130b89229e1ba82cf1512025c9b381b3082101a60778068914b11ec41748a3829e041c28884212439225619589969103190c32484c490ef11ec729486f80ae014c27e92f690b704548d890cc90a70ba41388776909700e4a15453da0de14f21f3c2bd07cd20fe1ba8fa690770dd4958476b88821daa41cc03717c91eb60ac826f1fb9108639f87ad018e004c2104757851a0d648db8850878f04cc3ab83c6906f0dd434c86db086a184ca2894a704c2407c85881410a6d20d6371811a8e3f117438f40b3857e02ca417c0e725652096221844b1e991ee601c803718d504e6139836b06ee4aa409c47b585da0bac75847b39a0a33f41748d168ef30cac892830d1fce4bf23bac15502a63c423b9c91d11be0f04477476b807644c23aec15b01de4b020ebc165022a075c0a1474d82aa04d239dc3e1224d1c5e34a935923a24d4238ac37500a64212357c52523ba00c421b460786d249322f4cd1b05de3aea2f3c02d08da503c8fb849c8ba300dc07392928b93129c0fb45c5807a11ec22190d08a67197424c450d8d824d12285c3a522a9132669e8d670b6235b2214c8130f6250f2212c5250a9d105e18c861507b90fbe266943c87bb19fc350437590b6424444a432988ca401217bc2bd1ced096633186f684730364981904883fb023c06f873b22c501be1fd806f0f4e45742104059809a01246cb8cdb047201641ba8c7707ba07f433786731f9e363c12c82d381ee4f720fec2390eea07f433682f705a6371c11c81fd0cda) (ReplayFast.packedGroup 6 0x15c227808a959b31cc6c58dbb1ae92b0e6fe8cbf1b763a2a557cf650b623da2545cd691a7e34bc6a48d5f01e2214a4edc04919a9244e15d895a91db038c0748c5e91c74f2c3b048799a5a356c4298d44905f0dfc38947df82b6053c6c040c78fbe031a3d7c15102be34aa022c04f00891d4e08a81468e8f11347f14425a58e0512205c0fd09f505ee0f0902882cb0dac5f2409b8cde516a006c15701363e3c3a4800d0f5e102a090c6f30b5241740b2812102f616b42d788ed187a2c2c0e281af08a605bc2c0854f15862d6423c85090a4a20bc59a873102161d4c904417b8242059482e86f30b52311458a80ef0b62313c62a845302de06bc43c81c524762d8c2c0854f159a1b9c37584790a4a31745f9882f00b205744e087308243059482e85a90242109462285b102f6313a212c5a90b5a16bc61e817b88a61bac864412182ca04845f985af17d104860b285a902f610944768121039206d43a3412182421bcc37886c706be13723a3c5af1586039c37985a911da2d642aac555212e4aca2aac1570ff110960b2905d0b5231142d88c4f01de055c01c81ff25421d94004810713822cfc62e86e70aa905ee0b2815720ba05ec62280ef0b62313c2928b3f020e4a820bdc5090b5a16bc61e8525179a2cd20b2d05d02ca1bcc37886c70b522e045c68b85171210940bd80eb01e22abc5b681b3038a07241f88b4715ea0d7c5b893290e861d3c26e85090a4a1fcc58f44dd93b6244a212c453029a13742128b1e89bb054c0a78b7111c62bd20bdc45302f62c7c29281690a9d05ee3a38453170213740bd844b1722290e373931482f7012c46e8af5038a06bc2a78aaf168e1424728810b02f5237602580390e321d3c863854e89bb012c3a38b810de605d40b78b7115ea00e452186e70b022e4423c844b09ba1a7446e8b6c94871bc432786470e26237435c8bcd182214247e88b6891bb0f8c82b8b768e8f114c37888dd0aae05d45b8827d05022db43a38b908aab114c29281690aa923b62d78c4091c71bac91d48dd8dce1bac5c8828116e121e601c8037162a071456647478d661b9c38941a9820e4aba0b2c1650de61bc42d481a9041e24320d4c16517a616a447188dd10f211e462a81a9037606fc5b18b15159a04240758091015e1cc43a3924f07e62fca471cc550de619643238581037e126246ec173256d21e637985a90b0231542d58c4a82cb083c1f286590c9e131c07a84c1085a1b1435d94af17a616a446e81650b5621e45ae853102e6022c4768a4310f21bc432d864f0c8e238c7d78fb5065a0c3c80b892294871bc4363865b0c8e1bd460d83ed07ea1c4c0dd81bf17f239dc17094dc91db03d437886c70cb6193c32386f506721ae45458c83061e0fcc1f6835d05ba53745fc86f10dea3eca471c6f111cd21e637886f511e9059646e86590c9e131c07a84c1085a2f4c37886470dea16a460e88e307e62fcc1fa88790e261ae4500836906ce2cfc5e08165190521e61fa8bdb04fa03c437886f510f621e436286bb0e1a290c26a869d18ba1b9c627853102c205947f28c8306ce2f02471cc1d18aa0fb4604838b03522d8a46ec6590c9e130420f90e517a6237460e88ed07860f0458182530fc2238a581c65b0c9e22ec1fa830e91db307437a8a270fc20fcc5f9836711ad237628486f30dea16ac2c388ed16ba23745968c1b03762f3458148dd8de61bd447683c111b92d762928c171896075c0e08b5d07163012600c3c1078626125e9c20f17a62cd46008b5903523102600c6f507ca0fcc1f68c1317d230041c5836911ad2f4e36286bb188a1bcc378890b295e19643278165028600a408a8b5920de03d406d82e7098214942168c3d003e2b9c1368bd318820fb40df914b28762b0a837c6590c9e131a836c6450caa12625c2cb8d0b562e12832c69d064d4186075871920e24a9282ec64f0cb2130282dc3530d9d3a9e34c83d69d3f0b3c9b34ce5809a01246724e15809e013470a4e959d3e3a5413f82711d4d3a5674f8e9504ea3b3274fc273050209f474f50599c2e09cc7194a318aa6030a4f0c15d29912706140939892f309e41bc47938e9e49d23bdc2fb0edb0a14131413384f20da451887930f2a1d3c3b6924b02651d2e4e089e1078625e21d3d16d07161d2c3bd83a6a0af053c1b492ab0c0d23668838034917f23641e288be984b258450789a7271629f250bc3c921c2285c8e78c2480230bac008505182a604e200bcfbd001e005c3d4400382aa000a009c4430025412e22b84faa0871894313808a9a1f03846875041874a0a741c6503f854640e62ef86750cbd142e14e850a8c7b1e747b983c10c79409614e83a51f35407e8869022a0330eec878910f2176448422d837d0669404e0288bdea01f115c72d500d845209223b7c4490edd401e140803902b21ca27fcc64f0cb21312051c09d01460c4a3d3c04b062a031c00087188e6f16c49cf442388760fec93e84230f4e1cda17ec22705fa015422d85eb1f9e506c56992909fe7041c904453f8a1e041c29f4fef82e6153a7f3d17f05122a9a7efc08528113196655865e94731a64a31492b8d323192494c929125525b6117826692d7042c95744f18df22594278896a92cb25b42c3858912c925b64b6858512d128161df83c3140924ae495894e946b28d42c28a388427084c0bb4fc38892))) (q (q (ReplayFast.packedGroup 6 0x427606f8d211dea331478a8e6702ba32d284bc189032a169a84ac3691bf932ae0a88cd6946332ac5185091a2fe09ac1a0835c9bd7119c6f5508ba52e0d2411882dca11337b434e8e0299e733cc249508782ae354243bc87718fd38ae68b9133195d388665f909d18e52df67108abd1c55237658f8b7d15ea23745c84b819676316460d8abd17dd2db65c08b6d0d3a2e42842c24322bd420607f84f6a0fb19fc8c886a29f4f199c4ad4c4391aa22b446694a9117126ae4d5831b12b5124e2338c7b1886124a7c7cf8f1ac918c607c90cc8c53118431886289dcb0edc3c745119b3a389c7728ef51d963a6c0a8851091db3e9c05040df91da037a839cb1b06c5417662f9034985f005483d8cd5087630ba82bc34108223b7a4f1c3b713c53f8e2b693429f1f3c345968e889d9334fc8b94e99845a098a6f5d35f0989366e233930c90af37ac74c8e231d92215c6cd4ae18d961b2457048ed81da23b223bc47725c62c6a5b1c67705c1083605f820d03a119463218650962b2d8c58a4ed79dd63b5c0718d1a9ed30dfc1ae496b9b2625aa76bcf691dd5095e7138d8319de385c71982eb04ad375622e84fa98f3023c06347b58c46022a3d9c7b50f663b5c76d47319c56375463c89c10e624aca704c47108ce16026e0c2bb1c1104768bf811c8f57124c6e0846708b21eac1fe84c09ed337147868ebb1a363d260a98010812f025c06145338c9614ca6a4c6d71dc534ae2b2858099373b8c0e2906c8f7307fc3b287970ece0de464d8d2b290200249684019979a053c65f8fd50f72357c639872720ae0062236c14f2202087e7ea8d49197e357c639821f1c41029e23680a69e5b3eb44b683609e0b012c6df4eef915e0c6c45d4ee38c8a195424a4ee18c8a195424e4edf88ee0d7a46cd1cf032e236223bc47706c93b5e1778e9a823f1b2c364811e9d9b0a943154ec796360d7a756c7070e1615325bac35f06ca1b2c165401186d60042393ccbf1abe012c3934b2b96562dd24edc04b13b539c61a08360993300f401b8c988803116420091729a5f39e47b24d039a0634bc738827b1d9907f665d81fd1a35354e6a98e5c923f185c48f4ea381123cb2288c51102711ed63da87b2975747f45d54e379c6e3d946e28f0d1cf20da47f242e38c8a195c1714ea19b26232a749c2c905aa197a745c6450cae0b825c2c64921f92b5632193ec829f2e140a74423802a53ac56a8b7f16f6108c556401f852e0c3c114824e803b007c00e81a09cfb2b5c262409f8056027c8f74b8d971a366a165c2d9059539ee189865d098939e622384411e9137660ab8e789b1f32fc6ec8d8f1c5d39e60ae8c9a9a9f055c0ae8d4e9c230ee419a83f69bfb05749514d7987720eb469fc9e50bbe34fa6a2c02b1af108064128dfd040131be01c803d006e31ba69bc28712d92f365e68e1093b7013c4ed4d339a6e391c7178d7f1bb209f46a2414f829e34940a98d329ca307fc6a5876320d22b32727d1e31b2538de027804b1b79387613682691d2934266598d089a0734bc6814cb382a205746cc869d1b5932666598c98979b03b45e64e11979a03c40748c7c9bfb03bc2d78059206931b601c803b006e31b26efc02d26d52f1e86684ca908321044ad4b9585b62ad45e389ad172936ce727869d1c8d209621e882498bf317c13c82811d25364e6c98efd1b660dac7564d939bbe36941b38d929bbf0da41b68ea09b230da41b68ea29b170da41b68e109b0f0da43f24d79805e068268ac64b290d34260a8815d1b49335e04980c6823f047c5684ccd80ca03bc0708d091a2a335c82b8ccc9aeb178c84a4d6981de012c0a892d1211534ae6958ec69abf35e434e8d869aa7389c34e8e6884b70dac12d4c638096318a100c0ef04021d943b3872500d2209266ac03d01de3352633c04b18cd2d8e0768b629a1f03bc6874cab99561b3a1cbc3ad072e073a65fccbf1a6d2c5658a8b62970b055c5c24d4b82a24fc40ff4d4986321a7465f8c731b0e377c7278d4586d2363a69fd2970d9d2c560788b149a630ee426c4d2f84fe09dc13e8ced1cf934b695d8033044e047265ac08f1fba213c3b1831b23f532ce65a869d196534ae34e8f049a4f349c770843b1dcd349e22384411dbd340e6768ce6814b029401a49e593ca093c2f286ce99db09b48f08e9499cf09e41408e7899ab110c83d4cd38572256a65fcd310d3a34fa64dcd4b0d3a354a639ce1d0d3a38da596c2791659237622088dc98cf013c0268d9098c701340248cd298bf39ec13d8f169813012c6044c5d80aa0a140454c4f809241f2092c0e1024930f62d785b11de5305e11f80349823192c15582a3262130260248cd08d2f1a5c3894c0585021d1a103c10b040d2fe604e81e50341053e0ac8157029e35ea5f9c01d01852fa602a808a97b7134c8994bd385160a441b2438187021bba5e6cbcd01ce03bc64d4bcd98f203ac7114b5d95ae3e7a06fcb5d19ce037c63c40e5979a2f4c07580e518bd2f4e63e80df19d92f3607380ef01c2319a5c6cec906d23b5a022ceef008a3b8a5c2c15d02a2349a5b4c05101e6022a5b1d149228a340a092c157024a07fa5aec0e701c2318a10fc3692775086e10d821f01151bf633f86fd28792d669e284fa8937191c32c849a968f03440814b3f84fa2cb23efc1570fbd2cb60ac916106f12c560718cec9607) (ReplayFast.packedGroup 6 0x349c45140b18a96290c38386eb099a15240d3869b0a72160c28e8521095a02c407e91f50816070c1d681a9103e022a0d4d3850746248c1f683db076e0ee40d88ced1886053c4ed82e7061a0c4c14182991722137c0a7867f08fa0e540d48f9b25ca23ba23ec0ed19e207fa058c3ad0a96290c8958f7d0a921a6c05884fb010214841ed854b14861bac36a83b9076e11f42d18ee488fb1bac29083db0a96290c1f683b70f56069c0e6847d1a8a099a058c5210a96290c1ed86eb1efa1b5427580b11dca0edc2d1cb81269911f6375852107da053c06f83db0daa069c23e8bbd16762e244298c1a81630edc23c85210a3a145c1f683db0a96290c37586d50a92069c28483b9039a377c00e826d0b460a0c8b98cad023602c22d1c6eb0a420fb40a780df0a3a0f6c2a58a430daa15240d3847d11ba07fc3b090710b462f6c56e45a3991e2bb2058cc5f18da053c4ed80df0ea2260c0589035088e11046818f4a88fb0eb40e68fd70236278a16bccb31969007e258901324f602844768a1b003d09be32a864d10962b820d3c3e9034d06f602780491a3106e613794b4834f06e40e1869b034e1a5c2d141a7837228c4698847d1a9206e451880f300a2152c2a4808b0dce1b5404a85a1037a069c1ed81f50a3614940a08467205a4394260864f0d9e400414b82d727b227941158410946306e40de8a9a88fb06e40de81a70d3611f42d184b118f1212e29284ca88fb1a6c0dc845d0dce47d420586d50a9611f44d780fd0b4206f40d383db0e5250140fa84b1095602545b480d90a36050413680ab006a526c1db83b914622e245888c2917b2316461a8157088e013c4254139961633246af813916fa1a7470d40698d3a2a2c6e1803900d134a66948dbd1b4a401c6e44d2f81da03bc7754d039aea3b225c0c105170133fe0278f049537069c63c46d98c9e196426545a38e261b642d183db0e0906e654d81a7037216841ed83b727f9331e027806e995b191c32c849c9537083c54d4c7987b61ca2637c28f046531866e28f3b1eca3c345efc10b15792dc69ae91db09fe14da566d0e3257214da54dc1a7039921e60a78d3303fe1d843b1874f20d248245664741995a391a394c1f10a4207da303c2ed0a23038c0658741064102c66638dd11a4635c478b8f450162181a24dcc9f1b3a353424d8d04894333bc69d8d8318fe126e63087f2869f037c64f8d0518f2389a0ecc50908f21d420d3c1a703ca076436c93b883b31a6c0ec871284770da46a54201820a2dc20ecc1a703ca1b842a586e70a92077c0ec81ad029e079c0288185036206247088375076e08ec5e6834f0a32126c8e88e9518ce12848718c6f1aa60804697903489372f340a7840118da33b46a98d4f0f561d943d38cff0d3a38da1a7cbcd076e14dc1a786cf1aa61eac3d3869d1c9e325c786434f8936048454d8c4125722cec6768d69185108ee0d881a703be07640d6814f013a07940f380510a122f7c13684ab0a6e13fc574823b0802137c3d5898301da353c3d387610eca1d3c3948dbf1fe6358211dc26d036206b40a782830476319c9ae8c6f0a22260c07687a7206a21e422384410e7e36e20d3c1a7035a0d3a656cd57195a1eb477e434f87b60d3a676cced1a050d3e1a790831aa31684261452787b6167c389434f87b6168422e869b239a07e4841813f0a4e146c2ab86e722560d3c27d840b0102037449582690dce38743d98cf1058a353c69d8c7f19de38cc7348e5724260564394873c9a9f52d40ff815d1aa133c63b0876520e2032c6858ccf1a46401c68c439383622d621a7c11509d6119c04584cb1f3e193c32686cf0726400414b834f252d33a66a58dfd1b311dae6a5876b1b420a046fe4cd1992e1dae0ff8d4b0ece368c6d6876b1b111d4664f8d9d1a0a353496990630fe51cfe3f9874f0ec252d2058c7510eaa41a439f80b10636484a664ce611afe2af472348a39b52342c6a88f171e0e228c78a47a79e2e37447a2827d212906a60a787a701c633446788cc9035233a23d3cc090e4a3f9439e8ce90f4e35ea693c0ed191a325a67fcf450e523cca646c36906ce365263dcc7b0b5e3c346b28dc50c0e3cea63dcd6f1e2a373c3038f42930706b469d8d83209e39a44c18e328f57389c7658c9f1db6367464680e7212912862508c7b0c8e1eaa665cd0b196a328a39cc0df1aa61ce40ff909f0ec241c49528d1b0d3a348a64bc27d1bf9228e22088a2991f44cc06582ed05d6323a646ce9523a2339a5edd1330196325c1778c8c9723137c7138ded1a4e2a7c39087190e8a41c48a38ccb265233fa5bbcd3b1b0638cc0838d8b255d2dc65c0811a963f33bc8998c7e8e73341464f8eeb17b61ce257ac6991cf52a7e07080ed1a0913c6278896512dd2a6e57a8b1f16e22ddc4c18b90952b11fc78a4a8588fe399a522cdd91a9d286e1828fcc936b26344da8a45077e286a4dac98d136911fe5428a9515362a7a185c409002a0c2c183847ea14f400c80483dc9b5705740a88daa9e8f3cf47a38edca11342246fc509f99761a746634c738c86192c1874b19963203bc0768eec963338a40788e5e961731cc7174afb95f62c2c34e8b189ba7353434e8d709b3f367c6e3869d1ba5341e07680e11a0d32ce0ae81511b51081e84f869d1ba23d146598f17040e422284fcedb1d9637b46ce815d040d)) (q (ReplayFast.packedGroup 6 0x33b481a41ed8dce18a20d3c5792912160209ac01d036a04d209cc7af078a22f209ac1390032195c36583db0742007426683ed0dae19542ef85e107460edc1dc81a700a212bc09a41a78b3e14e439482068273006432b86cb07b60e84271869b08ba007472283e90d7a19342ef83a300a614840b481c70e0a0edc1dc8139034e3e1c30041a78bc2179413541398bbe179412786bd0d860a5c809826e826b1af436486cb0af2160435e86550d921b0c3228537038e0724a4484ab15c1028e32386590931006634d85270dce0062034cf7b0b01018e13482328033006405140458fe610843aa4019803a07043838201076e011400c80630242234a031c0450a96518400c8045003a0eb41dc83db076e08040e48bcd036a071c37586d50a12053c03485190d9e04d49a78b7119da018c3dc821e80c7053c5e680631b1e39446744135875a0ee41d191d11af2041409c86630dee07fc3ff87611ee61d3c09a8d9f034e16bc48e88ef293e237a0d3c8571b26325c6d240698daa007429b84fd0b0211e41d1806908024e143004069829e2f348e88e95058a3a8403481a70e4d01a622584d5087a1dcc79b4019803a08040e48bcd038e1424290801915f62db439f836680331bac00e81c70a42147428b8045075a0f6c1db820103922f340da86d50a123f5c03485210a3a145c36a85490746142489582c50032018c6ba91730cc61bdc6768825100a11b43f185ba808b00740da8f7b003a0f6c0da8729280a0eb41db820103922f340e386eb0a961524284858108f20114323864f0cb62bec5b694b50ec21d9c3a787b70fe60d9c0f6852502421a044c38215061e022c80b89e68d0304846099295181d0d9e5a18b350d3a2c92022c479075a0ee45e686d50a921a040fa94130a36149468186cf252e3264299916f19da0d24117830f008a20940d38b0b197e385471081590c061cc43cc8db30d3a20e41b38e6e834f37640ff90350ec6013c026800720d202bc648404599322f343a08929034e29140ff87630ece41a40228ac306361c7c42186028d031ca41d68bcd0daa152428481ed0a2e14747eb814f00d2123c00c8d7522e633b40318825043e11b40ff804f0096001c3b18c711b7241a495a4063979a393c5c6810510f100660a78bcd00c63f5400c8d8e80d3053c1dc91d11af23a546338105058a04e40ff90350ec21d943b3874f026a34a4225843d00d23b9a1adc35b0ecd080600e81c10e0e080400e81b507460ee41d68f7b0b02122424185ef0c033e9c37b87ff11c2248c31e88f0840f310c7d38699061a0c4c1298299040e160c265841f0dee20143f188e1124619fc3008f9b144d16ee414947d1045081e49186f70ffe201c7b9871d208a16cc48d42018e0e00740da84cd0dd6152c36a869b074614e41db83db07720eb439480f9094a404c25780d91ef612c427b927f04da07d4241851b0bde08043678207130e26ac5e542079f4e1bdc403871d0ffe1e747b988050f6216cc2dd820712f61a0481190930d460c6c4a74207840e1a04351831b063e37f44948be2840f26142c3898e84031b1c63241a798fa3704711401d803a028e34d8526803b007437392171efa0eb41db854b0a9200740d3881f0dd60fb41ed8e110daa1b9c6a98d2f0e72353c10087610eca06c43a782070a42149405180f324f21362103d0891a5e142463082071ba631ec3f9851d1ba236a48038dbe8e731e3c0968fe9170108066a98a45039a1ce4a38876b0401004e07580128bcf02e42f3484b8b622a82422d0f9212120e60ac89788f5f0efc7da47ab9a7a3dea333c667186d1e9e1dc88948ed7077ca3947519756211238fc44b1cf11b6613e8ce68d2f055c3d7467588ae4b522d1c46927cd167634694568953077c42d44a18baa1c7a24dc62721090f562ce83d488fb11bc4d743958076524a191c03928b90b5e1dd8b4084af19d458441d981ce20e2033c0f100cd06a63798b9c81631bcc5c5406399a21daa00ec549003a152c0d386eb14860f6c1f68015007a315c5c38bd717da306413f815d088e018c00d84ab198e30ca031cbd704fe005401e85df0bc2018c57582ed0092247c8a0401f9c2e095c1128e0a803b1a6c00e80f91baa152c809826d0956290c1f686eb1efa15240d382c501620edc1dc83ad1fd251cc0e691f5091a02549c2801f16222e2461a8bef17b23164614815901da013c220806e8163069c7be854b003a1a6c07c8dd5095612bc1f68a430dd61b5429b86c50a023b941db83b9075a51c40e691f5091a02549c2801e803b02c42a58a4322560fb41ed86eb0a92069c34d8509058a028c00e91f50816070c9c2814f076e0ee40d88ced03b22a7c6a781a90ec235346ce874f0fe507666ed8e331a76360c7258e6902122af20d4c0ed1a9e1e9c3b08765123e22cc83887250636032c0258cd88147152c29286d9258e050a00ec3ed01be02c437586d5003a028c7728b8915922bb416b8bd88147152436a8acd07da037c2a58a430dd6142424d814f09420edc6658d4f19da0c8a00ec6d508f200747728ac922662bb200ec3ad0a12069c7be849b0dd6152c521847907b60fb4250814f09d6037c058912b0daa15240e68e2b1996351400e82011a4e06a40d084a9014609aa0d4c3ed039a119c23c80df07b6152c52186eb0daa132c29b81d90ca210044c182831c56) (ReplayFast.packedGroup 6 0x9a22ffc2a508e21bcc999812d03aa0b3c16a82330cbe1b34256857085af096c162818f07ee0b5c41787988b7711c42b98a370ada523a16bc25b07ee0b140c78471083647d4205845f05ae11442b984cb0c86477c87389d0883b3cfc2d68e4a85af063c12d83f705ae106e0ea885105b50b5e16284ad094e15b40c984710de647d420581ab0596101c22f9073270e274212dc2c50cfa063c0a28471160e0b5c1eb87fd083a12bc07c84ab08360c242b985710e760f841119193229e096c22dc9270b1223ea12dcc6704b6399c2dd8f6d1e2a17ec414425b9cca3c4c6618f6b1b9a3d6c7608dab0b7600dc12d441d960e0f5c34c8471083a4cdc2b984cb07c60aac228894f086d10761f183e1058a129c2b6858305ae2c1c1eb8699031e1e641de867d028a11c43898909083a0c0c3c686790c223eb4411835d068217fa20ec7fd02f213341888299055628dc1858407083a184437f8813101e20543d88f770e3a16cc22d8615072228a4331943c88b7276c2fd86ff102a1c7406f85b71d2a057c22d8747089a3b2c66587a48bf700dc2fd888e90530584602438f927e0e3c4fb47fd81fa025a3fbc1531b011e6633e8857025a102c0ea42d7858a11c416b84af01f215c439d83e10e7f464c38942d7858a11c437986d906561a64151865f06221cfc16b856d0ee71bcc1f087130ffa0b647d681d506a63a0216bc3e105ad1cfe34c82a308e21bcc81c89d08db32c1c1eb46a9928a396a30dc15f20b916e64ed85b91a223c7c77c8ed1194e110436c815d196a42f222dcef71e2e3b1469180111ba10b1658382c48823522c15a823106b90c2e22b8451080d0b16162866f0d524eac716879d017e0c2c39f866f275602fc716940f08d61254379818f031606ac346861b066220a41038a370822116ca2a94ab1dbe0df45b4430b8d521e74162866f275602fc716830b0e7f2e6c33793ab08d61bcc2ba861a86170b143548e2d0fe6537433793ab017e1e7423586f30316186c4148a370616237c476461ba5de1a343378495248a026448794ab0fee3f248ed861b22e51aa627482c48cb30e944df42c58e1a0b140e8873f0cb119b61ae919d0d9a11d42bb40998cbe0264a4546598fe61bcc238868d0aea196426c87730d520f84476866d23ca06a2354c6f30d1a19643b9847109b2131495c85770d9a15d4354835d13ad1dce19d87728d530fdc3cc86a903520f5a3ccd3eb0d723f3c32584008e7f0b140e886f30e7e196634684710ce22b6a162c70d03161e6432c87f3058a0f84476892711bf284c45ec3a511d119b649483a5117a3f1409c8926858b1e6432c818b0f3a24742b7818f1fc6064c37982c506620fdc46f8bb30cda29da4a7c2610621237e0c583bd0f3a1a342b7858302f20a6418382ab098a28dc219892711be3de451342c58d1a246c356865f058a522c1ae491d831619643f987991159246e1eb83f68cb31e640c7865911e313bc2798ae311bb05b47e9837b025919663cc89d709e62b8c277868d08e21ac40c5818f0de604ac56c808b0d56196446e8229048a15cc51b91a512351e660c5818f0de619c419b88f10f321e747f1856f0e724c7c34682a50d7228dc48e92b90866115494790f113ad24d605e81028f3313bc3cc841d0d62443c4eb491f850e3a6248ec3370ce21a3435c84c5080e49148a687ec8f33062c0c784710f320a942b98a3712373f8ca4748f1866e0fdc0c586f308e24c7c1eb47859da63cc46548d1304fe1e12477cca92426344a456c8cd074a22b2476cf3f1e7616c472548e1874a24d228cc471098a10bc219808b146e0aac28c48df8d1a1314835841f0c2a1f8435c82530c960c4246ec3f706060a5a462d0d52001228e16f9468912b360c72b850f1cc521e633f8f9690b7530c39d48578106021c0968ae290734ce405281ce90530aac7df48259eee4102185c68d08e21bcc274866f092a4eac18594aa8eeb32cc3ba8d8290474e441ae48079e5638fc2d68f2e8fe73cac71f85b11e4d1e763f9879d0b5a16bc7af47f39cc6399c2d58e5c89f3389c15c8e0a89eb13e427a808a8e7f1a9439f47b984520a2c98847af8b6232ea3cecf630b623d9a3ccc6f320211e3e0708cd68ee71ab462847418e8237fc68f8cab1b951d060af85b11bf2335c68d473f8d5603f462846598d4a196239cc67120411cc62d78f428e5313e408147279ade3bd478a8e67296a4be4a69471f97de2f645de8aed00222cea382c27f04ee09c473746d78dae0ba41768cdc8daf33841758de28d8726745028a1e8d1f0f2c0fa4681802a10240608ee08cb31aac32f40a59a8a377c08a80a48c9f50dca6946299ab6392c94d8db48c03167426c868d099516ee07680e7194114de29b8e2701d231fa29bc0ed01ce327a293c30d0d1e098412e90c28a3b05bc9e3451984ba0c42271c015088e10ec61c4421802a00f401f8b3900961082236c241011510860a9810b2171100618883d68743159443743678afa2ee21a1c05100ae130a162c34106860ad45d8426f91e60f0c462421f9f4a1bda10ac4f30115081e33793cc840310c42ce41ed9f0a1f5a00cc3b70e1a00644ea41a788ce522209ac4fd27ad00761b4831480330fac00e81b5003204d41f6869b0bc2191400e86d703da495400d8c4707d2005401e86bd0caa1b2436581a70a4214745988d09076e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e742b6856f03260b1437981fd065619e45d9830105564c3451b842b15ce50844e841fd80c603241f188ed03161fcc58381fd04de0c464948299874a23d2137c92902720e947e2898083fb0b14583818b00c603241f188ed028a4c143ce856f0de60adc13782990d2613142198a37054a197c36182d509a60c840fe429986662c1c0c583e311da05140c9829926720bde13486c309a6364c473429983aa3a7c47c8f8e84df062c47681450cc60c643ce8583048b41f426988be828b09bc49240c980c61e740c5856f0326160c3f98b07058a1bcc1fb80c90e26051434c903f08b60bdc14c81d5168e04ac11fd043104608fc1228a370116103c215846285331a641de817903561364763836506be4c342198fad2722107c188861505320e3c24283910fe20e9450f8665144d0e467bb839114591216a4285fd101e4cb4513438f8cc60ef445b85fd0dfa134c4a942f78de61e742b78699207e05ec0c787f329ba0e3c0ea871710ae04b4042814d05ae1e742c183bd290a204c3d882f70c2a4684470894685ef1e742c183bd290a204c3d882e7093e12ec184829f1d2a319c5e6867f05ee254422684d3287e1214860803718f9127e34c930d1f724d3c806831088b71bcc3ce856f028a1a6481f83f70e260ef40c987f3093e2a0422d81ab09b23b1c1af930d08664e4420f8a7b0c2a17f224fc1450de61e742b78699207e1c4c3f9838f08b7257c16bd13f05ae0af43d78c7e871f1a6426c8097261a020c38b8fcb086e3eec01983110c964cfa12bc1ab017a05dc04540c987ee018c3ce856d032605e42c18b07058a095c0d581450d322d1c4e8812b019219e45d98299060e14641c740c9858a018c3ce818b04ae4ce4064814513a204ac1fb81ab168e1a64173856d0ade1bcc15b82db0546090411e83530cbe022c51b86cf087210ac36f86d30ee6319c74a8bcd0eea116c89f4485a27a057c22dc5fb21810bde5e6879d0b06330401b82f725ca1a7471242f7a27a342434e90c108823d5a16bccc1057a44f4712429f955e39a212bc25715c6020476f89d084af07541fb80630f3a062c2b78b070de627447538b74828b0fdc0c586d881930b143894063858a05140318f89039e074428280bf019205b4096837b09ca022a064d31d03a23e2424686bf1ede2c1c38986ef0aea12b405892f51235018e0a282c50de6062c03184af01f212ac2b991bb219a139425887130d9a1afc88182ab107e1bbc93d867301920b4c18483f6819331bc24f406381920fc4064818f028a11ac16282d703aa0a7c99b857323761c4c3669193160a117c149812b05ee19cc12b861d093a194c34c917900c50bde35f86cd1b62414c99a89151fbd0a7e16b81d5019204040c78145058a12b427282f708b60a7c12bc46b0de619cc12b865f025a0aac7ef445b868204ac1ae828b01150a7e1f1846b0316139401984ad0b06075418c818f02f213345838419025a4cd424e8fdf0c960c5c1308923053e29ec822880f1eee26ec2bb42f7858a2c1c06482d70ada28dc38981d50de60bdc58286df025635d217bc0c9058a2c1c0a282d70316129c2b68a370b4616ec242871308d612b4379865f0532160c18c8179099a4e44740845b12460a7c53d88e50d060bda22dc3e30b060c6423c91031c560c0c200c8c906433ebc47a430384de198c83e42f78fea23ca16bc0c90326062c0a28b07058a1bcc8fa80c1035612342dd80331d8e0b5c8dd87132326519c97a42d7818212b42a982ab18850a7e7d3907c8193062c22d814505ae11ac58382c50de6139427580c9266e46ec38986cd0d7e20fc37783f7053e1274328864b0996211c200429fa2f245941ae8f9f188503260a284eb09ca116c0ea82d70316063c0bc846b099a2c1c16285830ada12b42538303093a16ec32586610ce60bdc99c89db01be1bcc1fb83bd0e261004113822f13263a041ae812d029a479c1eb892305ce1bfc4078f770aee1bf483e827f0b720e3c22687190e4a41c43c48321122e0a7c06445b98dfa1bfc40a871d0b7215c4459457792be259c4e24303894e12b42b68583028a13ac272845b05ae11ac16286f3090a197c0ea818f11ba0a640c58179160e0fdc181871307ae0aac51b85a322260e3e1de838f0aee29e433f87f514490e3e1c78a108aef29ec54086830fea28fa2b8c571193a0afc7394571857a0ae4643445b828a062c16280bf0356123422d85730e2615c41148b0709ca1e3441f891a8ae3139458391bb0d9a1c4c2b9818b107e464c2b893ad02ed15c664193891235116e0a282c523ea1bcc25684e50b76154c155818b017e2c1c48d82f7907e1c4a16bc18f0fb64cd40608919054a115c0ea82db09d64ebc095846c828b4fa416284710cfa05140e781d10226102c22f8577058a1cfc1bf890684b73e6437d414584b60b140c7847105ae12bc25880f9095615cc2b8904b0e7613ec8668439028a0fc48c98906828b0aac403867d028a0fdc18782270bea17fc3cc87fd06fe116c17b89608bff0b9c15b841b035620bc32185ff0b5a22544ef45ff9cc63bc474686970bfd190e3218dcf1eba14fc6b746439ada3bcc7328e8f02ae17fe076839485af096c162867d031e0b5c72d900f07e202242dd85ff0f321aa41a0869905560d7411383168bff11c4379832b054a17fc1138aa7025a075416a865f0d26) (ReplayFast.packedGroup 6 0x78c0c28187212e06ac9b38097227e0fdc58a80830102095c4e38265105e1c4c37186e902660a7c15c8067257234b4164c4f90b623a22033c2b913b62bd4033869304d21ecc4ba897280cf2bd47fc84c50c1610141ff82691a7e1ecc26f80671d11099689f88ed0d1a1c344b082b90592099448893d11fa21ae2132c321134e09941768035044e33d2164d13f11da2bd42628321134e2b5c11382ed19e9095e7318d1f0d2e07fc17688e2842b0aac34c8312820f169c0f381e3030a277484b81790ffa129c256810707e204042d3818513ba47143cc8713201e396c354873b2722464c1a9808910463a047d68c112091041e0ea83f7020e23c4417410787ee276c10a87130dc60e0c374860b218609a43d9810701bf037c63f8e27057a38fa06fc0df047f057c0a88dca81bf037c1a781ff0ec241c447780cb057a31a2083c107126108561fb816d01be1a6c27784f30d622b047e9860f061a17ec3d9826d051a1e14a6e8107296615c40af834f206a0ae415e843f1909041e4978929221102b60318215020e1e7438985a7212e27740f181e7284e23b415b823f01ca095c1f88775003a38cc63f8cef1b06023c1b483150e5a02b200ec77501ca07fc3b09071059216c46e28d1b003a3c32164ccc1254a347a12bc41b07ed08fe47682b7035604cc19983f1059e095c3ba8365087208fc1648d3b1b0625d49dd42c9999a16c46a78f111b960d6c74641bd9e2235ac4bf8dca826723b489f83f7162a1ba414f827f0266181c677413384fe1a5c0ff88690ece0bb43c590651a35041e0318107018207540de813307c60b240c491d307c609bc88180c108f20adc0fc84e509560cd40a6812b09ba0b447328d851cb2143c3a542c9821e030423c82b712160b24096814d05ab399c168c2c719890b2633b90e91646179c0d0413380c6041c0de81010182075423c82b70b4e12bc4ee84a3095a078c272833505ee05347158b1f058e2b24a0d8ca3191204cc63a42c7a602448a119c0e701c231a20dec0c103aa043c33b880d0fb62e1420d82a9054a12741fb803513ba2fe41fe9302820f133410a80630cfa041c18c832b201e396c582843908a208cc38983f107c6477c9c8835304de449c0de81d5021e04b48e9835d058e0b4493d81f912160c0c49141bd87e24e441a991df03560b3c16482d51f062a1426f927b09ba06f46908f6701c2186a119c215020e396c228867d160a403c03185a7094612b40c3818507e20cac38993912326101c01a82a506a6506c7408fab04650d4e35d86ee820f085433e8063071e1c4c1a98391083620bc0d5840b0ea610e42288cff09ba3bd47338f6d1ade373c076827f020e40da1a9c67d08be1cec20580f903aa2e1456a82db0996043c096824706a6216c219850715ee191c0c743918e2619f49c8841d03aa2e1456a8537021e04b480c88a323a611fc7b68059072110760d58f83081f137477a8f15167e35ba1c7c67d056e169c25784a713ba128c256912d284e0fdc20d87130dc606ac20586e90c1610e487c87b3071e103c1658b3b186a2c4429f8c4a881f103c74d8d4d1b3a2a3c73a440f8e0a14421c7cd1f19b2333c29f8d18842b018c19b82150f3a1c342d389dd030a079c3469427260e0c841c78fd109890e3e372822715ad085627483370ce2018c10a838f07c2106c20786f5031a0a9c8e78bb0881f0f84137870d081e115c33a92b907fe377ca2889b488370754087841a881f1ac419b869b056e06ac05e840f09ba13bc1bd837d0115103e7b68ef51cce3d9c7aa8d6f04fe057c076844d007a0c9c7fb8789001246121c7c3370ce2018c2d384af13ba1c34a13838f05ba247c190438fa2fe0c863d989a6842b1c3410a8189120d085603191c513ba1ac419b869b056e085488784dd1e2a3db477a8e671ece534c13e844d0c31085603191c513ba1a9435883370ce21a6c15b93bd064206140f0838f066e19c40ea87ed05c20a949d7812b048213bc10a43919e2a3d9c7aa803d10510e3e19b869b056e06ac05e8213071e1374277846d0b890e3e77a8e6701da1c9a190c90b1e2a31547b68ef51cce3d9c7aa815d04fa20e4076844d007a01647fb431182be40d217bc1ab1b2e3f4a162c27d2065060e7ee8183247d0a6627584e5107d09be20e8f42828b0514492423f9cba371474481331e1906a6225844d1ebd063e36f86ce819310a4a4240b1a3a607c2031c0c90aea018c16287130192073c9368471016205b44178112816307443f98b072326063c71680bf03521a640588673047d091680487ea847f256c1d28a2483530f5c55983f6831f464c28185050d9a073c0e88b07031e0f5c1fb88ed01f60a4c7d9833d059e19b20c7c4710de61a640d4818f0c4a187481f843709b222020c7c1a90de619e405b82cb006a19b49b891e70225032603180c907c223b40c5879d0ada064c0c782c507c20fc458386f30e2620bc37186cf069208c41178fb318e62eca0a2c8e5078223ca064c063019238b40c587f3160e05120fec299116d051645e88b08193018c0c587f3160e0b1406483e311da07f4389814506560cbc11f824529b908fea10823e848b0cac46f414587c623b43ce856f0316160c3f986f3028a0914188879d0b060f8c4768245066640a413782f6848b0c64122426f8d26506c96d42458cc609120fec0630192)) (q (ReplayFast.packedGroup 6 0x1e7404a80fd1216036c1848e011cce0b5c6e78f1502ca3b0a033c01d0002018c0f9890b1c02399c7b38d210126341c0334003807a40d2000c01d03a2018c2d3800103e2510c25780f3097e12dc476800307e204940a782d3067a04cc149829f034216c46ed8d8317be38ca0d0cdf91b8a25ac786414f8e1a2a0c4d383c5141d04ce7af8e631b9637fc0d080ef0fc90496749801198822e242d88c4a80070004031801d0b4e07c425788ed097e12ec06a81d101e6510c0e7913f07ee05b400180c3024a1c4c41786e30dd2182c87c8011025a053c5c481108007018c00e80010b4e07c4a2184af097612fc1fb913f11da1fcc0e880f3039e3e8c00187130dc61ba430590f90022053c6ed88951aa60e2c51940119cc60684099400382da1c349838011181a187c1ac843921f2000c4d383c51505053e697814e8343372c1b68ebe800744fc0d08e5d1cc6360c44a8e571c0a03c400141a19a5e04cc0a7c5b102be37144298eba8267372c5f28dfe824b026c7b8820680231c341c393068003018c2d3801d03de0f3c00083e107c644fc58a87750e82376c72e8e631b0638cc677844904fa00448a38e170e7a45fc989803b1c150006031813309ca13a400e81d1018212342d39411095a128c25383cf03de0f2c1f083e30e261dd40008085001e2e242a980991d32007a007ca9f03fe1d84838874f024a031c8a3800f1bfe37dc93a8d7680031dd407e808b04da053c641828f003e2a7c0ff87610eca41c43a78125018e451c0008def1bfe2a646fb417b8182121c07e812b0116053c147835d0d9a309c58d414f891a0d4c2a98099056a08b414b4133803a074407e8063094e169c1e781ef077a160c1f083e30eea053c20587130e7602241a99193272204cc7408d831c66225413490511c2d053e3ba84cd0e1a1ac40998ddb0b6e360c67788950e3a456c66d8a928267276c54f81ff0ec21d94838874f024a031c8a380011bde37fc9378e02824b338c68f8cd91a3202b60859274808b078c2d340439a3616c4677401d80c602b400e8479008a201c3ce81bd0466399c7b3815f024a06ac99c81a103be3f740218d20824b07540bd917b091a06a40a783f7024a04ca119c90b09e206241d28a2f146904966b78e6718aa0c040928d20837b1e744038479037a06ac0d0823304de08e408086b707e21c4c12b84e505ee137212bc7750202399c6e78f1501ce0da41638dfd057e0a041398e911eda3b0c22f82f723a108e6081879c846706841f083e30eea0b5c15e8965058e399a0dec79d03aa02fc8bd8487046609bc3ce84e909ca040c38983f10eea05dc0458c5d15e209b454a8a85191a0ddc3ca8745037a16b46b7897f1b9d08ce3ce81d507c205dc1f183e1017e13a427287130116041c20741a9a38a053e0b3875282673f7c3a941079f0651543608380808b007423c80ad00c6169c4ee818503c6079c0228b1f276e16c40658cbb2266346a065c4790b4e04cc58f93b702be08cc0ff876120e24f043898e2b03aa129c27584e502060a6417b80cb020d04ce65491331a25032e9e0812d010a3f7c17382d1019631a415f8cf4820f057c1638c75196e328c1b4850f1281011623385a703ce078c0c2818713ba425c2c181ab017e01143f98133020e1c4c11c83f102ee095c20f84b9029e2514215844f085e3b1c68a8af129ba0c5c12987e113d9053e0a7817711da022c62e826d05160a4c631848f053e2ddc66681a92069095e0a7817711da366c4ed8945067a3174136828b0526123c14f8b77199a353c81a8cf1089617a211cc71311da1fcc89f83f7162a0ae4417883f0dd2095c20991b90591041e233868d01361314a558fcb006a041c233868d098a026c47687f3227e0fdc103868905723dc4302852706fa1ecc8d389731cd60db46c6413391da119c11c871302660fc40bb89291b362b9c22782fc84731a3404d94ab006a08e4083c3f102ee0b3a022c0bf0356169c0f381e313ba425c25384e909ca47d40818303020e35546898f2b1c7e3c846d780e1087e143c0224303820613a4233871307e205dc17ecaf112b50bde0958b0501160a2c41142d1a3a2403482442cf88ce1a3404d83391606131211cc3f7059e24a42938712820f0fc40bb808b17a61962081c4e907ee0a64389401d815a018c00e88070f3a1ff40ea810f0342040c0c481911216041c07c84a501b60f2485f8a17239e1b343558035061613ea083ce671ece057c073879d1a420b4404782bd109e0b5c17386b70d51040e00e80ad0f3a1ff40d081d5021e201c031810328e22fe43b584ab04de041c15e82d70d6e0b4c11c86a885af3bd477885ad1c4d041e4b28e671ece373c7ae80e70a1e25a44a583c11a95040e00e80ad0f3a1ff40ea810f100e018c08191d3020d0b464b28e671ece3484073815f011e48640ff4107834207e41f083e30eea041c15e834e8343331466085ad18fd041e29b89651cce3c5477a909d0c9d040e48581a11cce3d9c6628d21011a039c033c15f018d007605680630b4e425c4ee818503c6079c08388ed00ce039408183f10eea00745c48e331cba31fc58f8e6319de30242248877006e4a9439e9061138209e482c829f05fa382a081c8ed0fe60fdc08182d712c20b3e1c1883f12522bd434c842f218509960a881fe80cf018c4ee80ad020e23b43f985a703ce) (ReplayFast.packedGroup 6 0x3b3a092c6970fbe34e2063c03704fa0af40634107802a102483641039d16416c16d40fb851a0922079d03f054647b2063c0f1018e134c7fb40ed8d7a1bba070ce7f1226329206fc0e904fa0af439783e681974ca489783e6818f03c413e8fb0816b0abc05340ad86624c12047c10925ba45b203dc6f308e23b3439c406381f63a4c62840458616391200ec27710d1003e00d85c123d22bac0b88ac68003003c000801508122f3c022801d06ea073c0e88063011e3b8ca5283b515a20c94094803f029e300c5b98bfd165201ec5a74063802a00f42f085e5017a02dc5c38c4915a20c9400d815f088a049c59c853d2526143c1368c3304ce2adc05a40458002003c00a8409003a0dd40e781d1008a023ca528ad1064a04a426e8c53003a00542048ee3095e026c0f883e300c5023e26c8b8718922d7c575801b02be335a022c0b7170e31245688325003648040af81ff020a2ce41da87610f2630ca00ec90d0b4e314a007cbb9000300740078001008a073c8e9868f11fd011600e8001031223fa00fc6f507920cac87083f705b62e1456a903f06950076000801f011e0074022409996960d7a00fc00f003e3cba022c00f2739007e00f80010249007e00e800f1cce000410187650f963d9c0af81d1017a0304537870d1f86150c7b1843909f5007600e8001011e003c7978001024a007c0d0801d001e0004022808f94a629c42c58a5c808b399c7b3815f040629bc3b2837f0f2e1e9c78a837904e609e4761917f1d21007e0d08185056e0074007801f08f203040ea812d029a137416a401f803a003c00084dd1cce3d9c0af82030eca1f2c00f87130a8641fc226843f1eaa3db47ae82df0c3a3f2a00fc2030eca1f2c0af82b70d360cdc77a80ed00da150a00ec18b0341003e00081bd0b4e007c00e81cf23a6511400780cf03de08cc4c386f5268a447c0cb86c10d9a04b41a6808507ee4c6419e400f803a073c8e9801f037a169c00081f10796003c0228133029d01167958e3f02be0112007c1bd0b4e00740e791d303e20f8c00740459c7e344c0708228801f00740e791d30eea06f42d381f1079651140e8801f00024c643898063162a003c25c804508f2083404c808f04061d8483880ad206601b413e87691dd502b66f791471a1501160f883cb0eea2c54114814f001e511495c808f008a02340638d05058a342a022c0c301020112047cb150eea39747318ddb1ca638cc6778e271812112401e827d21fd0116101876120e2011405682030eca1f2c8bf808e815b080c3b287cb154e023e7e18ed6808b37fc8a38d1e803b007c0de85a70002425c4ee804503ce023c4c382e7003a02b406580df06621c4c1bf814f1e5638fc0af80f2819725bc4a183c1129902b60de85a7003e425c4ee804503ce00740ea8001011e261c1738187030a1dd41fb8331065a0cbc38980cb01e6053c056812b092633cc217808a815b0fdc197832d06621a642d394210116040c2598ab708560d4c0568822820728e4440865d08de2cf420a9353209103ce71f8ca91a82344a065c1bd0b4e01140f3801f212e277400e8001011e261c1fb83310e260cbc34c8187030a128c0658e5b0e76215c1a9919310460c2c056cc1701590076000808f130e061c0c281ab003a040c18c80fb16a60cc423c80f314de041c41f814f08723cac71f8c231e4d03ce0bc84cd01e5040e34c8313061a19741558287006a099c2198a3902061ff200ec3f7042603ec5a9833115ce119c2728d9b003a3f243898673020e41540a78c5f1c7e36bc77d8d0f2129007e0de85a70002509c10381cf03a23e8c8e980c1017a261c537870d046607c4116812b07c60dfc3ba85a7284e3e8c4c3823300c62c5400784b309724ae40d488231fce2adc6318ed7003e09b48198cd51e0508ce25781ef09763cec6f98f3f1b6a3ccc287876e845b00044e742299be2344c66b8e3e835345fc38f82ca801f06a40078e5d1cc6360c44a876e80c747d42538062840f169c84b89dd008a079c4c3808f9e7e392c68b815f01c2031c0478caf035618a20dec59b034106a60078dda8343000447f417b8d5a0fda0b2ce391e36212c78c410786fe39dc08390568133119c262844f0132459441f8352829f270c1d289388133459424891db013217c2099c37f14dd049651183a512b103ce52e8a5314e24c6c536855f0cfe14d2076c4db01da4bea04ac155012902b6145941b29823f3c19e82292091018e0078062812b05846bd406782ba05446d3401d85262adc6cd833c8003000400e91d3039d010e0218d1e801f08fc00740639bb6398c6c188951cae394c08589e90eb21d32000c01d00c60744000880700ce0f8c1f8826f03ea242c3ba8e011cce373c78a838b02160da41e387e505ce03849228d2080cf00740e880010f3a03f40e78067012a12ac25880ad03ea0fdc08180db02da20ec26c82a3061e0a1c56084ef0e2620bc37190dd04ce00bc09640ad80020f8400e81d100ce02543ce80fd039e018c25584b1094a03cc347899705ae1dd467f812501864b5c30084e50e2605ec26e8e671ece3c540568f5501da09f4933412580020f843ba801d03a2018c0928b891bb6399c7318d83112a395c16584dd021610fc1ae927516361d541fc87c8824b0f8407681ff0ec21d3c05685ad058a3c42056ce011ece373c0568f5c81e7))) (q (q (ReplayFast.packedGroup 6 0x19142f281c505c252741ae827710c20b92035c1c70019004e59985b1166d003600b80ed001a004c1ac81ca802701ac00b86cb06be195c1cf870f01560f8c00982f5299a02cc5a2838b137d02ce00d840e8157005c07686cb06be47fc0b0870f056e02ac0598af316de2cb45b240b38702005401e801b243e495c07e810902461d243a28771016609e492e40b3a9221c82055c5df13cd01ae1c0801701da1b2c1af91ff0e1e101413b80ab00d621841c740ab97062bcc0558b4480d7101420740138cae1b2c1cf814f0721003600b816101da1c3c00a86cb001a18bc35a835904da0a54074801300d62e0c5798b45088a02ae42e832280d703b42f085df29aa216c23c862f04da005401e806b06aa12bc253838706d901ae2d68b0d17d61eb45624013802e03b4144870f0c9a195c1d6870707b60c3c106400d802e03b40e4806b07d6005c0b08015080a09dc0558415001a004c5bf400d802a1024006921f24ae03f4905847b26522f443a487331b7502ae2028381080d003613b8381002a487c0069256802f005c0b683ff026e308400b92270bbe070c0aa83f101562d94a6f895a815717842f28137002e070c37480b323aa04a40559223244e423c00a803d0812006c62b94e906223122059c70f002e02cc01182e39fd2057e38392070001055632b81c3244e1914a0a4137802e02cc0e29227038e1ba42ef83f1172a40541ad94e7026e05540af4137821a04da0afc0e902bd04de35e86c900a6474c8888adf095604da0afc015007a0f1a059c017244e1c3c00a85e10bca178c0af81ad021e475417192030356222401a808d187e2e945638c07177611ec05942e3802e06bc0afc01702be0b8c90181d106ae0c5e7f48155002a2e1c61f8b5f158e11ec96742e382be005c91385df062e10540e394cd05c60d6c4d680fc862f005c913815f0e1e071c1ad801b05c6195c365839f07020dfca7383f1029e47c41f3831686b70b8c2ef835a82bf057c1bc8b8682bf0e0400b92270e1e005401e85df00361ba41bc920318922e9462b815f04f6228483d4379838a005a07ecba30b622e8200bc0fd002e2e1a07ec3f10dd2005c07e81b30cae177c32281b505c20a3442043218bbe2ae44898b98802f0fc41bc801701fa006c3748015007a0c841c294e715f20f1e9038333078d10a62f285e30b020c5451b43c7876a0db604a903481fb03f41f481ce81fb005c1bc870f07d2072c1f8848b0b0203f432b86cb073e0dfc8f5838329ce0e1400a803d0d92191416e8bf309b2030c21c845f244600a41f0908f203a432c01f83fd206a2dca1aacb1316c20d5456540e980362dac0748aac841b261c1b640178e1e0e0400b9203041a0dde1bb80151112266408283c71891083616a80178e1e083400b841da44234ac0d98106802f0dfc0da81b3002e419c4448bd5029d08361f8820c8837005491e925116ad10569328aac841b0e0432686570d963f1c20286e906fe539c1f483e10e0e2f741cf830f080e0bd41069255081f487ca419256880f1c3c8f8838e851b005420486450bca0a34988440580362dfc0788b6a87ff0dfc9bb4095812a00521fec1f111590b9600a803d0e4241ec8348b7f168a0b9455643f9802a10245b994db15724b3c5a74317802a00f4104907b0ec60c5c8348ab517a222945a643e796e6057c6014017870200546018bff1572005c57f43c79f7a2c3a1c8c01518062bfc90d8b4e871f0de400a803d0c0641ec3e6907f17050d3e5b3827316dd09de1a794d704ee2e5a0aacc2b02a905860b08b8f17050e1e027804915c90e0600a8443088a30ea1bcd24724a50dde00a8c49187e2c3c00b8ac686db005460a8b0124362d421b4c015007a1c8c3cd8379178a53647fb435b96ca2dcc4d68aac86b3122c7db416182c2057c5b7434fa9ae2f120aacb8302aa2c72199c04d00962c82190d4e717b90c5e13b827117250c5603b807109f5079e2a68000815b079c056430b85760e52181c30316de054c58e430382a205745934301a3a60d8217ed17f1ce2098a17bc04d0092339467c85b119f50bb6360918a85d71bcc7e042a995aa0b6c5c2880b04990086015802100520aa45d84095887611146184067812a019c3fb8e30859f0cac922429781e647420ccc8d9033200d212bc29704ad08364f982cf078a27cc106899485d324f44c842d79b2232346d4415982b2057484341599c66056469d4133826637ba14bc2e9052d09767548ecf05d63432124ce3d04ba0922092c697024904ce6bb8ce31bda04cc6f24137826e14b216ac015161e2d7c90d8c4885a7112421e8f5885a333bc70b8d831c6604cc71342c98b563892092c7df024a055469242c585920b147b084471e9d0b2622482c8859f27f41068a18812b057c04a42cb856a49da164c44308963d4a14fc29f26ad0b16222844d1ea10aae2a5854901150a7e31087b4852f0bb467b426f8892150212ec5ad0b5638ea12bce971a01092679485b11c8108fe31284128337166c0cd42398d0a19020cdc19b10022d22119c695272508b6349842f0c424e4a114c1f90ea607da109c6d30c46097c945416782ce462a106c3c30782262a103c24725b5080e349935683f7066c0fd8bae837b1e841b741a98da6468a0d0c1f1095e07d20b8c3cb223d05363d1880904b104ce0718f48824f097418640e181c2) (ReplayFast.packedGroup 6 0x1ac00b800d002a102432686570d9619142f2809509160b8400986e700920d7c1ae81af26220e7c03a812915be2b4425583f70e0e12bca5380d707ad012600686e7002e004c32b864500d6025424582e108f2005420485df0bca093c676835b172a0c840558fe9060603a4032804b0092109c59840e9802a111c56782bd058d02ae386806b012a122c00b8013001a072c2be85cb099a14e41fb8707077a01f44e780ab13d62752055c07d0d7a1b242c184dd0b0e52bc1ba88d0812b01ac00b801508121b2c04a80ab19360d7a055c09500d6041c00686ed0156030414640ab802e005420486cb19360d8a04ac0150812004c00686e719da191432686b90156275400a8409188e101401e925528d60252055c5df10c901e632b864505ba177c6038bd719a62e92035c01700d60034375870f0dce1b2c055807901d20d74386845d0cae177c32285e509ee102c04094be81d3005401e840919da3fa401f8b8718ae2ce4223929280f3005c00686eb0d960d7c386845d0bbe13dc205808100f209440748c068157005c035800d0dd61b9c00a803d0812101462380ab01d603f49ed8bdd024607442e081048247005401e84d9020b488c5c3946b17d903f620282b7170e2f5c5f69217202a0c9c0ae911a81d702ac00686e7002a1024623840500d61bac01e8ced1fd22e1c9498b3881570034373801700d61bac36585df0bca0d7c055824f049a0a0c15b8e8b002a1024365835f19da311c202803d039e27c4181833317ae485c7fb40ab802e003432280ab00d71c3c035800d0e1a160427b84291ef63e82035c00d0dce005420480170dd61c3c32b86450bca01ac0d781c50b020b8407593111ef63ea2075c6cb0d921af42bc91fd002a10246238405007a0d7413b835b1fd20c0c598903480d7005c365800d0dd60d7c38786bd0d92177c2f285e30b0201ac127824d21423a2c05b8fa9146e047c290857880d7003400b870f0b02191432b82dd00d61eac2c0801701660e840e5406ba53201ac05940e98bbe2e944d68ac6816717942f18581146e072a055c1d50cae0b74035c4d90ea1019600d830300c9005e00b85e10bc6003400c9479002a00f45c38c330036013c21d86eb0dce2fb4a368c56802f071c00b40198a8a006200bc3eb039203a42f085e3001a005c2e5801928f21b9c271845d0026005420485df0bca08141dc8ced049e2104035854f02d22cc4032401787d6005420486550c8a52240e48405002e17842f1800d0026173400c94790bbe179410283b919da093c42080ab009e531c43e40ab80d6000e00a8409188e000a04acbe7178a1a745fa406b82ae057457e40178dce0032009c6eb001b0054387801701da05840068013021e170403580ab0c5e0254901888903562b44072808d170e30fc563920f256902ae3658085051e0d749bb4095802606bc006406b802606b40064013801a005c076870f002a1024322801300d60254901862f29aa117c03a808116b227c40af4095802e01ac07686cb06be47fc009800d02c21c3c32b85df0c8a17842f285e3015618bca6a86b506b201d4136828910b60b740748479146e0dd41fb8707077a01f404a80b30b0e2342059cbbf15962c4c5d38a3b009a089439a8fb0812b03b4317828904da1ad426686150bbe160c25784a7244602541b48fa7019102ae009800d0e1e1072035c013001a005c076870f002a102432281b500d6480a009c00d002e1c3c365801306be218c1ba88d28027003400b870f036a03b400a84090c8a004c035c62f29aa117c040839280270e041bb400d802e03b438786cb001a004c3178075051e02ac1ae82e300d502ae387801701da0034009862f29aa005420486450102117c5ac81c300d7005c07680130c5e0a3c0068bed174a2cb45874013801a005c07685df0bca0e04901806b0bf21154063801303a22a245c38bed174a006c4f0406b8e1e00349018889002e0584202801318922e1c61f8707041200043b285090f9609ba009c013076e003490183170399004e006920303860b52006c01702c203b400a803d0d96003403580130c5e1ad41ac808504da0a2414780e906ba3fa40969207066604141da80950c061d540328b1d027a2e0a032c0030029004e32b86cb00d60e7c006801701da005420486550bbe19142f280ab0bf2115403294cd0166126420a80eb293a0d741f182f500262dfc5a2847b071626f2009c01508121954322849924ae03f4009838b057e09e4905894681d7105400a838101d62dfc5a28b7b01220fec3d440eb856e10540b0801b0ff2106a063c3870f7a2902032c6570d9601ac1cf800d002e0584076870f0bbe17940e28065293a0d740a783f880cb1c3c00b800d00d602ac0e280ed0d6647cc0b0906702522b7c3de80c700ca0d3c15b86570d960e7c10487630e0e0f8c1959069130e106c55d40c7802e03b405585f908aa1acc8f9800d00d60714833812915be1ef452082b70702058400a80c716fe2ab4075922c818f005c07680ab0bf2115435991f3001a01ac0e2906702522b7c3de8a41002a058401e801b185d02ae1c086570d9601ac006801702c203b42ef86450bca02aca6680b305c21054a4e835d04ee004c5bf8b6f16ca537c5b5882d018d004e1c085d11fd2004a059c1c5001902ae00b806b080a0e04006816101da1c3c32b86cb0bbe)) (q (ReplayFast.packedGroup 6 0x275c1db884514560efc03d825514f901ee7098eb30b5a3aba010c6710de6008403d428188e2062c2cd862a84f70e94499427982be177211bc0d90b420f4c11b91cf007e10c45ae427787520cfc7b440b5817202d209bc5eb1b6204da13acdd722ce1fa2139c72b253d09be1a8804684a316c4789424f8b5e16b4785424d8d26406c02490171d3106d614281b4844b06ac2ee420d80a642aa102c8ff040a288c7c589ce840b273c98c8a6d14120814538867f204a2564106919b14d108364d08a69040a29c498c8a6d1412527c40987e30cfe29bc8128959139e443c103861514d508163838a6e81d31b5407441dd8a1a409a0ecc4fd08ea402a0dfc6390c7a528a0ddd04514f506de1a0937e836b45fc55341b3874a25c20d6cad728b200d20d5c71102bd069632c893682cf4f7c0fa415f8e16059c0af81618e1e29fa0afc57f02c216f40cc815f0cfe1c3c0d28a2b141e4094a138960834b283c527866308ca28aca4f89a7285a204a0d0c1f503ee474c9d2419983121a3c1d683cb1f4605c49d3418fa3a60d7a0b6c3b915a9059e2bd870f14c90586387890682bf1c3c54141598daa2ba4050400380060baa010c0030041055600182ec829f000c165413d8006059a031c00300c501ee001807a826f000c82d41238006063a08fc0031d25046e00191c8814b000c05241118006462a083c003084904160018c508203000c41540ff800619aa07ec003106903b6001941a81d7000c54b40e9800649a2072c00328c1031e0018bb08167000c98f40ab80064bba050c00320bd027e001811a812b000c93b407d80060d3203cc003231101be001848080d7000c050406580060442024c0030cbd011e00186ce807f473c0cc403d8e0631ac34388c2804719fc3c18258803f434c9c940178756007a00ad0310fd5004e23b835e801f027c861400d8202117458b40038f8e005420486450006003403b8071002e004c2ec8023001e004c0068055002e1bac373806b00ae138c00185d900a601dc0d28fef0a122d7c2108bec8047005c04a800c802f004c00b800c80371c3418a40179362015c0298b2f1109003600183f50046006c001801701fe11742eb8645002a102400681b7001f1c345ac400d8046006c006800f002e000c32b86cb0bbe17941af870d21021f6c127807880470034322801b0006005c07f80150812193432b86cb007a2f3c00780ed0c5e535435a845f05120a3c5ac835d036e083c011403d802e176c001401b80060fd40078003037600342f286cb06be177c0df9067049e2f3c5ca801b0641008e1f28707061e3ecc5e48be1167e2c0200dc003041e22b200bc00d0006003c0098bcf07ea00542048ee30c8a000c32b83e51832301c61f8bed17ae2cfc58781b703462b1c1708b5f057a11ec1c5894680270034365800f000606ec1af81dc801f0fcc001400d87da000e00a803d0d96177c2f2800d002e012400986e7000601dc029804700aa015c039803f060601ac271800f06ba2a24a7082b7003612842ea84791f6201bc55f401b8092004c3658017001e0d74a7082b70bbe1794544800d0dce000c02a806b00ae138c023805300a20194211400f8092004c00180230d96177c551836110cd000e00686e70026012400b8015007a102436585df0bca006c0b7800300fa0d74544828b29c22aa415b8c4703a217045c38c5717da2bac00780e502ba0a04627407d802e1914001800d003605bc3878049002a102432b86cb22a601f422e810109421adc5ac81ab073e52943ee832507c62b9c0d080db07fa301a03ec0490006006c00691530dce004c00a8409188e00f47f4803f170e2ce462f92928007003400d816f0e1e1b9c0098049002e14e400a803d08121af436486570d9617840d7839f038a000c1ae91990516538456f8aa90f7a03dc623810705562edc2c091d3018e15e401f83030b061c3438383e3065601f459589b3130e1bec40a871d0b6a40d4035c06b050209d45d6406b97ea09cc5e14003803600347f48049002624ec19991530dce423c181934d0052005c0e2835b20ce195c36581af073e05bc001845d0202128423c806b07c62b9c0d080db07f901ae00a8c0b15722d3c22381d880070124009893b0666454c00686e7211e0c0c01f801700060d6a00dc01300922a8c3658361002e01ac00d81cf0cae003425087dd179e301c1ba88ac8037004c0248aa3001a1b9c00b806b0942122c080845d0d960d8400a8bcf03960dd438383e30036152c62e8ae7219a3ecc57c92231656111c60f401b802e0124009800d0dce1c3c03584a109162a8c1ad86cb06c2072c38383750afa04042f085e328f23ea426e85a7018e2e9c00d827b18b501ae00980491546005c00686e7002a102432b86450bc21794623806b1dc6073c5a981d513e20adc72a8ba502b22eec01f8a8c80d7005420486550c8a02ac24c801300922a8c00b870f001a193432b870d0e0e15f43ee806b0f0e2fec32a8fa914721f02055c00d0092005c38786bd0d921b2c2f285e30b0202cc51b85790ea2166c16784d8812b01443a8406b817206cc08f4049802e1b2c0358049002602541af835d002a10242ef85e50d025294094824b00ea2b4204ac04900d6177c2f280950d02093a04ac017009201e200dc01b002a00f42f085e306ce0dd415585a728f22fc4271946a8093) (ReplayFast.packedGroup 6 0x4ed422b813686af51ec38943559d620b5c6da836b1dfd0d4692281ca869f117c2758072869b04540ef90ca86870bec98240a78a66029a1a0c8130fd50cd62d0843505964cec114403f832e00fa158c6f501560ac4159818909d21a3433785a1039a16740d691db068e050481d87bb277d0cce2c38204835716fc0d540bb817607b2192c69327c102de0168029016e07b2191c305211a296a190d1110395014e0298e311c5e16ac71a4311855607a214dc5a9150e2a742c28a9080cb01940964207840e294403d88f6840f2724524820713360c5c33f9105233628744a890251405081e4e4829b149e0c5c188861505ce19fc1908a1d0786142c103432184ee45fc10143119406272414d83172046293c40987b10cce081e4a8820714910a6e4e48a4b062e29241888a1d0cfe0ebc4a8829b0636280c12a83c51fda408a188c3170cfe0f0c28589c912a20c8430a83108643292c80f8a02862f29343868a4e8623443c524430586220c1218ac71105f90c464e6833f268a23f2182ca210622299c532870f06090c4603d88fc860b23f41028311079e0c14532899f102652a43d889cd12ae1c345318315148e46849bc8a5e862b093452f431191fa29944e6837f06220c544ab83a50e1a322a18ac7a711f90c465328a07139a0dfc1e0899f0d0e408c9fd881307461e043d8820f0e1a0fdc5318319036a198c3508fff0c2a09541018a60860b0f3c4cf9023140d0c0e2c78173886a05ca083c169020d0bf62de85cf0ba6173413c404780ca4ea200dc01b008d008600d80208503006c1404237803608da0ecc01b03b106b600d81ac82b3006c0ac403f803600fa04cc01b0131003600d800c85eb006c73e41e78036079a14fc01b053d0aae00d82aa8337006c0cd429980360a62000c01b00010bb600d84f4814b006c05242eb80363b1a009c01b00250b9600d907285c7006c7ca42e180362d7210dc01b04350b7600d84ec85ab006c3bb42d380363dc207fc01b01fd0b4600d8aa8859f006c45342cb803620da105c01b04150b2600d8bb4818f006c063429580362ea2146c01b173d0a1600d8b7884c3006c1d8425980362d6a128c01b16a9093e00d8b4a849b006c591424b80362c6a106c01b146d07ce00d8b0483db006c57b41e980362bba0e6c01b15d106ee00d8ae6826f006c19a413380362b62089c01b15ad022e00d8ad280ef006c315407580363f4a01ac01b006901ce00d808a80e3006c41f4057987a3ba202acc3d1dd9014e12782511e1d01460288f410b623cf2028c5ad1e71010e79d87311c95009e71482851c45009634580488037093402a80270226081403a801b0226221a00dc073004e009444b8043099a3e143f780510036120c2448891111a13a434185ef11261854331869e8037009400d889680a3081401284cd004e3e143eb85b700e214ec44b804300ae0144029870d00ee1f443c78d190a1e3362089c05100a6207c107818b0b3607ca03bc58928de06ea039c055110901c60f685b280ab0094089805700a604cc297807300ee07341028133004e01440298055041e0a540f991cd02f20ef41e791090519015602b8053026614bc29c8027004a1334038805100ee07a402a84fb08ce132c33d825a80ab009c0f4805700a604cc2978539004a133402a901b207a16cc7c0813683d3161c4104137804e00942669045113a1f6443f41338b42207a089c5d50b8e083203ac5890b0e226a021c69300ae0154889402791321c1c03d8826804b0d0c01287070b4a209a012c899103e093413087130686224c01380250b06083c021940502f21fac3e8888680870a541a182611126009c33f8583077a0f6c1f18701101e1c6c0218259111a217c439940b0595010e1a1824d04c2224c0f483e107c60f6c107802708f2015c02881cf1aa237ac6a1805700aa014402982d11dae04cc16987750ed21e3c021402580e6009403a80770de615f4716846b103e4b7c0c590eb059e153c36686bf07b60f84377942f02263da412581370ce61252013c67f0b060b2401386fa859f083c0c59404804f203c38d802704b2223442f887326da0b2e1d288328593207c14ac05100a6083c1e592e884c309341a185830e121c344548a6f00ae014481e9447110611c444f9031147a1bec1de868704c22132146c87510da4b84424426180aa01449f9424d8e1e225a113c3b926f50736437855682eb0744a0c81d482e705cc388828c82e705cca11816922564c54373912a82e744ac521851b0a021b34362912b20360a2436d8693271e4ffc03f90a302ea05bc0b9824d0982445c953864915ae098411382fd0bee18cc3598709044e130432484c300d616049a28a6f039a0ee437241cd89b207340bc89d914ca2634884424da14644ac35886c52256406c34986330cfa119c33984cb00920c14126428da256118480d82890db61a4c9c785452152151c89484ed0116130426192a70c9203448bf85f6850b16bc1644283a6e643c2023cb1b008d097e76a8ed10b5a387a114d3d5203610d4116825f17d204fc85141dd886a18420a6c29d074a05341c6407b8e161c1c53783d10b4a4ecca25807b01b207744958085041e08a20eec5a507a2512c9dc86c10e0e0fc41f583f52792474c1af89d680f701ec38389a680f701ec3838a0e80f7512c75685a507a24ecc38381dd041e)))) (q (q (q (ReplayFast.packedGroup 6 0x4a5c37284d902cd003e1c2870f0e0e0fcc1f086f30dc61bac0728f25000201dc36685690736003c1aa88ca801f1c34379838501ca1bac3718f2500ee0fcc3878707000215a41f086cd0736011c01c82e7040a04940e5856707060fc4374805101e2043c91a848b08a21a641168f9f001e13641b382b701e6088c0418869003a09fc74240839c0e09d46be40398e1e0f841f982050dd604940e5870700021ba492280e1246a114421c822d13b643e47d980f10072043c04180c328560dd2087c3f107c21efc76c85ad1db9030e04180c281e335646ae85ad1a69030e6b98156810709fc1388eb480ef0fcc375870f0e0e1b8c379838501ca0e0c1f883e10e1a1ba408d810f01e2020c792800105aa15f49f280db018601dc10280e19f66014203bc6f308e2114403b90792115030e86d80c3040a070c82585f5115a0382078c2d501e208b4a1a8d37041a08c49a4410f8de6046c371838307e20f84038814501a2043a0e1c8ad0491043e379830d045e043c23880770691051603886f302360fcc375870f0e0e1b8c1c280e51e4a00041c183f10e1a1ba40a2822b21b645fc95d928d038624d4238923509062b548c741c3a48a03e456a8b850981051603886f307e61bac38787070dc60e1407283f107c21c343748f2500020b542be80f122e617d40a281c305b622b20e1c0bd11590516070840b04920812070c2db01c205144c381391dde097a078c6f30a0635d2036c0f10f6e1e2c270806d064d055e0ab9284831f1a6c3894173a0522aaca1a415b82e60c0c80d912b027e089414482dc80af1a6c17e8f8b0796085c2c98189075a1a3c0e7819702c604b202ac0d91aa1009e01380550b5a015a025c04f009614520abc15702b639220bfc5952735057e0c7815e81a71b4c19240b587821e7c990409f830e034c05a4077805e00a404f807682bb19dc06083b903a2074c10c83f5043a0d641138b85093a115c0398241048649c2077c6d503b1026612b825c81274664128408d81de039c65e406f9e7a01bc0468e5f038632f40738dfb2222371c1f48d871e1d02360378e5f1e7a37ec794808d197a039c0488e432222371a046c06f038a3d8a037cdfb1e7a0264794838b1cbe359c0e581cf0212055c622817f0eb605740be83f7011a024c68e83a706a2490c15b82f900de4d9a0bfcdfb1cbe359c0ab874322d905766fd8e5f1ace520c1f88b1881330fa404c817f044902667b1809902b905fe2e68f6282bb37ec72f8d671ec6072465e80e70aa902666fd8e5f1ace042479e8f0f02ba15641648099039232f4048817e813337ec79480990716233202ac0551c5104a609481ca83d324f417483c513ed063e36b8de105de337a0a0c1410d320b8418985250a560abc0f4415582aa063a11ec9f913f6161c5004221916e22bc1e288aa84370df41bd8072818f1bd406382b30069068e1488cfc8323443c16990f082bf1b5c6f44123861a490c187410f84c63fac15641019b9e3b0c1b58f14802f08840808017054e2d8c3878580802f043c00b8175054e2d8c00b93e321022e1456a82db0dea043c1f280f3227226242634101832a0a52050c18903a1005e15391ad05b604041a580a1054e46b416d810106960e7c00b93e316c609e40ca875720e9040600b8221054e4f8c5b1815f02460f9413c810f0201048e16d91cf21d2048c876415f85b60a9c8b583b3073e048e154828f2721005e11082a70246005c0af939107ca0e620afc2db235a0a9c00b834b01430f7c1cc40178246088415393e316c60e048c9939107320e7c00b86d5014214c408a81e11fd206440af81d4832319f40a1401784422b5409182db235a0e048c981a326ae0a9c9c8839f27c62d8c5c281890322043c00b86310996114421b837909f5068e7f080a10da63eb20c8c70f0441048e8d682db051e117c15393e30c5a08841bb8b63170a1bd4087852307320e7c1e5812304364bca091c70f024606440de8000832315a42c0410f84420ddc5c28ad505b643a41d9823d25ce44141e581a30e1e043c0d7819102b20002087c10f0dc202840c8803502b2100c7d08bc68347088497381a30765088615382210d820e648d683cb124108861108377054e4f8c5c28ad505b61bd44eb83b3048208f4050809f025606bc0d18191006a073420181e7070e1754260438783ce0b7413c4221854e4f8c1c3837704421c4a1c3c2a727c60ddc0ea8315862a1c4a1c0c2a7235a0b6c1a583e107310dde56a83cd06ed0de60408033055104061bc86f503aa4ddc080867d0f3a08121bcc1950b010dde9e990ec85a30e7488f900c80d301a4388816f0266116419c82d106762edc19b870d07ea15341f586a70d5a130c81d8ff9288e11f428f8517020a11cc00d817480d301a40b781c5026611649df40698e1a1c442a681af00d10096378802480a3014472494ad1c990dd60718cea86db1b7405041bf878206fa1b4cf850ffe1bdc31a8637200905ce21a8173261d0d9e2b0807680d71a340354199841e066205bc3bb016d0c96019832482ab1b1c0aa436382e646ba0ded12b20360a2421a81730d26132c18482630db63fd403f926a81c30b6c07040ff878206f2079c0ed01e5022e04580fe86bb0aaca3b435b8802235c1e188ba84f709ec4db4139827210021aac8cd0782235216bc2d706a90d6606082db185a) (ReplayFast.packedGroup 6 0xe498283f701fa241a01cd245007236dc6588df51c9a3c740738091021609943b087630eb641a40be83a5247d00e600580298e0e241a005c13906b5002688884a906a1001e02d805d00c2017c026804f00f200e40058bc11d72379c2558ebd000e0b9c06c80d100123acc17f83071d3a025401e8e19103a00a475583a5107a0e540378816807b013475e805900b6018402f803d22224a246a3406f992a0b647364009903a01341c58eab0052386401e80091a8e071c761403d809e013475c8bc100b216a42d88ec102d22edc29281071d450026004805b23ad00a602681c11d85001e026800b007201640038eb300de38640ed803d005101be026800b000e3acc03c8de70072023c01e807b024d00f640c83bf103500a60ed881c800f002c026805903d6491464a804f1d7212ac03c8de7178200e488883d71a8e00f489b814902963d340e5807f005e00a4003814e807b0f8c74e949507c23aac0658ea48017016400583090079002e00580d922fe01ec03780390016036406780af01aa01640ed804f024e3cd472684ab1e7a035c7d590990d5e3d1c4258f4081af10cc21a824b060102be02c804f050e43e438a8127085e3cd2037c00b019e036402c806f050e43e48ac822d0e2901be00580d900b2076c01c807900ba013c03781271e6a37d460e8e831c9a12f425a80af1e3a03a465883f7023e20b41d28858815f071c7a1406f8016036402c81db007201e4093805b1bea3574a418e4c8017016400580f500de432c017811906c64752037c039009e002c79a80f50b3e049c06b8059222201bc8c390f3039a045c1b18fad06c202ba037c04f00b244446b1800900b6017403740f5809e01648888d630012016c02e913700df4a8472c400b80f2016425e84ab096a002c8d98149155644dc7e8814b21f6021c0428225006200bc01482631f721dec348860900de191c1a9835680df0b9c00d829700dd002e25a84ab00b2444401c80790016167c87285251f5a03d401781170ef609ac8ea836105ce01bc1f680af1bea3c746ae8edd1e023a0c15c816a815f0d5442a406f80b244440378225015d03d625a84ab21ca3eb402c8525222201e487990cb028601bc112808504d23cb417382fb015f21841fb879d0992014c0e481250b621eb4661403d83d600f406d802b005211cc13581bd029500f6040807f04c600bc01e4007809a3af470c805903d6491464a804f1d72001c02d805d01b600a48be8ec10b620f6474e820924221d8c15d90691cda02bc95a84791d6e17b416f4039875a00e2047c05b00ba09cc7ed403980f20134027916b007212ac2588eb91e46023c07a839b0d82231207ac04f009a3ae402c81eb248a44448bf8cb91ac60b34743408f86124d9201cc07900b240bc01c820f01ea43cc01480da807301e4817916b0dea0e2402c800700ba0134047839b073a1b041a38653056606b401a91d302220c9404282671a8e00e46f3408fa05e01640f59245064101e603c80590ed6023c1e484a8811f023c02c80790ed6048c25e80ff013a04540ef91cf035a40a2091c05900f204543b58123022603fc8e7412380b2023c26086990951023e02c81df03ae016c02784ab1cb244441a68d6303723c2203cc0791ef601641a6847100f23fc47bd8059035e4fbc09a81df02460024026804f07ee0d0c75c8d471c3212ac2928ebd0eba3b0203cc1230ab20164003805d23a605cc0ef80d905c601e40938d5d011e37d2093c843024e21ac1e18870824f210c1e283bf10f5049602d805d00c23204714830b1c19048e02c81eb02e60164379804d009e13f47bd809d095241dca0681d706123b0470c8eb9095614ac2188ebd003616c4430411b823606249a28f8b075a0f2c1a28347073a194c0cd8581011627ba08dc1ab0afe0662087c1792055042609f81f481ff0eb43b540fd801e03f4a3840f39eea1bda078c1cb0916073a074c2bf03050396272939681c31a4c86b40bb8cee439c05d80348187162c1b4408392c20394041869b120e03841f080c3062a0fcc0cb86f503124d140e786c10d9a01f2072c3b713ad038634d890701060adc3898315042e030c1e583f71fbe0f2c0cb81891f1604b40e740c3810626d404c867f0186142c4ff40c3813219fc8128a2a81332a0c041c07b120d01e62cc936328fd01de401871b043d019636886c1268a241a031c20f238a05ec1fb818b0de64fd40fb868d004203aca14809501aa10440b34047879e24aa022c1bb024e0502020d1d306be05540b49390807b07ac0a140398212426c8b6401d8d4e1ab4031400f86fe0fa437985590dc61bac374870d07c20fcc1f887070e1e0e141c1800f003a0394238817f000215942b0811b008e049401c8389239e06740cf902f1f260e74131803521b6194c10281cb008a491458a84c505ee4a3416284df1182057c0c0875f0e561c943b181ff1c1d00e61c280470de60e14072817f000215942be81cb00ca00bc2c1838306e6081401c825312da46d411984bb008222b4465890901fe23ac3bf88f28073080c01c924509b20a8c0914039861a22e404c80391196235401e88110f220dbc12a890280cb4a5c1a491e30462048c92288b9013222b48af89d0808f1bcc0324039915a1de47d9401d8b36003e1f883f307c21b8c007818b03f61bcc0fa81f700f204f4074900b2356)) (q (ReplayFast.packedGroup 6 0x5e488f88e880bb016402dc1bf11b50166467820500b20e9446d830511620f0451e8207049a240202cc8e9119e441446088cf220a241c13b917f25ce444419f830506660dfc1d186f9006e40ac1a081790f62447c1d9916b073e0f8c15981590b4e01647618dcf1dea3c54080827102a6042c9564059919e00dc1bf83a30b0222c448086670c2a024a027c33300ee203c0794005806e275a001c003000900860108004809b1ca4002404985da0012021c0b3000900fe8e3800480731fb400240378e1a0012019c66f000900c634d833c805b1c44002402980f600a2008c5a10021009636a831080230b2c114400984de040a002c161120a0014a258010800b00444828005040a2a042c38a0d004a01dc4079023208a00244d24025804a28a450680050b0e0e8c0169023046e2692016c3a30796473c0cb80050fa240c40bc831702e20e7453a8653011500960028587004a257c4ea8a0d209a40c418b824d14e900960028587074a02d45064011920a01ec5408205000a156414d801113aa3e2c52b8a7514520c5c1b483a5049a257a008c0051f0a1ffc3349031147a1bec343801112fa4c5c4dd40118df61a1c1de83a314fe083c7c5837f07ee26941958011209a28a2008c9fd074a24fa002ca7f120a004418283d529620012008c01112090076219861280230044506801d13aa1c1c52b8a2915021c3c102858927f602d453a89a52336257a00ec9d5060a0e8c107818b14520e944af8f6f14ea0a0c80e4011860a241453f89d5001b062c0774009859629ea002c3cb041e0eb400283f7001e1c4a002c3e305c5000e386890700f61c3400180050afe00242a684e902360fac19b869b07c60fd4006804f02c90036002870d02360cc44da400b835e02c2004c00309d21c34002811b0afe29bc1f5833706620f8c1fa85a1040216748528121085a03540558133291604240d782e513ad00161f583e300061c343888a6f00120fc41fa91c50e12001419880490a3a026a004c00300121c341fa941113ae0fc417540098e1a000c3888a6f07ea5044002866f066e0cc419c833b07c600c4019840d08d20ad4099802503ce00240e781d5006e505c1be8365001a0b3a004c07502de04ac8e2804c800b000c19b870d07c60fd41d691cf0e124e8c01f8711000a472c15881e680070cdc38683e307ea0fac00480030236028401f802d26cd000e00183e307d600248e786f50d6e0cdc198833b07ea4e8400586a70d5a04140e8818d018e10c417a400b80120f8c00187110b02165416a400387d60024386871100061be41fa81e70236241a004c71107d60cdc19d83f50072010c0048ae3039616042b186f300390026021803900121adc386871114de0fac19b833b07ea01642cb858103a2002c353801080b3010c004870d0e22000c37c83eb07ea166c01e40438072002438883eb066e0f8c1fa81f703ea13640e881cb0b02058c0869403028d00e600486b70e1a1c4453780030df20fac19b833106760f8c1fa80970316160401e8b530a120fc435386ad00b200e4021879d0b0e01a40ba81df036a300416b823c80b30fd438686f90b0229bc19883e3015a01a4024c9b511d9004603486ad002100263868003066e0cc446388b5295228aa001c3310676000c2c18009009213f49f2940301b61adc7ce404987c6160c1f5833707ea01240c581a080931bcc2c1833106761a3435b86ad00d64762004c0030b061c241f5870d07ea0024388803d8b02079a004c70907d60cdc198870d06760f8c1fa871114de16040048b5307e21adc35386ad282604843ce810500d24d340e88bf7036a0b5c508400987d60cdc198870d06760fd4537858116a61adc35681210f3a01ac03440038e1a002428487090e2229bc1f886b70d4e1acc35680030b02012401c83f507d60cdc2c08b5307c61c243868a6f06620ce419d800b00d244ac3f98059007a09a416b88e680b3074408286f503f901261fa83eb066e2d4c19d8039001601a43f9804903a20046008810480930cdc198870d07c606240f194dd036a06cc16b8a0080730fd41f5833716a60cc419d83e30242399c7a18f150f3a0414046823b00d207445fb8dce80071acc1f883eb07c6000c146859700c5000e7bd86ad0de61a9c38483eb066e065401c8049000615ac0fe8f2e8073064c0ca833707e21c3438483eb066210444fa400b87d60cdc1fa84d900710026388868d07d60cc438683e307ea1c240f385811c121bcc1f886b70d661ab407580492572002c2f980090b36248a004c2d51f3a018c004404f92c20e94515404d8fe623b44ba827a807b013c08a868d009a1c542ca8529238a05ec17a8ff90079013e0438ffc809b1a3408a8715238a05ec2638f9d20de044c01ed1cf014900e605681d0801b0f8c1fa800d238900de38689d6802f1a6c3e0400b81da1ee2004c0090dea1bc40058c1c8013002492293a101ee005c040803700720e6c16886c1147643dc1104039806e4e8407b924507ee005c07c91cf013a00e41108a3b01f63f641bf86530cba13040c68035035a10cc201836c8073019487b4037a74203dc92283f701f2037404091cf1962393478e8edd1e7a0af401c8037000e12a41318db71d6605441328271058e1d9c81a84cf09a201b201cc0f71dba3c7415e80f91e7a442c6fa8aa50e6e1bac7a040098012) (ReplayFast.packedGroup 6 0x22009c3410f020ef40118029002a012c009837f002d004e01481a513a203840094017877a008c1d183e3005200348cc80c10cee07b404d80d3144a268c5398a0b1116024200ac02914aa272c04d800c802300a41038a3d00c9001e0148007002a081a003c6630002083c33f8029002201ac1028587068240ac3c087b102f2001c2d086fb101e200c03b855b074618fc009837f1f160fdc0f4831907ba185402081f1018a035417980571345004e33f89cb12ee274c4dc83c504aa016c178400780d608142c3902b02f20d043d880070cc60004107867f005201740fb80cf0026025c00b8fe913a208fc03981690df6203c0f4807700a20e8c078401780520edc1fb841706ba0102009c02906fe1ba4038841313a1001e1078029070600041028587205605e400985a103ee001c00b83b7003227443139476802f00a42c3902b02f20d043d8838304da198c33f83f706320a4c14586a322e2135c26a89d1050a07a47268f011d0600eca354013840a161c0148383010a022433f86fb0a9e203c03b83a307ee0a4c145882322e22742008c001041e00a436980d30d26004c04080850706084c008829f012a1db41fb83b713a1004e34980010052034c11686d30cc6083c2ac867f002600ac017801d00fe0e1400880950a0e106400d801f2726185400b85831d020d0432387b10d3e1a842668319034e0fda00bc69300524e4c30a8663002e42a42668205287a161c122401b8002004c017802901a6156400e807f0022141c015820f006a005c27384ab040a07dc2c3810e802f00a411680d30da6025420c801b00520e14060801707ee1c3c0e481b1040a01740b4879c806b00a4116800101a61b4c009802f003a01fc0088095083215642838385041e025c01585830b26129c102801b0182005c1fb83a3076e1dfc06380228037028c00d89d0803b1a4c014822d041e01cc06784eb142a0cd42c18147021e07c2009c6930052034c3698663041e19fc131806f0c1a4d6430a8013053e0d3c05f8a152892160c18c82450d41004e8ed820f002600d406a8187017217240534013830a04ec02e84bb03e1000610785590cfe00a41e7869901264d8404f8467040a161c0228001010a004c3698663068240ac3d88179233e510c09d8035003a10cc03c80b50c2a0fba009c09326c208142c3867f008a1bec40887c310261ec40008085008e0fac18c8029070a03641e7820f0cc640ac83e86a102f2133430a94431b3644ec0978041083e14544ef4001812601149b082050b0e03641e7820f0052030c1f5832d037608fc27280691b36114c000800b205627440bc837f0025030e1e7802901860224116892a8187083c04980c326c208142c3867f005201c44cb86fb0746033603b880e818702fc27580cc808b036434c83cf041e168455881f9142a03940228072802b1c3c00a4093840e01ac00ac2050b0e0052035c70f005101a6272842b1b35015e10780930826094410d8185017e04a2014c09913ae00a452c804f01b601ac02b867f14ca0ca443c80c3040e05e410880688053013c06d806b00ae0e24107859102b6038ca13802881c7015c50780dd80d206fa031cc4d0501015e515804f00ae036a014c02900c5036e014818e81af00a4a46403d805200f2068c0290645032e01481e6800300a400040c780521d2a05ac029147102ce0148a10816300a41eb40af80522762056c02914f102ae0148962814b00a451640a18052296a04ec0291351026e1bf83b7048e443c24d83650c4a04ac0398137294100860c5859b0041025e03a83ad07ee013c7c88030809b0bac01f820b039607840f28177009a01ca04ac22d0c22187408e935081234134408879110261f8c1e0901f04aa3dfc1b887fb1ff60dbc220813101c609f402d87a4811f3e2c027408d87c21bba045c4fd203a013a043c997009d020e0d185c280f731dc1b58c9480f300d49ca826680eb4c5c027400f801e0fda037c6930da64352036c467092e33ca035c58d009d01a61d2896080c726d454186632006204c1828a2b14fa269c150823913ae081c80188130f023094030c24d14ed017e7c8804e8013196c004405d83ea013a02cc5a11429003602c83bd009e0f3c1e5805f0cfe0034030866300c6400c85388130c2a1e0402e94a91ffe094c12a80690b52063c101895c80d32584032c70f040901763318063214e400c40980610f021854032818f00ba2522032c70f1455018e33f893f0a1627da006c05f009e0f2c1e783bd001a01864c8867f0a1624b2006c3bd00be013c1e780830e1e0c6c49f900310221e44a19831f063a083c1db82051062018400683050b0e256c2d081dd108a257480f82550c2e0dbca358e1880c31c3c18d820506fe25542c4831b127e400c40887c300b6256c4ae81a90a26184202fc3bd00b2013c1e58a2d029a258a02ec7e72716094c1018a2680b7162480188110f22204c3f1901f04aa3dfc34e83710a1e27aa02cc3d1009f241c3878907009e1c1c484404f91b6017402d83a500b2233c458804f040a527c409880f0f623ddc02f820723424de4480405f8afa440c0ae87d51181016e02d805d91b6013c467820511d2441446086872046204c3d88901075e22c41308907040e510401b4059806e241a027c305040a017402c88cf066601dc027880f0ffe324c3e783bd0aba))) (q (q (ReplayFast.packedGroup 4 0x1bd41d6811b07964d140c483f7073a065c36086cd00fa0e5a005c00100060022003c2050b0e03346494001801a013c7c580070002004c04e80a5077e02ca004c20f079e03642d0801103f1001e0068015001e0fd41f1831900521c3c10283b706fe01d400486630002013c05580d70142029414e86f7100a1ffc3be87b1002e1f3c16182c1060a03440548235208e081c1b280d90c76001c005806c802f003c1fa83e327ed0056007832d065e00a41bf82ab28ee013ca0b8ab703e60152009c009000202ac0a680a4801f00a41bf83b7010d003600080ae8013000405780010052026c05640018002013c7c68207001a0024009867f0052013c107818b002a003c18c943f0fde1ec47b9834128de160c4e5824f03ee3da40418a5501b2033c1238030802b002400983a3076e1dfc4e5400d809e00a400a837f076e00340db8062802b0ef400484d30026198c33f80291396162412d80c9203a14e430a86bf011900060008304802700040458304802308540a0400980d60812000c001009d001e01484cd053215443514001800200a400383bd07960f8c008806b040a161c66d802320561f4c3e283a302f2156c31f8013001206944e88c4d01822d8c24d816d054a0164012400980521b541f1820f06fe00348cc80c10cee07b45b181cb09fe) (ReplayFast.packedGroup 3 0xfc026812b23a606bc024807300ce4df450581ef004e014c124827d00f650e406f8ddc801f000401b80990002002e006800b006e0ef437f880f1456000401b800d077a20944b0400d8002003c000804f041e00141db803700060fdc0478a2b14ee283c06e800106fa0edc0c88247017a00e2005c00d009d001600080048013000402f83b70de60f8405891990011001e0458006801309640214007809e00040088037060a001c4b0800b13ad001e0008011060a00340018013074a001c00481e88027000400680371455002e000800d006e081400581e9147a018410340118002003e01b8098801b000410780370006)) (q (ReplayFast.packedGroup 1 0x34001800500420022001c001001a0f841ed800523320f9401b8007019615340018205007a00cc02783cf001e0adc05b80c1289a093405d824122fe) (ReplayFast.packedGroup 0 0x802d0002001c01b8205000600442c48a5880070044000800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28287 : (runProg 6 (evenMask 217) (s28287,get4 s28287 0) p28287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h58 h62 h64 h78 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u62 (R u58 (R u57 Z2947 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2953 57) 58) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s28287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z780 u14 14) u15 15),(R Z5430 u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),Z6548,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2639 u49 49) u59 59),(R Z7392 u46 46),(R (R Z2639 u49 49) u59 59),(R (R Z2639 u49 49) u59 59)⟩⟩,⟨⟨(R u68 Z169 68),Z4499,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z990 4),(R (R Z5785 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z6790,Z1959,Z1959⟩,⟨(R u53 Z2810 53),Z7528,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z5015 u15 15) u42 42) u50 50) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1165,Z6134,Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6972,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7702,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5208 u91 91),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1435,Z6328,Z1435,Z1435⟩,⟨(R (R Z2395 u106 106) u126 126),Z7197,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4092 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u78 Z800 78) 96),(R (R Z5543 u42 42) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1787 u39 39),Z6602,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2700,Z7425,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z214 65),(R Z4651 u50 50),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),(R Z5856 u50 50),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2004 103),Z6826,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2881 u64 64),Z7582,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z5044 u15 15) u50 50) u60 60),Z440,Z440⟩,⟨(R Z1203 u32 32),Z6182,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,(R Z7031 u46 46),Z2222,Z2222⟩,⟨Z3351,(R Z7750 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z651,(R (R Z5270 u42 42) u106 106),Z651,Z651⟩,⟨Z1499,Z6378,Z1499,Z1499⟩,⟨(R u103 Z2445 103),Z7236,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4188,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z901,(R Z5576 u50 50),Z901,Z901⟩,⟨(R u4 Z1828 4),(R Z6660 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),Z7450,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4927 u15 15) u42 42) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1098,Z6006,Z1098,Z1098⟩,⟨(R u103 Z2024 103),(R Z6874 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2938 121),Z7624,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z532,(R Z5093 u91 91),Z532,Z532⟩,⟨(R u121 Z1270 121),Z6226,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u60 60),Z7087,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3388,Z7788,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z694 78),(R Z5331 u26 26),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1566,Z6440,Z1566,Z1566⟩,⟨Z2485,Z7275,Z2485,Z2485⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4287 u26 26),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z956,(R (R Z5763 u42 42) u106 106),Z956,Z956⟩,⟨(R u68 Z1864 68),Z6717,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7477,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4960 u15 15) u50 50) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1126,Z6062,Z1126,Z1126⟩,⟨(R Z2055 u39 39),Z6923,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 Z3084 128),Z7665,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5154 u42 42) u60 60) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1338 u122 122),Z6282,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2322,(R Z7154 u46 46),Z2322,Z2322⟩,⟨Z3469,Z7835,Z3469,Z3469⟩⟩,⟨⟨Z743,(R Z5389 u26 26),Z743,Z743⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6498,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7320,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5466 u42 42) u91 91) u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1712,Z6560,Z1712,Z1712⟩,⟨Z2659,Z7405,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4564 u42 42) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),(R Z5796 u50 50),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1964,(R Z6802 u46 46),Z1964,Z1964⟩,⟨(R u117 Z2833 117),(R Z7553 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1172,Z6146,Z1172,Z1172⟩,⟨Z2189,Z6986,Z2189,Z2189⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7715,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u78 Z628 78),(R Z5217 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1447,(R Z6336 u46 46),Z1447,Z1447⟩,⟨Z2407,Z7204,Z2407,Z2407⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4119 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z5547 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u39 39),(R Z6616 u46 46),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2713,Z7431,Z2713,Z2713⟩⟩,⟨⟨Z228,(R Z4728 u60 60),Z228,Z228⟩,⟨(R u117 Z1059 117),Z5962,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2009 103),(R Z6844 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u128 Z2896 128),Z7588,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u78 Z472 78),(R Z5058 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1209,Z6194,Z1209,Z1209⟩,⟨Z2233,Z7047,Z2233,Z2233⟩,⟨Z3357,Z7756,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5276 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1527 96),Z6394,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2454,(R Z7244 u46 46),Z2454,Z2454⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4224,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z911,(R (R (R Z5666 u42 42) u50 50) u106 106),Z911,Z911⟩,⟨(R u4 Z1836 4),(R Z6674 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z7456,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4936 u15 15),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1105,(R Z6016 u46 46),Z1105,Z1105⟩,⟨(R u103 Z2028 103),Z6886,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2942 121),Z7637,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z5105 u42 42) u106 106),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1282 u91 91),Z6238,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2276,Z7105,Z2276,Z2276⟩,⟨Z3417,Z7797,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5353 u26 26) u42 42) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1581 96),Z6458,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2489,Z7281,Z2489,Z2489⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4312 u26 26),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z968 u91 91),(R (R (R Z5768 u42 42) u50 50) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),(R Z6727 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7484 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4969 u15 15) u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1134,Z6082,Z1134,Z1134⟩,⟨(R u103 Z2059 103),Z6935,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u128 Z3096 128),Z7673,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u68 Z581 68),Z5164,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,Z6300,Z1347,Z1347⟩,⟨Z2328,Z7161,Z2328,Z2328⟩,⟨Z3475,(R Z7844 u46 46),Z3475,Z3475⟩⟩,⟨⟨Z747,(R Z5399 u26 26),Z747,Z747⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6512,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2599,Z7334,Z2599,Z2599⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z788 78),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1744,Z6578,Z1744,Z1744⟩,⟨Z2663,Z7412,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4572 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),Z5813,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,Z6811,Z1969,Z1969⟩,⟨(R u117 Z2843 117),(R Z7561 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5028 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,(R Z6156 u46 46),Z1178,Z1178⟩,⟨Z2207,Z6996,Z2207,Z2207⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7723 u46 46),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5225 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1473 u25 25) u61 61),Z6344,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2434,Z7220,Z2434,Z2434⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4149 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z5552,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1802 103),Z6634,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2717,Z7439,Z2717,Z2717⟩⟩,⟨⟨Z251,(R (R (R Z4911 u15 15) u42 42) u106 106),Z251,Z251⟩,⟨(R u117 Z1067 117),Z5974,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2013 103),Z6853,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u128 Z2902 128),(R Z7601 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z503,Z5072,Z503,Z503⟩,⟨(R u96 Z1217 96),Z6206,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2238,Z7070,Z2238,Z2238⟩,⟨Z3375,(R Z7764 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z686 78),(R Z5302 u50 50),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1532 78),Z6414,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2472,Z7254,Z2472,Z2472⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4251,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z916,(R (R Z5671 u42 42) u106 106),Z916,Z916⟩,⟨(R u68 Z1851 68),Z6682,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z7461,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4944 u15 15) u26 26),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1115,Z6030,Z1115,Z1115⟩,⟨Z2042,Z6902,Z2042,Z2042⟩,⟨(R u121 Z3026 121),Z7647,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5128 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1320,Z6258,Z1320,Z1320⟩,⟨(R Z2291 u106 106),(R Z7124 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3424,Z7806,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R (R Z5376 u26 26) u42 42) u50 50) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1589 96),Z6470,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2495,(R Z7288 u46 46),Z2495,Z2495⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4367 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),(R (R Z5773 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6757,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2783 117),Z7501,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4973 u15 15) u50 50),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1151,Z6094,Z1151,Z1151⟩,⟨(R u103 Z2065 103),Z6944,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7678 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z5191 u60 60),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1367 u25 25) u59 59),Z6308,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z2342,(R Z7168 u46 46),Z2342,Z2342⟩,Z3493⟩,⟨⟨Z752,(R (R Z5407 u26 26) u50 50),Z752,Z752⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6522,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2608 u122 122),(R Z7358 u46 46),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4055 u15 15),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 (R u78 Z796 78) 96),(R Z5505 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1762 u106 106),(R Z6586 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2692 u50 50) u60 60),Z7420,(R (R Z2692 u50 50) u60 60),(R (R Z2692 u50 50) u60 60)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4588 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1023,(R Z5823 u50 50),Z1023,Z1023⟩,⟨Z1973,Z6821,Z1973,Z1973⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7572,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5036 u15 15) u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z6164,Z1182,Z1182⟩,⟨Z2217,(R Z7018 u46 46),Z2217,Z2217⟩,⟨Z3327,Z7735,Z3327,Z3327⟩⟩,⟨⟨Z639,Z5234,Z639,Z639⟩,⟨Z1495,Z6362,Z1495,Z1495⟩,⟨(R u103 Z2441 103),Z7227,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4175,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z888 u26 26) u50 50),Z5565,(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z1818,Z6646,Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z7444,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4921 u15 15) u26 26),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1087,Z5990,Z1087,Z1087⟩,⟨(R u103 Z2020 103),Z6866,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2908,Z7615,Z2908,Z2908⟩⟩,⟨⟨(R Z518 u15 15),(R Z5081 u26 26),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1226 96),(R Z6218 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,Z7077,Z2242,Z2242⟩,⟨Z3382,Z7782,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R (R Z5317 u26 26) u42 42) u91 91) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6430,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2479 u64 64),Z7265,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4259 u26 26),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z940,(R (R (R Z5758 u42 42) u60 60) u106 106),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z6696 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z7471,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u103 Z327 103),(R (R Z4954 u15 15) u91 91),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1121,Z6050,Z1121,Z1121⟩,⟨(R Z2051 u39 39),(R Z6913 u46 46),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u121 Z3037 121),Z7655,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5150 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1328,Z6272,Z1328,Z1328⟩,⟨Z2295,Z7140,Z2295,Z2295⟩,⟨Z3430,(R Z7823 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z733,(R (R (R Z5381 u26 26) u42 42) u106 106),Z733,Z733⟩,⟨(R u96 Z1634 96),(R Z6480 u46 46),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u128 Z2499 128),Z7301,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4417,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R (R (R Z5778 u42 42) u50 50) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z6781,Z1924,Z1924⟩,⟨(R Z2805 u126 126),Z7510,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u68 Z367 68),(R Z5001 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1158,Z6122,Z1158,Z1158⟩,⟨Z2072,Z6965,Z2072,Z2072⟩,⟨Z3211,Z7692,Z3211,Z3211⟩⟩,⟨⟨Z599,(R Z5199 u26 26),Z599,Z599⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),Z6318,(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2347,Z7190,Z2347,Z2347⟩,Z3503⟩,⟨⟨Z756,(R Z5423 u91 91),Z756,Z756⟩,⟨Z1659,Z6536,Z1659,Z1659⟩,⟨Z2613,(R Z7384 u46 46),Z2613,Z2613⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z5444 u42 42) u91 91) u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1700 65),Z6550,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z7393 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z170 68),(R Z4504 u60 60),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5787 u42 42) u60 60) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z6798,Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z7536,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,(R (R (R Z5016 u15 15) u42 42) u106 106),Z384,Z384⟩,⟨Z1166,Z6136,Z1166,Z1166⟩,⟨(R u121 Z2126 121),Z6976,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3237 u59 59) u61 61),(R Z7708 u46 46),(R (R Z3237 u59 59) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z5212 u42 42) u91 91) u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1438 96),Z6330,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,(R Z7198 u46 46),Z2401,Z2401⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4103 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R Z5544 u42 42) u106 106),Z811,Z811⟩,⟨(R Z1788 u39 39),Z6606,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2701,Z7428,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z218 65),(R Z4674 u50 50),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1053 117),(R (R Z5861 u50 50) u60 60),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2005 103),(R Z6835 u46 46),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R Z2883 u64 64),(R Z7584 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5046 u15 15) u50 50),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1205,Z6186,Z1205,Z1205⟩,⟨Z2223,(R Z7032 u46 46),Z2223,Z2223⟩,⟨Z3352,Z7751,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5271 u42 42) u50 50) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1500,Z6382,Z1500,Z1500⟩,⟨Z2446,Z7241,Z2446,Z2446⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4195 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z903,Z5583,Z903,Z903⟩,⟨(R u4 Z1831 4),Z6662,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z7453,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,(R Z4932 u15 15),Z277,Z277⟩,⟨Z1100,Z6008,Z1100,Z1100⟩,⟨(R u103 Z2025 103),Z6875,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2939 121),(R Z7627 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5095 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1271 121),Z6228,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z7091 u46 46),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3412,(R Z7791 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z695 78),(R Z5333 u26 26),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1568,Z6442,Z1568,Z1568⟩,⟨(R u128 Z2486 128),Z7276,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4288 u26 26),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z964 u91 91),(R (R Z5764 u42 42) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1865,Z6719,Z1865,Z1865⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7479 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4961 u15 15) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1127,Z6070,Z1127,Z1127⟩,⟨Z2056,(R Z6928 u46 46),Z2056,Z2056⟩,⟨(R u128 Z3085 128),Z7667,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5156 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1339 u122 122),Z6284,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2323,Z7155,Z2323,Z2323⟩,⟨Z3470,(R Z7837 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z744,(R Z5390 u26 26),Z744,Z744⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6500,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7323,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u78 Z785 78),(R (R (R (R Z5467 u42 42) u50 50) u91 91) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1734 u42 42),Z6562,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,(R Z7407 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4565 u42 42) u50 50) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),Z5798,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,Z6803,Z1965,Z1965⟩,⟨(R u117 Z2834 117),Z7555,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5021 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1175,Z6148,Z1175,Z1175⟩,⟨Z2194,(R Z6988 u46 46),Z2194,Z2194⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7718,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u78 Z629 78),(R Z5218 u91 91),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1450,Z6338,Z1450,Z1450⟩,⟨Z2413,Z7209,Z2413,Z2413⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4125 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5548 u42 42) u60 60) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1792 103),Z6618,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2714,Z7432,Z2714,Z2714⟩⟩,⟨⟨Z244,(R Z4904 u15 15),Z244,Z244⟩,⟨(R u117 Z1062 117),Z5966,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2010 103),Z6845,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u128 Z2899 128),Z7594,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z478 78),Z5059,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1210 96),Z6198,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2235,Z7048,Z2235,Z2235⟩,⟨Z3359,(R Z7759 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z683 78),(R Z5292 u50 50),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1528 96),Z6402,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2459,Z7245,Z2459,Z2459⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4239,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z913,(R (R Z5667 u42 42) u106 106),Z913,Z913⟩,⟨(R u4 Z1837 4),(R Z6676 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z7457 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R (R Z4937 u15 15) u26 26) u91 91),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1108,Z6018,Z1108,Z1108⟩,⟨(R u103 Z2029 103),Z6889,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2943 121),(R Z7639 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z545 u91 91),Z5106,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1316,Z6242,Z1316,Z1316⟩,⟨Z2278,Z7107,Z2278,Z2278⟩,⟨Z3418,(R Z7799 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5373 u26 26) u42 42) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 Z1582 96),Z6460,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2491,(R Z7283 u46 46),Z2491,Z2491⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4315 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z969 u91 91),(R (R Z5769 u42 42) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1905 117),Z6733,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7497 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4970 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1135,(R Z6086 u46 46),Z1135,Z1135⟩,⟨(R u103 Z2060 103),Z6937,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u128 Z3097 128),(R Z7674 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u68 Z583 68),Z5165,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1349,Z6302,Z1349,Z1349⟩,⟨Z2330,(R Z7163 u46 46),Z2330,Z2330⟩,⟨Z3488,Z7846,Z3488,Z3488⟩⟩,⟨⟨Z748,(R Z5402 u26 26),Z748,Z748⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6514,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2602,Z7337,Z2602,Z2602⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z790 96),(R Z5493 u91 91),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1750,Z6580,Z1750,Z1750⟩,⟨Z2665,Z7414,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4576 u42 42) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1015 68),(R Z5815 u60 60),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R Z6814 u46 46),Z1970,Z1970⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7562 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5029 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1179,Z6158,Z1179,Z1179⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z6997 u46 46),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7724,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R u78 Z634 78),Z5228,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1479,Z6350,Z1479,Z1479⟩,⟨(R u103 Z2436 103),Z7221,(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4152 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5555,Z859,Z859⟩,⟨(R u103 Z1803 103),(R Z6638 u46 46),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2718,(R Z7440 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4915 u15 15) u50 50),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u117 Z1069 117),Z5978,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2014 103),Z6857,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u128 Z2903 128),Z7602,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z5073 u26 26) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1219 96),Z6210,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2239,Z7071,Z2239,Z2239⟩,⟨Z3376,(R Z7778 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z687 78),Z5303,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1534 78),Z6418,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7259,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4252,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z917,(R (R Z5754 u42 42) u106 106),Z917,Z917⟩,⟨(R u68 Z1853 68),(R Z6690 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R Z7464 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z321,(R (R Z4945 u15 15) u26 26),Z321,Z321⟩,⟨Z1116,Z6034,Z1116,Z1116⟩,⟨Z2044,Z6904,Z2044,Z2044⟩,⟨(R u121 Z3027 121),(R Z7648 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),Z5133,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1322,Z6262,Z1322,Z1322⟩,⟨(R Z2292 u106 106),Z7126,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3425,Z7810,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5377 u26 26) u42 42) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1593,Z6472,Z1593,Z1593⟩,⟨(R u128 Z2496 128),Z7290,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4384 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),(R (R (R Z5774 u42 42) u50 50) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6758,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2785 117),Z7507,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4975 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1153,Z6110,Z1153,Z1153⟩,⟨(R u103 Z2066 103),Z6949,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7679,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5193 u26 26) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,Z6310,Z1394,Z1394⟩,⟨Z2344,Z7179,Z2344,Z2344⟩,Z3495⟩,⟨⟨Z753,(R Z5414 u26 26),Z753,Z753⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6524,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2609,(R Z7366 u46 46),Z2609,Z2609⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4063 u15 15) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z797 78),(R (R Z5507 u60 60) u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1763 u106 106),(R Z6588 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2693,Z7421,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z208 65),Z4592,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1027 53),(R Z5827 u50 50),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,Z6823,Z1974,Z1974⟩,⟨Z2859,(R Z7574 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z5037 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,Z6170,Z1186,Z1186⟩,⟨Z2219,(R Z7023 u46 46),Z2219,Z2219⟩,⟨Z3331,Z7736,Z3331,Z3331⟩⟩,⟨⟨Z641,(R (R Z5248 u42 42) u106 106),Z641,Z641⟩,⟨Z1496,Z6366,Z1496,Z1496⟩,⟨(R u103 Z2442 103),Z7232,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4179 u60 60),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z894,Z5571,Z894,Z894⟩,⟨(R u4 Z1822 4),Z6654,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z7447,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z264,(R (R Z4922 u15 15) u91 91),Z264,Z264⟩,⟨Z1088,Z5994,Z1088,Z1088⟩,⟨(R u103 Z2021 103),(R Z6870 u46 46),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2935 121),(R Z7619 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z520,(R Z5087 u26 26),Z520,Z520⟩,⟨(R u96 Z1228 96),(R Z6220 u46 46),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2249,(R Z7078 u46 46),Z2249,Z2249⟩,⟨Z3384,(R Z7783 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5323 u26 26) u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1543 78),(R Z6434 u46 46),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7269,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4274 u26 26) u42 42) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z941,(R (R Z5760 u42 42) u106 106),Z941,Z941⟩,⟨(R u68 Z1860 68),Z6702,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z7472,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z328,(R (R (R (R Z4956 u15 15) u42 42) u91 91) u106 106),Z328,Z328⟩,⟨Z1123,Z6054,Z1123,Z1123⟩,⟨(R Z2052 u39 39),Z6914,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z3039 121),(R Z7656 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5151 u42 42) u50 50) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1331,Z6274,Z1331,Z1331⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z7141 u46 46),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3441,Z7824,Z3441,Z3441⟩⟩,⟨⟨Z736,(R Z5382 u26 26),Z736,Z736⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6484,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2500 128),(R Z7303 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4419,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R (R Z5779 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z6784,Z1937,Z1937⟩,⟨Z2806,(R Z7518 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5012 u15 15) u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1161,Z6124,Z1161,Z1161⟩,⟨Z2082,Z6966,Z2082,Z2082⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7693 u46 46),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z619,(R (R Z5202 u26 26) u50 50),Z619,Z619⟩,⟨(R u96 Z1431 96),Z6322,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2378 78),Z7191,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3505⟩,⟨⟨Z757,(R Z5424 u91 91),Z757,Z757⟩,⟨(R u1 Z1663 1),Z6538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z7385,Z2623,Z2623⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z5453 u91 91),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1703 65),Z6552,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z7398,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4556 u42 42) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),(R Z5790 u50 50),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6799,Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z7537,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,(R (R (R Z5017 u15 15) u42 42) u106 106),Z387,Z387⟩,⟨Z1167,Z6138,Z1167,Z1167⟩,⟨(R u121 Z2128 121),(R Z6978 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3263,Z7710,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z626 78),(R Z5214 u91 91),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u96 Z1439 96),Z6332,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2402,Z7199,Z2402,Z2402⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4107 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5545 u42 42) u50 50) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6610,Z1789,Z1789⟩,⟨Z2706,Z7429,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z219 65),(R Z4679 u50 50),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),Z5954,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2007 103),Z6839,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u128 Z2893 128),Z7585,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z5053 u15 15),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1207 u32 32),Z6188,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,Z7038,Z2224,Z2224⟩,⟨Z3353,Z7754,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5273 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u62 Z1509 62),(R Z6386 u46 46),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u103 Z2447 103),Z7242,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4196 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z905,(R Z5585 u60 60),Z905,Z905⟩,⟨(R u4 Z1833 4),Z6664,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z7454,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,(R Z4933 u15 15),Z281,Z281⟩,⟨Z1101,Z6010,Z1101,Z1101⟩,⟨(R u103 Z2026 103),(R Z6878 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2940 121),(R Z7628 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z541,(R Z5101 u91 91),Z541,Z541⟩,⟨(R u121 Z1279 121),Z6234,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,(R Z7103 u46 46),Z2274,Z2274⟩,⟨Z3413,(R Z7792 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z696 78),(R Z5336 u26 26),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1571,Z6450,Z1571,Z1571⟩,⟨Z2487,(R Z7279 u46 46),Z2487,Z2487⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4291 u26 26) u50 50),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z966,(R (R (R Z5765 u42 42) u60 60) u106 106),Z966,Z966⟩,⟨(R u53 Z1879 53),Z6721,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z7480,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4962 u15 15) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1128,Z6074,Z1128,Z1128⟩,⟨(R u103 Z2057 103),Z6933,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3086,(R Z7669 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z577 68),Z5157,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1340 u122 122),Z6294,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2325,(R Z7159 u46 46),Z2325,Z2325⟩,⟨Z3471,(R Z7838 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z745,(R Z5396 u26 26),Z745,Z745⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6502,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7328 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z786 78),(R (R (R Z5469 u42 42) u91 91) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1739,Z6570,Z1739,Z1739⟩,⟨Z2661,Z7408,Z2661,Z2661⟩⟩,⟨⟨Z175,(R (R (R Z4568 u42 42) u50 50) u106 106),Z175,Z175⟩,⟨(R u68 Z1010 68),(R Z5802 u50 50),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,Z6806,Z1966,Z1966⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7557 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5022 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,Z6150,Z1176,Z1176⟩,⟨Z2196,Z6992,Z2196,Z2196⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7719 u46 46),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5219 u60 60) u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1469 u25 25) u61 61),Z6340,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u103 Z2429 103),(R Z7211 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4127 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z5550 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1796 103),Z6622,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2715,Z7435,Z2715,Z2715⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4905 u15 15) u26 26),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1064 117),Z5970,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2011 103),Z6850,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u128 Z2900 128),Z7599,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5063 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1213 96),Z6200,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2236,(R Z7049 u46 46),Z2236,Z2236⟩,⟨Z3372,Z7760,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z684 78),Z5297,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6406,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2461,Z7246,Z2461,Z2461⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4244 u60 60),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z914,(R (R Z5668 u42 42) u106 106),Z914,Z914⟩,⟨(R u4 Z1838 4),Z6678,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z7458,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z315,(R (R Z4938 u15 15) u26 26),Z315,Z315⟩,⟨Z1113,Z6020,Z1113,Z1113⟩,⟨Z2030,Z6895,Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z7641,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,Z5108,Z546,Z546⟩,⟨Z1317,Z6246,Z1317,Z1317⟩,⟨(R Z2289 u106 106),(R Z7114 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3420,Z7801,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z5374 u26 26) u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1583 96),Z6462,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2492 128),Z7284,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4340 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z970,(R (R Z5770 u42 42) u106 106),Z970,Z970⟩,⟨(R u117 Z1907 117),Z6734,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z7498,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4971 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1137,(R Z6088 u46 46),Z1137,Z1137⟩,⟨(R u103 Z2061 103),Z6940,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3098,Z7675,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z586 68),Z5171,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1358,Z6304,Z1358,Z1358⟩,⟨Z2334,Z7164,Z2334,Z2334⟩,⟨Z3489,(R Z7849 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z749,(R (R Z5403 u26 26) u50 50),Z749,Z749⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6518 u46 46),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2605,(R Z7339 u46 46),Z2605,Z2605⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z792 96),(R (R Z5494 u50 50) u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1760 u106 106),Z6582,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z7416,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4578 u42 42) u60 60) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R Z5817 u50 50),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,Z6815,Z1971,Z1971⟩,⟨(R u117 Z2845 117),Z7567,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5030 u15 15) u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1180,Z6160,Z1180,Z1180⟩,⟨(R (R Z2215 u41 41) u59 59),Z7003,(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,⟨Z3319,(R Z7727 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z635 78),Z5231,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1487,Z6354,Z1487,Z1487⟩,⟨(R u103 Z2438 103),(R Z7223 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4167 u50 50),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,Z5558,Z864,Z864⟩,⟨(R u103 Z1808 103),(R Z6640 u46 46),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2721 53),Z7441,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4918 u15 15) u60 60),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1070,Z5982,Z1070,Z1070⟩,⟨(R u103 Z2016 103),Z6861,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2904,Z7603,Z2904,Z2904⟩⟩,⟨⟨(R Z515 u15 15),(R Z5076 u26 26),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1222 96),Z6212,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2240,Z7073,Z2240,Z2240⟩,⟨Z3378,Z7779,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z688 78),(R Z5311 u60 60),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1537 96),Z6422,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7261 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4255 u26 26) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z935,(R (R (R Z5755 u42 42) u50 50) u106 106),Z935,Z935⟩,⟨(R u68 Z1854 68),(R Z6692 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z7466,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u103 Z322 103),(R (R Z4951 u15 15) u26 26),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1118,Z6042,Z1118,Z1118⟩,⟨Z2047,Z6910,Z2047,Z2047⟩,⟨(R u121 Z3028 121),Z7649,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5148 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1325,Z6266,Z1325,Z1325⟩,⟨Z2293,(R Z7133 u46 46),Z2293,Z2293⟩,⟨Z3427,(R Z7812 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5378 u26 26) u42 42) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1595,Z6474,Z1595,Z1595⟩,⟨(R u128 Z2497 128),Z7295,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4392,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5775 u42 42) u50 50) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),(R Z6760 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2786 117),(R Z7508 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4978 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1155,Z6112,Z1155,Z1155⟩,⟨Z2068,(R Z6955 u46 46),Z2068,Z2068⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7682 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5194 u26 26),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6314,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2345,Z7182,Z2345,Z2345⟩,Z3498⟩,⟨⟨Z754,(R (R Z5416 u26 26) u60 60),Z754,Z754⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6526,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2610 u122 122),Z7367,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4067 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u78 Z798 78) 96),(R (R Z5522 u42 42) u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1764 u106 106),Z6592,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2694,Z7423,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z212 65),Z4632,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1032 53),Z5834,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,Z6824,Z1975,Z1975⟩,⟨Z2878,Z7575,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R Z5041 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1189,Z6174,Z1189,Z1189⟩,⟨Z2220,Z7024,Z2220,Z2220⟩,⟨Z3337,Z7738,Z3337,Z3337⟩⟩,⟨⟨Z644,Z5257,Z644,Z644⟩,⟨Z1497,Z6370,Z1497,Z1497⟩,⟨Z2443,(R Z7234 u46 46),Z2443,Z2443⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4186,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,(R Z5572 u50 50),Z895,Z895⟩,⟨(R u4 Z1825 4),Z6656,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z7448,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4923 u15 15),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1090,Z5998,Z1090,Z1090⟩,⟨(R u103 Z2022 103),Z6871,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2936 121),Z7620,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z523,(R Z5088 u91 91),Z523,Z523⟩,⟨Z1231,Z6222,Z1231,Z1231⟩,⟨(R Z2264 u42 42),Z7079,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3385,Z7784,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z692 78),(R Z5328 u26 26),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,(R Z6436 u46 46),Z1553,Z1553⟩,⟨(R u128 Z2483 128),Z7272,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4275 u26 26) u42 42) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z944,(R (R Z5761 u42 42) u106 106),Z944,Z944⟩,⟨(R u68 Z1862 68),Z6704,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z7475 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R (R Z4958 u15 15) u91 91),Z334,Z334⟩,⟨Z1124,Z6056,Z1124,Z1124⟩,⟨(R Z2053 u39 39),Z6919,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z3050 u91 91),Z7657,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5152 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1336 u122 122),Z6276,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7142,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3443,(R Z7827 u46 46),Z3443,Z3443⟩⟩,⟨⟨Z737,(R Z5383 u26 26),Z737,Z737⟩,⟨(R u96 Z1637 96),Z6486,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2502,Z7304,Z2502,Z2502⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4491 u50 50),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5780 u42 42) u60 60) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z6787,Z1954,Z1954⟩,⟨(R u53 Z2807 53),Z7520,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5013 u15 15) u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1162,Z6126,Z1162,Z1162⟩,⟨(R u121 Z2121 121),(R Z6967 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7699,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5204 u26 26),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1432 96),Z6324,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u78 Z2383 78),Z7193,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3531⟩,⟨⟨Z758,(R Z5427 u91 91),Z758,Z758⟩,⟨(R u65 Z1689 65),Z6542,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2634 u49 49) u59 59),Z7386,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5465 u42 42) u91 91) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1706,(R Z6554 u46 46),Z1706,Z1706⟩,⟨Z2658,Z7402,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4560 u42 42) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),Z5792,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z6801,Z1963,Z1963⟩,⟨(R u53 Z2821 53),Z7549,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5018 u15 15) u42 42) u60 60) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1169,Z6142,Z1169,Z1169⟩,⟨(R Z2131 u106 106),Z6979,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7714 u46 46),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u78 Z627 78),(R Z5215 u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1444 u91 91),(R Z6334 u46 46),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2404,Z7200,Z2404,Z2404⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4112 u15 15) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z5546 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u39 39),(R Z6614 u46 46),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2707,(R Z7430 u46 46),Z2707,Z2707⟩⟩,⟨⟨Z225,Z4719,Z225,Z225⟩,⟨(R u117 Z1058 117),Z5958,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2008 103),Z6843,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u128 Z2894 128),Z7586,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z5055 u15 15) u60 60),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1208 u32 32),Z6190,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2225,Z7042,Z2225,Z2225⟩,⟨Z3355,(R Z7755 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5274 u42 42) u60 60) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z6390,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2450,Z7243,Z2450,Z2450⟩,Z3611⟩⟩,⟨⟨⟨Z88,Z4199,Z88,Z88⟩,⟨Z908,(R (R Z5664 u42 42) u106 106),Z908,Z908⟩,⟨(R u4 Z1834 4),Z6666,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z7455,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4934 u15 15) u60 60),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1103,(R Z6014 u46 46),Z1103,Z1103⟩,⟨(R u103 Z2027 103),(R Z6879 u46 46),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2941 121),Z7635,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z543 u91 91),Z5103,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1280 121),Z6236,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,Z7104,Z2275,Z2275⟩,⟨Z3415,Z7794,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z697 78),(R Z5339 u26 26),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6454,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u128 Z2488 128),Z7280,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4292 u26 26) u50 50),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z967 u91 91),(R (R Z5767 u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6725,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2757 53),(R Z7483 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4965 u15 15) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1129,Z6078,Z1129,Z1129⟩,⟨(R u103 Z2058 103),Z6934,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z3095 128),Z7671,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u68 Z580 68),Z5158,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,Z6298,Z1346,Z1346⟩,⟨Z2326,Z7160,Z2326,Z2326⟩,⟨Z3472,(R Z7843 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z746,(R (R Z5397 u26 26) u50 50),Z746,Z746⟩,⟨(R u96 Z1643 96),Z6510,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2598,Z7329,Z2598,Z2598⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u78 Z787 78) 96),(R (R (R (R Z5470 u42 42) u60 60) u91 91) u106 106),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1741,Z6576,Z1741,Z1741⟩,⟨Z2662,Z7409,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4569 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),(R Z5806 u50 50),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,Z6809,Z1968,Z1968⟩,⟨(R u117 Z2836 117),Z7558,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5023 u15 15) u50 50),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,(R Z6154 u46 46),Z1177,Z1177⟩,⟨Z2198,Z6995,Z2198,Z2198⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7720,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z5221 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1470 u25 25) u61 61),Z6342,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R u103 Z2432 103),Z7212,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z5551,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1797 103),Z6630,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2716,Z7438,Z2716,Z2716⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4906 u15 15) u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1065 117),Z5972,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2012 103),(R Z6852 u46 46),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2901,Z7600,Z2901,Z2901⟩⟩,⟨⟨Z493,Z5065,Z493,Z493⟩,⟨(R u96 Z1216 96),Z6202,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2237,Z7051,Z2237,Z2237⟩,⟨Z3373,(R Z7763 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z685 78),(R Z5298 u50 50),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1531,Z6410,Z1531,Z1531⟩,⟨Z2463,(R Z7253 u46 46),Z2463,Z2463⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4250,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z915,(R (R (R Z5669 u42 42) u60 60) u106 106),Z915,Z915⟩,⟨(R u68 Z1848 68),Z6680,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z7459,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u103 Z316 103),(R (R (R (R Z4942 u15 15) u26 26) u42 42) u106 106),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1114,Z6022,Z1114,Z1114⟩,⟨Z2041,(R Z6897 u46 46),Z2041,Z2041⟩,⟨(R (R u121 Z2945 121) u122 122),Z7643,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z548 4),Z5114,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1319,Z6254,Z1319,Z1319⟩,⟨(R Z2290 u106 106),Z7122,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3422,Z7803,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R Z5375 u26 26) u42 42) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1587 96),Z6466,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u128 Z2494 128),(R Z7287 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4355 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),(R (R (R Z5771 u42 42) u60 60) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6740,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2782 117),Z7499,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4972 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1146,Z6090,Z1146,Z1146⟩,⟨(R u103 Z2062 103),(R Z6942 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z3102 u122 122),Z7676,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u68 Z587 68),Z5177,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1363 u25 25) u59 59),Z6306,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z2336,(R Z7167 u46 46),Z2336,Z2336⟩,Z3491⟩,⟨⟨Z751,(R (R (R Z5405 u26 26) u50 50) u60 60),Z751,Z751⟩,⟨(R u96 Z1649 96),(R Z6520 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2607 u122 122),(R Z7349 u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4051 u15 15),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z794 96),(R (R Z5498 u50 50) u91 91),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1761,Z6584,Z1761,Z1761⟩,⟨Z2672,(R Z7419 u46 46),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4580 u42 42) u60 60) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1018,Z5819,Z1018,Z1018⟩,⟨Z1972,Z6820,Z1972,Z1972⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7568,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5035 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1181,Z6162,Z1181,Z1181⟩,⟨Z2216,(R Z7005 u46 46),Z2216,Z2216⟩,⟨Z3321,(R Z7728 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z637,(R Z5232 u60 60),Z637,Z637⟩,⟨Z1490,Z6358,Z1490,Z1490⟩,⟨Z2440,Z7224,Z2440,Z2440⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4171,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z885 u26 26),Z5559,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1815,Z6642,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7442,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4920 u15 15),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1076,Z5986,Z1076,Z1076⟩,⟨(R u103 Z2018 103),(R Z6865 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u128 Z2905 128),Z7609,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z517,(R (R (R Z5078 u26 26) u42 42) u106 106),Z517,Z517⟩,⟨(R u96 Z1223 96),Z6214,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2241,Z7076,Z2241,Z2241⟩,⟨Z3380,Z7780,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5313 u26 26) u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6426,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7262,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4257 u26 26),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z938,(R (R Z5757 u42 42) u106 106),Z938,Z938⟩,⟨(R u68 Z1857 68),(R Z6694 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),(R Z7470 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4952 u15 15) u91 91),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1119,Z6046,Z1119,Z1119⟩,⟨Z2050,Z6911,Z2050,Z2050⟩,⟨(R u121 Z3036 121),Z7654,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5149 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1326,Z6270,Z1326,Z1326⟩,⟨(R Z2294 u106 106),Z7139,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3428,Z7818,Z3428,Z3428⟩⟩,⟨⟨Z732,(R (R (R (R Z5379 u26 26) u42 42) u60 60) u106 106),Z732,Z732⟩,⟨(R Z1605 u91 91),(R Z6478 u46 46),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2498,Z7298,Z2498,Z2498⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4407,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z982 4),(R (R (R (R Z5776 u42 42) u50 50) u60 60) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z6761,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z7509,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4992 u15 15) u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1156,Z6118,Z1156,Z1156⟩,⟨Z2071,Z6961,Z2071,Z2071⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7683 u46 46),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z595,(R (R (R Z5198 u26 26) u42 42) u106 106),Z595,Z595⟩,⟨(R (R Z1419 u32 32) u60 60),Z6316,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2346,(R Z7184 u46 46),Z2346,Z2346⟩,Z3501⟩,⟨⟨Z755,(R (R (R Z5421 u42 42) u91 91) u106 106),Z755,Z755⟩,⟨(R u96 Z1653 96),Z6534,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2611 u122 122),(R Z7379 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4084 u15 15) u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z799 78),Z5531,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,Z6594,Z1765,Z1765⟩,⟨Z2698,Z7424,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z213 65),(R Z4640 u60 60),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1033 53),(R Z5842 u50 50),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1976,(R Z6825 u46 46),Z1976,Z1976⟩,⟨(R Z2880 u64 64),Z7576,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,(R (R Z5042 u15 15) u50 50),Z436,Z436⟩,⟨Z1192,Z6176,Z1192,Z1192⟩,⟨Z2221,(R Z7027 u46 46),Z2221,Z2221⟩,⟨Z3339,Z7749,Z3339,Z3339⟩⟩,⟨⟨Z645,(R (R Z5269 u42 42) u106 106),Z645,Z645⟩,⟨Z1498,Z6374,Z1498,Z1498⟩,⟨(R u103 Z2444 103),Z7235,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4187,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z899,(R Z5573 u50 50),Z899,Z899⟩,⟨(R u4 Z1827 4),(R Z6658 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R Z7449 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4925 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1093,Z6002,Z1093,Z1093⟩,⟨(R u103 Z2023 103),Z6872,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2937 121),(R Z7623 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z526,(R (R (R Z5092 u42 42) u91 91) u106 106),Z526,Z526⟩,⟨(R u121 Z1268 121),Z6224,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2266 u42 42) u60 60),Z7080,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3386,(R Z7787 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5330 u26 26) u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1564,Z6438,Z1564,Z1564⟩,⟨Z2484,(R Z7274 u46 46),Z2484,Z2484⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4276 u26 26) u42 42) u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z947,(R (R (R Z5762 u42 42) u50 50) u106 106),Z947,Z947⟩,⟨(R u68 Z1863 68),Z6716,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z7476,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4959 u15 15) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1125,Z6058,Z1125,Z1125⟩,⟨(R Z2054 u39 39),Z6920,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u128 Z3083 128),Z7660,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5153 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1337 u122 122),(R Z6278 u46 46),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2321 u41 41) u61 61),Z7143,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3445,(R Z7833 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z742,(R (R Z5384 u26 26) u50 50),Z742,Z742⟩,⟨(R u96 Z1638 96),Z6494,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7305,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4496,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5783 u42 42) u60 60) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,(R Z6789 u46 46),Z1957,Z1957⟩,⟨(R u53 Z2808 53),Z7522,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5014 u15 15) u42 42) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1163,Z6130,Z1163,Z1163⟩,⟨(R u121 Z2123 121),Z6971,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7701 u46 46),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5207 u26 26),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1433 96),Z6326,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u78 Z2389 78),Z7196,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3534⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5428 u60 60) u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1692 65),Z6546,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z7388 u46 46),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28287 ok28287)
