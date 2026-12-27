import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s27389 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 1080966172667134010) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 675616913946230796) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225344864161882050265136) (lf 8560145030894435418160) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624369291) (lf 1144014369836744758) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 9371972927815693402198) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 828740400788733966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130743)) (node (node (lf 1482901) (lf 9150395803058917769260) (lf 1482901) (lf 1482901)) (node (lf 11584834534455804051498) (lf 1022408384810631188) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 827491) (lf 738672806287671318) (lf 827491) (lf 827491)) (lf 3195149)) (node (node (lf 6375858191) (lf 1144013269854961716) (lf 6375858191) (lf 6375858191)) (node (lf 1035937878814244998) (lf 1022435873809694758) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 828752495148040224) (lf 136904835899593) (lf 136904835899593)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 9371981919621785370682) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174948553) (lf 5682272792713718054926) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 8560226103384309628990) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 112159246368844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098979476296204436) (lf 9371981942711529554020) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384921) (lf 7305793436785970806798) (lf 14564384921) (lf 14564384921)) (lf 136905641238713)) (node (node (lf 5972893719) (lf 9371783753541599313964) (lf 5972893719) (lf 5972893719)) (node (lf 4094074925) (lf 137998776107030) (lf 4094074925) (lf 4094074925)) (node (lf 134705812644037) (lf 8191183113528157863958) (lf 134705812644037) (lf 134705812644037)) (lf 3178785)) (node (node (lf 1351717) (lf 837769591484006454) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 1022431476971077688) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 999900278654697504) (lf 1958125) (lf 1958125)) (lf 3457359))) (node (node (node (lf 1368199) (lf 810742499986800684) (lf 1368199) (lf 1368199)) (node (lf 11142112670088564097038) (lf 9150566957436944203852) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 14698569875) (lf 6493947546356924235790) (lf 14698569875) (lf 14698569875)) (lf 2056419)) (node (node (lf 3288604689) (lf 981902375571374166) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 1022418279878557708) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 8191029990041315360788) (lf 122610245066907) (lf 122610245066907)) (lf 1711431637323710524)) (node (node (lf 6107127819) (lf 8412697176895033917484) (lf 6107127819) (lf 6107127819)) (node (lf 139650796044470) (lf 124805710135328) (lf 139650796044470) (lf 139650796044470)) (node (lf 135805324288199) (lf 7674728322658879438870) (lf 135805324288199) (lf 135805324288199)) (lf 3522861)) (node (node (lf 1368103) (lf 1026920777310126134) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 127550328954940) (lf 14698520779) (lf 14698520779)) (node (lf 7584194605) (lf 1044942872669356064) (lf 7584194605) (lf 7584194605)) (lf 3342681))) (node (node (node (lf 1384601) (lf 1080962875676033076) (lf 1384601) (lf 1384601)) (node (lf 16174686353) (lf 1035947767908483150) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 972855590743441422) (lf 48934106488855) (lf 48934106488855)) (lf 16443547829)) (node (node (lf 14161191059) (lf 1144040758250029158) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 1022413881966198798) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364418639) (lf 7305604289999667413014) (lf 69825364418639) (lf 69825364418639)) (lf 3219847)) (node (node (lf 4228128795) (lf 8855256909476329340980) (lf 4228128795) (lf 4228128795)) (node (lf 11953940559313576148996) (lf 90166597746724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 855768595756744730) (lf 62129454227529) (lf 62129454227529)) (lf 3408183)) (node (node (lf 3288670245) (lf 9150620988537844842550) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 124808529150032) (lf 114912724082885) (lf 114912724082885)) (node (lf 925807) (lf 90166127984676) (lf 925807) (lf 925807)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 8855401027962940342330) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929432590) (lf 693631314603229196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856721) (lf 1044931877553274928) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887797105876965343236) (lf 918836587625283642) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661720085) (lf 9372026971011221946454) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 855761998687207438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781975)) (node (node (lf 5838921751) (lf 7896026213243641315372) (lf 5838921751) (lf 5838921751)) (node (lf 11584834533905444192282) (lf 124804502355988) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876195) (lf 7010510428015306260502) (lf 1876195) (lf 1876195)) (lf 3326221)) (node (node (lf 10551960982613441822734) (lf 8855419039062914973748) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1646665) (lf 96763667513392) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 91263491948576) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 963882476215320652) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 6493929531958414721038) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 972885277826285636) (lf 811059) (lf 811059))) (node (node (lf 79174434898054) (lf 1035940073541779532) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638307581975) (lf 9150666050922397696102) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777817) (lf 891790797719519246) (lf 1777817) (lf 1777817)) (lf 1121531563521802424)) (node (node (lf 3825475609) (lf 9371864818334892130348) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705591) (lf 1022435872735952918) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229124) (lf 891795194289553430) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326241)) (node (node (lf 88255274414891845003001860) (lf 8486340043499488362550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 104460248924220) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 118753161871392) (lf 1941675) (lf 1941675)) (lf 3244369))) (node (node (node (lf 598033) (lf 963864887317676076) (lf 598033) (lf 598033)) (node (lf 11142328850567661928462) (lf 9150611993433217990732) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 16443449541) (lf 7231817309306648477710) (lf 16443449541) (lf 16443449541)) (lf 1728691)) (node (node (lf 11879456911) (lf 1144031962157006934) (lf 11879456911) (lf 11879456911)) (node (lf 135802505322647) (lf 1022431474018287628) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331803290) (lf 7231862348601457147924) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 140203773386943)) (node (node (lf 12550627467) (lf 9371927868729675431980) (lf 12550627467) (lf 12550627467)) (node (lf 1556656) (lf 15234203680) (lf 1556656) (lf 1556656)) (node (lf 131407143297191) (lf 891795195766030358) (lf 131407143297191) (lf 131407143297191)) (lf 3457327)) (node (node (lf 127005875314855) (lf 8412679167994082541622) (lf 127005875314855) (lf 127005875314855)) (node (lf 981896882577490058) (lf 1044959920871243838) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 892973) (lf 1044943972181000224) (lf 892973) (lf 892973)) (lf 3473755))) (node (node (node (lf 1138699) (lf 1144013270459334708) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 1035953265466703950) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 738668408241160206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121147495)) (node (node (lf 12013756563) (lf 1117024658043895920) (lf 12013756563) (lf 12013756563)) (node (lf 12416639145) (lf 137998239236110) (lf 12416639145) (lf 12416639145)) (node (lf 14967070935) (lf 792716001010778134) (lf 14967070935) (lf 14967070935)) (lf 3416479)) (node (node (lf 6375612439) (lf 837768491972378676) (lf 6375612439) (lf 6375612439)) (node (lf 15369609413) (lf 1022431475628900388) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642313) (lf 84668569616410) (lf 66528037642313) (lf 66528037642313)) (lf 3211577)) (node (node (lf 7046832169) (lf 9372062982216054931510) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 127558583386204) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 7010591501604692099110) (lf 8523735119) (lf 8523735119)) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 8855419042361449857082) (lf 12550758539) (lf 12550758539)) (node (lf 12396576851988690042896) (lf 76971988221964) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1085498367919587536) (lf 8560181064089500958776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 95117487743115) (lf 1026922978682372154) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740197) (lf 9371972930014716657754) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495359512) (lf 78071500079118) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2039929)) (node (node (lf 963853893275631750) (lf 9150404810258172526636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 1044959918052671508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 7010555464011580047382) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 3422855203) (lf 9150611980239078457396) (lf 3422855203) (lf 3422855203)) (node (lf 7047028807) (lf 1022431476434206768) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 855780690384781344) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260743))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907620) (lf 1144026463994495052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761491) (lf 7231799294908138962958) (lf 1761491) (lf 1761491)) (node (lf 2056437) (lf 8560289158177139441734) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 1144026464598868044) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 16845135932) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711884953) (lf 972855591012335630) (lf 16711884953) (lf 16711884953)) (lf 2089211)) (node (node (lf 12416393367) (lf 1035922479140945964) (lf 12416393367) (lf 12416393367)) (node (lf 516151) (lf 124804904779802) (lf 516151) (lf 516151)) (node (lf 9003074083391570215076) (lf 999881586957058070) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407)) (node (node (lf 125906229436579) (lf 918834384776822838) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 124807857881148) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 891817184522125344) (lf 1958059) (lf 1958059)) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 1026915282100977708) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695672361) (lf 9371981929517390020684) (lf 62125695672361) (lf 62125695672361)) (node (lf 134154915823812) (lf 738668406630514702) (lf 134154915823812) (lf 134154915823812)) (lf 8121131109)) (node (node (lf 14027202705) (lf 1035953267681312868) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1044959917515800588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 191321265094732) (lf 8560226080294565445652) (lf 191321265094732) (lf 191321265094732)) (lf 1148555359906676926)) (node (node (lf 10403094669) (lf 9371972904725949218860) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 124808529051680) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 8560226081394077073430) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569)) (node (node (lf 8486322021408760414342) (lf 8486484158687564480566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 124807723843652) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 999917870841004064) (lf 16175177901) (lf 16175177901)) (lf 3318163))) (node (node (node (lf 9597722763) (lf 963870384875814966) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 1117019159478976590) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 7010510423617259749390) (lf 122610110881943) (lf 122610110881943)) (lf 8523800663)) (node (node (lf 10182836929063844724740) (lf 1144050653720461432) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614297241) (lf 1022431474152505358) (lf 136901614297241) (lf 136901614297241)) (node (lf 139652943790294) (lf 882787994900365334) (lf 139652943790294) (lf 139652943790294)) (lf 3547567)) (node (node (lf 1812127759) (lf 8855274923874838855732) (lf 1812127759) (lf 1812127759)) (node (lf 47834057990211) (lf 1022413883576811558) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 7010555466210603302938) (lf 136904835916005) (lf 136904835916005)) (lf 3391803)) (node (node (lf 12416524455) (lf 8412634134196832010298) (lf 12416524455) (lf 12416524455)) (node (lf 936861435992506508) (lf 639588115048153100) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114734831) (lf 7969849215037097885734) (lf 17114734831) (lf 17114734831)) (lf 3309929)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9150611983537613340730) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432137) (lf 7674638245168773726220) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367650955440) (lf 118753430536252) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11611021453) (lf 1080966172666970119) (lf 11611021453) (lf 11611021453)) (node (lf 1098979476296319140) (lf 9150666044325327929434) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711885015) (lf 7674701296663068655630) (lf 16711885015) (lf 16711885015)) (lf 8120901689)) (node (node (lf 1253401) (lf 8043618180232095678508) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1022413882503069718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076771388835266596) (lf 7231952421693516349462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211543)) (node (node (lf 11476983971) (lf 9150666023434607001652) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 101161714024504) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 1044931877552914464) (lf 811083) (lf 811083)) (lf 3457357))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 8855401037858544992332) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698602707) (lf 675618015605342222) (lf 14698602707) (lf 14698602707)) (lf 2056439)) (node (node (lf 5435957263) (lf 131950321729614) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091751) (lf 1022401787203895308) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 8560289127390813863950) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 958525)) (node (node (lf 14564139161) (lf 8412679162496524402732) (lf 14564139161) (lf 14564139161)) (node (lf 12819325111) (lf 1022431474957811738) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798886) (lf 855766398747000854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326247)) (node (node (lf 8412490009117514285188) (lf 9150503894947532996662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302214723) (lf 124809065988156) (lf 5302214723) (lf 5302214723)) (node (lf 1663147) (lf 1044939574134423584) (lf 1663147) (lf 1663147)) (lf 3211609))) (node (node (node (lf 1646727) (lf 1144008872412823596) (lf 1646727) (lf 1646727)) (node (lf 11879686289) (lf 981902372551442510) (lf 11879686289) (lf 11879686289)) (node (lf 134154513055892) (lf 855761998686978062) (lf 134154513055892) (lf 134154513055892)) (lf 16712114405)) (node (node (lf 1812111379) (lf 1144039658738401380) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 78071969611790) (lf 1515577) (lf 1515577)) (node (lf 6376087639) (lf 6789095455934860443670) (lf 6376087639) (lf 6376087639)) (lf 8523817073)) (node (node (lf 1261708) (lf 9372026947921477763116) (lf 1261708) (lf 1261708)) (node (lf 8338874188302428700867) (lf 127558583386144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 8560289131788860375062) (lf 66527500755045) (lf 66527500755045)) (lf 3391797)) (node (node (lf 2751782949) (lf 8855464076158700388406) (lf 2751782949) (lf 2751782949)) (node (lf 51132458639373) (lf 1022435875957178438) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994217999302828) (lf 7674593222366639472676) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3424613))) (node (node (node (lf 10403045515) (lf 1080963975053443126) (lf 10403045515) (lf 10403045515)) (node (lf 12282388627) (lf 1144050653250650190) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 7674638246268285353998) (lf 122609976631447) (lf 122609976631447)) (lf 7986667575)) (node (node (lf 12147925139) (lf 7527082324569524437036) (lf 12147925139) (lf 12147925139)) (node (lf 16711622825) (lf 1044959917650018318) (lf 16711622825) (lf 16711622825)) (node (lf 1818840) (lf 82469546360854) (lf 1818840) (lf 1818840)) (lf 3227913)) (node (node (lf 6375563279) (lf 9150503893848021368884) (lf 6375563279) (lf 6375563279)) (node (lf 98531217821732469624815622) (lf 1022421580158320678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 999883785980313626) (lf 136904835915977) (lf 136904835915977)) (lf 3522875)) (node (node (lf 15637749925) (lf 9371864826031473524794) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027648652) (lf 639588119074684940) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584161873) (lf 1044926379995136038) (lf 7584161873) (lf 7584161873)) (lf 3441003))))) (node (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 368683) (lf 1116994970222968890) (lf 368683) (lf 368683)) (node (lf 52232104501263) (lf 7674521151578461880332) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192074449) (lf 891809489417191472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7453250302387237781643) (lf 1144014369970962486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 8855473100950141190230) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 7305739393590442262542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783975)) (node (node (lf 1237015) (lf 9371756731943835041836) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 1022413882368851988) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 843875) (lf 7674584207470803320854) (lf 843875) (lf 843875)) (lf 3244301)) (node (node (lf 10551960982613844508694) (lf 8855401024664405458996) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8486466154191170060422) (lf 124805710577702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 90163980304416) (lf 136905372803273) (lf 136905372803273)) (lf 3227973))) (node (node (node (lf 106501) (lf 3391869) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 9150666026733141884986) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174948497) (lf 675618011578810382) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 999903577189875774) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 963882479503720524) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 9150666049822886068324) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 8191237152325639897102) (lf 136903762043033) (lf 136903762043033)) (lf 136904835801273)) (node (node (lf 2214797333) (lf 7896125292435443646508) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 1022424877619511318) (lf 1564735) (lf 1564735)) (node (lf 134705812644005) (lf 8560117995003019984918) (lf 134705812644005) (lf 134705812644005)) (lf 3211553)) (node (node (lf 55528894341157) (lf 7896044233139708969014) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 1022435875017654328) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 104457765879840) (lf 1941731) (lf 1941731)) (lf 3490127))) (node (node (node (lf 1630343) (lf 819749699241558060) (lf 1630343) (lf 1630343)) (node (lf 11142328850567661961254) (lf 9371927886321861476428) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14564352197) (lf 6789095451536813932558) (lf 14564352197) (lf 14564352197)) (lf 2056403)) (node (node (lf 5436088337) (lf 1035945571099918422) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 76972458213388) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 828743699054985236) (lf 122610245001371) (lf 122610245001371)) (lf 2089087)) (node (node (lf 6107389979) (lf 8486484153190006341676) (lf 6107389979) (lf 6107389979)) (node (lf 12819308721) (lf 124806381305888) (lf 12819308721) (lf 12819308721)) (node (lf 135805324288167) (lf 8191237156723686408214) (lf 135805324288167) (lf 135805324288167)) (lf 3359023)) (node (node (lf 6912532515) (lf 1080963973643878454) (lf 6912532515) (lf 6912532515)) (node (lf 13758980235) (lf 127558583386172) (lf 13758980235) (lf 13758980235)) (node (lf 893029) (lf 972886377069330464) (lf 893029) (lf 893029)) (lf 3359067))) (node (node (node (lf 1646745) (lf 1116991671687872517) (lf 1646745) (lf 1646745)) (node (lf 1080961228892078224) (lf 1080983764853276750) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 78071499849742) (lf 52232641372183) (lf 52232641372183)) (lf 2007221)) (node (node (lf 10403111059) (lf 1117024657037197317) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 1022418280012775438) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376054863) (lf 7674539171474529533974) (lf 6376054863) (lf 6376054863)) (lf 3227907)) (node (node (lf 6375612443) (lf 9150404814656219037748) (lf 6375612443) (lf 6375612443)) (node (lf 13758931139) (lf 124805576097828) (lf 13758931139) (lf 13758931139)) (node (lf 62129454227497) (lf 882790193923620890) (lf 62129454227497) (lf 62129454227497)) (lf 3424567)) (node (node (lf 3825541157) (lf 9371981917422762115126) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 1044959922079203408) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 999889283538452516) (lf 8523735143) (lf 8523735143)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 9150548933142830039098) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 792710503452639244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856689) (lf 972878680487854136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887797121270128132100) (lf 102263641718842) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337380) (lf 9372062999808240975958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 891790796243042318) (lf 1777753) (lf 1777753)) (lf 16577781943)) (node (node (lf 84023517546404981246148614) (lf 8043600165833586163756) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 1022424877485293588) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892579) (lf 747680007689912342) (lf 1892579) (lf 1892579)) (lf 3178773)) (node (node (lf 158331889188880) (lf 9150566944242804670516) (lf 158331889188880) (lf 158331889188880)) (node (lf 4899528773) (lf 124806381404208) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 855775192826560544) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 1035940071326990412) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151171) (lf 6789077437138304417806) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 8191291226307494019142) (lf 679987) (lf 679987))) (node (node (lf 79174434898054) (lf 1117004866834595916) (lf 79174434898054) (lf 79174434898054)) (node (lf 93696104730989123407855654) (lf 9372026979807314968678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885001) (lf 8191246159524894654478) (lf 16711885001) (lf 16711885001)) (lf 9187586568371679461560)) (node (node (lf 5972959257) (lf 963864884029276204) (lf 5972959257) (lf 5972959257)) (node (lf 516155) (lf 82470016614422) (lf 516155) (lf 516155)) (node (lf 9003074085041039229092) (lf 936831191234347030) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173)) (node (node (lf 88255274414894044227608580) (lf 8855274924974350483510) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012101) (lf 107758783856700) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 6174507040) (lf 1958115) (lf 1958115)) (lf 3260753))) (node (node (node (lf 335897) (lf 981879285827190828) (lf 335897) (lf 335897)) (node (lf 11142328850567259275278) (lf 9371972922318135263308) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 14564237461) (lf 7305604285601620901902) (lf 14564237461) (lf 14564237461)) (lf 9224480056518695862450)) (node (node (lf 14026940559) (lf 1035947770123173978) (lf 14026940559) (lf 14026940559)) (node (lf 135801968320663) (lf 1022435872064864268) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020317460381850) (lf 7674638249566820237332) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1148555360443678942)) (node (node (lf 14698111115) (lf 8486529189186280128556) (lf 14698111115) (lf 14698111115)) (node (lf 12752191664) (lf 16844816416) (lf 12752191664) (lf 12752191664)) (node (lf 9076870068535266394310) (lf 8191246163922941165590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506479)) (node (node (lf 127005875298467) (lf 8855401025763917086774) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1022425980218163268) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 114355383959584) (lf 7315497005) (lf 7315497005)) (lf 3490139))) (node (node (node (lf 1006739467) (lf 837769595309211702) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 1117018059967332430) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 738668410388643854) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121147479)) (node (node (lf 14161240211) (lf 1144046255204073477) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 1130507969604599822) (lf 12416639129) (lf 12416639129)) (node (lf 17114587355) (lf 828744798566613014) (lf 17114587355) (lf 17114587355)) (lf 3449251)) (node (node (lf 4228128783) (lf 7896044232040197341236) (lf 4228128783) (lf 4228128783)) (node (lf 8412634141899923931268) (lf 1022435873675477028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 999883785980084250) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227961)) (node (node (lf 7046897705) (lf 918836583800078394) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 1044959923018727518) (lf 130306155323533) (lf 130306155323533)) (node (lf 1040495) (lf 972868784883204134) (lf 1040495) (lf 1040495)) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 9150566947541339553850) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553901283135817486237712) (lf 999876089398689804) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587504) (lf 999903577189630012) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11610988683) (lf 1035930177802911802) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 8855473103149164445786) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549304248486395928) (lf 999877188910546958) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 8121147481)) (node (node (lf 7896026202252887867526) (lf 9371765739143089799212) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998078618) (lf 124804636344342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139018789) (lf 792716003963699222) (lf 57731139018789) (lf 57731139018789)) (lf 3293461)) (node (node (lf 11208532131) (lf 9371972909123995729972) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1022435874480783408) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 936845484885409824) (lf 893003) (lf 893003)) (lf 3293511))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 8043744298613848326220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794259) (lf 7305586271203111387150) (lf 1794259) (lf 1794259)) (node (lf 2007267) (lf 1044949469739319376) (lf 2007267) (lf 2007267))) (node (node (lf 1140973581) (lf 117656804573262) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091763) (lf 1022395190134030348) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 8191327224318187470862) (lf 1794139) (lf 1794139)) (lf 2056411)) (node (node (lf 14563877015) (lf 1116987273641574444) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 1022413882771505178) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 1044917583901851670) (lf 1892455) (lf 1892455)) (lf 3211559)) (node (node (lf 99517413531813) (lf 7896125297933001785398) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 114355853721660) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 936853181466918944) (lf 1859787) (lf 1859787)) (lf 3473751))) (node (node (node (lf 1187975) (lf 1035922481355735084) (lf 1187975) (lf 1187975)) (node (lf 11216124826914660876304) (lf 9150666036628746534988) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118761350267028) (lf 792711602964267022) (lf 118761350267028) (lf 118761350267028)) (lf 958565)) (node (node (lf 936845489248256140) (lf 1080989263955099748) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076626847213796245654) (lf 1022398488803180558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1044916484390486036) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 10335977612) (lf 9150620983040286703660) (lf 10335977612) (lf 10335977612)) (node (lf 13624713411) (lf 124809065988128) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 972859989058846742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244337)) (node (node (lf 1035927981128999046) (lf 8855419040162426601526) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132727140421) (lf 1022439174357893188) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 122052099670048) (lf 15906676941) (lf 15906676941)) (lf 3514795))) (node (node (node (lf 10403029131) (lf 981884783385329718) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 1144040757645852750) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 747675609643401230) (lf 135804250415303) (lf 135804250415303)) (lf 8523800631)) (node (node (lf 1243022086067363844) (lf 1144050653854679160) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12416622761) (lf 1022435872199081998) (lf 12416622761) (lf 12416622761)) (node (lf 14967054545) (lf 891795194289324054) (lf 14967054545) (lf 14967054545)) (lf 3383707)) (node (node (lf 4228079639) (lf 9150422829054728552500) (lf 4228079639) (lf 4228079639)) (node (lf 56630687948871) (lf 1022418281623388198) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 828746997858500634) (lf 136905372803303) (lf 136905372803303)) (lf 3440955)) (node (node (lf 15637749927) (lf 8486421110491804434490) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 6493893502061884063756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 855775194840023078) (lf 17114718439) (lf 17114718439)) (lf 3342697)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 9371972912422530613306) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948557) (lf 8560172032700990390284) (lf 16174948557) (lf 16174948557)) (node (lf 1085497268139327664) (lf 1044953867785797692) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13758505101) (lf 1080966174210916410) (lf 13758505101) (lf 13758505101)) (node (lf 1098979476296319124) (lf 9372026973210245202010) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564384921) (lf 855762000700489742) (lf 14564384921) (lf 14564384921)) (lf 66527500640313)) (node (node (lf 1677910037) (lf 8412553061706957799468) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 828744801452490774) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081112293) (lf 7305739397988488773654) (lf 134706081112293) (lf 134706081112293)) (lf 3408159)) (node (node (lf 12013854883) (lf 9372026952319524274228) (lf 12013854883) (lf 12013854883)) (node (lf 7047094345) (lf 124806918275128) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 101159096746016) (lf 811051) (lf 811051)) (lf 3490125))) (node (node (node (lf 581639) (lf 3244417) (lf 581639) (lf 581639)) (node (lf 3288653839) (lf 9150548943038434689100) (lf 3288653839) (lf 3288653839)) (node (lf 14430134467) (lf 8191029986742780477454) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 2214731789) (lf 131950455947342) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 124803965255692) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 675621310113693716) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 893021)) (node (node (lf 972878684850667668) (lf 8855401020266358947884) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325179) (lf 1022435873004388378) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 8191210135125922136086) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375405)) (node (node (lf 8412526037914533249156) (lf 9371864823832450269238) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 6644531260) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 891820483057057824) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3227993))) (node (node (node (lf 1253521) (lf 819754097288069172) (lf 1253521) (lf 1253521)) (node (lf 16174686381) (lf 1035945568885194830) (lf 16174686381) (lf 16174686381)) (node (lf 134154915709076) (lf 882783596853854222) (lf 134154915709076) (lf 134154915709076)) (lf 2040053)) (node (node (lf 10134659219) (lf 1080990363466727526) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 124804099473422) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451407) (lf 693636810013884438) (lf 69825364451407) (lf 69825364451407)) (lf 991345)) (node (node (lf 1212556) (lf 9372062976718496792620) (lf 1212556) (lf 1212556)) (node (lf 1613893) (lf 1022408385884373028) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 792718200034033690) (lf 66528037642343) (lf 66528037642343)) (lf 3424565)) (node (node (lf 3288670247) (lf 9150611981338590085174) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 124807858061382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 7010555471708161441828) (lf 1957999) (lf 1957999)) (lf 3457381))) (node (node (node (lf 11476787339) (lf 1080963973643681799) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 8855419057754612645974) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 792711605917188110) (lf 122609976533143) (lf 122609976533143)) (lf 17114800375)) (node (node (lf 12147957909) (lf 810742496161595436) (lf 12147957909) (lf 12147957909)) (node (lf 16711622809) (lf 1022399588717477908) (lf 16711622809) (lf 16711622809)) (node (lf 1818832) (lf 999881586956828694) (lf 1818832) (lf 1818832)) (lf 3260681)) (node (node (lf 4228046863) (lf 9371864822732938641460) (lf 4228046863) (lf 4228046863)) (node (lf 127008023060679) (lf 1022424878693253158) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 7969885237237047148570) (lf 136904835915945) (lf 136904835915945)) (lf 3350935)) (node (node (lf 12416589993) (lf 963872580610670650) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139599) (lf 8190993956846249820172) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584161841) (lf 7010591507102250238000) (lf 7584161841) (lf 7584161841)) (lf 3457387))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 1144016568389845050) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 675616916093714444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 972874282710007856) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155085) (lf 918836583665713157) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 9150621006130030886998) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 828740402936217614) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783959)) (node (node (lf 3691192343) (lf 6863008545114027376684) (lf 3691192343) (lf 3691192343)) (node (lf 11584834534455803985946) (lf 1022418280415428628) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 811075) (lf 6789149499130388987926) (lf 811075) (lf 811075)) (lf 3260685)) (node (node (lf 10551960982613844508686) (lf 9150548929844295155764) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1035945575462789254) (lf 1044959919260631078) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803241) (lf 936838887815544864) (lf 136905372803241) (lf 136905372803241)) (lf 3260741))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 9372026955618059157562) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823225868432) (lf 6051207674188580175886) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974899) (lf 7674737355146901635140) (lf 974899) (lf 974899))) (node (node (lf 5301723147) (lf 981896878013235276) (lf 5301723147) (lf 5301723147)) (node (lf 31339772698647) (lf 9372026978707803340900) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777865) (lf 8560172033800502018062) (lf 1777865) (lf 1777865)) (lf 1121531563521933528)) (node (node (lf 3825410069) (lf 8043699245025388494892) (lf 3825410069) (lf 3825410069)) (node (lf 4228341815) (lf 1022425977131155478) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 855766396733718550) (lf 128108474179749) (lf 128108474179749)) (lf 3244321)) (node (node (lf 88253503491431971867082756) (lf 8043618185729653817398) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 124806918537272) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 108856349261856) (lf 2056429) (lf 2056429)) (lf 3539279))) (node (node (node (lf 204817) (lf 918828891043889196) (lf 204817) (lf 204817)) (node (lf 11142328842870677880846) (lf 8486529206778466173004) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 14564352149) (lf 693632411967373326) (lf 14564352149) (lf 14564352149)) (lf 1859795)) (node (node (lf 5436219409) (lf 1080981567373705302) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 1022424876948422668) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 81367887249428) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 14093884494345342271550)) (node (node (lf 12550627475) (lf 8855419034664868462636) (lf 12550627475) (lf 12550627475)) (node (lf 12752191664) (lf 124806918242336) (lf 12752191664) (lf 12752191664)) (node (lf 128108608413863) (lf 8560172038198548529174) (lf 128108608413863) (lf 128108608413863)) (lf 3408175)) (node (node (lf 6912663591) (lf 1116992771199713334) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 1022424880303865918) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 108857825738784) (lf 7315693613) (lf 7315693613)) (lf 3391835))) (node (node (node (lf 1646761) (lf 1116991672560844852) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 1117012562409111630) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 999877188910317582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023543)) (node (node (lf 12013723795) (lf 1117024657909678192) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 78071969841166) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 693636812161368086) (lf 8523604055) (lf 8523604055)) (lf 3260675)) (node (node (lf 2214780943) (lf 9371765743541136310324) (lf 2214780943) (lf 2214780943)) (node (lf 15369543875) (lf 1022424878559035428) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738633) (lf 891797393312579610) (lf 66527500738633) (lf 66527500738633)) (lf 3473719)) (node (node (lf 7046766629) (lf 9150666024534118629430) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 1044959922616074328) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 1044925280483246116) (lf 7449927759) (lf 7449927759)) (lf 3424615)))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9371909862027747311674) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 76969840738316) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 1044936275599523896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887797121270329483268) (lf 963872583899070522) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025198314593337364) (lf 8855464095949909688410) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549287205854838808) (lf 936826793187835918) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 16577650871)) (node (node (lf 118207768879251) (lf 8412535047308448284716) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276699) (lf 1022425976996937748) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 8191102048734865047574) (lf 1859779) (lf 1859779)) (lf 3195157)) (node (node (lf 1335331) (lf 9371927873127721943092) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 1022424879364341808) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 1044926379994693664) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 130304007577741) (lf 1080976068271784012) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 675618013457858574) (lf 5839151123) (lf 5839151123)) (node (lf 13651122103079349665842) (lf 8191327255104513048646) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9664848006) (lf 1144026463994478597) (lf 9664848006) (lf 9664848006)) (node (lf 93696104730989123407855638) (lf 9372063008604333998182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711884953) (lf 8560181040999756775438) (lf 16711884953) (lf 16711884953)) (lf 1121531562716496056)) (node (node (lf 5973155865) (lf 981879282807193644) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 124804636835862) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 972859988790181910) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260709)) (node (node (lf 99517413499043) (lf 9150422830154240180278) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 124807723647036) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 122052099407904) (lf 2056431) (lf 2056431)) (lf 3342673))) (node (node (node (lf 598041) (lf 1026915279751708677) (lf 598041) (lf 598041)) (node (lf 1450033) (lf 8855473095452583051340) (lf 1450033) (lf 1450033)) (node (lf 16443449493) (lf 7674539167076483022862) (lf 16443449493) (lf 16443449493)) (lf 2007157)) (node (node (lf 11879456909) (lf 1080983766396960858) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 124803965747212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 8560081965106489327636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1148555360443678910)) (node (node (lf 14698373275) (lf 8855464070661142249516) (lf 14698373275) (lf 14698373275)) (node (lf 1507504) (lf 124807723647008) (lf 1507504) (lf 1507504)) (node (lf 9076870068535266394278) (lf 936831192039817238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522863)) (node (node (lf 819747502366670982) (lf 9150548930943806783542) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 51132458688581) (lf 1022431477776384068) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 1044949469739221024) (lf 16175177957) (lf 16175177957)) (lf 3539291))) (node (node (node (lf 1812045835) (lf 918834388602028086) (lf 1812045835) (lf 1812045835)) (node (lf 12282405043) (lf 1144039658134208590) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 6789149494732342476814) (lf 119311441748119) (lf 119311441748119)) (lf 8121147447)) (node (node (lf 1220629) (lf 1144046255204073479) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1022424877082640398) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 82467398877206) (lf 17114587351) (lf 17114587351)) (lf 3482023)) (node (node (lf 6375612431) (lf 8043618184630142189620) (lf 6375612431) (lf 6375612431)) (node (lf 1630279) (lf 124805576359972) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 1044919782924877850) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309881)) (node (node (lf 11342766245) (lf 7896125300132025040954) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 5534662810227242549260) (lf 130305886822541) (lf 130305886822541)) (node (lf 909391) (lf 7305766428382346068006) (lf 909391) (lf 909391)) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9371927876426256826426) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 1044912086343483404) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8892402629997261095088) (lf 1044942872669356092) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13758472331) (lf 1035930177937129530) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 9150621008329054142554) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777879) (lf 1044913185855340558) (lf 1777879) (lf 1777879)) (lf 8121032793)) (node (node (lf 963870386017198214) (lf 837764093925867564) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1126004372998013082) (lf 1022407285433204758) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076773038304280644) (lf 8191147084731138834454) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326229)) (node (node (lf 11476967587) (lf 9150620987438333214772) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 124806381666352) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 96763197653024) (lf 909387) (lf 909387)) (lf 3342663))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 1062946280693907596) (lf 8412679180088710447180) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728707) (lf 7674521152677973508110) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 1044953867785830488) (lf 2007251) (lf 2007251))) (node (node (lf 2214731791) (lf 119855827861582) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957927) (lf 1022398488668962828) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 999877188910809102) (lf 51133398278171) (lf 51133398278171)) (lf 2056379)) (node (node (lf 12416393365) (lf 1144008871808450604) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 84669039607834) (lf 8523341879) (lf 8523341879)) (node (lf 57731273252903) (lf 7305766419586253045782) (lf 57731273252903) (lf 57731273252903)) (lf 3227943)) (node (node (lf 125906229502117) (lf 8412634131997808754742) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 124808529051708) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 104459779162144) (lf 1859755) (lf 1859755)) (lf 3490135))) (node (node (node (lf 1253511) (lf 1116987274648551468) (lf 1253511) (lf 1253511)) (node (lf 11879686313) (lf 9372026965513663807564) (lf 11879686313) (lf 11879686313)) (node (lf 134154915823764) (lf 828740400520101902) (lf 134154915823764) (lf 134154915823764)) (lf 958517)) (node (node (lf 1204243) (lf 1117018060974129252) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 675618016075104270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 693636808134836246) (lf 52232909938767) (lf 52232909938767)) (lf 1040505)) (node (node (lf 10335977612) (lf 9371981911925203976236) (lf 10335977612) (lf 10335977612)) (node (lf 13624729795) (lf 15234465824) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 8191327228716233981974) (lf 1908841) (lf 1908841)) (lf 3260721)) (node (node (lf 1035927981061849222) (lf 9150566945342316298294) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1044959921273897028) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 127550328897568) (lf 15906676909) (lf 15906676909)) (lf 3375461))) (node (node (node (lf 11476770955) (lf 1035927978913873974) (lf 11476770955) (lf 11476770955)) (node (lf 12550856883) (lf 1117024657037197390) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 792711603769704462) (lf 119311441649815) (lf 119311441649815)) (lf 7986798679)) (node (node (lf 12147925139) (lf 6715425585324827770924) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 124804099964942) (lf 12416622745) (lf 12416622745)) (node (lf 14899937488) (lf 936831191234117654) (lf 14899937488) (lf 14899937488)) (lf 3178761)) (node (node (lf 6375563287) (lf 9371783757939645825076) (lf 6375563287) (lf 6375563287)) (node (lf 98530627489893313900199942) (lf 91266109374502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 855768595756974106) (lf 132506789404873) (lf 132506789404873)) (lf 3473723)) (node (node (lf 11879653541) (lf 8855355991966666555450) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697804) (lf 639588116927201292) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654084813030) (lf 8191210143922015158310) (lf 139654084813030) (lf 139654084813030)) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 8855473085556978401338) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432081) (lf 972854491500707852) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 8191246185913173721150) (lf 958563) (lf 958563))) (node (node (lf 112711552868493) (lf 1116994971229945914) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002839869819446395028) (lf 9372063002007264231514) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 8191210130727875624974) (lf 14564384969) (lf 14564384969)) (lf 113643491687329514818043960)) (node (node (lf 2214797335) (lf 8486340038001930223660) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 82470016352278) (lf 4094124085) (lf 4094124085)) (node (lf 130307766132933) (lf 7674674279463350894614) (lf 130307766132933) (lf 130307766132933)) (lf 3490079)) (node (node (lf 12013887651) (lf 9372062981116543303732) (lf 12013887651) (lf 12013887651)) (node (lf 7047159881) (lf 1022424879901212728) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 891813885987192864) (lf 614443) (lf 614443)) (lf 3408207))) (node (node (node (lf 1171591) (lf 3342721) (lf 1171591) (lf 1171591)) (node (lf 4228210727) (lf 9371909871923351961676) (lf 4228210727) (lf 4228210727)) (node (lf 14430134419) (lf 8559964868217642598414) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 3288473613) (lf 136348502523982) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 1022407284762116108) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765561280206010400794) (lf 6789077440436839301140) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 892989)) (node (node (lf 1269787) (lf 9150548925446248644652) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 1044959918455324698) (lf 17114325175) (lf 17114325175)) (node (lf 131407277777095) (lf 8560145016600784257046) (lf 131407277777095) (lf 131407277777095)) (lf 3440941)) (node (node (lf 8412526040113556504708) (lf 963870381587415094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 15234465852) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 936856480001851424) (lf 1941613) (lf 1941613)) (lf 3277145))) (node (node (node (lf 1384593) (lf 98965106835508) (lf 1384593) (lf 1384593)) (node (lf 132503030833297) (lf 1080981565829988430) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 891790796242812942) (lf 1761367) (lf 1761367)) (lf 16712114357)) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 1022407284896333838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087631) (lf 7010456384819777716246) (lf 6376087631) (lf 6376087631)) (lf 211114689233008)) (node (node (lf 2214813719) (lf 6863008549512073887796) (lf 2214813719) (lf 2214813719)) (node (lf 11953832472922519257092) (lf 1022413883442593828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243913) (lf 828746997589868570) (lf 62129454243913) (lf 62129454243913)) (lf 3473717)) (node (node (lf 3825541159) (lf 9371972910223507357750) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 1044959921408114758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 936838887815741476) (lf 7584211047) (lf 7584211047)) (lf 3506533))) (node (node (node (lf 13624270987) (lf 1080963975187660854) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 9150566962934502342742) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 8191147080333092323342) (lf 135804653068439) (lf 135804653068439)) (lf 16712130791)) (node (node (lf 1253525) (lf 7896017206044386557996) (lf 1253525) (lf 1253525)) (node (lf 9150418326558640242840) (lf 1022401787740766228) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14899937488) (lf 1044917583901622294) (lf 14899937488) (lf 14899937488)) (lf 3293449)) (node (node (lf 6375530511) (lf 1080962874132250676) (lf 6375530511) (lf 6375530511)) (node (lf 127008023044291) (lf 1022425978204897318) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 8191246166121964421146) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 15637815465) (lf 981886979388588090) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 675616912067182604) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 936845484885508144) (lf 62129454063665) (lf 62129454063665)) (lf 3506539))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 483371) (lf 8486466146488078221370) (lf 483371) (lf 483371)) (node (lf 100949364644900102929465358) (lf 8191029985643268849676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 999895880608481328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887652990688889487364) (lf 918836583665713159) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638464533) (lf 9150666042126304673878) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 8191183109130111352846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783927)) (node (node (lf 5838675991) (lf 819749695416352812) (lf 5838675991) (lf 5838675991)) (node (lf 11584825526706189451290) (lf 81370504724500) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 811043) (lf 747680005542428694) (lf 811043) (lf 811043)) (lf 3293453)) (node (node (lf 10551960982613844475918) (lf 9371909858729212428340) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1035945575395639430) (lf 1022418282294476848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063176) (lf 828753594659684384) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 9372062984415078187066) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 6124994650483552600078) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8560181070686570725444) (lf 811091) (lf 811091))) (node (node (lf 647183) (lf 1026932874287022156) (lf 647183) (lf 647183)) (node (lf 30239992635415) (lf 9372063007504822370404) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040025) (lf 7969885230639977381902) (lf 2040025) (lf 2040025)) (lf 1121531563521933496)) (node (node (lf 5972893717) (lf 9150503889449974857772) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 1022431474689376278) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 882787994900594710) (lf 130307497435301) (lf 130307497435301)) (lf 3277089)) (node (node (lf 88255274378863047984037892) (lf 8412553067204515938358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 1044959920468590648) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 114354578489376) (lf 1941707) (lf 1941707)) (lf 3211601))) (node (node (node (lf 335889) (lf 94567060324396) (lf 335889) (lf 335889)) (node (lf 11142328850567661961230) (lf 8855464088253328293964) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14161584277) (lf 7010456380421731205134) (lf 14161584277) (lf 14161584277)) (lf 1859763)) (node (node (lf 9731956877) (lf 1117010364392734806) (lf 9731956877) (lf 9731956877)) (node (lf 105015642742935) (lf 1022425976460066828) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868826) (lf 738671706776043540) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 140204310257855)) (node (node (lf 14698111123) (lf 9150566939844758159404) (lf 14698111123) (lf 14698111123)) (node (lf 1556664) (lf 6644269088) (lf 1556664) (lf 1556664)) (node (lf 135805726941351) (lf 7969885235038023893014) (lf 135805726941351) (lf 135805726941351)) (lf 3440943)) (node (node (lf 88859811120682653817520134) (lf 8043744286519220420662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 1022435875420307518) (lf 14698504331) (lf 14698504331)) (node (lf 893005) (lf 999907975236206624) (lf 893005) (lf 893005)) (lf 3440987))) (node (node (node (lf 7379454317793767374980) (lf 1116991672695062580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 1144034160575987790) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1044913185855111182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523817079)) (node (node (lf 14161207443) (lf 1117024657037197319) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 124804099702798) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523604047) (lf 738672804677025814) (lf 8523604047) (lf 8523604047)) (lf 3326211)) (node (node (lf 4228128791) (lf 7527109350565335220276) (lf 4228128791) (lf 4228128791)) (node (lf 125907840344261) (lf 1022425978070679588) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738601) (lf 936833390257373210) (lf 66527500738601) (lf 66527500738601)) (lf 3522871)) (node (node (lf 3825606697) (lf 9372026953419035902006) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323589) (lf 124809468690524) (lf 130306155323589) (lf 130306155323589)) (node (lf 909415) (lf 972867685640241188) (lf 909415) (lf 909415)) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 8486484160886587736122) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 936825693675978764) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789224625) (lf 7969885253729721565240) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940491) (lf 981886982408585274) (lf 9731940491) (lf 9731940491)) (node (lf 93091568025196665124454420) (lf 9150612001129799385178) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900403601495359512) (lf 972855590743670798) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 9372063017957162926262)) (node (node (lf 819738705199775878) (lf 8855256905078282829868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 1022431474555158548) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 792716001816215574) (lf 1859747) (lf 1859747)) (lf 3227925)) (node (node (lf 2617548835) (lf 8486529193584326639668) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 1022425978875985968) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 96761050169376) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227975))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 1117004865827618892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 7010438366023221690382) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 8560262136579375169606) (lf 2023669) (lf 2023669))) (node (node (lf 9597698182) (lf 1144026463994478599) (lf 9597698182) (lf 9597698182)) (node (lf 93696104730989123407757334) (lf 9372063014101892137072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 936826793993306126) (lf 16711885001) (lf 16711885001)) (lf 1121530463204868280)) (node (node (lf 10268893333) (lf 1026915279751987244) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 1044959918186889238) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 82469546590230) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861)) (node (node (lf 125905692565667) (lf 9371783759039157452854) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 108858295500860) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 127550328635424) (lf 1958091) (lf 1958091)) (lf 3408215))) (node (node (node (lf 598057) (lf 1026915279751708679) (lf 598057) (lf 598057)) (node (lf 7583703085) (lf 9150621000632472748108) (lf 7583703085) (lf 7583703085)) (node (lf 16443285653) (lf 693632414114856974) (lf 16443285653) (lf 16443285653)) (lf 991349)) (node (node (lf 14026940557) (lf 1144034161180262490) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1022439170599796748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 1044916484390223892) (lf 6241869901) (lf 6241869901)) (lf 1148555360443547838)) (node (node (lf 981886983751221386) (lf 9150611975841031946284) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 124807857881120) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 8191291199919214952470) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178801)) (node (node (lf 1035920284480454790) (lf 8412697182392592056374) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 1022435875822960708) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 118753430536224) (lf 16175177933) (lf 16175177933)) (lf 3244381))) (node (node (node (lf 1812062219) (lf 100064618463286) (lf 1812062219) (lf 1812062219)) (node (lf 12550840499) (lf 1080990361923141710) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 747675607495917582) (lf 122610110881991) (lf 122610110881991)) (lf 8523800679)) (node (node (lf 1243006692703223812) (lf 1144046255808168048) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614297257) (lf 1022425976594284558) (lf 136901614297257) (lf 136901614297257)) (node (lf 140202699612375) (lf 855766396733489174) (lf 140202699612375) (lf 140202699612375)) (lf 3514795)) (node (node (lf 6375858209) (lf 8486340042399976734772) (lf 6375858209) (lf 6375858209)) (node (lf 47834058006599) (lf 1044959919126413348) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404901) (lf 6789149501329412243482) (lf 132506789404901) (lf 132506789404901)) (lf 3359035)) (node (node (lf 11879653543) (lf 8043699252721969889338) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027697860) (lf 5682236762817187397644) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194343) (lf 7674701309857208188966) (lf 16175194343) (lf 16175194343)) (lf 3260777)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 8486529196882861523002) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226405969936) (lf 7231862344203410636812) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919390896) (lf 1044949469739221052) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 112711552835723) (lf 1080966172666970117) (lf 112711552835723) (lf 112711552835723)) (node (lf 828761849185206420) (lf 9371981937213971415130) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384969) (lf 7305766415188206534670) (lf 14564384969) (lf 14564384969)) (lf 8121032761)) (node (node (lf 963870385950048390) (lf 7896044227642150830124) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126002723126591642) (lf 1022408384944848918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076773038304280612) (lf 828744798835245078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391)) (node (node (lf 12013838499) (lf 9371981916323250487348) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 1044959919931719728) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 999895880608120864) (lf 909355) (lf 909355)) (lf 3375437))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 8486466156383682871372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 7969669057857863204878) (lf 1728659) (lf 1728659)) (lf 2007219)) (node (node (lf 3288473615) (lf 126452897726542) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 1022399588180606988) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625001034) (lf 1044913185855602702) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 958557)) (node (node (lf 14563877013) (lf 8043744281021662281772) (lf 14563877013) (lf 14563877013)) (node (lf 1040447) (lf 1022424877887946778) (lf 1040447) (lf 1040447)) (node (lf 108203214782563847118798918) (lf 7674701301061115166742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 6641602578041397330052) (lf 8855355989767643299894) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 118753900298300) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 999903577189629984) (lf 2056395) (lf 2056395)) (lf 3178841))) (node (node (node (lf 1384583) (lf 1144008872278605868) (lf 1384583) (lf 1384583)) (node (lf 132503030833321) (lf 9372062994310682837068) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098997070428668052) (lf 78069352366094) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 7852564533)) (node (node (lf 1543675923) (lf 1144039658604183652) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1022399588314824718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 6493947550754970746902) (lf 69825364451415) (lf 69825364451415)) (lf 1040497)) (node (node (lf 1261716) (lf 9150666019036560490540) (lf 1261716) (lf 1261716)) (node (lf 14161600707) (lf 124809468690464) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 999881586957320214) (lf 62129454243941) (lf 62129454243941)) (lf 3309873)) (node (node (lf 1384489) (lf 8486529194683838267446) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 1022431477910601798) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 1044957166320730144) (lf 15906480301) (lf 15906480301)) (lf 3391845))) (node (node (node (lf 13624254603) (lf 1080963973643681797) (lf 13624254603) (lf 13624254603)) (node (lf 12282388643) (lf 1144046255204073550) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 7010555459613533536270) (lf 135804250415255) (lf 135804250415255)) (lf 7986798647)) (node (node (lf 1220755) (lf 6862999537914772619308) (lf 1220755) (lf 1220755)) (node (lf 16711622837) (lf 1022439170734014478) (lf 16711622837) (lf 16711622837)) (node (lf 14899937488) (lf 972859988789952534) (lf 14899937488) (lf 14899937488)) (lf 3211529)) (node (node (lf 4228079631) (lf 7896125296833490157620) (lf 4228079631) (lf 4228079631)) (node (lf 98531217785703672605851654) (lf 124805710315558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 972862187813437466) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)) (node (node (lf 12416524453) (lf 9150503897146556252218) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 7674485122781442850828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 7674737338654227218470) (lf 1974385) (lf 1974385)) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 9150620990736868098106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178579089) (lf 666610816350584846) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 8191291221909447508030) (lf 958547) (lf 958547))) (node (node (lf 13758734477) (lf 1144016568994218042) (lf 13758734477) (lf 13758734477)) (node (lf 1098977826827436180) (lf 9150621013826612281444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885015) (lf 8560145012202737745934) (lf 16711885015) (lf 16711885015)) (lf 136905775456441)) (node (node (lf 3825410071) (lf 9150422824656682041388) (lf 3825410071) (lf 3825410071)) (node (lf 4094124077) (lf 124804636573718) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132901) (lf 7969822184643240591382) (lf 130307766132901) (lf 130307766132901)) (lf 3522847)) (node (node (lf 8338730055520019054755) (lf 7527109351664846848054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 1022425979412856888) (lf 13490512069) (lf 13490512069)) (node (lf 13355938164704931299370) (lf 101161244229664) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3440975))) (node (node (node (lf 1237127) (lf 139647037456389) (lf 1237127) (lf 1237127)) (node (lf 4228177935) (lf 8855419052257054507084) (lf 4228177935) (lf 4228177935)) (node (lf 14698569923) (lf 693632410088325134) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 5435957261) (lf 139647037456462) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1022413881831981068) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 675621311992741908) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 761917)) (node (node (lf 6107127827) (lf 9371909854331165917228) (lf 6107127827) (lf 6107127827)) (node (lf 140200551866551) (lf 124805575901216) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777063) (lf 7305793441184017317910) (lf 131407277777063) (lf 131407277777063)) (lf 3457325)) (node (node (lf 8412526040113757855876) (lf 981884780365332534) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758980291) (lf 122052435230780) (lf 13758980291) (lf 13758980291)) (node (lf 925805) (lf 999906875724562464) (lf 925805) (lf 925805)) (lf 3293529))) (node (node (node (lf 1646737) (lf 1035926879402246196) (lf 1646737) (lf 1646737)) (node (lf 16174686377) (lf 1117010363385823310) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587159) (lf 936826793187606542) (lf 48934106587159) (lf 48934106587159)) (lf 2007269)) (node (node (lf 12013707411) (lf 1144040758115811430) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750364200) (lf 1022408384407977998) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8523604059) (lf 7231817313704694988822) (lf 8523604059) (lf 8523604059)) (lf 3162371)) (node (node (lf 2214813711) (lf 8412535051706494795828) (lf 2214813711) (lf 2214813711)) (node (lf 97926681079912863791333380) (lf 1022418281489170468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 84666422132762) (lf 66528037642341) (lf 66528037642341)) (lf 3522869)) (node (node (lf 7046766631) (lf 8855473083357955145782) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 1022435876628267088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 972867685371576356) (lf 7584211023) (lf 7584211023)) (lf 3539301))) (node (node (node (lf 11476885643) (lf 1116992772206690358) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 9150611998930776129622) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 8560081961807954444302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130775)) (node (node (lf 12147957909) (lf 8043591158634331406380) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 1022407285298987028) (lf 1531963) (lf 1531963)) (node (lf 1769680) (lf 6789140491931134230550) (lf 1769680) (lf 1769680)) (lf 3326217)) (node (node (lf 6375858199) (lf 1116991671688085556) (lf 6375858199) (lf 6375858199)) (node (lf 963880284776317062) (lf 1022431475763118118) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789388457) (lf 8560289133987883630618) (lf 132506789388457) (lf 132506789388457)) (lf 3178821)) (node (node (lf 15637881001) (lf 1035930175722340410) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 6789077436038792790028) (lf 44535523106831) (lf 44535523106831)) (node (lf 7583965233) (lf 1044931877553012784) (lf 7583965233) (lf 7583965233)) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p27389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec477784f909163bc4779c49513093bc621484669ddf040c08489851dab125476a4ee99dd23bac4c24eed892a1202775c49509f13ba6755899d064617ac3a6898b0cca1b1441986eb0f6210a419c89630212119c24584f89d9b1ad47664ee78b9e1842772c63f06213b8e12d83489dc31fec2cf4edd8be21b2a3a6c14d0d6a1d341e384c88e9b1ad443388650e9a3b7418b4edf86e632aa767c33b1d9e267276ec6b50b72083c71c474d8d6a192413d827d0e9a133276dc6b5029a132426385b90c920c6276cc0a71925208e37488229daf0da41f74ed58862120a768c5d71da13b4e1058ed1813e08d23e1c82f0f853b3e755833912c617ac7354ecd86761b4274bc5f10da1162619186b506620cdc4b1899d04ea3a5c2c44ecb81c6045a6fac1c51be93b2621a843700413aae755898509c625fa755ceb5133a134c35a868506761b3a243c14d13151206243863d09013a7e17e834c8a77140c29d4e9d8d0a1b2a74cc1f303da14aa730c50b0a1e073a6fdc2eb068d376e25b86270b3d1fd637987f50b3d37062cf82430fee20943a246ef8dde1f2a431c09f046d1e6641287c48ee30f1c3a6c3c500411cae1e183bf00411b8673087c48a93155c29c452d9d8620ca122c50d0a1e00820e4c8050f3106462d685b1032226740e48323048a25cc1998e9f12c509160e48191065a26720e4c5a10b5609140f981ed03de16c40e485c90b7e170c2e38901133226444bc82330a5a0fa430d41c9848a06444ce81c903e607bc2ed85b10b42070436b89990bde186c4bf8995083625e41da8549040637022a4c5030b3e1fdc37487450fc620c4125853b08061b120c8c24503da07cc0f881ef03ae176c2d885ad0b42070443385f10be625fc4cc89950b7e06444b181d503360b7c2a48973067614fa2a4c677040e09ac0d58301063e3aaa0d5c5030ee21dd437486ed0e8a1f8c3fd824b035614ea16fc323064a3a620c8c19106563b244b94191854617cc4ca85f11332176c431833d1d3a3b244b98549032106ae200859e832338046fd8ddb0486155c16f87450ed21ba437087710e5606ac0d4831f03220c02378c6f10e9907263378673132a07244b14ec984ea3a5a763c5391d8b1d1c761c8190fc937066e089009d83081c1214ea78406093c1214e938b621684118453f8b6216b418842458a7e262c75381930382219c749899d0be609140e94e459c8a167a122c5f3132a140c4bf83bb0be226642ed8e9d0a92091437487f70b7e167a122c745014e091275fc3730a753af63f388050f653a8626e897e9d2714fc4c584df1d2625fa74ec2071d3a3a822a4c5b10b421522749cea70336070443386d7133217bc4ca81d30cde3a4a75dc6c51d22090a75cc59f0f923abe40287fa9d27176c74b8973014e3a4a74bc5b10b5a0ce4188474984b608c22a4c24d049e3aaa2a3c0a7080d14fe753801b002e176c0e088670e92265429f85490a8e17bc2f981cb133225fc4ce8963066e19cc75784d309d226140578117014e042461e85fb1d2d3ade13583009d5f3abc27089850872125423f4eaf92c619cc19b85db0d8a20dc377871d0866258c2d785ad099a04f47578985014e04240c44eb3840e09ac1844eaf90ce11fc2448ead8266043a3a4cea70a661d2433286770cde19d44b1899d130a13bc2d684391d5e13bc2d68439003e219c1c083a31d5a120a3a4c7491d6626642f8899d1d6b139c4bf4eb38a661d2426985ad10ce1b5c4ce81d30d0e0cf436747498e92266429985ad10ce1b5c4ce81d30d0e0cf427586ce9d631b5c4ce4eaf89123ab616386ce8e93140c2ed85a1038217c44ce897f066e1b1441988350dd61bb43f287490f4214e42aa80a71d2e092c126859d080e103430d4eab84622402754c4b707ba1f0c41787969d4f219c0e785f3133a17bc752c6d713313a8e05780ad00f203246c88d1102ba35c2750c5b10b5a081c4b98e9f84ea0c4274ec33912e53a6e3e1882f10413a6618889729d2f1b1474882489d2b20143a44e93840e0cb412586c51d231d2440288349d1f02bc056801500b604420e6c04103991bee40086fa9d1b0d441c042a1805e07b40c981ba852f0a5c31b82a09d1701040f781cc81c310e426340df81c2037c3254e8984da0b42743c02d026a019a742c1f90b193a0e331829a9d03010c7404dc183de07b41184dbb9b7637241c58dc09b770e441cb8dba9d030d541bf4e7f9c6e0e141cf83a107dd39f602081f100cd39ee0f382dc998b05446624e79898616ea3a8c81f0ea139de02183a500cd37362fd85ff1b9939d628586b10d06192a739c81f0e5539c602081ef03a51e2e40e878a9cdf1064033461f861206243b888250e35164e3b787770de61bbc41087cb097212ec30f85930d81061619580a7030939b617c82fb00cd39ae33983350d8939a61d780669ccf202440c87729ccb129c27c4e63905e1dba730c6e9106138e671c84cc9cbf1ad410583149c97140432b85c51c953976137829e8a5314242944e5b8d1a192a72cc10102ad395e17b829a9cab050c1844e538a120da42984e519062393e41287709c9b09a41804e4b83461462724c3ab0b1d391e2cf88311c8b20943fb4e4382860c12720c2f702020a6a71fc6ef106d38f62658649062d38ee2658e39887e11040104e3786aa0e1a2c4c6870da5161e2c380650b11) (q (ReplayFast.packedGroup 6 0x142429745518a1615422a7c50b0a9d1536285854c8a97142c2a541b7805e06da0dfc02f037d06ee01781ba837b00bc0de436b80620daa188c6b506210c4e35a8312862b1ad418a43178d6a0c5a298c5090a611dc635987709c3f00bc70f46ed8d661bb2730c0411cc13da633d8f369ecf0cdc27282f08dbf1b7c0034f659396277c1c289c3015a029c1b98c829ec70dcc4e14f619e5e092a054c0a900f601f42dd4357870614341ab864a810716d42d9808304893d7e27583c89c7f056c0ab807301411e8e2f484070d8a38fc3d14e918bd6139c0538e6b1d22092a7aec6590afa1a9210fc5c50346087a78ccf1900861202178c5e70cde1b12177c2f105dd3d6e33f84830c6a1aa27acc67f0cb612643544f198cfe1204241835707011abe32d8f188d5b1ab431786ae9eaf13fc788c4af1e213d5609981310d513d4e25184849ea312c427e4f4f8cb610cc32542ef85de019a7a6c6810b0a0bbc3534e1f80ae00440dd4e1d993a387c1ff8e1c9b6336c462c83ff1b653d2e01f804105ad358e62d8cf102e2358a6b4cd6919f205c463144ab8cb612ac3524f498a06179c33b81c50a713d1e76282429e8300b40188f409e7f142c79f4f458cf63c8a3b1c7730cf2042440c876305593d0e3ae873f900a1cfa7a0c4a708a539361038e4c9e7f15cc33e8f209e7b09341214f3b8bde184a79cc33f1e453cde32d86a69e6b10a426b84b88f4320143d04e23840e388a799c25b04711f6e14587db100a1d7239ec7d910321cf2798c5b10c2d3cbe74a87749ccf399c3164ec78bce19dc0e28ec704911d0e41787429e5b068c5b14f2b83b22e12785cf0b00a13ca60288f0b01193c9e1768339059d3c9620d86109e4717c43664f218bde153278fc49f0d493c7617686810d4d1f963f288190f3d3c6e40287da9e33129c22b4f1789e213ea37cc8110df2014278ac4151ddf3bbc0284f138262019a38bc81d0e2d3c462588066854f179433b84870fc60a9c403c825100e18b2420c31d063e210242fc895063a217a787c0c103151eee3dc870d903e1c323a8c7bb10223c22380c7010ea2094a786c903063a2482785ceff0ded3c26392818a8807118c20188b29e0f12c475f4f0590321d8a404c819101218b23acc8250eb13c0e40887ba9e031f2c3ba4ebd8cea119475e85368f4f1e9c77fc81f0e013bf612d834c9df7026411a4ef99c9e1d8277bc4930df7014437d87bc9ddf3bbc37c4ef5873204ac24984170f763bbe40887a89dd309740334ee591ae23640334ecf8196019a75fc42300cd3ad609c80669d63098412f80669d5f081418f830488cf047c096846688b70c1475384be88a7114c31a845a9d5709f413d872a9d4f1de43be87cc8dd31ac434185f30d99151e33c86e88323151c4b98191133a16a42d285a10676397e77286cc8f6320643d847fb8fa61e8a3b7c0d100cd15263be87788a8f1dbc48085d10bae26644bc854909a61b5c4ce87fb09d6262c4bf8143076e177c20784bb0f9220143d085468ff7133c275898a8a931dbc48085d113323ac43b789010baa264428085d1133216942d086d10d963a7419186650d061a1c4c2899512c617741358109038a0ac42a487e78eca1f2e40287e68edf0c7c3b7882f1042397c4ce8eab133208142de8ea709a613ac276898b12fe26140a184290776177c25f87c90f9620143e987fb0eee167c31483069d4f08142d285a10da21b2c191833d0d06258c4ca8e3b038a179c3ba8e951d4d3aae2de85a70b4a173c2e689791322194c36084cf131610cc27584c49cbf0cb43b7882f1042081418f85bd0b4e169436b89990b9e17344bc89910a02194c36084cf131610cc265897f027a17a41da8305105b167c75787748edf081418f876f105a397c4ce832f0602189475a86c50bd225fa752c3291d6d397e10285a50b4238ec4b18687067a1b3271dc26b1c470c9c1804e139cc620823fbc5031d7d1bce06480aa8ddb16cc32284ca8dd30424158448786e614da1efc363004106461ef848703220f7c09e83370bd63aac35a86f30f8a1f2437486ed10621fec3628e6b1d9e18844b18275062225fc100820b077624042e4859e8de73aac6ed84ba832312cc3618191099e25e437984ff0f2f125427846f388363a921efce1313160f7c26789790fee20b40ac81570de6021404f809b0e76240410185c910ce1afc36b8221133209342e7841b069a186c27f81ff094a3a1a1efce13131617ac75586d713320f7c48082030b921fdc41886e90f2e376e1dd897e90cb0eac03347f78bd63aac35a8e6b1d9e258c13a83128f2f1f143fb8dda87bf3aac35a886710ca082c72f85d104b60c5c7678235046218dc324827b04fa20b441880850de61ba43cb87c51c4625e41db85c7096e0f7c214835b130a12542284e2388361cac1f7861b03f214940dd4e1390ce21943754df5838a092a3b8c3c10866132a375c6b50dd60c5c71e827b04fa1dc23b5c6fb00a11bae35a85b9041e084471d45898e4a0b7e408876a832306444ce8589066e0b7a2c4c1910dd50b7e75585891c45064670981910b623aac35a85f3132a0cec367863f0d0e258c16f8df49d9b07e42c74e139d9a26747558ee90b120cdc71145899d561afc2c48e129dd33b34375c99d1dd21baa3b6c7bf0e9b1f443b646eb8e9a262c75583391d9e258c41986730dd6) (ReplayFast.packedGroup 6 0x2ba2f1c4311f45128e2f184a31e0e270a258c5af0989128e64180610bc6128c2c789e500b63e7c4e144a393be270c2f280610a06128c25889cb070a1ab433a837309c615542c584870cb21fa476186a90ff620cc33d89e70d8a3d446e3840d02d610222f1cc8300c2178c4f2858f13863d9c1c28f2913be272c1b985e50cd2134c2758e1113a61a5434b84290776119470787b302661e846ce8d1b02ca102a7b3c4ed1e513a6e74d86c08bc7277c64184b100c21ab42c586590d5219ec4f385e30aaa128c4e585031386121c76188331ecd3e8e1b484509f43042c38b86e69f3f02b40538c871e9f1a5c65c44a38cfe018425186ad1e9e1aa27cec3690862125432f84509daf174c76b4f9b80f21bca7ccc07901553e5e21984c49f2b15542ac89d91ed3174c32f83690a51320e64189c309a63c1e26e84e309ce274c4e589e71d3a16bc7b44edf8b8e0edc75c8f629907320c7c989df081a270c7ad89e7014e3c1c4f285e71f1a321c34c8cb3092a272c1c28ede9f27032c0564f919c9e0c8c19d89ab040e050c72286bd06093e3e3d087c89f1b19a428184ed09d6272c4e98373085210243cf87b11d86119434a84869f171e6425c4f07990610344ef8f0713ce3d6c4e14f638852133c25bc3b7096d3d6e19b82f1106a1e8433785e7014e1e8c20483b307760dcc4e98f7113953c1e64189df1eb6270c4e58675081a179c053837308121e7c7618f070a6d35fe2d786ca9907320c7b186851afe134c3658f898b5e270c26e8f879ed2274a7c2c1f5037d3e0e0fe858a9eff0eec25b4d7f9afe3dfa7c0c25904aa019a6bfcc831ec6277c34884ed1386029c7c0858713b2156465c80af002a01e46eb810f1afe05746ac4f8199063d8c34284ed0d9616ac3588431092a197c325848301ca043a7bfcc831ec627947adc68509da127c7b98f5b07023df600e810e9ef7139c4e14f7981c6043a7b1cf6319053dde1db84ba9eeb1bdc3ab82529ee7120423f843d021d3dc62748f69887213127b1c9e71ec63d9636a89e49ec719fc1a6849f0d5a1aa47a9c1fd1e9f19642c54f338b861b02641cc831d6739fc4e54c83869a3acc4f28f291e661a5c4e589df10fa0e144e18f6506e6029c0648c829e670d3477089e513be179c7088f329e73081c1844e119396277c27583851386274c1b984291c221a6471c4f33869a3b8479983851c613cce4e58f6313bd3ca636a89e69dc307f42c74eb3939639fc1a689cb13be21f443c8ee10b423acc33d8f690d9a07f42c580670baa0324487833b13560e144e1831f1e4f0dcc0538c8a9dc30d3475989c313be179c0538ee11e0f15547b44ef58f3e1ec42324ee193be272c1b98503090e1fa43fd840b07660ed47b489b703fa3b5c2c54ec7819202b2759ceb30aaa3af625386ac9d67279c19b89df05e220d43e589cb0bce140c24389c29d23080c3ff4e8f86a20e0a73fc4e31385397e72287e2854f140c15341ab8bda06aa71ec0231e5102a601e80a89c73140c75e486388423c1a41ec6b31c7120be1988e90904b140c763481f81863bd2243c675090d20763588e5e9033010c73f48178d6a38f2408c6b31e9d203e3588f38901b1744799480b84ea3c9a402c67f1ea5200601f8e8e8fdf175c43147e1864a3aca28ac5010a2914de2818536834f009c0d341a9804e06a20d2c02703490d7e014835e86bb00a41ae436180520d82045c0230115021e01180868113008c044408d80460232085c037021503c601280f0838f00e40e340f3804a03ca077c02501dd0dde01d837686f300ec1bc437580760dd229cc5030a711f5e41287d68fa720bc3f046e590021b923c2c8010f091cb6400872c8e0b200438247ab90021fba3aac8010ea91e4640087aa8f1f20043c846e390221b8a3c1c8110f051cd640887348e1f2044387477d90221e3a3b3c77d0ecd1d7e3be875e8e831df43a0471f8efa1c7a3dac7d30f691e6e3e9879a8e3b1f4c38e47ff900a3b823ecc819102d1d6e40c875a8f1320643ec477b8ef61e223f9c77b0fe51f063bd87c08f5b1dec3d647f18ef620f23cac77b0f291f463e887f08eaf1f443ab47378fa21cda397c7d10e5d1e0640f87808dbf207436f4731903a1cc2316c80f0c591ff6406862c8ff3202c316459f8ffe167a37fc7fd0b3d1bf63fc859e80a31bfc02846f78dfa014237ac6f700a11b9e37a8050800f1b9c00346e58dca001a371c6e3000d1de63bc877d1edf20e43624f6d89be0cbc0a183030c560c142ce86250b2e1b1441887c5904a1f1425f45178a02145a28cc5010a313ab601f8eac9e8b1ac47a24f238d623c8a379c03d0de53c862858f209da7175c7694e978d623a5a76ec6b11db93a763588e9c9ed707b40e64e998a123a62746c0431d193b2e01f8eca81c31acc07041cf8082073a0e8c04103a1075602081d48707010c1c1438780860e1a1c0c04307010dfe021837e870b010c1c24e37808638da367c6b10d9d1b3635886cc8da31ac436846cb8d621b2a369c6b10da5074e02081d2837300bc0dc44c98d661322263c6b3098d0c6635a8318899b1acc26644c58d661312265c6b30995067e287819e86b314341ac40af807a02ba2a9c50b0aa5044601f8110822700fc0894117807e045a08ac03f022902b601e80ac815700f405540a180560282087c03f021d14ae284852a8a5f))) (q (q (ReplayFast.packedGroup 6 0x9d43438caa9faf196c17686a89fab19ec25386a49fa706d414f4fd182023a0a7e7c3bb0bda102a7e6c1c50a8d18b63b3862c9f97029c1da824b1f931bc42cf4fc785ee0d041a34e418cb609bc7204fc382123f0a7e2c50b0d12192a2a8c6590aa13e2632a85c91f113f0e0e28d0c9f830cec29fc6cf0da218fc29f4fbf8cf61b3a7dec07100413eee33b866d15513ee61038f649f6f19f42a94fb58cfa19727d9c0c303153ec62f48e6a9f5f06d414b4fad8cf6197278cc26b1e313a6e2e38e9a8cbb197417b86a89f570dcc2354f9f825e043a7cac1b50a553e46178852d1e911f9e33b81c51e921f9c1554f8986421b027c3c32714493a462f68e909c77081418f8e3a9ecb029c2f682469e9f045c76580e506253ca613585469d4f1f8475384ba9e33099c4b84f0782123bc272bc65d1cad3bbe2dc82349dbf042433c8ef09d670eec05385ed080d39fe13583029c63164c1814e2d826604526aac1f103a532ce3178637195714fc3664aeb833a00824efc663020211524e5c45508a6270e32f836a936f1254218845492c309bc14d490f9aaa0594659487b836a21e62ea853090ef082c188483b8782132a409c26f0c95104e77784129023027c1fb47fd80f602ba232c3c10989024623280910fba279c36a8e6513c9154633e85508fbb1a0c2f986ca8f37175c04f83f48efb1df43d445518ae2152c2a885a11d32204a3afc43308a102463fe89e701223d92375c197036d024632d809087b70534375437d87820534265409188ca19f404889c30a1621f443c837d094e10cc40886a50d52114422a82650aaa15c416c82f71cda0d6c07689d912c213fc2e186530a2a103420e87dd0fbe26dc3cd875f076a0f6c35f828c902707340c9852a8ffb13ac048479f86da154a251c35106fd0f7e080827107be1162048c465012213c437489d3139610a44e184d309451abe3da87fc8af70ebc27f45798be61a0c1d183b10a9512be2f986830aa6152c0f9859089470c8c1dd833b135617b4103814308b612fc35e87c90f9a1ffc2a486291ca90df625785790d490c2e2188450812313b44f384650d121b544f2849f0122018c032837b0af21a942a88635039a121400d810e8123196c232849f0d121a942b889d90aaa1aa427689d309a6142c04889c3014e13b44f38337093e17a41dd84d30b86194c17d843106160db4205879f0f1214541ad84508617128c2428aeb021e0054057409188ca127c34486a50ae215ec35489c313ce17a443e8879068239b417b834313b21ad44e180a70a02119434483bb0a1621f443c85c30862192c251830b04fa09ec1b6837d03760084205879d1c8a080c4878091045d13d60f981cc8947192c24280e51af91196232883b0946018c4e184f509c6139c4e589e70872127474e86850b5e204a27ac9df138620ec25184f513960dcc35789e51386017c05680a719560e8c71846af93be270c27a89cb06e6128c25789c31076017c05680a710f632aa27ac6af13ca39fc794446593a6277c28189c30bca137427a89e50cd238b44e5837308523d6c243869510ee119273fc4a3093a270c41d806300be1a140568f73014e38c61d28cb30d2a32e2716c4a3093a270c27a89e509ba277c2f2883b00c6017c36a89e70d0a02b47b986cf014e3acc1d28f4e89eb277c41d84a30d5e272c25785e50a06137433a83731eb6121c2aa86ad1f3e279c2148f950c7e0bdc4b086551c5a26ac71889b7083213d243dc3a109f9204e2418f7909991f4e3e98812907721ec4f3883b1ec938c67b18edf0dde080441b831106461b121b3c5d306ce14a241dc4a3095e20ea716c32f04d21b144038830907721ec4f389c309a63c1a357c4a310f219fc257806500c6017c21884ab1cee0eac242883b0d5d21ee26989df09da13ac4e589d3138619d47d58429077617941b989e51eb614dc34a84651ea21eca41dc0db021d200641188148947128c400883b13be3c644e58e7f13be128c41d88011f4a3c644e589e513860e142f283731c621a54716887b13a610cc2638c831ef7029c6554f199e323e1c7bd89e69f0f3e2474e4f1993ca3ca44f282d91d3a1a142d785db13861b3c7c38eb3867626ac103864f0646029c33485030776050c7c8871b0e8a1e7440a81890496102c081836d0a6a1204245869c9003200478c8eb29b8f038c6bec131021d200678c89cb1076277c4e1838506e6029c65588011906352c6e3815d1af93c6641d84a3093e19fc78c8131021e3dcc00e83809f57134c27589d31f3e270a7d4c1ff0b153e9e10583169f4b07fc2c74f9f8cf63e562f285030cea0dcc7ad84870aaa3e36253865b0d493d6e1dd84290fc61fa43cc87fb0f6a12fc205817108d53d463d080a7081520ee41d89e51e52277c7a889cb13860dcc2f284eb13a620ec4f284d310f63d6a7b3c62f0c7a11527adc9c313be029c4e185e509a6383c7c64e1188ca1ec43e3487b939610a44f286750916119471c88778f5e3e543cc8f63136d20ee25189c313be3d444e5887910fa39b4058883b13ce134c2538e1090771a4433a84d30a0621dc43d86c309d61b744e989c3107610a41dd85e506e6029c205879f0f623b0c232846b090e14ec1ce810703be1be27a8c4d309da270c4f38f65093e3c1e4ef8e119eb6383e20684fe9b3b3a6c25d4d1b865e1de47b64c8380f2) (ReplayFast.packedGroup 6 0x453e21c84ef09893a261728e88a29b0dcc2ac8e38a08f046c823514b82620aec08751498ed6451e3de8490a28b1734295504b87d20282075c0eb2095450e1eb913f80d644fa8a0c5871ca7174c729513f816602221bac3fd06e9410601483930ed51e563ca8050a03f038c0a94609875e175430485909003107c1b5454190021a7211cc541070108be11785a90471002e00a800f0016006c80f469f874a0054007800b0036149476481bb04e6198c741864b0d3e410289ec4f30c2d44ee09c86a305f91e361bc878d06c144e62a281d0a26f0e841bf5135874a0e0285bc1b7216e06ea899c3a506fd44c6098845d022944be1eb806d80da02221bac38d06e944b60ff8066a25710cc26551298d0e1b32893d07102210b2616182c90c954496391818aa247036c0885121857a0acc325511f8866131a1f5c03b07d54476005800f00cd446e0cb827e801300240068066a2330e341fe8410a0873bfc8214e7b824a0a1473d906da0da03ca88bd07122050d4e1a9836aa22b0eb4237837ea22707fc2c65111824640f203bc07500ee16ea887c471220d4436012818b0e461c94386910b8df2000407751098a4a0daa858c1ed2161418e0129062a1931744864510782663ffa3c6c7810f19441606c828701e141161d590448a47148c1505103826611c4088510181b21eee09380ef0f76123223cc47901ce044287fc0e31d5943f60ec818f035101ee03d80aaa1f70e7c2514e6981a239a287cc079048943ce2da90f2a1ef00fc020902885070a0c5af8b9b05122c1287ac0b515e143ce11b8b09046943c6142812501e1439e2ab8a4ea1c7438c5ea839317c53cae8738f2b16dd40561449014a1df1c4407750ed805e00ac11b50eb817643a60368086961314242879026850743a4584828315fd43a6142828716c5439e0f281df16b54396014802716c9438e1cd839717992b2605d80c31591410e3869042852b0a5485d50e180e202aa86fd0dd172e076c5c250dd83d2077c5b850c58746431285dc5090a1e42ea86dc513169943660608f74a1af00ec01b8b24a1ab18ec322850b0a1a0e0424250d1a1a2434e34a8697174543465d3869917c9433e2ce84bca19b142428781f90375432e21484b8a193097430b50c78fa21bda862c50b0a1a11bc1c150c3874e0daa860c25703fe184a85fcb6f16220a1c5d350bd97c617fc5cb50bb83ee06ea85cc1ef039d3e563e685490605051e0a5814700411db63308f948df71bec246448f85c21db424750b78baa14a285ac13308ea044a859c1f103a142c60c981b684f709ec1078310a15f154c27a854aa15b14c40fc8528a157175c11b50a98cf6426a853c0d10691429606680d107e5428e30686070b7542861e084c8907b16e410782111079427e21484be9feb39b403385850d5906fe0fb81be9fab142c34484311fe93a6e7b184cf1d35186e32d8fd48c33186c2d086189e4b173c79244878a06121a84ec5f90809426e19d86cca13304c408a509789d63efa84ac33b1f7d3c2637c8f08a1270d6c28a502f841208348174e538cbe394a070c4e901c111962748464a12309cc06f829ea11f15bc2f78610a11b17c474e508b89da1f72844c4eb0d95421e0fc81bea10b0eac1b55083840a0c02840c5551ed141fe0da85d5046141f613980f5053541ee21989de8ee305343b8507986d211627cac5d51f2941de7a481c50fd61d9c15850758b0a3d040335073822641c607380e50c9541be099847502210fe62c58fb70b210fc61fc85a707e141b63a68712a0d717542955069804602fc37350678a3a0f9c1b550658a7a0e02239c54108e60e0a831d03b0de9413e0ff81390d46413a830c5a90b720fd2301c6090c0616ea82fc04f0096011c3a8c751091941461d585cf20a141762e6858c86bb0d3c1ae46d38be61b4a82dc3c11f2d41662d085af07e9415e351858e87d70e4437c43e38d0e1b3a16ac3e307d616ea166c2d50c7e0b3282ac1ff07621a8c2c850538886112432550518a3a0daa827c27104ee0bf2810c0c72041413624a84a2a09703a43255049819602aa823c0d701dd41162928590a08703c40018086a08315042c6503f85820adc325503d81b203ba81dc70d01dd40e681a836aa06f0d44290865b06d6106c2c85035870215bc2125033809a013c0d480f320631cbc389502f84e60082816c0712057031c05550298c8e18ec169502783ea06ea812c66302020a6c14f902383ee06e2432c03110c93c561cc80c31e29408603880a0a03f198c7648456a03b02dc05a8d92a037030c05c8c529993009401480271991104e0ec8412a0332f645c0853517c9405e15d81149d1f0e7c7475015831e0692809c2290371404629483671d1d403e0e2882ea01b1ad413a8e5aa0170ffc2355009866e401e2f586c4a00b05c462c500383ca1daa189c27506720c4a18ac33b06293fe613a833f06323fe218ac313062a18fc2d886cca0031c143884fff81c604427fec26705593fee08482ac9ff31a1c19f86cc863316c418c4ff7840e390a7fac6630c953aee2f58eba9fe709d419c83109fe3068c32b85169fdf099c4044fe586723f927f6c6250d893fae18e8e4c9fd30ce47f3c2e5068d3f9617683469fc719a44044fe184ee073a7efc2e504da3f427eec32b040e39527edc2ed1eb10c1e0a183069fb3068c1454cab867e)) (q (ReplayFast.packedGroup 6 0x133c6ce4ebf88423afa8b3c5571e911e7e3d08e950bc2029c7b2824b0bfe07043cf8408a10709a418d9082a28b195c3ba87731e361d6c28b8697051544ee16c83449f9717b47e5510d82464432247c12d091d41d62c190749f47197c7d150598b6e416278ac12b1e293d6e26e8f5a86af010c1ab4ea9876e3aa2751c03d1d452c860f48b20a0ef19dc83b50118ba6404268dc4df1a3542461359090a0c317cc8304527824a149a0cac3a7032944160929104a02b076480a50c18ba2430289cc12301dd415e0ff90569faf1a047eb43e583f20f92833c3af20cd41961d29064801703e40055123825e448a822c1f9208944be0ff913aa2130eac884511583e644e2879c5a321e5121e2f28486a11f1734847501383ea404a80ec0b92039406e062901aa02f04c480b4fb189ce3ec2405c6811015203e343880e8da71a0c369487b8cc221ea7b5c1931ed53a361cf8e8ca12308141948300a0c31a0c857505981d602040a74c8782ca05a4643504d84e64132755c72b1d56051418b4eb389ba3aca827c67b1db9412e26d84baa073082c81bc33b103940d637086c48d171a2c2a95033814e17b419b84e70d8a20d474a87a1049616742054eb583f63ad2734c1f5036d34a61d7860f1a4f07f42c84cbf873203143734b218bf6094a227c3a10709111e223844f0c952bae01b81210df1069e0c781a68eab196429541cb808200840e5810e8a7b032c7cc4511893e12021f2c5250375049e06c812701dd01d603a8d2707260e546958d2d0a22336c2798ced1a6214f403a8d27072634ac1ca8d2d19da13cc69880cb07c9149e14380f28a2301d469383951a5a0e4c2884239895e161a03ac23919b601d4694838f1a5a0e34288cd2b09e633b40b18d30847301d4694838f1a5a08e42258cbe894701240c543539dfe449211cc0751a520e346958ced009a012402783890a2201cc06783e90152085411c8d0f03161c9c3aa82530bee109211cc0751a520e34695851107d2033c1c88d330712183c21241958062033c1f4806700f7004c1b540758a4e0e2474685451a0e01ec00b835100ea419c832819519b62c8458f83530b7608242398d0f0476412461640a9819e412a03dc38906a201d403d8c01019e0fa481c407b87120d4403a906720ca065466d803116422c7c1a985bb04720f2c03d8cbf1d1a151468384a31a1e08ec61680cb0151128e2518e8d0d120d44021803103fa11cc106903701be008211cc1950472336a396c1fd1cd108e61a8838906d608e403a435380ea0d441c483e106a608e681a80cb033b33b40af8c2c832b01d41a8804300620e245908b1f032a32fc06e844b1a5a0e74699906520ce08e4223819d004211be040807f0b7506761a8838906d6197c03a8d2d073a34cc833906516422c7c00b846f0c9606742dd84a30792130c241423987120d4403a8b1f1642112c696839d1a66419c83280dd008600c41f085bb00fe00840ce844f088e08e4325469f8cbe451229ec16d1f3230b20cac1950a2303b40ad447381a207f4307826288df0e2411c407b808601348b587110e0a44fc61680cb00f5065603a819506a20e2403980cf07d202841b585d50cbe40d429543ed9a620f960b68c2c80eb2c8469583991a5a0d441c4839b1a6611cc58f807520a60f94074844b197e0dac28e8511032a3404021803107da0084040807900fe30b42dd8ced02da14f4698846f1d1d0f9669583991a5a34bc2258cbf009a012466d80d901de1c4438283e5225e30021f2c1951a0234ac1cc8d2d073634cc03a8b2106a20e242398b1f20a60dac288844b197e336c1f6851d0892010c01883e5004201dc038853d185a3a3c23781791a610fb60c6904f20660a1c68b43e5809a32fc66d80d901de1c44396838908e634045908b1f00360054848827915d644ec89c8d171a0e0a1c87e407586a20e2469583991a5a0e6c699844908e600c45908b1f0d3e0f941f6844b20a601d4075815695d701740f981fd1a0e343c11d80ab185901d6021905900ea2baa82cd0650b75413613880208d3f34ac1cc8d2d0896056a0cac351008600c41c48b21163e45b40ca8d2b07320e6c6968d33221214940fc847320a6112c0cb869f20b241840dc872b0bae16ea293d04d22cd06561c484a31d1a10c4344819522d2413424141958712128c746911506a2149c5908b1f07c20da40ca8d33073a1254696419586a2010c01881f90a7a16ec0ca8021037603e434f511587120d44293916d16422c7c00b84a31d1a44542188689041a08d406881f50012126c6968483073a45a469983e10a7a16ea293c3e70a4e0daa88ac38909463a342188689222a12542415115a2de0e24251843106a245a488a836908aa198c0de516f8712128c746868908622c8458f844b089e34b4241864b073a45a41498d3306d2421a826c389209945b61a8838922da34ac1f491091a660e748268d2ca2db0d44021803107122c8458f8399073634b4699844b221214940fc84730d3e414c0cb81b9012e00828b5d03d01de336c06a807f004145a61c48351222a44248b3cd2d073a34ca8b2c26b05623be418051638d0a3c8a409c6b5102545862ce85970f421f2c20285f90a6d457e0a481450489457606480a8a2b718d431e86a8a2b30e841c051578bc2091a8aac6210b3d454e13a833910ed454623c8fff0995) (ReplayFast.packedGroup 6 0x49d63d0840aa4e70454087867f20e149c61d48031007a032475a526d86d20fc272fce5f1e913aae2eb820b0fde027c1b481af1d560fda875c10112c3198c4b04f0b885213547bf4aeb9e1643aa3a9c39d15d61d4a92dc4d51d3540be2e7925a90f7040443d926d0cc20d94817526f81ae418a860c3b70ffd095e12b90c0a3830e5c8e052258ce248927f8c5c51fe1415e1d8905687bf18dc1ef526d8baa040443d81b5046e19841b2809320991f6e2e28ff103461f6a935c5591549480613592011c4549a627585a10b4e499e844863d09894996103882d1c45498e2768e9ca4c30d3412d8e3ea45b0d3430b82f32459497e3fd8776a4bb393c71151c78d06471a92dc41b0c2d49663a2824aa347081c8d18e229c27081c2e4831f1c2542ae03190aaa4af17c48bc525583ea0d32929c327061142ae02d84249d8b071476290aaa4a31bc412544bd864e12f2711c26b1c45493e276908ca49b081c180524b873a1bea7d7c1011f5d49261a8836aa46f393c3cc9236a12715548495247816a062a922c42d0dc5490e22a8459094a0daa920c19307c946ee2e391baa47f13a4775523d8b5e0fda91dc5eb040e1ffa91cc65104d60b6c0d19083063648269048772a46f12fc2ce8e54a46b0ea422c4dab8b9e106c1d883a91b563c92370d22709b61b82919c4a509fd48c60ff8618a42f485c156522f86b61162916c2f51d7d482e727920aa45710c424a89de8b2b152441c87770dde10a426b86c50b2a12fa914c4830d123a32913c5e909b61b12912c5e909c21b12911d1790c2615dc75f521f84560d3290ec4e9243e4872910c5a70b5e184a115c05d00b60bf2112c225045616ea90fc0d109f5487623284e909f213ec24e8424a4370d041a24e8b9d160d3290cc41b0c31153e2f7854e86f715d434485ef06f6152a90bc2d90699485620d84faa42702541e183f4a42304bc089520f814e3f3a7fec2db1ff947768ee91cca19f081c7094df59d2a37d225ec26b028647dc25e90cea41b17443094e138602384c36051ed8bde47b2905c13d0fc148263ad828a9f970cc42818fcaa40f053418a520583f63a1a901c05b04c543060fb8e93218148060e287731e0a0aaa8ffd071022d45ee8bd87b2a3fb19b40e28f490d2e0aaa780c7e11e023d228fdc5cd0c2147e6101900ea3db17348f64fcb838a3f2a867d0cf0611452e10283b522953b16762824a9ccf07cc0e945998b3a16647338e54a3ef0c9c1358143234147d61958e4c8e7b1cf410f513b849a44ea8f9c5c504d20c6c84181a32289398e73187d4a3e309b417282cea353050c7ee91a10ee646a425f51ef8f9209343d08617081a3aca8f6c56f0c2546de1dd91b6a3d71b9439351e98b6208d221fc3c5087e13128e1c2652385479e2e88234a3cb0534189517d82ae056c039814e8a5706dc8be852aa3c70814195824f1ec94786343833d1e453fde1958ff6a3bf05347d351ab832e192a13bc277235547762d784cca3b713bc84651d98d0a192a6bfc4c7099218f46bf51d79c9e166c72244cd887213bc266514fa29e16bc8e651d5805e00b414f51d39b2234440b28c769b83140c2f381c51b811b863708f7e883f107c73e443b8906120421d8380a3a3027c0ac51cf8d0a13bc36751cd89de3a726dacc9b1a7205946da51cb81da04f40ab51c9a33e0fda173c26d01f60b9c14d51c78be6152a23fc68508fd471620d85cf07820fd27f1c5031fc5166e2cd86290601470e08181c105ad0fce2e983f2a383144c1af500b821219e480581889ff719e47fd51bf92a2155c4aa51bd8cfa152a8ddc3b50ffd46e61b98c968e6b1cd40e351b78bda1ffa3d3c0410086154a208c7a7082146d60c981cea2ff053407046ff8cea140c1dd84d506e645fc37f51a78a06469a8d9cec31e9146c63e58486a35f1f6437e51ad8a0617943ff51ab84f200822c8c06300c2164225ec773097a46a62cc8808a34f19d440441ad84e206b28d2c5f30d0615328d1cf2f1ec946863e387cd101215242cd83089eb70dcc7ad84869baf375c633817d19f906b610481aca33f169c2dc8236a33b40b40ac519b805e00ac1175199829e03740ad50a189d642828cbc01d029d3f4e075814e8cc319847e94fef8cda3fba6cac6891e4131ee6ca8c7b02ca344a8cac0cd0141452e2e587fe99ef316c0be8cf098c333dc0be8c609ba7315c676817d1b593686071914a9a43318c67c817d1ba50fb61f6816902ca324a643cc871b4233ac0be8c54990f321c690816d1855464e04f815aa323304c5f8817d17f9463e1dd84bea31b1d841564dab8b5e0fba697c15b019a38fa648cc911b560594697518b83e2073a8c4ceb90979461e0998110a2db45b426251858ab62a828c1ca9d14f21354545452b8b1e14aa8c0d0ad0b1e14a28bed17d00ca0eac0db852a9d33179429dc3731eb614ea724ce990a563924298517f8f6a11aa8bec531215a06da8bdc7cb0a7545e612d91778ba2185a8bac20704d60714155824322e73a543b25171a02e0454097829a8a2f170c329851688830f140a384c70992110421fc3c700410f1621f83c5098945be010804320c106b60d6819ea2db19142dd4e6f883a39ba7e4c3bb1f923d928b3c5d1041608c27a3c1c51e8e459a8b5c1ff0b2145a633d86cca15715647a4446588721192813c5d72156409c11a4d9d876e)))) (q (q (ReplayFast.packedGroup 6 0x20c44118799106a1e840a58a99077617a415184df11ce238c4cc830920963e2409e89571f4e18dc13e845502b2029c7598f9f205a32c42058c6301860e3461c812120be4522184c9990caa099c24a824914ea3ec4418867302962a642678a53061212d440385011f3a2a8a184c14b1532133c529899904ce0aac511824914ea3ec4418879910661d6c41a8f1b0776137c25f86270d7e0c244ab84cb8b923a42184c65511d223941058eab0fde2a8c0d085c30a320a3c1ad80ed08a50aae1248a750bd219cc19a814b1532050c1358d1b06122a1c915831d1331092653a824914462abc15589e5064e052c54c814309962a1c2768e9d0fba176c10380a70fc22aa46fa87748997052c54c84dd077609245118aaf055627940a18429097e1f342a487e085570cf47604249955e052c54c833b04920aac37489e509da2aa47dd8a8714ea17940e2853a84930cfc76042418492165c12044c98bce090a263c7c30c4e3dfa181c1fb04c5052e2638aaf029613a4543867114ea17a42648a231c8a20c4727832f0606255c7578f2f027a39644cc4303898e2abc0a584e9150e19c453a85e90992288c72288331e0a0cbc21988e911ca0c0c18e89991fbe277c4f284a5095209ac0848f81242d0c0e2638aaf029613a4543867114ea17a42648a231c8a20c47278835065e10cc2cd8303027a20ec2658a530766171c91d4303860639fc134853f13c9352e08480a71859132647488e507b5052e88f905b029a052c09e8a2311ca23a422083c509f213244cc904d0cc610cc080924303620a7a264c4c7155e0cbc18e82690606152441c849514ea489454344c7899229d42d784eb2112453c3ee863d0d0e2a1c5548e37098e27941b98ecb09c604246a544c989d60f147b884c9150e1f7453a8aa9070e0dcc53a8c831e53138c7bd4ec18d861a1c8c787c90f423b045438a750d9e1b3437484d309d6176c5548a9906e6029c1dd840a9d831a1c3b3c4ed0d9d1b4e1938f288b2b0eec7858f8f081514fe7ef89988613135c2148595246e0c2441885970d890aae3698aa90da21b3c1f185db0cca1a144f28a75150e07143fb87eb0de21d9c155853f14450aae192826b1d8244ec155518f955e4adc511918f0d9e13ac0a18a98a31f463c55752b7955e0c5409e918f8d9e134c27684eb150e2a6453a8429231d4ad61d08382a56704248b247f78cea1fda958c63d09821b2a900c67724013cbe8418e512449390e1038f651e5e390a913d155244d4a0e1039282a55f142c284858ca55b20a478d8ff0a5570c7c84852a98dd2073a953c5530a9a0d548994243864a388c0e28f2f048548261348feb063a195490452a583fe0bf2951c1f903714a869138621236d4a7e6448da302ca349263acd0f02ca31d294ecc8102ca345a3fbc5e50fed412e1dd904aa06f17c481b509d80e600823bcc62b0c460cb43bc8f389c8b0cbc27386c48f3b17941b985030dfa3914761879d213a121a94dc33d07c53a2619e8e88a29b17948a64ee78be23b9a94cc559090d47262eb91c8a52f10a40a184bea52b4a5425f471b89ba050c1dd92790eea1f247ee862b097d06160a183bb030a1c6c3cc8e4f097e18ac79c483d861e20f294ac7cd0e3e0622949c5ef215d4a062809280a52316e41f74f258aaa3c92947ce951d814a360e682f31d154a2e02f8e8121490f061e085cf08360fba944c33d0dd14a1e19d86e89443070451052818b8a3a42819c5ef1e49152e2f78d950a96070481945898252062c2c482dca4470d349408348a33717bc2e8919b24454a16172834ca0670db4819528386560c12406c09f10194a061728340a4ff080c7225279840e46da916c5d104b648b28d0d1a1097d45ee19d8f22a18f106c27f50358ce61b127f7c58d0c313fb62e88e930c2d3f9e2f483b50ffe1dd441a8fed06013f4e8bd846a9eb70cf47f34f358212187a77dc6751eb53bc606884249a9f13647b14b2b8c1616ea1a2c1ef068928861268ec0943f17c484444b18c6a18bc27584b12111287626b90351e69283e2538a078cb61aa24ffcc3b1f263b1c6a785ff1a2927ce1a682ed068126a62f8896f8cf642222b6d0c70ad9247612d91e6912b174477d489388de3f4a3d7c079029d1e9693f9281144227fc2758a0f09da281c3d78a1d0db6287c253865b0cf649b47eb84ff0d5225bc4d4840d06620b64133867902123acc15687670f491ebe93f9281144213ac50784ed140e134c449889523c217c44d48679021249e450f891d09fe122c25284a91de23ac43d786170f32173c7b189f2923b193c93f9281144213b450389a9021213ac5078429123a134c206841b13e6133c7b18ea90f8e02140ac815b1d9604045958fef12dd49e6253865b0c3619ec27f858524f21aa2940c893112a1b5c36a8a1d143e129c32d84ff0842108c7368ff522b603f422a526d894e3eb248ec5c7123a27ca50bc65f06d20fc48568e6e923b16fc2e485c3143a247450b841b013e49b293fd28114424a0c7328a1f0db6287484691e1140e26a408484f9095204546ab927f141e4a144ff512d875e44b2942d28114424a0c8a78433223e281c26285af21121a1c4d48ecb0212320c0538c3aa50727fc26e84e3141e453c50352818daa399450f527f899e48544f9527d85da1a04354527b894e13fa93cc2fb1d7d49de0f781990399) (q (ReplayFast.packedGroup 6 0x123c32885b50b460b9412d90bb04613c367968f0c8e9316d42d187489e5b0c8418f89749cf7142428581ff07561632566c1ef1cc129d68af831690af2e545b68219159916160f181e716b9125e2d585a30c2d123e2c290f711ae194432285b50c8e18cc14c8ff3069a266412f825b04c2123c42b890312420a0c18e812f17863ac443283b108a1123e328834d133216d47f9858521ee0a8c53a8283005a448c097845d1d620e2424b832116c62e6c5dc81e30d32123a53ac6330b0a191c14c88d70ca20a8c4ba831f17862d8c5a48b9b0c1e078c5da80c30b11161632885090a1e16140fa825b037116162c286510b56168c73d81f914e9161679686510c7618cc353802f21ee18ec2d585090b46143c31985830b0a4a8c864861700ce3d544cc4f2d9e5a18ec31986a89e5b194401790f70c663d344314f1d83ce2a1e060825291af18ec3198555150e1a9c46b4ee987d20daa76dc5090a1e00bc0fa8ee903712cfe285850d08ea0e0a2b6c5350ad9235e2aa86510b56168c3098509167e2a9c46b8a870aaa3c743284b3f950e1554328850b167e3b6c7968aad1e3b3c748684f2d950e3b6c2ac86510c76191c284850b0a1e18cc12f825b0372398440082cf0672289c14c831f1e5a288a78ec999026643dc2d585a31d620eb43084edb8aaa194473dc5ab0b46184a59fc8df0ab223c2543c5550ca216ac2d18a870c2520064ad855912a90bbe01885090a1a0e9c40082ee950f0b642aa86510c7616ac32385090b46142c12681fb167e0b94175825b0686288c3088a871e9639ec46b8ebe9cf73b6c2ac87a51cf6255276dc95b144e39ee190828a995323842ac88f2967f15543198f1c9333142c28790b920511aae86d8b3e8ca319442da85090a161aac17682e50b0e1bb44cc8ff317860c7436d8a268d570a8c3558ec119523b6c5d38b11024a39ec85f8b6f03c63db683682dc9cf72c245cb8e7b17853b6e3288ca91db53b3e284850b1d9d3b06323863305351aae3558ec10a1614242c38f079fb6448a355c02d21ee03dc12286511e0e2e9c3558b59028e2fa40948f6d0db62a742678a569edb01a41e5809515a202ec7a1c35301113cd601381e31e113c1e3288edb8c663c7437641478a1e14340a34ecf9326155c4cb4ec1a0523a760f98e609cb714242858e3980be01742c54e2b8a16143489a46ed8a1638aa0a3c1470dd938c6284850b237d38ae715855f0aae2ab2715c5090a16461455346ab8c7618cc25386aa9beb07d40dc46ff88521bfa6e2c1a312b135268d38772851709a432b82050346087c7a1828a9a1b2db42898bd095d72d345628b370176048c5754aa3800644e2328c509154a142c55585b50b46143c7f98a251a1a0d3417482e50ca206ec5514d0d9a1a1424552850b155618ec3198d4906861a9c00385591a9b2f0c35f8be89a9316d47f98a250a122a942858aab0c76191c2878d4912b2194485c82ce8ca30b6417682e5000e266c3288559063609a43ed4d499a1a16d47f98a250a122a942858aab0c76191c12a8e61059e47c4176899b000e0c742ac8bc29a1b142c284858705da32a628585090b0e18ec319834d155f1aa41d88f829553038c87c4aa38462256254cc285050e3782543c5b51fe529d630b8a53875e4aba511c99d132615644cb49e58b5216c430949998db626724abc6d50dae001a474c3ad1d9d09de13b8e5a8db3121c3d2440f881e1b6427d440f91d2103c20d889b11161b6c44e849f09c62232474c40f0836226c36c8041007e1b5c36d889f113a23947df833d093e1e944358fc31119103e474889b11121b64029804300b21b5c36d889f113a239424f87a5111a222c2128373081e138c71548e98db223a44458041007e3b74472908d0d0e1e94446886b038a138c0848d0c88731a1421c853e8db31b6444784eb11d3227c25386d51139239e2ab87a491230dcc3d246d991161b642698495094e2274245888d0852133c44486d5113e23943d283730bca453471c9081112123962f986830f4d1b6644584f311ca010c020800f001a00f44738ca918c60574627814f09d613a444f888d02120dcc43587a50d161b64253889c91cf05946e283ff1b952396021803d007e35246a683ff18711b662f786d91135238e2b991bc9173172493f483b83e20732411c0f1000a06a229fc03f0086122228cc8bb1172008225ac4b522fe146225ac4b50a3214fc3e0c4e509ce297229fc53b22fe2a2229dc4e314ed146625a8a2509ce280225ac4b51402138c8a78a08896b0cec25a84d31db512d625a91cf141112d62718a0088cf0cbc8048e511e710c2615281c68557036c7cf42498a8e45cc125414b84d63cd2003c00713ca14fc1558309144609a4124832f02962a6426f831d1c623db43ba87770a921aec37784670b2e167468d8623097d119e41c8249065e052c54c92a114e90c26155800713ca052c54c824909be23a447286550626454c19c8ff3029205144ab827b0b5216e419085c900423674529834706920d8c17490a504c50aae0a58a990286288c09e800706262792003c14b1532092426f88e711c60cd43398a751f620eec41988311e0a1ec43cc82ab150e10a40848f07097e11ac09e813f02820dc472c899904ce1954235838f055a201c233850709261f0400342aba4561254218845d0556288c1248a751f62) (ReplayFast.packedGroup 6 0x46c46f8039004a235c38c4583871e43542c148d780be02c437a89130196235a489c5090a1625545e6471986ae244c591435782620d5c5bd8039004a14242858719171a076c11d8aed021e0054055805f0162032c5a68bcd02461bd44aac39921c62f3c35191128e331c641a18bc48e330c8c38c833703291c6631d85ab0d990d5e5bd83570e32048c5a6471985762f140128719047e02b457648df808e237a38cc131007e1424285805f0e3207640ed81df16ca2e345ea8edb1f511c66058805f05762f1401c85090a161bd44008bd522261a8c5e78399047e2f340658aec86af0a8c5bd80390e320094591811b01ae042c22e88e7171a076c489835704762bb2489c95511af244c57643578c76191c320850b0c66017c05880cb06ae235c37a4955969a05747cc8b3691cf239c489c165169923c601c803716f60afc59148e79d8e2bb246fc72303162d3246bcbcd071a2f2a440c071016202aa400c3891ef60e443ebcb3f17951bb6323863305362c222c1c3571795123e05a80c115c1117e0f98a5285530bb47aa42a78ab2155c0034235854e05740af8ad6832b08d419882a9032908d611a8195832a0d3211ac2350553123c4408883032a18ec32385090a1e18cc22f86a70d520aa40fe858304b6098403381b9026e0a64141896488bf123c319850b13c614244ee81950c8e143c4f485590dda117c12d825f122606e4190829912c9117e24789e90db6279a154c63b0a12142c3198aaf0d4d0746285850f03de0742153cb1302e22b6a145c02d0a1e143403c80dd0041090e285850f03e6074211ac195069a08d4247850b0486398c0e288df14e9090e285850f091e07540ca85b50c8e2dcc15383171f362b7c12188f311e229d2121cb41032a123c31d86330d5243fc0b28b16846b090c285850f091e075411a828b16f10a9e34886970d322e145b18b808517123c1a04243832a0bfc247921b0c6618ec0ca828b0d4e1aa41d882a7040e0bfc28586470a1209347c1825b0e920a6415485e71e1a090a154c5090a162a844aa8bb1132d0a2e1538195091e142c15481c5155a117c37681950a160c7414546ed97362f0c34c88d707622ee222fc48f05fe065490d42a9891e0bfc285850f03aa0d045bc42a78a16143c24781d5032a18ec2d585a30c6615543538f9f0c26096c40082a7063e2dda153c63b0c6606542aa86a71f3e168c2d5861304b620043a48611091e191c284850b1cc607145568aa111be434c91c83ad14463ac407f829c8517265c0808ec0846b07143d24195891e3d54153863b0b6a191c2d18d4d02720a2c5c28bc3032a07ec1a18311179208d417e845f05523c3459790ed007e12ac7c04235854e0a2c6a681950c8e07ec2478f55170a18cc09c91d5046a191c284850f204908d6247850b04b2398c2528066832b0a9c1458bc30b46353424582d9091e16ac2da85090a16184c5cb86ed05ee0bcc47382310342065455280070ca6145c3eb881513ce3eec34e41958b4616d41188295046a0bcc09c86450a1218cc85e819508b1239e284850f03722dbc10b8f1512b11bb6153828b172e2f0c2478f55170a168c2da850b21762dbc118821712aa0714489428b891e3d5415385ab0b6a14242d1850b0dda0a2c3098f9f1556279c17b81c521762d6c1188dc485171bb416c848f0b6a191c285824d06860c44473828b1556279c5128b8b8cee179c1929174851707ec6a68139091e0bf432385b506860c4412685a3054e0b642d585090c22096c1308f41075a3ac477288591e5a0a2a473c1fb1a9a04e415385ab0c8e14242d1850b0c660bdc8ea8f9f0c2209841d68eb119523b92376c6ed05ee3b3c287850905f206ec2d185b50c8e142c5c58343062238c487682591f860c744738a1a9f870be46a6848f1eaa142c5bb8e631e2138c632385b5062217dc1318f0d214e17e45da4b8b8b6a168c1188e311f860c845c54fc3849e38c2556caad038a27a278ac6db12b5353615386330c761a9478a8f9f1a993c5632382a70b4616ac309825b04be18cc31d86a5091e1914284850f1e2a115c09a902505f93c5615385a30b56184430980d104be123c7aa86450a16143431983a708aa3a1c1c08f149f1f3e3c5a74f9f8dda1424285800724d62aaa5f2c391071e2f927c7cb410a6a2d627bdc397073a2f3a7aac50b0a1e42ca7a6c50b0a1a0e0274ec3811795398e44181c511c11aae3558b589b8b2a946e2899a94eb16d43238a74854f0a9c73185090a163ea41d786a309fd38ae192897488bf259418e89ae854f398c351850b091e143c0ff81d10aaa38ac15382fb04c241d2153c48f0c761914284850b007e010c44188d911c2121445f88c906e62df45ec8b2508be194c1534e2b9cc6160c351850b091e143c0ff81d11c563a7478ac48f0a1600fc44188e121aa07144648b81162e11845be4e9d9cc60bec2d585a30c2e108c83a4e638a1614240ff8a530b1a0ec427f4df58e82088a5d8cff11cc6420a145c8690516227a5b1c3b111ad2b9e0ff8a5291af07f495748018a12142c40089508e9314242878df48ca32b141eb8bcc891f123c46b81ff0ca217dc2da85090a160bb4172858d14a639ec85d805f074a0ec487287491fe63c345b18bb517722ec401d8e9d16ee2d240ec8f1507fe02b457348d7891e235c2da8f4d05ca2f0c7f98f0c9e9b))) (q (q (ReplayFast.packedGroup 6 0x3dc55b810f05461434287803f004201a4284836b07961bb42858083009604ac5508acb052a0afc746808916d62e0480c8703031e1cd2041c001006213fc14586450c660e9c22a80f7156e028c286850f007e0084034850906d60f2c041810b15f22bcc5599123073a022422e87050919020e0008031007e0a2c7c980828147000427f83a70c8a18cc22a80f70a1a143c0188ab7007e14241b583cb13be0a2c376850b0146020c87981bd2246117451186f91d1a2c2a37cca75016a00d455c913f0e061be40958aa11b4205ac5e34ab994ea2b445658abd02562baa55bc00109fe0e9c32289df0a1214341b5828b0b6a143c55c8ab7204e06f255bc6ed016a142c00083a721aa3a3c5858aed21ae0a2c53a8ae115a22b2c55b8ac7157a1184575c1e50df52b86000828b14ea1bb405a85090a1a0e9c1b583cb227e1c0c51186f89573142c00084ff074e435474786450c66115407b80fd13be0a2c37685090a1e2ae40858ae121e606f255cc6ed00020a2c1d386450c66115428590d51d1e2c2c55c80310a122bac5708e1f01052bae37680bb0046142c00083a721aa3a3c86b85090a1a0dac1e5828b0062143c01e80cb0042019c03481d715d52ae65598ab702162ae258bc0c101762afa575caed15d52c2e5f28bd9073a2f72576c12b023a2ca2575c6f51dfe022455b8ab982ba2ae2570ca7521ae2be45798add15662b5c577839d0256079405d8ac588c21bea557c03b00722df2556c06500ae0912550c12b02522e8a53ac02700462af2511c1d71cc23caa4f3c0c321e92556012802715fd091601886450a12168c286863306d6115490980f704891c1638287bc922707fc74348e78bf242f246fcbe307fe2f7246bc50b1d1920067468bd68faf046c93747498a12142c3078f828ddb1bb45aa4717863e1b02384c6450a121434319836b07521152376c6bf1691194630b85868537255c0ca428b8a1214341d38ee8834b2f9c5ed84631659001601f80e3053500065a6800517a600040b68aec800b069459b800115da00148878b4d02ca2c8a0d2c00115da057c5a64001834a2c8c01e800116160a2c37641a58e2e2f3401e8001161600145e8802d01b606941228bd300d201c45628651017e022438487ad22322f2c1d18b3e8e2f00f40008b0b0516235a376cb3702ba2d32002cb4d000a2cdc40084fe800b2f3c5a6812b00022c2c085815115da2eb456280b5000a01ac1a9808687d700fc0218484870700f47de42a98f4a282c1b98a02834b036c881410b807a0a2a017c50b0a1a4ad2002c215043a086c5b287491719000600082a9173a03b40f381e3171a1bb45b2400187d60aa45ce812500022c8c06b802f01e22554002402f8552239c5ce400581ae00dc5e682a9173a0494012850b0a1a1c2c38887170ed60e24871838d17960e0c22e810b05460a941218b7a80030fac5e682a9173a0494012803f0fae237c388891300022bb401a86f51ce600bc5b28287220a03c459b80d5000a069414d8a2315890a6e287850d00564272017c2a900022bb407686470c660a6c15480ed0dda2e3428482a104762dea000c8df0e2200fc1548b9d024a00045b2802f15522cdc06c80f111cf0a145d6400191be1c444738b8d07d62f3448987d7007e0aa45ce8125004a0a1c88280f1166e00040028aa90dea00ac7398ac504320692473c2a9173a03b43768b65220a3e6c59b48df87d625541f58bcd0fae0aa45ce8125004a1dac01c8b7b11be019473048df804a0fac5e687d705522e74092876b00763d345e547d787120e641c687d7179d0fae1f588d7966e2d34400c15f1f262bb22c1c69705c50fae5a683eb016a14f457643eb85522e74092818b05522e7409280ed004a142428587230e4a1c3416f835716ca1bb45c681e707d60a0407882e300021a4434b86f917aa0e2474243eb85522e7407686ed171a079c09280250a12142c287850d219a06ec5ea806507d63a721abc7230e1a149a154c02511ae239c46f8357171a2d3409180c11e1e1c944008bd503fe294c17682fb05523de45bd858303b63c22400c357171a07a45a680c10246239c01288010df1278e0f483ea91e301ac043435791be0d5c38685090a1e23c4562802b00e6404c5b28bad05122d3409180f101aa035c122803f164523c64f183571dfe23c4576806b010e08543a48a2316c923c64f188f106ae279c5b28b4d0246410c511c21d1759278e46b80d111be02cc7cc8aec91e30a0485d8b6505122eb246fcb4d166e048c46f8bac900320042c148e7807223c47aa8b7a91bf03641ab870d01e20a0414490bb16c9235e46b8b7b11ce2e3411d8aed205a288c46b8b7b11ce2e340ed803911be009456289e315d5288e4738b8d11ae2dec11d8c8315d927a61eb808c93c7142428782150432408c5b248e7969a278c576816b178a239c0af8b231b422cda4f1c35712aa1c3401e89e716ca2d3409189e3005601c412280d5175a0a2407849e391ae2dec1ab8e7312aa279c5b28ac513c62eb24f3c03d03f60d5c77f85090a1e00bc85d81b920260a0410a8ac5208643a408d8b3715522c8a4f1c21d202925565e6891381862d3246fc38912250d5e1ab88d783e239822c1c50b0a1a0e2448985830e322f541c88e9c8e3307fc3518a528b070e2431d86470c82142c3198583179d0d5e5bd83571646) (ReplayFast.packedGroup 6 0x28e1d68001016a22040198aef069e00140188af90a1e14248098add0a2600ac02480b10c76142c01f81331d6a019c57181ef15be14d453480890f0e47041e5842509e63b743c98af7032a13841bc4089831e012402387370e5e1f440e390fd05b615aa041c04103a23ad44cc40338a1614348ac4031875e1d22002c48f205a2c5a000c6ed0216048c01280d9000200cc2258709079600141458b170106094c04487230e4a00c455f89e3158d02263768001000a0a2c06c8b170825020e3768001000a0a2c06c8b170216048c0448083224a1bb400080330896036458b810b02461c241e5870d006203cc5608281050e433455e40838dda0004019844b000a0a2c06c8b170216048c38483cb0105022637680010066112c002828b01b22c5c08581230e120f2c38c808395a24494018ceff0e1a2a8c044400581b20004019844b0e1216cc2d183f506a60d5c018808317c62e5c00281e7174d020e01880d90146020c0f581e9170d028e000850b07360e44400408386a6042c88686ec8063168c1ab8353000200cc22587090b660fd4121808300620016177803b071a0012041c0d90a16143c0eb81cf21bd0016376810b0246020c3eb8b3d000a2cba018c243092e0e3401d80330272168c06c835706a6000422587090b660fd4376810b02460f2c1d48031013639f405180830fae107c59980051631125e12180330272168c06c835706a6000422587090b660fd4376810b02460f2c1d480310a160bbc04d8e7d21ba107c24a8e8f171d0bbe000803307521bb45ee90c5167e0bba20fc025073617f420b87a90e1e442a121c0330272168c06c83570002112c38485b307ea0ea4018850b17222f8c0f4809b1cfa2dfc01c841f0722090c5eb441f8dda0004019844b06a6168c38485b307ea042c09180830fae2ce40028b2686af00cc00083570d4639ea1abc353000200cc1d485090a16125c2c3858b0932075c0fc8e8f06ae1bb4085812303164434391838d0e1a16121abc10b17422da41ab841e892f036424b458582162d9c2938b9e883f0d4c37684138216048c0c5435381b21bb406180c11721042e00080330a16042c121c4951d1d042e000803308961c241e586ed01b22c0c0608b0d02162c3c1c68353082e1eb439485a30b660fd40c5811d15f60014121435381b20004019844b0bfe2c0a085c6ed01b20004019844b1606030438483cb0a12143c1458ab502162c4438c8b050252062c3918eff011a085410c92a315fd042e000803308961c240858b05083a0d4a085c39101b20004019844b160607a41458ab500461bb401d80c102150d4e1c880d9000200cc2258b0303d20a2c55a86ed0076030438483cb006204e41a98ad3007a23a40fb8aff043238f40aa811d15522bea1a9c0010066112c1d48139006239f458080d904762c0a06cc0010066112c38485a30b6603641fa841b0b460004019844b0e1216cc06c83f5053718ec2d584f3094e1b2c14d42ef97d605a4597425391ae0002036c0bb22224004036424395fa40b40af8ad281b3033428785092026000414580330752112c37680310c8e18cc14f80d904a649c475a89e7007e010c14a8243164a2b5c58a8b1f07fe0a2442e42438dda048c1219046852b1bb45788165164d0a0e1c6876a84a7000437680cd0516094c87089e684a7000401980d90dda048c28785092026112c141824581e6090e386912481b30004019844b0a1e14248098955019a0a2c1d486ed00622c3c06180d9007e04cc59f8eb500ce2c3458281d700760e34085c1291e11036637680010066112c1458b0f0186143c284901315fe2bec06c899905062c140e881e316020a942c440d98dda0004019844b24e2059456940a38a12143c86f90131e55020e06c9062809707fc43240338dda000401886450a12142c286863300960eac1b5845513be03f41e590cd01060a2c0a8809b155a0914957858b1cee00fc01e803300821a442fb8aed13ce028c5ef8b6b17b22bcc5c0838d004e0ffc20940a3903e2ce40ae8b268107012c322850d000214244ef90cd0c66115407b80fd07560dac37685b30b460fd453a8749162e020c0858b9316ba04ac1298243014607645b8425380020eac2d185090a1a0dac2d983f50a16094c20d8fa881470eac3a48b930a16090c0878b7121aa2c6401c8e8f01462e3a129c0010756168c284850d06d616cc1fa87490dda2c5c07b83cb0062143c87b802100d23d0a085c0830dda012c00083ab0b461424286836b0b660fd43a48b170c8a18cc22a80f7079603f4018850f021600fc087802100d2022477f872304a62a840c54253875614242858fa905de39ea085c0010062012c1d585090a1a0dac322863308aa03f44ef90cd0b4616cc1fa829501061bb43a48b1714ea0f2c28590d515da3a3c0858b2916d6086404687070eae094c5d18f1d0bee05940ae8e5b15e63e6459d42538a12142c7d485f704a50a563a485090a16075c2c281e103b6162c5af841f16b5042e86b810b04322c540518b6682170d4c0464083809600041d585a30a1214341b585b307ea19144ef80831595028e1c78ac4810700041d58749157e433455e81e114ea1bb4095800107561d2458b850b1d1a2b1c01d838f1e11012e376800109fe0a2c051804b01763e4c559404b800200c427f828b0c8a18cc1d3845501fa)) (q (ReplayFast.packedGroup 6 0xcc40848679154209040c382af025a03145afc1e71e112d76214892f0776137425f813d0286246c7fc8429125e0eec26e84bf0286246c053890d021219e44748373250e252a405c33b16ba13ac405894096bb3a5c7df894d0db6253a405c33b0dd2252c5ad89390cea202c4a786db129a478448681c51d3224ba405c675125e3a640e081c5101624325adc33b0ecd2d5e325845106b600025a9c1b905e649525a7c1cd03e207cc3534b4d83f207fc14e4b49872a0d824b6c8ff063e25b25a1d23508a92d061998e2a96772cec14c827103992cfe2ff80c5082d2cee13682988dcf009409180c10dcd2cde1969006966719f42b886590d4d2cc60f691b4965301dc0504b2795ba185a3cdc09f233e1e6a592c33b1e892c8e2be8610963f196c253867b0d512c661d38b17819e109258ac3a7084913de85584f69627108c27f4b1186e63ca2587c0cd04c525be275896f161b16bc7cb452d866614b2585c4eb09f12c1617d82f915f613fa202c2f70699051e33a83730bca13541dd84291dea1012015c02b028d09de0158276907b00ac41e4a178056285a581c02b24592c060158eaa95ff00ac930487b805621ea21fc02b087d1106015844095fb00ac6974afb805639ba57bc02b22dd2bce0158ebe839700ac0e54af180564132577c02b1d690f6e01583da8e5b00ac3964aed80563fd21efc02b07bd2bae0158e3e95c700ac7c04ae180563d5a56fc02b1e21218e015886295bb00ac758472b80561caa56dc02b1d912b5e0158e7c95a700ac73b402180560082033c02b00cd2b460158e6c959718fc354452d838a14b2564c08107912b1e322922f00012b163298f3295831ac48ec452d8fee14b49124abf83a635540f986ac8caf140432b8267100d2af6322863d0c8618d48ff4a1d82860cbc68d86bf1439073e2f981ce8edf00ac1d6876e82970c9c0a54abb84b6466a55cc5e71d891bfe2f286fe850700ec1414ab786623f322c1c1eb0b05171613485c48b2b13542ca4ab58656390a0c2c32b03092ace094818a943b19c450e473d80761cf2018c6850061094e102825291cf103447347178b921c5a556c5af254d1de62f58778955317a47224aa38bca3bea550c4d91dbd29d6192920081e3046c07847678d0a1d9a534c6871d110b9e33182e69027198c409481f8cc641f214fc663053d13be218881e887313bc21c4a2384b6459a4f3c4e32015278e19591a88bbb17747a349998cc645c23edc6570fb5263e359916c92ab16cc82c40f181ae03c2291c6630a450a0e0618282812f00ac1b484371d921cac04b83f691d310a42358fcf0f421eca40bc14d102d238e0af8c3891af10c424c8754910305ac0bd8cf4904f18bc31a8484903f010c01f84990cfe1212400c16b02ce30ea3ffc3ab06d2163214ec663053911f62388e2c88f304c423c903f021e045423e90708feb029c2f0840b081216742ff8f648fcb15dc79d47df805644b239ec3910e790b76092828705b90d3e1a7838b06c11bd61c98029018604a437a47d78d6a09bc7ea47d580be01742c745378a6e1f942024757859a3f8416847558cb611523a4c3930736389a3a0c67f0cb63c7a14cc66305311cf601390028e77198c139829e8e6b00ac737879a8e1f17342be87548e1342e41694707805600fc78947058aea184237cc02b1a5e0d22376c5a10b6208da357c0a70656327a2e2c6550b891aae2d0923c8b8b0c74867459f82d605ec67445898d0e0cf436644c9840e13221e8c27505ad0f3e32b8fd8879b13b41bf421f8b8a087a111c3210b8e14040d182231c960f347c488290e7e0f3c3ff43cd879a0f646fa859e84470c842e387d50fbe1e243fa8741104e088c1e88f88879f0f3c11145858bde238a24bc32d1fd5123e3318e5c8913129c7eb44578862125422b402d89ae3a6a015c02d0056056a231c0371f41107e21486af1dbd104e2e38d9c882305e40b88cfa870731940ba8c22851336041448d9a86af18bc31e845886a735848028cee85df3e5425c42338bae08ca145c4f307e1087e28087f50e76087a129cff106361cf2121c4e509ce22ca085d13f07fe104207ac0cb084903661cf9248810740c48824045888a11343254031867a1d9a017c02f000a02c40188b510172438456d4031800a00bc051808302a22cc411a850f0a12404c000835b00621aac32381510b6a0c5c5a4850b159a01140198f8f01ea1e9418e898e810700bc0028082814700041ad86450c661162041cb43016e40b456d40458056143c2868382805f020c05e80bf000a00041ad85b30b46142c02280a301b200bc2798b1316862d3c5aa8b5700622b3423183d91f1e0fdc51b40a396a218ec32284f300661222022c083017e001431d8645008a12140198b50808b020c00280a302162d4c0228b12809316cc2d183f6808b02f40028045009200045a18b4f00622b341a784611f1e0de43c587b70919042e04180d9817e00145a840a38a1614341c340839576001600280bb016a2acc7c98ac8800b001444089e6800b143c002850b217202d4440808315e600cc5778001000a00c457c850f0a12404c56e85130c76142c3198adf0a6a028c3528a9e814700c434a8af8810702d4440803315de0004002803115f2143c284901315ba144c01580b10a160eb40518ad701062b7c29a88d11d6a266457182a513ad) (ReplayFast.packedGroup 6 0x114c21a8437175a0dac02c8b9c9687198c14f82970c9204e403dc459168601ec0334bd398f217e463f46618cc202ec0618c188cc3302c05f8d92812b040404a815a895b12b462980b3181505560aa8bd517a5123e330848e8e771cec62f4bd5817e02e45f84bd3981e02cc62f41558176030c05a8bf6812b02540aa4af198be17e4633409580ba015c0808b97012a2baa39dc8811b6519860b2816918f9123e614816d1a290556080815502b50f7e094811d1979031e01e80c700cd0a4680e901b18f10556047810102ae01cc578866104e60a0425284a907be0a440aa806701620334067824487bf040433084a90cc60a7c39d848f0c92116405483df09f613ac8be43df8cc212a40808663053e192422c80a9094a129c047827305020f7c5f280670162091657e824517a3364c2fc8d9895fb33342fc8cca87bf040433081570e760a7c32484a700e62bf45f283de8e7b02e439e4af18202198c14b8fd10c9209c422c81b91ed20d945788aea972f0bcc7e846618cc213fa054c3a701511cf6079873d0e212b1e6298ce902fa365a3d3c59f02ca3442256c0bb016a2fca0aac1010022014c8128f6915d5023e04781550202056c0808663013e02643d386a3076212b47d782971fa207e4324806708b2004c84247a78202277c2298649086a442414f4155811e040433182f71cae0a5c324827108b21494951408f8bee023c5e88b9720aa415c43d88e517c9023e5e981ff0cc6040456385f705ea2f441d8905520ae1e9c3218649086a10dc14f851f0362056c0aa808f17cd1e9e5e8905720aa0bd40ff81010cc611648228101053e198c22c836915fa1e9a5e9c5f7172d055647285f302aa00825cbc1010cc63f4414b864917b109ce5ea82f704e502a606780a881b30eac1a880d90ae20e02139c27317a617dc5cb8bd502720ec432481ff02020a7c0ad808f179e2f9e0338be58bee255c36d88f297a72e5c2fb8bd084e72e5c5ea81ff049a17dc4ef905520ae04e413982910f4f394c080866308b2056c1b287a684e717dc0808b970cc609cc22c47a78c7e1e9c0298bd28f4f0eac43280090f4e3a4c0504bd597aa19247e8415580ee11bc0aa4bdf8dd21b342c385a123012bc60298af097ab2e5c5ea81010bee0a5c0808663094e2f66822845897ab17dc5cb81010cc63d9c4ef84530d521924822829c95ef1ac42f9846f15ed0b8e092906d05c5023e02f8053011e45ac0d88ada816f02dc62f4bd3811e2bc25e8c10113be114c3248273a08a0a7a04ac2730c9202541ef4bcf8b1e23940334bcd87d24422594c5d916510e7e021839f00cd2f2e6268bc982ca338a5d6c0411759023610c808c978f00d46194bc5816e02f45f84bc39ada33f40b88c66977305b40b28d58975b2bc40108193053d2e8e0b6816519812e860b28c06973f2e7c64f816718792e7e0b2816b1a792e760d6809315b502a600480a8972f2e741408b970bf6375435f8dae973b04042fd8cd30d7e333a330c10102b6055c03989df08a6192421a83a707d202a4330836a9737038c0894b97818209160918244972711ec08b4b8f8bfe33425c6c1251ed914a62ea86590a512e1e1149194970304a479a4b7f8d121212129c2690636094c89d87da96fb315c6af817119d9104666e8d6102ca311a0b9c41102ee05840b98c2288230d4c0af815d185d0e0e5be841107052df661f8cd502fa35aa5bdc2f7141d0d8e1b180208a8f071427183730a8d2de60e28b77821234225b8c1c518e12dbe2c383a51d1a46025b5c0b519192da62148e111e15218e06683028d5f1abc210842310c62b4412f834a897310a426c84b896cf14242ea85ba96cb16e42d884eb24cd151e05385ed0a8e09243b2859d24e9124609084610921208e092828710452d76068860f075e1092576c09105b6001a208c15f082126be030920292a331046ad816519ad253e8b0879c9237005c48d494d820635a40ae8165189d252e134826b12c92506064806692731494843492f807e0104166491b802a09fa289c04103e6019a10ec21d0a2604b2486c05f00ca098a428c3271375213e01480270046305a426c32b066e26ba405c019003e084a3fbc99f04ce259a213c9af04ce25d2167c35b084e1142096c12d12a21fdc36a82cf129d1fde4a6812d0dae2542357c42308422b44356860f06950b3e42884a709fe0906589842115a22bb450780fd1ecd061e17b8346825b061c1678241025a252a120c241121a061c33b81c50d5e24e44978e99059d1abe2768186899b07142f38331040e09ac7b08e54881702bc056801700ba0732167c4eb12810906120880b1235090619e86e9129647844a68241129e161c2ad892f06561abc7c98ec71c4217fc70042418d0e0cf436685ab030e1ac4176824103820b3c1668637222e1aa2120c2ed0d0e0cf4366892f0bb61ba44a582070656029c12587471d861fdc7ac8938830f061c94d890c830f1f744a585e7038a061c4a7867b1f7e1b2c191833b125e16bc48d80a7040e09ac12582490e8a24e472787e11caa04f42668940830f061c36d894c830f202c48d826b064a081c3ee894b038a179c84689390492029c497412d8be604b49318938825b24bc05385ed07761374426884f16ba1f243e387cd1d2a1e8478287b10e3e3acc205838d06da0dcc4a586830be6154c0e09289121a))))) (q (q (q (ReplayFast.packedGroup 6 0x435c1a180c717fe151a063c0c716a103a64738101161102de2fb84a7016e1a0c3638b39016e1b1c34380a3094e13cc11a910f02021cf42b4834703f6327a05bc0a3088a113422585f7094e08d4358864b094a02dc0aa8bde816f08d405184450d621134325844b0bee042c2978197016e176436481e4816f028c11a8197089a112c29784f3221e309c06e86e90d9a31f42d7822701d21cf41a382b5173e17e405b42278bee052413d8c4f00ae014c5eb4197846a1bb43668155861a0cf4074410b81461134222844b0d62192c1498197097a311c0fb834c818f17e42ae8155018e2f0c5788dc91236042a0f2c64b061a224a05bc84f178e079462480b7044e047478442279a06300c6a0821d1a5502de60b80c68147056c81685f7046a129c05b80a3044e2f143748683045a13ac54f422d87621ac400e80eb0cbe0dfc11c4227814617dc11a84a7016e0ec40ad80730d6208b48ca8ee1044e349c37485f30d062d9c32f84c312aa21e41869052845b17dc25380a3046a02dc0ad8073050a028402e87d509d61ba4341822c850b17dc25380b70762056c04c84a9179e07fc1a6422d8d622bf205bcb43045a13cc275823502b6443c35885f7095212940518f69016e0334144808f128246947c28c7d10c6046c1a386c704c6075c142833b067a03a48298cc906a50a165e186bf050902de11a84eb221e13cc05b87a69687464c116c23502b601cc2538b43045a4654050808f067a487a57ecbe70cc603ac54fc33b22f908b6358823502b613ac5a186c9014613cc03980b7044e08b42dd833b153d02de5e880b715fa048c19d818b22fa1c8c06a903a96871be425284a909d608d40ad8073094e305465d83470692015c0298b87044e00245a18ff3193d305663c822906912f9e19e8c9f069908e61d8823897af098c3d3cbd10ad315a43d34bd38cbe17544494bc39baa17e46e54b3987623b8459c45698bfe17ec2b447a78e7a1e9c5e9435397861afc1a98f090aba312470b4bd586760d225e4c5f90bfe37fa5e1cbc3018602d46574bc3978e062c7848727183232a248dc3d307ae17e460d473d8ac217e439d454780023c2439e838b17ad03a6074808f123512be1988546846b17dc11a84f302ae04dc89184a717860ec45e284af07e240b45ea89509787448c09b85f7094a112c1f8902d013e026c4a68951173a2f0c061828904c600a41c9894103ae07ec5e48f08978717e45e14bc9984217e45f34bc58762163c0fc914096530eec3ce429181822f1205bc291016d25364a68b2902be2f22594cc4d02ba30d213fc2ed067a1d5a11ac08f0d6217dc25384f302b2055c09b844b089a111407b84a5205a448c18a895118be2f5436386c9067a305411a80cd0c962ca413f801115c532ee1a48347019a2bba5eac0cd17a9317e1a38c5f01292e3e21489e2967b01740564b398dd23e941a54afd95fa17ec5c74235846a2ce42fc8b3c98bf07ec1394bcb885219e44f14b9d9ac62e740af815d186125464a8894d18be2f2a4a8c5ff12a1317e62f8b90997317fc63b46eb83f21baa62fc15f02ba17fc61a495192a22e465c8815f02ba30a25c8cc5302e233a24a6ccf518be05c46b348e3997625344718d6891cf42f447385fb17212f466e68bd098c7059c0b58c2c987b33e40bd8c6297732ee465c8c3c998b01cc0504cc39ca63b5c8588aac895f43ec1b484ae87df168c2d983ee99831cac1b18c4e997b036c9084c19871a3064820816519412f1e01b8bc6997305a465c4cbb929a33925cdc133173532a66248e32839f064c0e74c9f82720bf2646c1fd04e531fe113822d0b75157e2d38eee8ab716848f443df8abe156c522411b87be046a63ec3a30709150e72485430336192a004d11d0012053a63cc65f20d5319e18e891e989f008456d835898930e5c1c88e24988f42dc32f81ba987f0a1c5c64c07802e301a607c3b11d9919863308c0e9877059c0b28c98984f02c47cc8154984304740948d22978f00ec5e34c19871a0e4c69f411b823632ec08f8cc297ff04740948bff19fe3464691821d1a2d305e6c28da7043a36f2330c0c10cc1303e33080c5017a303a54fc3c90e9300648cb456198ce158467e45699aa2059c710456182f636e22aec38d0e9105ce2b085690aba2a7a04ac09502e530560668879002e024c734890d135e2f542974879a32a2e1c43c4c0b8426301e00d814e97ef10dc219917c97e716a49484be7823a04a468e47578d0e1d5a4a0c03712812e76624816519bd220661a88811a6d2dae061839b1e111cf601480c317390a46060829086a7030c5b5417386a605cc61f817b19a90a166628da71b5e315c6c18da502360a1439e40b7816e0a421efc12307bd02de06280b697ab07f45e74b9d87263c2210bc21702590b8e0f1828705c5246e48d814e928300e401a8c26897b2c240fa91ab216d0a2602081ef00cd0a161448285050e360a208c429097904967b58125251907960f281df1bb10496138829e82370494091811b19d509ce01e8940848b002405040c7981e17e460a409582e610440b581671841023e080808f012a1db40638b9d02b5031e06383ad020202542fb815b013e026421240c7820202545ec808f0eda09cc140815b01322f5425484a5018e0a441224bd983660bcc14b4bd58202027c1148b42973b024c04f810113be) (q (ReplayFast.packedGroup 6 0x2bba5b6c2bb05552bd656689568b6b2e545c1823b15e908c611881eb03be2dca118cba703ba2e1210bc5b50b4608c4000835b0a122ef45ca8be916da343410b4acd894e18ca557cacd155d190623d81148c6719043194b3f8f522cfa29ac53511852ffe02c8057255d2cae2f88bc89297423c5e446058c0a2caa3bec331012116a62e685cf20a2430c30c41d58b5206640ea44bd8d6639e220ac4bd082a31540b88cea882b057c0ae8c2a85a3252c1684377871a0ddc3be841497f72f9c34c8e0c97cf1a5c34a8e0a97bf4a746cd4bcf979e0b325ebc06300ca0bf25e8ccdb02ca31125e7c33d05af0ba434382d69793186482e8616978b18642f7858c8277126c09d42d7a5520b5a5e1cbc91c2e17ec6fe47ad8f5a2cfa123c5eb048d2446488891f0992254a5dcc44907e107560ea81cc8fcb16a479841d58fca07525d1c6670ce62e8a5d8c135254918d61ce83951c29120e317863509052e8e33789e08bfb17f420b4ba1806e00d46164b9f8aaa121c4ca4b87886611525b4c9830db626123e9c66b090e1f4c34e425384a62ec2591c66b0d39160624b8a0a89c31734591446784d2119a1b3c6590b020d9a26bc4e109b6135c52e44e194c6138453d4b578a06179c860494f86e6253a5a1c4730d592ce632786551339094e19182528db3155436c4b3787760edc4f54b098daa249a57ec26b1cfe3be41584af18d5a11cc1a54ac78daa284a562c6d513ed2a7e36a8a2e8aa3019c56e87e48a5315c4294855095331b6c54549e98daa28ea04bc5d7012d255653b86db14f1202654d86db1539109e2808426853b10a433584d506e63dfc5b487c90f961a5424341cf839e0a72215c50508562022387c3bb1d723c2a0dbc57d0e1e06dc356494ba3160b5a145c373051518ce31d86328a5343ec294491d98b6315c628821d17e1246e33c826b10110f7e19683df1c9923e60cd8b4e82eb357c0ba8cec82f3315c0bc8d5e907720ec74548e784b64832319c6330c8e19145ab484d86a244220dbc1f7036d183603f8c0a8c0f1834303915c8fab114c1d389ca8f4f1a04354863705a51d7e1d585128eaf09b4741475586622132109c00d0022027c10982d48e9b0e5c1c58e2e8587039416181168e7b057c0ae8c2c8e27082c48e46ed98262e845fd46cf993a34ec0b28db6896312c461e8db4850b1754142455f95a20d321b1c63d08a108362eb855f1da20fdc106820906c51aae35586ce8da710cc3aa46d18cfa2ab2367cf8701211aae19a809086330cdc18c46a793360c74512460f9c1637ac1528d2c8bb3033c66245cb85da1ab22dbca3d021226ea2d2c1c10da50e0e2e483828b3f373c6a981651961160e307834c8ad30264069455d85d60ba4033454b863a0c7c47c45478cb61d7a29bcd2d02ca323a1a2cc6502f633ea166c33d0dd21d5c1a282cc8a5f17bc2568fee899b17c48bb422d845a0e5c1c58cac897b336462181651ab912c6258816702ca326a258cd3902d630e2256c3b1075a1862248c001072e0e2c5ee448f8b4e16bc30b44458d461862213cac50b8649e441443ed814e13321efce51166d0e0e2e1812c86a717a42e5820521063f9c2a486211edd0c661958a248473348411c8d5702ca32d2186c30d18ba33cc0b88d64861b0c34625816519c10c360af815d1865046e1f68dd2817f02fc4f440bd9aaa046a046c0bd01190b8e1c7849085bb252c213429989ba483a0f6c1e305b9076633a8e98830b13740c241a783b2069a0e7c1ed039d0926198824885271a242a542918bda3f22145c5e50a6d09c68e9859f1852059c629423982d205b461c42358b4a16dc1fb422d994a0e4465041e58cbe41e2024c3df009105ce8c1817309b6135c52f417394ca138453e4155849e249205ac0b501762fd208dcf6b03aa09c414c40ad861a0d02024d0e7149100be017811b2246012481680a382a2065a024c11b089617dc01787dd094e028c0b99123026e1ac408080f703ca13ec82d8f6900921aac76386d1015a0d0c19d81592392053c2378227190e1a5c148819107da03d61908c66815b07d470f876e8147129c01787dd023617dc0569123205a08e405140ad8236112c253802f0fba17dc89180ad014700bc08d9123094e1f742fb815501ea08b405140ad978a0fc420e80ac81eb0eb407a41978706238c35f83ec8237046c017823482e70ec4770411b8bee065c01787dd06322f140ad828b019a31f47638bc7044e05541f4809f04c6218c0eb81f50236321c7b48cc9052205cc1f68f090db61afc05a829305c631aa18cc28b005e17dc0f2419782b60a2c066802f0bee19ec7df902d02aa065c0ab807306760d0c08d8c87013e098c23981f5044e1a9c258814f01aa0a441f686bf052643c454c87130e9a160a149cba3183d0a4669086bf1ba50a2e0ad802f0fba17dc816834d20ae028a142c1af0a6108e65e280a2846b4a6c71640ad815a028a116c3b10faa109427d40a3814617ec113cbb91bad079627d8197894a3bc2085c10b0d9d055601784fa82171b4431f831881d30a4425640c784b2095400440a3891e2b1a017c2350146054401780a308960a2a05bcc751b1d00be11a80a302a208d464184eb014617dc25384f3046a443c05b8509218a08e407485a30b6a08dc22585090a16143c31d85ab0d9a17dc11c88e721723cac0008029005e) (ReplayFast.packedGroup 6 0x1a0c2318a3a888b07544f682050b920e3451e831d1e463b7450f832309a628cc0a183bb08b6189c2224517871a28f42f881d513da25dc134831d065649348f0925711ce1dd44d9840d0aaa1e843e58a291e923acc51b8a330d06287a231c9b3146e0b6c53a444583aa1c6c4f641d5871a28f42228a3906761ba451b8a29101e26cc81b81d50ffa029c1988b70888b111436d8a3a888b0e3451e833b005e42a42d88ff31452029c1c68a3d0dd228dc4d98abf06620714638842f9f2613fa1c6c38d0daa122451d438d94520e344f689e90d863f1c4bb831d136619cc27383de880f111427f438d871a248c4d986d7147228a410191f9105e28dc0e08f3f13d10e3636b8a391366096c2e88a23034228a47d888351e361f2c1c685551e92145c51b91ed14690e365148fb1106a1e8405385e909ce1864309840d0bde101c51b859d201d0a6608b80e5114d01f63fe807d015d061626e83bb0bda029c7fb82070656050c55a81850eea1ddc22d80c11d2a1e8438e842f04960a64759818903b60e3408e846292c305640ab902d0556238a4a6c67f0cb610c42d949258bde3c845108612921f2bcc5934643840e19d40e292b28c633dac59d43e78c62190c22a417982da05e21f0c3e707c216d2404c70912ae202426b450b9e0a208a26bc4d70a1523a626c84e314c5237e504831d1305229e15590991d0503ee210858712c20d3407d8adc8d5f17242e389248abf1abc211842106ca157a449c6d713f1215e36d8a6488773dcc1d091591efa10ea1f6ca2f13720fb452745ff814e3a543d08eb30bfe455a411c66d1ff9204e1db8ea69013136454c45098a1229522b6c6790ad91eae5a1834c80fb01f42da47a9a35e1a723c1d0090406391a1c0c9c5038a29c2085c33b02150d965ae8364844f0e0438c8695044d1d3636d8a38844f3e9411344e589ce28ba153c4e5054d1c661c08699190d1c264ab8808897b140c1038e5e8003000425e46038002180a302c0010c09084e00082128593000416446078002181a366c00118fd1b2e00091268ca300045e9464b800241ca2a1c0010a85191e0008af688f3000423c422580020892322c001207d18ee0008ac0808b00040224277800209da319c00124e518b6000889288df0004237461f80024572223c001088d1856000881280ef000403b40eb800203aa308c001214517f600090708b77000480642d580020b5206fc00101bd16d600085ba8b67000432545ab8b92171c49445a397ae08ac212458785e60bd4579456d8a0618b455b44c5898a12ba1d6c3ad000d0d961a186ac83730d940dc453f80020d241a69121068114d63d591468a1f000433f8f590e8211e406cc0d9090914361338ab68a172a6c26c8a888a131b6c52b44c5838a1246315811888bf09ac30f43d584d612ba1aec35d173a029c1ea8bef17da05745f8441f8b9a185220bcbe717f6386a201c267095d0fbe771825b13e50eb636a8a9a874704244f38ce2871719d44a741ad975a06b21c0c38118c205b40b48c368703243c6e8435d9d8e2532161c32b144d05d60ba816302d2336a153c4e714bd0a6e1728756852b18dc5654231873617f210bc2c31331075693b81d483a309ac92941bd872a1d320d2c679083d06565a981bc828f135447441198cea3f4a024c671143900ce2e98a168057078c4114001959a18ec2d5802b0c6613cc36581950002001620d895680030014015863309e6046402485ab0c761b2c0ca85b30c8a14fc2628acd000200cc1ec814706ba2b3a0a3c02b000a2b345ff85ab00a60164212800d11ce028208cc043007a191431d853f159a2ffc01f8b2f15f22f742018bea8093191431d853f159a2ffc0218041007e142c5f48b8317b6069429a402b959a00145ff85ab0b4618440154033959a142428588ab11521564453402b800a00041ad83ef0c6600fc01e8217005601241e98294805700f4021800106b60fbc5668bff17c62be41e988df11410016566863b0b5616cc32285a30a16143c319802b09e613143658195028e0a9c0028b5915ea106c309803315de42e47c78b450d2e293c2678a94800b0a9c0158633053600cc24885a30b56184c5578aef075a2b740028001005218ec323850b0a1e0464099870903a208c478442a7854e00aa1aec6d502e50a9e566850b0a122b9c2c341478b5618cc015863b09e61b2c0ca80010052168c285850f16aa2bd400285f700662f6c01d838b028e2fa43098aef21722e945c1823102521a5c2b64147800200cc5ed838b007617dc5aa8acd00522d8c38c8a5308be2e545d281d703f204a486c8857205a16d2015c6330a16143401583a3070100ae32886cd00020d6c1f785ab0b4600ac5ac8b5107a61844024cacd0a1614240248a47054e2932015c0050ca21b340008633092a00ac0a383d30d7e2ed20a3c5ab0b461844000835b21c60fbc2458acd0a16255c0ca802f145a0d7451f8a4d028e28e21aecacd0002142428583d3082e291c52687a9054e1e0c1ae8bdc8ca3194431946cd8c66085e27d8b550ca22fa40008be10726001456680290c7616ac32385090b46143c862861115ea2f6c2fc81950076001c27686cd0d2e2e9480b8bcf06862cb441d8217172a047486f90bb16a608547ba4651959a16ac28485a30a162d8c328441787a6105a573cacd15ce160a577c0d1075a))) (q (q (ReplayFast.packedGroup 6 0xfb411085cf0836431c0428bb90c5905e60bc8c071d9620ec5ef86991542183c0e785cf08c505e66af8d73188a05e434c81651af235dc23e8cda844b13645c7420984120f34000845b06860cf41268323046e17c412d825f249e3b1c1d084d305aa193c1038225121626fc18f8f65014e0dfa112c2070286146c18f8907044a242228dc143156a104c4d885cf218e118e6d584a9121d08de19e8091046e105624a802e86cb17f475642d593aa27344e282070286089211bc323067a0004104809109f213b426983cd049a1b6c11b814313a908de36d89d5139a2714103822588520d72104c45b06860cf4358867b041202442ac84f90d521ab427f82a90d9219640fe83650832175c2c5822507f23dac93b82d5046d0f36275845b067a0e848ed921c874313e401784fb0122034420d842104b62b7409b8aea86ff315c64087450d32393c6478eaf1c5a1cf21aecf6507761f143a242918686207c080917c80ef1564585400188b60d0c19e833b0646000403b8291163e26b2148c6db135501de130825b04be01dc4d689050406493c4d185f1049a17244d085ed014e138c7b287470e960a4476187fb064225742c483550f4a0dcc2439299081215544d3840d23f50a464d080a71d8e0a447168c810d32323a148c24d1d8e268408d80a709d62b9414889a485531eac27f400180020d0c58f420984b6098412f807795be1eac570400186860cf419d83230002096c10487a500ee493c1aa40778b121f74763825b049a493c27580770276105447186bf06ba0b6c50582a902122c721aec96b1a9625a21aac6830be21ac48d28553155a15d41bf880b0c090aa648f8a031426080c2e4829084130cec00082090d8e0cf42998e710cee493c50f807706aa282c1548a0314260424053814686ab093419181c508c61a5c34c88251e92029c3f489fb13fa1ed455042098002423419e86b1039713e427d8e2d0c0e066e11c86bf023500061a1833d06760c8c0008e710f4a066c00381c5049a3b1c50080a7104a1a5c636419b8db607147638a03014e31bc35f8c7280ef0aac276853880030cec19e83430fba3b1c1ae8001238e4694745801b172601dc1aa83a1044901de00f890d0799000619d833d06860d742f987dd1d8e01dc48689af08e6066c28d8e8b24ee007c00b801b039608240008c068a371a0c2f9851d0fb9066e69386830be61f7428d819b0a3b154c3208209098313ac3a483cc83371a0c3ee86b11d16066c00f8017003616cc0e582090982301a03bc1fd06760cf41a1835d0d0617cc3ee8ec704b201dc2ea86090b222b4c8308553003e005c00d81cb06ab08242758c06841310542ee8aed12e101de19d833d0be61ac428e8209074a349c28f85210d9a01dc7408355239a0f22290c7dd211613ac1bf874902b1147e04f83f107ea14948cf4209867a147434185f320c2154c104857909fd082619e8f6b041208dc358801704b20cec1448d270f36147c290854301fa2fda28fc65f10f114762f987dd0d620ebc694822520c2007c00b81af041216d411b809f1ebd08962f987dd0d623bc42768e8121f61b3411291c886bb1a0c2f986630b1246942a983a51a4e147c1ae85d50a610d7628f829705561a0c2c491a50be6154c1d28d2703fa198c3ee8ec7161e11cc29885d30a3a17744fa84ed09d60dfc500874906b914c63ee853109da43ea28fc589234a1a0c2f98553074a349c0fe86630fba3b1c35881b50a3e14944d78263161e11cc2ee84ed09d6192c9458a010c5a0d744fa45dd89da167601784fe8b1307bc31845399d96055a09dc25f04c2096c3588c070e921834830883b234a182c302857515a6191c74080f70275118e1a18d8708c63e6c682815d1add118e6c38c6d02ca341222dc343067a0cec01f803d11ca116c3d2840f10d60714231889d0e321b1c47287a50db6226c9278a1f111622340ec888e88c7103c33d8a0688b70d0c19e833b0646116c2318539063a0c7c42d88431f5a3bf443e8559893e00ba29cc46310fe0c7c4218efd0db621f2231c8e500b20934231831d063e081c29c88dd10ce215477e80071dc217743b688d48a7309342ac825b0a7115661038853171607142f3838d0e8e1a5c8d9453980a6015c02c82631dc214e436d88608a73081c020876d0db6236c46981c50ab22ae46c6815f1e01118e18f867b040e118c33b81c50bce0e343a38ec30a72155479b446391ca217c4298efd011e236a22dc24d0646116c23145179b5e32540b28d3288c70cf4126803f007a046c275886f156a21ca22dc20711ca132471187751d2a3d9445b444592da0c8418e8918871b0d1c1a683231e790d4e2fe811686370cc45bb430186360cb41a941d586360f7a0e7c8a3071a28f40ea89ed088a073c18f89230602118c51c4301811e11120e7c1d513da0e3451e8445039e26cc13583270b3a0c043b98f050eea1f2c28b845b1476193c2c4866d23fa28dc34187dd211228a42698a33236e189c4f1459d83aa081c4f6458988b628ec1c68a3d0be21d320e7ca690d0e0cf42c491f104da0b9489181ce8a2f11141c68a3d114616fc2e48a391246118e2f88b0288b70e3451e867b16f611160ea89ed071a28f44bb831d04d2111451c802f14520cac103924d0eea17fc5858a32888b25dc28b8923145207544f6831d071a28f4222867b0d0e) (ReplayFast.packedGroup 6 0xfec38d88cb049621ca200c5010a0623421fdc7a51112029c446888f06e6133c2ca424b840e179433b81c5097a06ac1da8e23063e21120c2d27b09be139c36a818504b6147a0c2c5210bde238428185b10bda20fc191805700b218642aa858d04960a8c19c9285113e21a41038feb063a1dd43e591bb090e22c44648185242a13a4467424b91c2140c02a80571106398c7a487e30fd61bc4125885920fe3a7a125c5ed0086010410188b9049610041fd8df68a4317b4021801100ae01648bc88590406147c5e4894b205e0e8494988d9116218fc111902510d1147e42c8043007a13fc27d84951192147c1d083391fbe238444f88411e4d147e4648343040617b4021801111060d04875824510d24a4c05382671cc60922273c8f30646010c00884ff09f6125446392251062393c273887f0a5a23742f7929322f2091442a92ab1139139e19c8fdf113a125c02444dfa4f622f402b80590daa22fc22d88e51655136e3d281c510d50f3613a8f4a878f31c46f683ff1bdd0df640b84f0848b18f431f805500a6015c02c84f123be05341be824502b10e8602180410bde1a2a186c043007a00fc186437b99ee05b40b48c308627033c05042ef89d635fa149c66f0f45064629185b282170c7c47a40498092262c0858973032213ac94d87dd12c62654103832b0bce09ac0e2897f014e12bc12589850e8a482c8ee4191933a255c4bf804913160bbc2328979076a171c4ce85e909ce042c4b9832f03220c4c1038293132a140c72382f08527081c2f4832f0d120a4c49286f122a90c4e024898b05de11944bc85c709d225fc4ce819110ce0c4c4ca837b0bde15dc48784a109f10c4e1da84e7021625cc0e8c32f0a06074417842ef92fe042c4b9899d065e261491288351d2a1f2c17789790626106c1038f65049a40bc30c85ef173d0c4e4ab899c85df255c2e3810b12e60cbc91288311c9e0bbc28085030b3626444ca831f0bde15bc473890085df0ed40858973065e48940e8d23b106901260e8899d12ae0c4c4bc85eb05de01244c2810b12e60644433814309be1de41d0866f132a0dec81985ef0aee243c25090c68743137c0a186c51a3620c435f8f8a83a301244c2810b12e600c44b18ea1040e0742189c97f00922614927899d05de133c2e3810b12e6136c0a1871b0ef2188437042ef82160cb44b9404985de267408589730bd60122177cea1021625cc43382ef099e1aec4bc820d1202081418981d112c50c4e94491e1132a25fc594800685df3a840858973028612e43e481cb12c64a248f0899512fe001c33a83bb0b7e253a0e5c143085209ac19381cb0d720bba0e8c10b12e6050c0e887770dde085c4c28ddb213d083604f919301fa03dc10683a108320f32085c3c710ce0f6c4c5810b133a0c4c4b084cf12f2255c863879724290f1e43383db1316042c4ce84df12ae17ac1e38979218e122c6d5851f12c639ac41987b115423bca28fc3391bf62b741a443c7821626742f584df027a0edc2e384cf09761bbc41b8e6b2012258c31186211fe608048c4410b90ce042c1ed898a82170c545ad8149028a0644433810b0676133c374827b12f22064660410b867625fc0538767130a1ba44ca837309c617942ca898b09d60f1c94d810b000e258c765810913fd0f1e27587dd132a1ad40c888670be2493c74b8985107a16d41e3897f015e38dc58844839b7e328c0b28d4289031204241843124520c2a28ec12901822d7a28dc73b1876220223bcd9118ee057c6b8446d9a6205746d6436586ca11dc716446388da461a08cc37302310d8e3178362889b0ebc289441188621f521f8c2ab07db448c16082b7089a11b42d943cda4662b8a105c20b0fde3b4c0fa809f232603f457d83f1089613fa13ec27d028a3e9a1d0cae30419090624f84ff09de127c120437f8cb6127c185435591c612c4187800885ab106c93d429584061bfa148c637052a1a943028fa8846f13b427c400186862c7c000422185b6347a104c1091045067625484a515b905e60178b0a8003000419e81790556453c29c417982f23b1c0cd417989d6000209dc19d19b50006104800106860c8c09d8179063a0c7c11b831d063e088404786db131508de19d825b052223fa110c207049a298c4c489451eca1d1472781010fc20a5c09e822902a505e609d820900020934191817904421b6c8d1924f14c508868d18a6482f304ec104800106760934191817904b6388c3ba87731d2a3c1410384c91eca298452c85a506a905e60bc925d0e8905e60bc82071eca298a0bcc6db1f72299209dc001041209ac1268323028604ec0bc8e7f042e088436d802f09f2134c2c986b7156a2f2c52f4221800e19b4327826b09922ad411089e308522972110c4d309b21f74541417982f2085e2768eea82f3000410486bf02760cf419d824d02f23e6c4b04179863a1afc35c81cb16d2085c331831f02861ac4191823911c6134c36486c70c5a05e42eb8813039d072e33c841082770824000824d0646096c09d831f0d7e493c0bcc14304d6081c79c87750eee3a543778f65097224aa09dc25f0be217dc00081430412116c1a1833d06761ac436183231cfe1dd43b9873f0f62493c0e584d30d8e3b1c2c984cf0d7605e436e87f10e5204ec6af8d73188a04a4923413b84b6081c92785f10d620934765813b1222)) (q (ReplayFast.packedGroup 6 0x103402180a70dae1b5446288c7083616140e788c3076a0a4a007c005018d003617687a6800b010c01f8eed000a0614007800d09e613a40a786b5008600fc413818500121b0c02a8057245613bc218830b16fe16ec17e834d068e0c3c009841b0bea0f82009c053001a004c02c842507921842002c009030a13cc91584ef08620fac346800500ae015417e818500a601642128053001a05641a6825b0141031e1218008807b010c0208fb6801306dc0c280c70426106c4d48b2500ae015402c80530012239401f827f078e239401e803f11c60c3435f813b0496133c11388c08427031c01f88e500ae09fc33d86b1030a014c02c8425042609d4854833b212a16c42d784f306920c443248fa3052109d61e388e500aa014c007800d0022004c02b8059001213ac27c8559081e236c462887d07aa1462109c059030a014c212803f007a42840cb809508b6084a063c8e500aa014c02b8059018e17c48f0827504b6239c81c858d069a0bf483f8e5916ca002213ac0c70be247849278185083623942068275052a13ac50f8b6524d2481c74b84f9131e199417786130646103c1d9813d0aaa0a2c45b88c310a621d405384e30212081422f428b9e0221bc43884e305150a56472833f11ca0d5445481cf108a228412585c905290d562e384cf06aa0dac1d088b316ae1f246a743a18a06133c2e385e50e1e3f2c438436b807a00fc45b88c310ea04242f680a715aa1c3a1aac36b06aa080c429436b8406211a1aac4cf0406212414e8854867f232c42588b5114a1abc43982031f9509d606391e1030a106c02a805300ae00045758275068d031e0c2805300ae0164212833f04c6000402a8057013e05640ad8347018e09d608082fc818f015402c8275253613ac063433f80b206140298425067e416c02980571f82015401e803f00b200240cb433f80b20614029842509d6084e358818500aa014c02b805906921b2419d8009042605620dbc1b7044300f401f819a836f0cfc0c284f3036e0d5445883a10442133c4674221867e0614279805300b206dc1aa836b247e109411088c8874300f401f859e844322fc02a805711e600fc22e84f120f621a41b988e10742220c17e810904410dae021803d007e370c6a38165194d0d5620d8be511dd0cfe24581b711e61a543498185081a010c020801317ca23bc27c841b09a622fc45883b5067e233c91f88c9051623842a785ef0ade154c8618362867f061424581b717ca23bc20d88b109f201540298043001a004c01e803f00ae016425984cf07920cfc218922b06aa121431c868d0c223a7a19fc4b309e106de27781b709e213e216bc503129e1fe20dbd07b1cca21a42a384ef119200fc2448883021206dc3b8889f063a0c9c1a08d24836f0614029801100260164212836b1eba06dc12283ee8497073c084886c844f232c1b988b4830b089c0c2824b11de49ec4ab424b844e49ec5f24227830a0cfc1e6800d05ae003c11384fd09d6053c01e803f00022542113c3cd0746092c16b88e5007a00fc02c8007044e226c47288db0086003c00684ed09d62314466814f06e62a8c0a186951af50f361d182d711ca003c00683d111b613ec27684eb118a053c1e643d1805e13b421c800f001a00f401f814f032d0e8e0098011001a003c28c824b0db622f2125c00f001a004400983c70496167428c424b878e0b5c47284fb09d6092c46288c3111a230428185bf0e35092e00682d7001e13ec275814f09a6092c1d183cd86e60c321d1c00d001e053c472803f0f4a232c0a183bb0852427c3e387cd0f621c7c1d184bc878f010c01f84ed0a210cfe16b88e504961d9c19f83cd0086003c006803d007e029c64b8c9907fa0f1c70e43cd801e003401e803f10de0f8c1e3c4eb029e025219fc041007e0a8c19f42d784962394020803f04ea0b5c19d8767067f0cfc45b8b7911650cfe01e803f078e029c2708109185d0b5e19d824b04ea239443a8043007a21bc05383c7192e0dcc3b384e084eb1a1c19f83cc8497010401f8323049609d4198887d0d0e0f4213ac3230496100413a833109b509d6008803f125e09d416b44db8db621fa200c3230cf60f3419884bd10de029c3b3840106e6137a125c24b0db60cac44d424b8656092a25ec8e5007e015c13f88748803239401f805704fe21c2125c89d11ca00fc02b833104fe21aa0c2c1850802092c25e8f230d0e0cc443744bd866e22fa125c401030a12f474b84eb09b6092c45044db916a3c8c3438f4511ca0edc267851b09b6193c46e887f038a139a28dc5c700ae3d1447280590be22f241268f230d0e080445b8dc110dd136e26784db09cf01046f944db899e171c74b84d31e461a1c8b185f111ca13847b187c90dde207441584db0e2e081c5ab917910a5138643881c5118512f620088bf08021b5493d88bc878f010c020803d078d10060c2803d007e146c20084bd09c20fec62b44e1807a00fc28d84bd02ce0fec61644df808600f401f8c3302ce317225ec043007e0ffc0b5817b19e5100601e803f030a146c0218db108020ffc0b28d34880300f401f818519120fee35f84b084973d1447280571dce003c006803d007e02540a787ff17e640da0c2c05700b20614472824b00022caa125c1850be2239426f832309c20b5412089a90802495c22d833b067a0e0c30c85550bda) (ReplayFast.packedGroup 6 0xac5ba800302620aec5d4808b175602a40eb81df03b62f045c48055019203bc5a340a981b62c1c012808b1756000c0158b750072039c5db82a3009a141c28181c70e621cdc05481f701e62e240d38bb3073241a437b8ac301720b220d3c3a701a21c1a079c003015207dc15185070a0600ac5ba81c70e62036c583802501162eac15d8ba90072039c5db804d197e2ecc1d38707168e032c077c16b15c902a615185070a0600ac5ba81c70e6639cc0458bab000604c40738bb70a022d840d3821501de0e641ce8bb31782015c0ff8b890152086456140ef8546141c281802b16ea071c280800301b61ce43f98737160e00940458bab026200e40738bb7009a1bdc058804b17821a542b540db81162eac00182c1056e2ac4223408b80060aec5d4813100562dd40738bb70a0a140c280839501162c1c06d81ed03be076c5e08b8906c21dfc3c5823f15ca32341d28baf06f21174088408b81ce2edc1ca800305762ea40158b75054601342838503069e1e1c3bd87370e2a071c0ed823f17122b940648f9907d9000e0158b7501ce2edc15185070a062e640ee81c70e661e0400180f31755000e5cc802b16ea077415185070a06071c3998e7303e62c1c0d48b610eae039c5db87390fe60e445e0870d1dfe013449c83e5042a007c88483cb013e03bc5618003011506a62838501050e06a20f9c0e7176e2e6415185070a0600ac5ba81dd038e1ce43f9839117821cc4390812f03da2eac5a3804d1e1e062c5c480b103fa01520f6c2a30a0e140c0158b75038e1ccc3c080e7176e03ce2828501169100ae0738bb71562141428082bf058a0b2c5cc802b025e111c5d5839506c21e1c3e88391178203cc29185b308621b2a079c0e7176e0afc5cc85010a0a0b141658ab10056111c5d5839506c21e1c3e8839117821e043bd8029025e0b1c5d4804d16c2078c5a381ed0162014401d816f01e62ebc23d8bbe83db07cc569844d175e2ecc01d86f480570afc5cc82cb058a039c5db82a3160e1d5c01587690fda0d6c5d58391178249040f68b608723140c280869b03d60e742b5435b81ce0d6c229402b960e2e6455885010e1a39cc0158b6103260a8432f85b300422c1c5db8127166a01cc0ad434f8a0a14041b042c9a05a2b920c8c16d177d047623a8baf0076013409183910f2903ce0b08fff1669039e08e8b0705462ac42838503168e039c22484430c8a0b245cc8757175206445c6828716c203cc0e383f116ea49045e040f38e661c348888b35221e05bc5df40e7968e047458381330546141c28185011756039c15f8b75083e0d3a073cbab01ce03cc5a3811d160e0a8c28385030a022e640c884390cbe10fc5ba834f838e1ccc386878122220d3c59a8baf08ea441a21fc2a3054230fc5b0443981ce047422c4191956207740f581e316ea2f045b082c505960642073c0e708c5107e02685050a02075c02781db06c22e243c082450e463ecc5d940f3823a2c1c151804d0a0e1414281850105021d5c15f8b7501e61c2c38887310f0a071c027836087e30a8c55885070a0611242218645173207ac0e38b75058a0b2c2d943eda07a2cd2091c5050a06117423a8baf07220de208ec3ed023a2e6455881dd02462dd21f6c0db05462ac428385030a02112c5d5812316ea071c3998781069e41bc5d74123858a0b2c022411d95620fc2026cab1168e048c0958129023a2c1c5db8b99163a0fb45a3811d163a048c58380db02562edc02685050a06140465e90b508ba112c5d7878d1755103e7278e3a880312bc08484e306e612421fec5550b950fbe19583bb09ba050c38d86270c3a188431491a087d7106c16a8bc5205d0f8637290ee87b7136494b43d5a55a3e221a9c35307a338b41558f66879b15f420f43c7a33a238a075d17d01d6055a1d1c6550c9e0124047800680c7448c7168117022a2af422a8453003a018c4e143a18136003a1bfc41b0b9e17c4863819d0c2d0df621884ed06fe11fc3ee8e8c86d746640ac429591ce0ebc8bc429386d617bc149805d05290dae2f784210e090d560338bc8867f04cc12243338ae619f47c6420d84ea283a002c00504190676002819c84170014105430f800a157a186c0050b0d0a56002890e81f7001407d4293800a1542148c00524090a2e002855c84ff00146274277800a3302025c005009509d60028b04812f001404b424b800a1cd2122c0050edd090e00287de844f00144894221800a09da109c005157500ce0028032836f00145804185800a21ea09dc005087d031e00284408143001457d4067800a2bca02cc00507b5015e002872c80ab00144324053800a2b8a021c00515c101060028ade807f001456e403d800a1caa010c00515b5004e0028e8680230014010400f800a019a006c00515a100260b48c58800b003400280090bd2061420d80130ce2003c2068043066e402405388350f461e8436a83b5081222ac1b9858511510016110800500121b0c278818509e6004483d885c8023003c00480130ce240244188e4f10663c1411080050d8613c400680430022125c445824523ca4a4c437850d116d003602980090442255c0c284f31176004c00280090d860104006887d0a5a0ccc46d92251f6a00f4368883110c216c4727837d092e226a006c041007e0032029c6d70011004e00288b3000a002419b800f030a)))) (q (q (q (ReplayFast.packedGroup 6 0x276c0988077139d04c636b89dd0db6276c33d85590cba257c32a89c10b7e0eec26e83ef134e0cec5ad86e91392275c21486750f3a0b5c101826510ee04b207dc6d501b702a44ed40bb84821b544ed401581f613fc08080fb024e1f9481b849504de18647418139017613ec00a843309e100561378b4d053e198c06d84590526084c00a9050824f03ec092c19d09fd048e17a82f3001d03060608c10823b2e5c03341138b720844107827e821b0234356410ba4620faa079c95712a903c625a84d681df33b45fe8cf119fa087467340e787f64a7a072c9570a11023604684fe81c714042818a4481b718547f4868e81af1b54024404b8ebe012c16940d587de16f4103814308520f6c8f7835c819b154c899854c8193133427840c58f121d6c7f88697079d0306602816502ba2fe429e8c08817f01a4176834c817701a420240b984d6081c2f381c51e923c0483b87eb02e24942055c2f905f6019c0348407069902a6034834d080e01a41a6808d85f60be4033408b8c6e23e2044c3310c85020e2f888e680f309e400d80e305a101c61e6894a80df0a6c092406d9b3633b41528d8880d3098412f82d500820c3c27f405580aa0c8418e890480ab042c4ae405180ae0914356404f86320cdc36d82c2809b0da476b85d3215a0282023c10f022a10f4072863a806b13b401a403b892a120201cc03d07e500de34f90c2806b1a1476a402b80760e3c28e40298952003a012c5f71629005600f81b8800700ac5dd803500523e6c5c48015176e00945d580370006112c5834003968e2b0c5d983d7018600945d58003163a01347d987230e4e3bfc3868791017e02340788231042a2d841408939178100de014803500f240aa01acb47000600dc58e4029968e000c01a8b1c802b2d1c5d98399002a2c1c0018b1d01ae00a43dd401597660e640018b1d02ba059459a8ae51f362eec5c481511586008c1eb87ad002900a60128bab00062c7422e846121f62eba012cb47004a00a45d9403582ba2cd2012c5010a0a009401a835f07a62eea01ac393176600ae5a3802980062c740ae8165166a14f457240258052000c58e87870efe1cdc5a380250712013c1ca8393072e2edc5d98bc1006a2c1c01580cb006f0594572403580062c7401b85070a0a035c36f816500d24124572402b80062c742838503026e089c2898b9906122dd2012cb470ef600a400ac003163a00dc026815d02ca059c59a8ae517523e6c5c480c100a2079c0ed81e903c22e645ba8bc116c2064c15c84f480072d1c0018015176e43fc23e8b3502c62efa00ac00305562c1c00a8bab009a0e541a787810ef61ee438a848d22221174045401580562e240268b47002a1c9c7874015802a2ecc00185050f1e0094716847d08ba11d45df8375175d00963c7800305562c1c5a38025002a2ecc0158b89009a14142818bb7073200d45d7806f06f244c45cc4035802a2ecc5db8399006a000c155803908ba43ea01ccbb7160e440459a403580060aac583802500562e2400a8bb3018a01346e390ff1d962d1c5cc8bb708ba079c1cc80550f7e1ef439787d105061dac0d48391175e00e45b08bc116ea064c88a4015802a2edc0018ab108920d9200ac3a700562e24001804d168e030400a803505562c1c02381311732079c03683e900de2ebc044910d16c20e744268bc080df030401d838f16bd01b600182ab02b5011e00182ab001e3de40678152806b00940118b07158604bc067800e802b075c030805d168e0e9c0158b890006141c2828f79021e0aac59a801501aa2c1c01a80251732012c56b8bc116ea0e7401c80ab0dce2b9403786de806b005401a8bc1089a2dd411d80ab15c900d65838b3507221fb4386812680572d1c01580471732000c01a8cbd160e01b45db833f1736075c0fa8b3501062d82036c02b000600d465e8b0700e20f2c1f48ac300da022e7658b3480e300ac0238b99006a01c2044c1e3035240c42934071809a1a6487d8baf071e124c3df87d107222d745e040358056011c5cc83a700e200d45db407181a204cc19f80570512075c0fa8bc116ea02245b0404783f6069a01ac02b08ba00d402a839d1782015c086804680ab013424640478056000c558838f175e2e4c1a89065177e419c0b6861f15c900d6245802b074e00d422e804d0f7e1edc781872f0fa21e2c39283911782128c583802b0a0a140c02a8379008e02ec5d781a915860d445e68b60806b1174068804d025e0a4402b800f05122e645e081d703ea2dd45b08089176e1a6c1ce8535072100ae015803508ba2d1c5d98bb70732030c02acbb7168e01343a84035968e00d4572805501c6057c59a40558006045a01ac035158601c43794035800632f408b8085203d00ae5a3802b17322ecc001804d0a0e141409983a901162f040fe8c8d00aa2b9406680351586008c03580a9022632f406a83e1160d02a62388190811704cc0618003009a141c28281eb0736022c5b081f5001e09cc0668ae5158600d4011906900d6047436f80d50225022e0f58003004e04745cd8cbd166a2c1c041c0830351022601385030a02048c08e80890f2500ae09881fb0056012c1cf8bc1175e2d1c001808b05562c1a045cbb301861414281808b158640b457283ff0bf20dda045c0ed010a04c40018f7902a500ae0648ae5168e05ac1a18ba88007) (ReplayFast.packedGroup 6 0x1a0c342863d0c7e21dc0a4814517aa0c4413d81cd03f616e4008801504c6218c48680d102b60e1427f844b06b107360fd8c9f04562f5c27f8263083607320eccd0908fa42646f886991bd1072e52d81c5137906667338e71244101de0538a5e808f133c0b34035803e27e4562807713ea00d405f899e806b011c3d2801f13f227ac01a89f70dae27d4120852d039d01de00f8892808f007c4fc80470dae27d2023c035066627da01ac01f0daa27e200fc885110e1ac402381cf00ee27dc33580350be247844cf8109039627bc21484d913d62cdc0d487a50d061ba41918001003a029c0a3929506da0dc41b7813f028242bc8e38553003e005c0c6819908162e441e486e30c062cfc61a41cb806a47844cf8047039e13ac3ee87a513d606a60e285e7080101de0548076808f06a44fb84ed008d06a636d924f13e900d64fa8035006101de01a89f4808f00d482789f4806b01dc4f780350852073c2ac837c806b196c244899f0dae27e430d926d163e0cc42aa89670fee0b6417d87e7008e1e9401a8571039e27c433c81090cae4632032c06509fe13e48638b1309e2072c57f417d869a084c12b835500ce003c0d4856880cb3b8c1a486f9033a431a02fc06500be010c1d78f8c801305f400441cd8522096c57541cb8862055c7b3845308220d446d0848483930ec409c800e82f71584077817b1239071e1bd848282eb05d42368d78837338647148c1d1c6a08746f341a9a05a3b1c2ad4191893e00c20bcc06b01661c04043411989c604620b9c15b026e1294029416787763e244148821098e132a0a9c7c90f42383c759414b8a7a13fa087c4f11cc9040e18a8ecb0676320c25840df81be446c2d940cda256447c2d3913c817b00c400340af8bd2054a042ca070d5a424c1b1407d80ca0174212404f82e20242018c031015e136403e8167021219e4151842908ba013c36d80bd019a0eec05383310206051c94a836d027a043c18a8084821f0a8c34185f30aa600740e0840b05622b5461c87610d6e201a081c6db00fa099c08740cd94064a1c53840bd806202bc26c807d02ce042433c82a308ba013c36d85330352280c1c08331067603341338049017a0a6468440cd8662042421484d9156e15b483b87610ca61adc2aa879914d612dc7b48a2e80fb00c405785bf009e1b6c03e92891eb6012406682690caa10a41f7832b1fd6352453840cd8db6013c03e8f5b00921954944833d006202bc6558687085213642df8a030f4a0eec33a81a903b2470c16b407d806202bc26c845d0b7e013c36d89c50bc2029c1f783bb135a0cec37489e10cea0dcc0d481d915461e742ca81030aaa17ec2ab823d099e3a8c03e8c971372197c80840af809e1b6c05780cd14ca2714070c4eb2535033602782a302f2215c057c04f0db603840b982a302f21b6c02780e102e60a8c01884e30bbe117454a80a706621a0c2f9801d2136284c13582070492052c3cf81c1027a1dd4066924d00321afc05788e282e705cc27589d525122a520b9d29b0fba2782070c031009e11740178b0b02e600c41b984e3009e1b6c4ea8cab1eb6284c024832b1fd6497c070417380620dcc27185df02121312042c9e102ce1e92018c6db02e6297c36d804f02e600c45ad81910db6013c0b98031138a0cc42f081b92116280c538838114ca09ac05c80851fb906e636d8a5e806300c452f417382e606e410b804e8373013c0dc833d0b7e1b6c50583ef02f229f20dcc04f0b7e1b6c3b3802f14160fbc5858a7c82e7013c36d8b5b014e32ac4e68b5b06761ba454282a3038a0cc419d8315190609ec41d8c70809f1b5c0274153840a0eec84191d70a9220c491340858eea17ec947404f8db6021402c8a27009e0c74087404f8db6043c36d85f7010a03cc2ef80590b7e054c0798a27000a000c07283b5009e081c4168fea82a71b6c0a985f7010a03cc02c8a2702e61dd474a91e282e7013c841410f811e0122042c6db0bee071c08780851dd605cc0798f931db1021636d8a9d0bee021407280f30776177c0028153021e023c02484f11f3a2a9c10181b8810b043c0e3840d0db617dc1d18a9d0b7e133c1db86c1105207241ee80850746056409e841309a63bac404410f838e1b6c2fb808f00922a7435f8321063a054c513800504fa454c0728961027a14f485583b7081a043c11c84d309761f243d08eb301e5071e27f84951e2d045e229815b07d22c62030c229161d007608a811700c2007400d81cd019905e60c88178837f029c18a813d252906e628085c1043e1bf42fd87891fe106a61dd84290b7e0dcc1c587b308d505c626c81678cf2072c35b816681c3029c2f084090fea17e43a38ec3090d00ee27480e102e213a401d41a78b8e193c2a086c0832313a401d85f709d2119407090ff09ee3de20b8d0ff09f105ae04f823282cf09ac19384290b320f6c21491f682c305ac0b08c4082c7448c14d829882a71b5c4ad4131866a0cbc4cf40fb9afa0d3206dc0a7140103567c281bf069902ee36a8a4080fb01f44e4813113b2493c05d89dc80fb04c44ec80db0262276407d89dd0be2054c4da807d139e136426783b713820a744eb86830dd245ec19180d5134d01f609889d901f627742f886b108ba13ac7cb87dd1382169c71b89d700fa2c420a9c13106fe2762099c02f09f104c636b89dd0db6)) (q (ReplayFast.packedGroup 6 0x78c648811b00a21a440008b4b181a315c676811f00d61c0c16f82e1054601b4022c0ad03de01140e9406b80d602cc8a180871b4e085427987aa83bf360c63481651a01073678382aa80a301a41a184a70d5a13fc0fe847300a2027c855412f839a09541a1825900d204bc0218051037f082c855412f839a096412a806900860d0c028812f232642aa097c001039a0d04340825904aa01a40218343008206fc2e5855524fa13e4269915b00a20c8c126812f0f4e07042918545100a103485587ef0402077c0f385e10d4d079e35e81e70c021a9a0f3c8030e860e320efc6d71d7619c446f41d9a4f611cc75e41cd8686129c15441b3876206ca0e5c321009106d66338048808b0d0c33e8045140d06ce09b805280c307d4030408b856a022a0d6c4cf07a9068648b831d11f9057e3e0815e82fb30b4683823b1a1d05ee330853d01d1019601f80fd00c905de8f6857f06a9042e2478ed702150236351808c82e7134c27c403f807e05f20b5c3a1006505865be873d17a1057e29d8a8882bb1b5449941498daa251a08cc8d70cb6125418584310756089c27c84ff083a143a082c25d1129024e2b38563000d008608084a902b6277c0498101086a10dc0d680208207129c106409d813a003a041c65f06d20a1404b845080f308ec15740779b46322494f815f1ef235d2025c0790006020c54585eb12ae04645058103040a172452f804b0b9a173c53f81cf076a088c93280491fbe2732025ca5f0232282c0418a8b065a01e4025824d00ee1dd441a924d0c4a2aa203bc1191416020c545832d0206081474a8077048d012e03c800301062a2c2f5811914160cb44ab81030b920d340828049210602bc025877514fa452c8e281ce820b0b640418a8b12ae01e408c8a0b05ca0bd44e6829314ea2a12025c08315160d341a48079000617ac08c8a0b065a255c08185c9210602bc3ba8a7d2296073c1a090170782486404d82b305d60af4025410381062a2c03c8119141624f44ab810304b63b8c0248003069a0c8c16c8a5f0bd2160410392090eea46ec0d0880d039d01e608c8a0b063a0c7c03c8048810704645058207010604f43618031000e17c48f089cd064a1f843ba8e950dba02f43f88ecb205e1ca452f8c8300ee073c7b285ed23762b6456a81051e1d020e04185c90232282c1778a7d07de297a041c031000e17c449e8083052a45e412d817d0b0604d40ab4119822a2a2c08c801512ad046608a8a8b054e012403b8119127a0c8402c84f119263e4c27d411980ee045454582a7041601640e78a7d09e2133c4ab8713205a32d208ac1a9029245ea081c21500f102f6000801080f301e405e40e789a613ea03cc93d04b601e4186834c80f324f412d85d11fda185c0d981b50a5e13fa00fc42902e204243d28a01038a0462008c34900223c8c3328e9709d617c48948f45003e040c37487671ce2134c763824d00f2081c19580e7022a029c7b28c9b0e8a1afc92e41158656045452d81cb09921afc6f94115865605c40848a6514c207140ec40e786560934073825b068e241c84c831f253d039e1958207014e3d9464d8c590e8e1d1435f87b11c9e2ad4941924d138e27440ae862b1f5501e63d28079134626944d089ad053a133c5518f25133d01e619881c51b1631c40b280a703b2280a008c01f1d8e039c0488115012a007c0738091022a0f8c27591290b5e168434381031d8e1ba43b3813d0e92301c03c838705a2004431b82650c9209b403982cd03f60bb4175815b02d6243473483030a563b8406883fb09fe05842258c6302f505ae125817302ee13fa0b0cec7049a12c40b087a501b628048dc8a0882c3081c18287751d2a3d945378a5d14c619d435b8224822b0f8c275868702061ba43b381610ece448c0ab40e7803e1d9c15180e71d9638b408a84ff215647444d740e785461df476380e6820705247918102803f17dc0d485f700621d9c01784ff003e03440b583030cf60bec12184ab00a5007e2fb80310ece00bc27f816b22d216bc2d090970cf61ba400f81cd0cb61a941d78fa90a4a20442fb80310ece00bc27f867b0d4a0ebc8b48b170ab507360188e9322d105ae01891690b62425c33d8767005e17dc37486ad0d5206fc1d78659003e38e42c5842503f205aa0dfc6ad0d520ebc7a94177a14e2c542284161a24601e48be401f8ece00bc37480310cf610bc32e8177003e058447d8931125624b432a82690cea089200fc67b0cba3efc269876713f625a44fe89150caa0c8474d801f04ea0d2a0bbc7670dd200bc21780310cf619742df81770f4a06fc0b0c24f0696058413882ed1d9506fe47b8919122e100c55183fd120905de053832b07de31dc65c824f193224dc4a1844f2371058623b81611ab611dc0b0817718a506a608181a9005e06fc0e641dd9c06344c2308e04837f040c018820b020606a4017814906762f5427f8cb316ba1a920d4c1030323064411b410396b632ac9439207012206a40df8a8314ba140c2f381c506620eec05381db1276082c08181ce83b7080c45c92588207481c94380910352133c08141bfa50e02440df8a6f038a0cec5ea8f4f1ce20c6a0dfc0910662481c94381a90852042426c83bb037d06a653d8a6303522a4a0e6c33b17aa13fc1a390a70605054e27184290776054c25f414986760c541a3867b0d0e) (ReplayFast.packedGroup 6 0x1cc26b8a89009e1b0474d882114aa1f0c0058005097204f472c8dc501aa3782039c079006648ac4cd86550d8220a43d08495007613fc2068eb314ed013e019803b0caa01cc4cd8a251fbe013a03dc03b09b2137452e40798066171c2e1803c804304045ec81850cc60014010815b17ee026403d4073806619541d18e41133500ae01d8033151210a40b1802a80d300cc01d84dd14ee00ec26c8115042e2822019c03300e601a2026c49508620132039c4950862255c7ac804d8cfe196c026874080d31b0c01d84b3021e255a014c029008b129c13a403d94aa002c552403b808a01cc508803b063e0c744a28989000a06143318e5902021d245fb9242807700ec0228a7b007a01a403983ad000e28440088109040e0c8c135866d1d6e02248b287731526070478287b10d0617cc2a982ad11d20db434c846880e7011403481150e11011602c803d00d20a8c02286ab00e6255c512803d04d6042403480070c9e0a8c03c899b04120c7457687611c9e1d6473f91cb051901e601e826b086601a4003866d13be0404252815b00520b6409182ad01321d84207895880e701a4003803b0daa2a22022c03b09d60bbc01e82a3008a0f44641819a80d301a402c807312de01a2039c4a7007a01e4084867905461aac03486d301da01cc512826b01060ab43b0875900c2266c32a831d0519020e16c8a0f1d7a19f42aa80b9155501ce01d815f007a01e4084867905461aac0398a011f6220d441987cb1e0a1ec404182ad05b2283c75e867d0db1020e33c862b1e3211ac7da889080e700ec0af803d00f2042433c82a30d5609ac041808705b20bdc156897d063a01ca043c083007a0a8c3558a0f1d7a19f42aa80b914dd020e01e826b00f2042433c82a30d563ec44198f05055a0b64014407980d200ec01e8a091512129c369826b14ba03b47d888330eb601844c180290caa0c7416c828c80e71d847828e4f10663a942cb903480d301cc16c803d00d22a6c19a803b09ae283c75e867d0aaa3e445494073807a01a454d83350076135c53d81090cf201cc54982f110663c140e282ae80e719f401e806915360cd401d8a7b021219e45318fb110663c14156826716f62622034c069022a2842034ca630c36155458f82d900220c8c253803b14f600f408486790cb60a8c13582ad0eca1d8478d87cb1c9e121c71d8a93128a14a454685010b86194c28a82cf100d00ee10b803b075a126432d867f086200f415187411eb20136081811907ce0134185403b807600f2026c2ab01b100ee151803a807b00f44e9806d09121c22022c4eb161a422201ec09100b203840198a25040e29dc2f68319007a1dd424480070ee63f7c4cd806904d201140728003237501160058005154a03144ac403d944a3fac7ef899a80730d1c000834c806700cc4ab402b91d63fa44b08091066204f433c8109097234e467c87c70f9a000478287b10e3e344c550846b031200ac03c403385da00a61a68045068d003e25d90cb07762972005c0290016394c0d7809703c9002e014800f0016394c7b481f906d20d5c22984a70952303c0508cc280533da401480330762020a019ce53005206bc7b481f906d2197c04b8451026e027401940299ed2003c014800b007212942bd40399ca63da40fc83690b1e00e41b1813702d500e67298f6903f2330c07e80a080530d9c1b4865f094e0d8c3548f69044e04d404d8032801f394c0d88f6903f20da42e9800f03ca114c21b83b1007a3b5c1fb80cf0051003e72981b10cbe03e407f803d0099002e7298f6903f20da42e9865f001e1ad4043826f03621f5c4a6858f181e2dbc1d7800b022609dc01c8073062d021e00786b508623da4729865f0bc606dc24c8c0f0dd63f12007c4310cbe174c7298f6906d2178c0fc83b108ae126424d8c0f0202003c344809b07ee08d41e183bf0442037a036c33d002101862028001030d015e33386710095014e36a8a0280a3108427f4041833a096c12f826100a2431c5754001808a0104000826d05ce04740924001808201140938001068101160208343008a0a5c030815a808b0404020c0450082431c1a1826115fe097c028c4ff01fa019a020c0450002010427c84d309fe00c400383430646255c4cd80530d7e014418e8f93144a0ce402c820b01222bb44b0870901ca367c642813d1eee059428587c680a70104018804509fe001c1a1841700a6015a035c5371b51014e07e8116808b01040188001033a01144ab899b12ae00040188053144a0c8c1268e4d040e1dd474a8f6501e5014e01880070c9e255c001848b05fe0ce402c80910e12099c24a80f1034a2a22022c041033a0004022849d0942014c028c03112ae01444ac4045808200c40ce800106860c8c0228091067201a601889570d7e1af451285c513350116018800706460a8c33683411c5a016438489570d722a244cd84290089014601889570642266a022c2db04ce082408487611636201a021c1cb03690106028815b00a205640e6812f06863e6c02281df03ea076412c804300821ab2021c343000201a47cd812f039a01140ef81d904b201ac0fa81b30f4e010c1a081bf00ad01ae1508b33166101161a1812f039a3e6c5ef81e317420144348800100d602d4094818b17021c9403a82df02ca0b8457482a3054a0114637406b868604bc0e68f9b17be))) (q (q (ReplayFast.packedGroup 6 0x164521800b0072005416c80ab04562ce44bd806515d6099c49485ab01da080c1908003051a28c48db875c801700c402c81150016043a037c6d7015e01bc054806480df1b5c02080af000e1b0c0378145029a02ec01c80fb01562f5c1158f9915d6066c07e80131762134c56b81f7020a13c41c180971746038c36a8a41124e28bc2f583bb0f0502ee05786d7002901be057800702b2055c4b09021055601ba057c0af1fbe02bc36b86d5017e012427280af017e00d424b854910721dd418e832d00820f7c178862100ae293c91f8083148228bc52485c324f102be05786d7015102be36a86d701a600d402489b9063a19cc05789270072024c1ef8c9f02e502be01a86d513720ca40698049063a2a7c2e48f2f015e073c91f80ba81ab196c253843308a2009493d40d381a6018436a89b881a701840188061006a0ca41358041069a0b6407984ff01c20074043810316120c7c84887731e0a48ac7fd81ce813b03f477584f90222112c11c809d07b2071a019c021003a00cc843403b80760fd2064c11d1819031e3648010816700d40988850813330e411d8d0a810b38246fc823b196d001e7f283390062001a02ec0410695007e175803e80370174020858d0cbe14fa004d23f0036031c00b84fb2092065c004814d010a007c015802906820a2c01c408589f2031c00b84fb2092006c0cb814d001200bc1a0807b891200c200dc0c70036461c27c4079806a28ac53a89b0809f045402781570132448c0278159078e40b4037c6bf02c1013e0378099003e013c3588749180e01ec06184ff0142052c014913701660324069912302a22f1c1b5807f08de01e406f803301e205ec0428039032a004c07981d701b6015406a86bf037103565e380d51b7608b40de839d02ca351206ac0d5109e1bec784810901dd036e427806b0c6a035477b8f090d2a36ba06ac12b024203ba069c07b01920284061804f01b62baa064c06f00f6028400f874909fe02cc01486b101ca01fc0a780dd0245024603f919880f701ec0ad807b00de0044363801f0d6203ac33184f3017a007c04c804f016a032408b8cc480f7007c0a880dd0f5e02f403784f3003a034c043803880df026400f806f09f238b4048807b01ba1ebc0cd407b80de13e40488137013238b43ee807b009e065c02080d5167a03e2048c4f90fba024403d804f0082035401c813901f201740498aea813b4644376816902da2fb2004c009023d007e04e80110d8e416c341867b0d0e18fc3178433009e010488f926900a23e5c27c8b65078a007c010810709520434033924303f203740cf813a822f0214054822b007101be343806e8013045c0048c2f02da33ba08fc11f0d9d048e21b89ca80cb0194018801480cb016408a803122a600e40328093193d01960288064823f20041a240a38556028a08cc55b023208ba08ecc0102ca2fd208ccb670375045e004816f0302308a04ac09508f20d2a005c6b51eb204643a040078016001a089c5f703510146028800680cb0194003410d82ee001a046c08d000d01060208006807f00fc003410b8216001a083c199000d041634f80068207041400340cd819a001a00ac015000d01f62fb807c815702ac0034101821a001a05fc0bf000d02a60548006819303240034037806e001a056c0ad000d03fe1f5800681f30d5400340f3861a001a078c5a9000d0396301800680e301c400340e18fca001a06fd1e7000d036e473800681b3123c00340d5895a001a062c5f7162d030e58980068173279400340b5a05e001a050d0c7000d027650f80068133493c00340979b2a001a049c257000d024690a800681133b8c0034085a3c2001a041d1ed000d019e033800680f7413c00340798c22001a039c5f707f101be76e800680d315bc003404f8be2001a01ec5ef000d00ee2e7800680671734003402b8846001a014c421000d008630b8006803f184c003401d8c32001a007c64f0caa0122005c0410691001e00381150076001c005806d01220cc400781711132225c21484d90cf2042405e80db1402051c1dd85ed06da0dc494a801f20c2050409f86830be6154c0c68193003a070420586df184a30a456a874f03c2308c0ed8a86801f002c504803b000e01b404881430fc21ddc377807b14ba003c35d83ee8017085c003c03b0042013c2678097000a00ac04e86b50072001c3318fdf020248ac1a9809102b601bc0508109205a218c0be40078076008402784cf012e00a40038039000a002c01e808300e612cc01980d51b0601a424a905509ae02846f28de3012615942798ddd01862dac8868107198e448c680406989fe377c20c869522d63792015c03b0042013c2678097000a0224005803d0d6e01e4102802b013200cc13483070eea451478d8007094e0114042402b80763f7c915809102e20282010c02b013a0c7c18e808900420262015c02b01320c8404491530122099c10580b50f8e3c1401c82d906623fec0508495009a168c27f402b8d7e0bfc034922b005502d635f82ff00d200ec04c83210112454c10580971eee04f44b0403380663712028c4a500a1022e31f808a801305fc00440b389862b2201ec033007902b60209218814300cc544409d8066289204cc0331335025e0198a54811300cc4ac408783fe0722041c03311d901ce01988ea809f01e4019803b0966) (ReplayFast.packedGroup 6 0x1040748001003a13cc19086bf018231ec042802302f22c8404c875319610006002802d0072000402d82eb027204d40508aeb000700140448065015d00060028041007207fc03380d9050200b417e800709fe13ec1d8808709a6007c000800300d2006c00580170b8e00b401086d5004a2a540238952804b0ed40e8891f008e284a010c02d02ba1b545018a710cde075200bc005007207fc033804101b213fc043801b0016000c0348001050200b417e83b1003e122c00382d90aaa02ec065801700f6025404f84cf0cd2069a00dc005013600ea00bc0050aaa00b401c82d9050207fc17e800700ce13fc24583b1003e00040018069008201c42ed80c9002e02ec00d808f00fa19a434e88151c9e47d200dc0050aaa00b401c82d9050207fc17e800700ce13fc24583b1003e00040018069008201c42ed80c907de005e04880b3012e02043d286690b920eec10185030f51000e0028001050200b401c81ff05fa019c27f83b1003e13ec26980070082155407f800b000602ec017801b002e008424a80aa80431554129803100bd005e00b84cf0049000e002803903fe019c140802d05fa13fc02083b101fe002c000801f09f6134c0038003004204b436a894701ea247c018c4cf084d00860028281005a00e40ff82fd000e019c27d84d309fe0ec400f804101fe002c0018301000a00e40ff804100ce13fc1d880ff00160004140802d05fa001c2aa86d5142606b450c4003805a0574029802d0aaa0754129866714d500060028281005a00e40ff82fd00ce13fc1d8801f09f6134c043848b0082036400386b3247e454400080b50066008408680f9019a10cc00585bd027a320c1a480c706460ae4326868b06da000c02b803108ce014a018c02d00ae0ed42f486c51ea220d2001c00500820d2419182810176000c0ef802f076a00c405981a3009d00c601c82d9005a155401892830eea1dcc3ec8e91164601b2017c55500c6025c129802e8063012c02291f300a90006002803d0b5a13fc1d884fb011610cc000402d800a023401c401b800a001c05f82810036001400380bf005a001405f8031002e1b5454740318caa010a016c655005a094c018804381ce3a6a018c14900bd00b632a8031005a133c1ea80b280632b1c0404025805e00440b3812c8037010c36a80ba800b017400d800500620bb4154401b800a1b5c018801b00c213fc02c8f93019e02bc05d802505f601da012c00515e200c200dc04d0035001602680310912034493d80050072009405790a681a3016400d404d806219fc244804d141d006e02e808b09f10006000801a819f00043aa40cb800216aa064c0011671031e000853e818b000416e40bd80022d0205dc0011e1902de00092228167000449040b180022592057c001068102ae0008a0c814b00044c3409f800229ca04bc001140902560008a7881230004513408f80022a72045c00109e102060008a1480ff00044c6407d80022a5a03dc00114cd01e6000898080eb00044cb4073800225d2037c001120501b6000895a80c7000449a405f8002252202ac001127d013e0008a1a808b0004540402f800229b200bc001152100464c98001809e105427f8045002e00c401780c70022000401c82ed0cf610540898f9302c202dc2fd85170d42015462b823b1b12022c55f8b4f1cea4ac46034055808a005c0188f9300720bec0088001016e17ec28b8243019e032405883af02c22e8420a806b005e1a44089812b1e1e1c8c3928eff1e06015461682e30982322a02ac02302ca23c403a82511e110116018801100720bb41558da102ad00be00b80310022000401c82ed0cf60bec20a86b10fba00bc31990170d4210ec5e1402f8236320c0ba4017811e025c0c8801702260044000802f013e3b4404891d0805f00c4008800100da19ec01781130d6204cc27f80c700fa3e3402f80c5045e05647b584c10ca201ca00bc1910226018c0178097002204cc05e84ff088a00c40368039202e1b1c7c9805500be196c0228109018a002c1b58159099e005c26081dd169e0262031c1a106420c7c4b5405d894e00c201ac7631c750096253927b001a00941b1805e8017002c02e8011067a013c04b80bd0d6200d40478217082a073c031813309fe10bc363807d00622c7c02f82d9018a0dac0ac801700fe020409e84c120c204642a580b700f2054c0aa405d80de01744bd808f0082488a02ec03500f6025403780bf14ae01041348655063a22b44578051003e24a42d58205014a017419190831c261dd43b991f31496020c5288a310a0619a48d68fe324f206ac1d983b9077a290c26881c31ee21f3c92281ce814b01bc028801f125202fc52b804105b20bac174828b00ce030c00e848b092a15540e787db0cd6292c34e8083103629448d88a30803f02fc00f8038812b01ec32a8035063a01bc05980a914ae025449483410111025603789bb05b609a491c908314961dcc32f875b1e0a0a3441180ed136e16da03dc031006a01ec0558655063a196c2538b8701da49ec00180b300de48fc2db8a3101aa032c06880b1039e002426986b3137622b44578035014a04f41a08094814b19e41348e7f15fa1dcc3bb875b0856246c38e828d051e10b40c181891566063c05291ea815701bc4dd8a43006205c40e7804d1eb1025e2758008801701bc08a80071376)) (q (ReplayFast.packedGroup 4 0x260008007000a000c04680d68007001c000807900260014028803900060a2c008802b076a042c00540038002001c00a8009000601ba004c0050002001c00480a1001600e400a822b0092085400780a5247e01fc267842f15d6029c6588bb10d2a32da007c005000e000410a80090142002c27c80b100720b6400a800f08ba005c92d807f00b201cc06280bd0069005e00380bb00b2022a004c005000e00040098039002a003c028912f0952125400e80ad007e029420684f30016032c037800900fe10a426a925b099e3aa410d8e068023004c0028001000e00e416c80150092003c028828b003e00ac061806f003a122c24a8555014a1f4c33580750d3a020c40d92810021005600280a8800f004c0028015016d0006002804100720014003800105d60ba4033801c802700140204007800a000400384a70201001e0028041069200140008041003a001c27c8039015a00ac1408c9f01262bac0058013198a03dc7cc809c8027056481080a2800f00140008041003a13cc014802b017202b401c800315d62db400981f7015e10bc02c808b08ba001c2ec8313062e006431b8649006e1142003c00500720004020801d005200ac0568aeb002607c40fb81d7000a0104074894100020074279800703be01ac0be8517004e04849254007800a) (ReplayFast.packedGroup 0 0xe40008007000600140098009003a00ac014800d01ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27389 : (runProg 6 (evenMask 217) (s27389,get4 s27389 0) p27389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h23 h62 h64 h78 h87 h94 h96 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27389 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R Z5538 u103 103),Z1023,Z1023⟩,⟨Z1990,(R Z6754 u94 94),Z1990,Z1990⟩,⟨Z2882,Z7658,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z219 65),Z4366,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,Z5806,Z1288,Z1288⟩,⟨Z2237,(R Z6982 u94 94),Z2237,Z2237⟩,(R u121 Z3029 121)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5085,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1469 u61 61),Z6118,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7205 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3373⟩,⟨⟨(R u15 Z725 15),(R Z5372 u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1814 u103 103),Z6430,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2706,(R Z7400 u80 80),Z2706,Z2706⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z5580,Z1100,Z1100⟩,⟨(R u112 Z2073 112),Z6901,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2920 57),Z7785,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z277,(R Z4472 u103 103),Z277,Z277⟩,⟨(R Z1340 u94 94),Z5856,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2275 112),Z7009,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3093⟩,⟨⟨(R u4 Z555 4),Z5114,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 Z1518 62),(R Z6196 u94 94),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2600,Z7245,Z2600,Z2600⟩,Z3469⟩,⟨⟨Z864,(R Z5420 u103 103),Z864,Z864⟩,⟨(R u68 Z1851 68),Z6510,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z7441 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4128,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u23 Z1150 23),Z5684,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u121 Z2128 121),Z6920,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z351 4),Z4592,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1377,Z5986,Z1377,Z1377⟩,⟨Z2334,Z7050,Z2334,Z2334⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u15 Z614 15),Z5166,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6298 u80 80),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2647,Z7266,Z2647,Z2647⟩,Z3534⟩,⟨⟨Z917,(R Z5458 u103 103),Z917,Z917⟩,⟨(R u117 Z1905 117),(R Z6561 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2757 53),(R Z7466 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4300,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1228 96),(R Z5727 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,(R Z6941 u80 80),Z2198,Z2198⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z422 65),Z4708,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1419 u32 32),Z6054,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2418,Z7181,Z2418,Z2418⟩,Z3320⟩,⟨⟨(R u15 Z708 15),Z5323,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1736 u42 42),(R Z6361 u94 94),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,(R Z7298 u80 80),Z2678,Z2678⟩,Z3574⟩,⟨⟨(R u4 Z982 4),Z5500,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,(R Z6658 u110 110),Z1951,Z1951⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7527 u94 94) u110 110),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),Z5555,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2002,(R Z6775 u110 110),Z2002,Z2002⟩,⟨Z2897,(R Z7683 u110 110),Z2897,Z2897⟩⟩,⟨⟨(R Z250 u14 14),Z4376,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1305,Z5813,Z1305,Z1305⟩,⟨Z2241,(R Z6992 u94 94),Z2241,Z2241⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z512 15),Z5093,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1473 u61 61),(R Z6130 u94 94),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7218,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3380⟩,⟨⟨(R u15 Z731 15),Z5393,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,(R Z6453 u94 94),Z1818,Z1818⟩,⟨Z2714,(R (R Z7413 u80 80) u94 94),Z2714,Z2714⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R Z5654 u103 103),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6905,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R Z7808 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4496,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1358,Z5863,Z1358,Z1358⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7018 u110 110),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z563 4),Z5137,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1566,Z6214,Z1566,Z1566⟩,⟨Z2607,(R Z7250 u94 94),Z2607,Z2607⟩,Z3475⟩,⟨⟨Z888,Z5426,Z888,Z888⟩,⟨(R u68 Z1859 68),(R Z6533 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R (R Z7448 u80 80) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4156,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u23 Z1154 23),Z5695,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u106 Z2176 106),Z6924,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z366 68),Z4620,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1386,Z6006,Z1386,Z1386⟩,⟨(R Z2345 u110 110),Z7087,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3257⟩,⟨⟨(R u78 Z633 78),Z5171,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z6310 u80 80) u94 94),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2658,(R Z7274 u110 110),Z2658,Z2658⟩,Z3540⟩,⟨⟨Z952,Z5475,Z952,Z952⟩,⟨(R Z1919 u103 103),Z6594,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7472 u80 80),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3738⟩⟩,⟨⟨⟨Z175,Z4312,Z175,Z175⟩,⟨(R u57 Z1242 57),(R Z5738 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,(R Z6949 u94 94),Z2214,Z2214⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z430 65),Z4712,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1425 96),(R Z6064 u94 94),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u112 Z2428 112),(R Z7190 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3331⟩,⟨⟨(R u15 Z712 15),(R Z5329 u103 103),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u106 Z1755 106),Z6378,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2683,(R (R Z7303 u80 80) u110 110),Z2683,Z2683⟩,Z3582⟩,⟨⟨(R u4 Z989 4),Z5507,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R Z6694 u110 110),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z7579,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z5562,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2052 u48 48),(R (R Z6789 u80 80) u110 110),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2906 u128 128),Z7716,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z257,Z4400,Z257,Z257⟩,⟨Z1316,Z5827,Z1316,Z1316⟩,⟨(R Z2267 u48 48),(R (R Z6997 u94 94) u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3052⟩,⟨⟨(R Z541 u79 79),Z5099,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1495 u94 94),Z6162,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2560,Z7229,Z2560,Z2560⟩,Z3417⟩,⟨⟨(R u1 Z819 1),Z5405,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1828 4),Z6470,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2718,(R Z7425 u80 80),Z2718,Z2718⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5662 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6909,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2931 121),Z7830,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z334,Z4512,Z334,Z334⟩,⟨Z1367,(R Z5914 u94 94),Z1367,Z1367⟩,⟨(R u112 Z2287 112),(R Z7027 u110 110),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z580 68),(R Z5143 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R Z6234 u80 80),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2611,(R Z7254 u94 94),Z2611,Z2611⟩,Z3498⟩,⟨⟨Z899,(R Z5443 u103 103),Z899,Z899⟩,⟨(R u68 Z1864 68),(R Z6542 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R Z7454 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4168,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1195,Z5701,Z1195,Z1195⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6932 u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z379 68),Z4676,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1390,Z6022,Z1390,Z1390⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z7161,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z683 78),Z5182,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),(R Z6326 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z7281,Z2663,Z2663⟩,Z3546⟩,⟨⟨Z967,Z5483,Z967,Z967⟩,⟨Z1933,(R Z6614 u110 110),Z1933,Z1933⟩,⟨(R u117 Z2783 117),(R Z7480 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4336,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R Z5744 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6962,Z2222,Z2222⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z464 u42 42),Z4726,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1430,Z6078,Z1430,Z1430⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7194 u80 80),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3339⟩,⟨⟨(R u15 Z716 15),Z5336,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1776,Z6402,Z1776,Z1776⟩,⟨Z2694,Z7334,Z2694,Z2694⟩,Z3591⟩,⟨⟨(R u68 Z1004 68),Z5526,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1972 u110 110),(R Z6716 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2834 117),Z7600,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5574,Z1088,Z1088⟩,⟨(R u112 Z2067 112),Z6823,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2910 u128 128),(R (R Z7759 u94 94) u110 110),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z268 78),Z4407,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1336 u94 94),Z5832,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2271 106),Z7003,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u64 Z3071 64)⟩,⟨⟨Z546,Z5107,Z546,Z546⟩,⟨Z1499,Z6186,Z1499,Z1499⟩,⟨Z2585,Z7240,Z2585,Z2585⟩,Z3424⟩,⟨⟨(R u65 Z849 65),Z5412,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),(R Z6493 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R Z7432 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1128 u94 94),Z5676,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2121 121),(R Z6913 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z341 4),(R Z4538 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1372,Z5966,Z1372,Z1372⟩,⟨(R Z2318 u61 61),Z7034,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨(R u68 Z592 68),Z5159,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1580 96),Z6270,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2635,(R Z7261 u110 110),Z2635,Z2635⟩,Z3506⟩,⟨⟨Z913,Z5451,Z913,Z913⟩,⟨(R u53 Z1883 53),(R Z6550 u94 94),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2751 117),(R Z7459 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4188,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1222 96),(R Z5717 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6937 u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u1 Z392 1),Z4692,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z6041 u80 80),Z1394,Z1394⟩,⟨(R u15 Z2414 15),Z7177,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u64 Z3269 64)⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),Z5189,(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨Z1706,(R Z6342 u80 80),Z1706,Z1706⟩,⟨Z2668,Z7290,Z2668,Z2668⟩,Z3564⟩,⟨⟨(R u4 Z973 4),Z5495,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1942,Z6634,Z1942,Z1942⟩,⟨(R Z2805 u126 126),Z7495,(R Z2805 u126 126),(R Z2805 u126 126)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4354,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1277 121),(R Z5751 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z6976,Z2228,Z2228⟩,(R u57 Z3015 57)⟩,⟨⟨(R u106 Z476 106),Z5076,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1438 96),Z6094,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R Z7198 u80 80) u110 110),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3353⟩,⟨⟨(R u15 Z720 15),Z5360,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1789,Z6414,Z1789,Z1789⟩,⟨Z2700,(R Z7359 u94 94),Z2700,Z2700⟩,Z3596⟩,⟨⟨(R u68 Z1012 68),Z5531,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u110 110),(R Z6727 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u64 Z2876 64),(R Z7628 u110 110),(R u64 Z2876 64),(R u64 Z2876 64)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5539 u103 103),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1995,Z6758,Z1995,Z1995⟩,⟨Z2891,(R Z7669 u110 110),Z2891,Z2891⟩⟩,⟨⟨Z225,Z4368,Z225,Z225⟩,⟨Z1299,Z5807,Z1299,Z1299⟩,⟨Z2238,Z6985,Z2238,Z2238⟩,(R u121 Z3036 121)⟩,⟨⟨Z493,Z5087,Z493,Z493⟩,⟨(R Z1470 u61 61),Z6122,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7209,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3375⟩,⟨⟨(R u15 Z728 15),Z5386,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z6434 u110 110),Z1815,Z1815⟩,⟨Z2709,(R (R Z7401 u80 80) u94 94),Z2709,Z2709⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,Z5581,Z1101,Z1101⟩,⟨(R u112 Z2076 112),(R Z6902 u80 80),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2921 57),(R Z7791 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,Z4480,Z281,Z281⟩,⟨Z1341,Z5857,Z1341,Z1341⟩,⟨Z2278,Z7013,Z2278,Z2278⟩,Z3098⟩,⟨⟨(R u4 Z557 4),Z5129,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,Z6202,Z1553,Z1553⟩,⟨Z2601,Z7246,Z2601,Z2601⟩,Z3470⟩,⟨⟨Z882,Z5422,Z882,Z882⟩,⟨(R u68 Z1853 68),Z6514,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R (R Z7444 u80 80) u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4132,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 Z1151 23),Z5686,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u106 Z2164 106),Z6921,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z352 4),Z4604,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1379,(R Z5989 u94 94),Z1379,Z1379⟩,⟨Z2336,(R Z7071 u80 80),Z2336,Z2336⟩,Z3211⟩,⟨⟨(R u15 Z615 15),Z5167,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1637 96),(R Z6302 u80 80),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2648,Z7269,Z2648,Z2648⟩,Z3536⟩,⟨⟨(R u23 Z930 23),(R Z5460 u103 103),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u117 Z1907 117),(R Z6562 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7469 u80 80),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4301,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1231 u87 87),(R Z5728 u103 103),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2207,(R (R Z6942 u80 80) u110 110),Z2207,Z2207⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u65 Z424 65),Z4709,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),Z6058,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2419 15),Z7182,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3321⟩,⟨⟨(R u15 Z709 15),Z5324,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u106 Z1743 106),(R Z6362 u94 94),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2679,(R Z7299 u80 80),Z2679,Z2679⟩,Z3575⟩,⟨⟨(R u4 Z984 4),Z5502,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,Z6666,Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z7528 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),Z5556,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2003,(R Z6781 u80 80),Z2003,Z2003⟩,⟨Z2898,(R Z7692 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R Z253 u14 14),(R Z4380 u103 103),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1310,Z5815,Z1310,Z1310⟩,⟨Z2242,(R Z6994 u94 94),Z2242,Z2242⟩,(R u121 Z3040 121)⟩,⟨⟨Z517,Z5094,Z517,Z517⟩,⟨Z1484,Z6138,Z1484,Z1484⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7223 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3412⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5394,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1822 4),(R Z6454 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,(R Z7414 u80 80),Z2715,Z2715⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,(R Z5658 u103 103),Z1115,Z1115⟩,⟨(R u57 Z2097 57),Z6906,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2928 57),Z7820,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4504,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1363,Z5865,Z1363,Z1363⟩,⟨(R u106 Z2282 106),Z7019,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3102⟩,⟨⟨(R u4 Z564 4),(R Z5139 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R Z6217 u110 110),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2608,(R Z7251 u94 94),Z2608,Z2608⟩,Z3489⟩,⟨⟨Z890,Z5427,Z890,Z890⟩,⟨(R u68 Z1860 68),(R Z6537 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R (R (R Z7449 u80 80) u94 94) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4160,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u23 Z1155 23),Z5697,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u106 Z2177 106),Z6925,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z367 68),Z4632,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1387,Z6010,Z1387,Z1387⟩,⟨(R Z2346 u110 110),Z7112,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z634 78),Z5178,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z6312 u80 80) u94 94),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2660,Z7275,Z2660,Z2660⟩,Z3542⟩,⟨⟨Z958,Z5477,Z958,Z958⟩,⟨Z1924,Z6602,Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R (R Z7475 u80 80) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4316,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R Z5740 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R Z6955 u110 110),Z2215,Z2215⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z431 65),Z4717,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1426 96),Z6068,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u112 Z2430 112),(R Z7191 u80 80),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3333⟩,⟨⟨(R u15 Z713 15),Z5331,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1761,Z6382,Z1761,Z1761⟩,⟨Z2690,(R Z7304 u80 80),Z2690,Z2690⟩,Z3583⟩,⟨⟨(R u4 Z990 4),(R Z5521 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1966,Z6702,Z1966,Z1966⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7592 u94 94),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u87 87),Z5563,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2053,(R Z6790 u80 80),Z2053,Z2053⟩,⟨(R Z2907 u128 128),(R Z7738 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z262 78),Z4402,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1322,Z5828,Z1322,Z1322⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6998 u94 94),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u64 Z3058 64)⟩,⟨⟨Z543,Z5101,Z543,Z543⟩,⟨(R Z1496 u94 94),(R Z6174 u80 80),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2576,(R Z7234 u110 110),Z2576,Z2576⟩,Z3418⟩,⟨⟨(R u65 Z840 65),Z5407,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z6474,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z7428 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1125,Z5672,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6910,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2932 121),(R Z7838 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4520 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1368,Z5954,Z1368,Z1368⟩,⟨Z2295,Z7028,Z2295,Z2295⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z581 68),(R Z5145 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u23 Z1571 23),Z6246,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2613,(R Z7255 u94 94),Z2613,Z2613⟩,Z3500⟩,⟨⟨Z901,Z5445,Z901,Z901⟩,⟨Z1871,(R Z6545 u94 94),Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R Z7455 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4172,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1208 u32 32),Z5702,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6934 u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u62 (R u57 Z2951 57) 62)⟩,⟨⟨(R Z384 u80 80),Z4680,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1391,Z6030,Z1391,Z1391⟩,⟨Z2401,(R Z7168 u110 110),Z2401,Z2401⟩,Z3263⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5184,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u65 Z1692 65),(R Z6330 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R Z7283 u110 110),Z2665,Z2665⟩,Z3547⟩,⟨⟨(R Z968 u87 87),Z5484,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1935,Z6618,Z1935,Z1935⟩,⟨(R u117 Z2785 117),(R (R Z7483 u80 80) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4340,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R Z5746 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z6967 u110 110),Z2223,Z2223⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4728,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1431 96),Z6082,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 Z2485 112),(R Z7195 u80 80),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3341⟩,⟨⟨(R u15 Z717 15),Z5337,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1782,Z6406,Z1782,Z1782⟩,⟨Z2697,(R Z7343 u94 94),Z2697,Z2697⟩,Z3593⟩,⟨⟨(R u68 Z1006 68),Z5527,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,Z6719,Z1973,Z1973⟩,⟨(R u117 Z2843 117),(R Z7601 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z5576,Z1090,Z1090⟩,⟨(R u112 Z2070 112),Z6861,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2911 u128 128),(R Z7761 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z269 78),Z4408,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1337 u94 94),Z5834,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2272 106),(R Z7005 u110 110),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3072⟩,⟨⟨(R u4 Z548 4),Z5109,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,Z6189,Z1505,Z1505⟩,⟨Z2597,Z7241,Z2597,Z2597⟩,Z3462⟩,⟨⟨(R u65 Z851 65),Z5414,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1837 4),(R Z6494 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R (R Z7434 u80 80) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3889,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u23 Z1135 23),Z5677,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u121 Z2123 121),Z6914,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z345 4),(R Z4540 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1373,(R Z5970 u80 80),Z1373,Z1373⟩,⟨(R Z2319 u61 61),(R Z7038 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u64 (R u62 Z3172 62) 64)⟩,⟨⟨(R Z595 u80 80),Z5161,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1583 96),Z6274,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2639,Z7262,Z2639,Z2639⟩,Z3527⟩,⟨⟨Z914,Z5453,Z914,Z914⟩,⟨(R u53 Z1885 53),(R (R Z6553 u94 94) u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),(R Z7461 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4256,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1223 96),(R Z5720 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6938 u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u65 Z415 65),Z4696,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,(R Z6042 u80 80),Z1398,Z1398⟩,⟨Z2415,(R Z7178 u94 94),Z2415,Z2415⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),Z5191,(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨Z1712,Z6350,Z1712,Z1712⟩,⟨Z2671,(R Z7295 u80 80),Z2671,Z2671⟩,Z3566⟩,⟨⟨(R u4 Z976 4),Z5496,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1945,(R Z6638 u110 110),Z1945,Z1945⟩,⟨Z2806,Z7503,Z2806,Z2806⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4355,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z5792,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R Z6978 u110 110),Z2233,Z2233⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 Z478 78),(R Z5077 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1439 96),Z6102,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R Z7199 u80 80),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,Z3355⟩,⟨⟨(R u15 Z722 15),Z5362,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1799,Z6418,Z1799,Z1799⟩,⟨Z2701,Z7378,Z2701,Z2701⟩,Z3613⟩,⟨⟨(R u68 Z1013 68),(R Z5533 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1981,Z6728,Z1981,Z1981⟩,⟨(R u64 Z2877 64),Z7634,(R u64 Z2877 64),(R u64 Z2877 64)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z5541 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1998,(R Z6760 u110 110),Z1998,Z1998⟩,⟨Z2892,(R Z7678 u110 110),Z2892,Z2892⟩⟩,⟨⟨Z228,Z4373,Z228,Z228⟩,⟨Z1300,Z5808,Z1300,Z1300⟩,⟨Z2239,(R Z6988 u110 110),Z2239,Z2239⟩,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z499 15),Z5088,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1471 u61 61),Z6126,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7216,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3376⟩,⟨⟨(R u15 Z729 15),Z5387,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1816 u103 103),Z6442,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2710,(R Z7405 u80 80),Z2710,Z2710⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,Z5583,Z1103,Z1103⟩,⟨(R Z2079 u103 103),Z6903,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2922 57),Z7797,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z296 15),Z4484,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1349,Z5859,Z1349,Z1349⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7014,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z560 4),Z5130,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u23 Z1564 23),Z6206,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2602,(R Z7248 u94 94),Z2602,Z2602⟩,Z3471⟩,⟨⟨Z885,Z5423,Z885,Z885⟩,⟨(R u68 Z1854 68),(R Z6518 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R (R Z7446 u80 80) u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3688⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4144,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u23 Z1152 23),Z5693,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u106 Z2166 106),(R Z6922 u94 94),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z353 4),Z4608,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1381,Z5998,Z1381,Z1381⟩,⟨(R Z2342 u110 110),(R (R Z7072 u80 80) u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u78 Z631 78),Z5168,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6306 u80 80),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2649,Z7270,Z2649,Z2649⟩,Z3538⟩,⟨⟨(R u23 Z935 23),(R Z5461 u103 103),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u117 Z1914 117),Z6570,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),(R (R Z7470 u80 80) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4302,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,(R Z5729 u103 103),Z1235,Z1235⟩,⟨Z2210,(R Z6943 u80 80),Z2210,Z2210⟩,Z2999⟩,⟨⟨(R u65 Z427 65),Z4710,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1421 96),(R Z6061 u94 94),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u15 Z2420 15),(R Z7184 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3323⟩,⟨⟨(R u15 Z710 15),Z5326,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u106 Z1746 106),Z6370,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2680,(R Z7300 u80 80),Z2680,Z2680⟩,Z3577⟩,⟨⟨(R u4 Z986 4),Z5503,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,Z6682,Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R Z7529 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5558,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2030,(R (R Z6783 u80 80) u94 94),Z2030,Z2030⟩,⟨Z2901,(R Z7695 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R Z254 u14 14),Z4388,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1311,Z5824,Z1311,Z1311⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6995 u94 94),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 Z3041 121)⟩,⟨⟨Z523,Z5096,Z523,Z523⟩,⟨Z1485,Z6142,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7224,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3413⟩,⟨⟨Z811,Z5396,Z811,Z811⟩,⟨(R u4 Z1825 4),Z6462,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,(R Z7421 u80 80),Z2716,Z2716⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,(R Z5659 u103 103),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R Z6907 u94 94),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7824,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4509,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1364,Z5867,Z1364,Z1364⟩,⟨(R u106 Z2284 106),Z7020,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z566 4),(R Z5140 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u23 Z1568 23),(R Z6218 u110 110),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2609,(R Z7252 u94 94),Z2609,Z2609⟩,Z3493⟩,⟨⟨Z895,Z5428,Z895,Z895⟩,⟨(R u68 Z1862 68),(R Z6538 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),(R (R Z7450 u80 80) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4165,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1182,Z5698,Z1182,Z1182⟩,⟨(R u106 Z2178 106),Z6926,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2946⟩,⟨⟨(R u68 Z372 68),Z4636,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1388,(R Z6014 u110 110),Z1388,Z1388⟩,⟨Z2347,Z7116,Z2347,Z2347⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z635 78),Z5179,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z6318 u80 80),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2661,(R Z7279 u110 110),Z2661,Z2661⟩,Z3543⟩,⟨⟨(R Z964 u87 87),Z5478,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1929,Z6606,Z1929,Z1929⟩,⟨(R u117 Z2780 117),(R Z7477 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4324,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1265 121),(R Z5742 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,Z6960,Z2219,Z2219⟩,(R u57 Z3003 57)⟩,⟨⟨Z440,Z4719,Z440,Z440⟩,⟨(R u96 Z1427 96),Z6070,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u112 Z2433 112),(R (R Z7192 u80 80) u94 94),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3335⟩,⟨⟨(R u15 Z714 15),Z5332,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1765,(R Z6386 u110 110),Z1765,Z1765⟩,⟨Z2691,(R Z7305 u80 80),Z2691,Z2691⟩,Z3586⟩,⟨⟨(R u68 Z999 68),Z5523,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,Z6714,Z1969,Z1969⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7598,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5565,Z1076,Z1076⟩,⟨(R Z2055 u48 48),(R Z6791 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2908,(R Z7746 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z263 78),Z4404,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1328,Z5829,Z1328,Z1328⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6999 u94 94),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z544 u79 79),(R Z5104 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1497 u94 94),Z6178,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2581,Z7235,Z2581,Z2581⟩,Z3420⟩,⟨⟨(R u65 Z843 65),Z5409,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),(R Z6478 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R (R Z7430 u80 80) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1126 u94 94),Z5674,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6911,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2933 121),(R Z7844 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4524 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1369,Z5958,Z1369,Z1369⟩,⟨Z2302,(R Z7031 u110 110),Z2302,Z2302⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z586 68),(R Z5147 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),(R Z6253 u94 94),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2623,Z7258,Z2623,Z2623⟩,Z3501⟩,⟨⟨Z908,Z5448,Z908,Z908⟩,⟨(R u53 Z1874 53),(R Z6546 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R (R Z7457 u80 80) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4180,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1219 96),Z5704,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6935 u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u62 (R u57 Z2953 57) 62)⟩,⟨⟨Z387,Z4684,Z387,Z387⟩,⟨Z1392,Z6033,Z1392,Z1392⟩,⟨Z2412,(R Z7173 u80 80),Z2412,Z2412⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5186,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z6334 u80 80) u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z7284,Z2666,Z2666⟩,Z3548⟩,⟨⟨(R Z969 u87 87),Z5485,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1937,Z6622,Z1937,Z1937⟩,⟨(R u117 Z2786 117),(R (R Z7484 u80 80) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4352,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1274 121),(R Z5747 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,(R Z6972 u94 94),Z2224,Z2224⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z472 78),Z5073,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1432 96),(R Z6086 u110 110),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),(R Z7196 u80 80),(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,Z3351⟩,⟨⟨(R u15 Z718 15),Z5339,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1787,(R Z6409 u94 94),Z1787,Z1787⟩,⟨Z2698,(R Z7353 u94 94),Z2698,Z2698⟩,Z3594⟩,⟨⟨(R u68 Z1008 68),Z5528,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u110 110),(R Z6721 u94 94),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2857 u87 87) u103 103),Z7602,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5577,Z1093,Z1093⟩,⟨(R u112 Z2071 112),(R Z6874 u110 110),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2916 57),Z7779,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z270,Z4412,Z270,Z270⟩,⟨Z1338,Z5836,Z1338,Z1338⟩,⟨(R u112 Z2273 112),Z7006,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3076⟩,⟨⟨(R u4 Z551 4),Z5110,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u62 Z1507 62),(R Z6193 u94 94),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2598,Z7242,Z2598,Z2598⟩,Z3465⟩,⟨⟨(R u65 Z854 65),Z5416,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1838 4),Z6502,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z7437 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3892,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u23 Z1140 23),Z5679,(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨(R u121 Z2125 121),Z6915,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z346 4),(R Z4544 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1374,Z5974,Z1374,Z1374⟩,⟨(R Z2320 u61 61),Z7042,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨Z599,Z5162,Z599,Z599⟩,⟨(R u96 Z1586 96),Z6286,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2645,Z7263,Z2645,Z2645⟩,Z3530⟩,⟨⟨Z915,(R Z5455 u103 103),Z915,Z915⟩,⟨(R u53 Z1887 53),(R (R Z6554 u94 94) u110 110),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2753,(R Z7462 u80 80),Z2753,Z2753⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4272 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1224,(R Z5721 u103 103),Z1224,Z1224⟩,⟨Z2189,(R Z6939 u80 80),Z2189,Z2189⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z418 65),Z4700,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1415 u32 32),Z6046,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2416 15),Z7179,(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩,⟨⟨(R u15 Z706 15),Z5313,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1734 u42 42),Z6354,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2672,(R Z7296 u80 80),Z2672,Z2672⟩,Z3568⟩,⟨⟨(R u4 Z978 4),Z5498,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,Z6646,Z1948,Z1948⟩,⟨(R u53 Z2807 53),(R Z7525 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4356,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),Z5793,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z6979,Z2234,Z2234⟩,(R u121 Z3027 121)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5079,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1444,Z6106,Z1444,Z1444⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z7200 u80 80),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3357⟩,⟨⟨(R u15 Z723 15),(R Z5369 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1805,Z6422,Z1805,Z1805⟩,⟨Z2703,Z7380,Z2703,Z2703⟩,Z3620⟩,⟨⟨(R u68 Z1015 68),(R Z5534 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,(R Z6749 u80 80),Z1982,Z1982⟩,⟨Z2878,(R Z7646 u94 94),Z2878,Z2878⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5554,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2001,Z6761,Z2001,Z2001⟩,⟨Z2895,(R Z7682 u110 110),Z2895,Z2895⟩⟩,⟨⟨(R Z249 u14 14),Z4375,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1302,Z5811,Z1302,Z1302⟩,⟨Z2240,Z6989,Z2240,Z2240⟩,(R u121 Z3038 121)⟩,⟨⟨(R u15 Z500 15),(R Z5091 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1472 u61 61),(R Z6129 u94 94),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7217 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3378⟩,⟨⟨(R u15 Z730 15),Z5389,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1817 u103 103),Z6450,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2713,(R Z7412 u80 80),Z2713,Z2713⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,Z5585,Z1105,Z1105⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z7801,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4492,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1355,Z5861,Z1355,Z1355⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7017,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z561 4),Z5135,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1565 15),Z6210,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2605,(R Z7249 u94 94),Z2605,Z2605⟩,Z3472⟩,⟨⟨Z887,Z5425,Z887,Z887⟩,⟨(R u68 Z1857 68),Z6526,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z7447 u80 80) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4148 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1153 23),Z5694,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u106 Z2171 106),Z6923,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z361 68),Z4612,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1384,Z6002,Z1384,Z1384⟩,⟨(R Z2344 u110 110),(R Z7085 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3256⟩,⟨⟨(R u78 Z632 78),Z5169,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z6309 u80 80) u94 94),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2657,Z7273,Z2657,Z2657⟩,Z3539⟩,⟨⟨Z941,Z5473,Z941,Z941⟩,⟨(R u117 Z1917 117),Z6582,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7471 u80 80),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4304,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R Z5731 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R Z6944 u80 80),Z2212,Z2212⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z428 65),Z4711,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1423,(R Z6062 u94 94),Z1423,Z1423⟩,⟨(R u15 Z2421 15),(R Z7188 u80 80),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3327⟩,⟨⟨(R u15 Z711 15),Z5328,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1750,Z6374,Z1750,Z1750⟩,⟨Z2681,(R Z7301 u80 80),Z2681,Z2681⟩,Z3579⟩,⟨⟨(R u4 Z987 4),Z5505,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1962,(R Z6690 u110 110),Z1962,Z1962⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7557 u110 110),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z5561,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,(R Z6787 u80 80),Z2033,Z2033⟩,⟨Z2904,Z7713,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z256 78),Z4392,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1313,Z5825,Z1313,Z1313⟩,⟨(R Z2266 u42 42),(R Z6996 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3050⟩,⟨⟨(R Z540 u79 79),Z5098,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1487,Z6146,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7228 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3415⟩,⟨⟨(R u1 Z814 1),Z5403,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z6466,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,(R (R Z7424 u80 80) u94 94),Z2717,Z2717⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1123 u94 94),(R Z5660 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),Z6908,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),Z7825,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4511,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1366,Z5870,Z1366,Z1366⟩,⟨(R u112 Z2285 112),(R Z7023 u110 110),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z574 68),(R Z5142 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1569 15),Z6226,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2610,(R (R Z7253 u94 94) u110 110),Z2610,Z2610⟩,Z3495⟩,⟨⟨Z897,Z5430,Z897,Z897⟩,⟨(R u68 Z1863 68),(R Z6541 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R (R Z7451 u80 80) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4167,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1186 23),Z5699,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u106 Z2182 106),(R Z6928 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u62 (R u57 Z2947 57) 62)⟩,⟨⟨(R u68 Z373 68),Z4648,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1389,Z6018,Z1389,Z1389⟩,⟨(R u62 Z2356 62),(R Z7135 u94 94),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z651 u79 79),Z5180,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),(R Z6322 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z7280,Z2662,Z2662⟩,Z3545⟩,⟨⟨(R Z966 u87 87),Z5482,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1931,Z6610,Z1931,Z1931⟩,⟨(R u117 Z2782 117),(R (R Z7479 u80 80) u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4328 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),(R Z5743 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R Z6961 u94 94),Z2220,Z2220⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4720,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1429,Z6074,Z1429,Z1429⟩,⟨Z2439,(R Z7193 u80 80),Z2439,Z2439⟩,Z3337⟩,⟨⟨(R u15 Z715 15),Z5335,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1770,Z6394,Z1770,Z1770⟩,⟨Z2693,Z7321,Z2693,Z2693⟩,Z3589⟩,⟨⟨(R u68 Z1002 68),Z5524,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1971 u110 110),Z6715,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2833 117),Z7599,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z5572,Z1087,Z1087⟩,⟨(R Z2056 u48 48),Z6798,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2909 u128 128),(R Z7757 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z264,Z4405,Z264,Z264⟩,⟨(R Z1335 u94 94),Z5831,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2270 106),Z7002,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z545 u79 79),Z5106,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1498 u94 94),Z6182,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2582,(R Z7238 u94 94),Z2582,Z2582⟩,Z3422⟩,⟨⟨(R u65 Z845 65),Z5411,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z6486,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R Z7431 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1127 u94 94),Z5675,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6912,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z340 4),(R Z4536 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1370,Z5962,Z1370,Z1370⟩,⟨(R Z2316 u61 61),(R Z7032 u110 110),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u64 (R u62 Z3170 62) 64)⟩,⟨⟨(R u68 Z587 68),Z5157,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z6262,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2634,Z7259,Z2634,Z2634⟩,Z3505⟩,⟨⟨Z911,Z5450,Z911,Z911⟩,⟨(R u53 Z1879 53),(R Z6549 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R Z7458 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4186,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1221,Z5706,Z1221,Z1221⟩,⟨(R u106 Z2186 106),(R (R Z6936 u80 80) u94 94),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z389 1),Z4690,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z6034,Z1393,Z1393⟩,⟨Z2413,Z7176,Z2413,Z2413⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),Z5187,(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z6338 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z7287 u110 110),Z2667,Z2667⟩,Z3550⟩,⟨⟨Z970,Z5494,Z970,Z970⟩,⟨Z1939,Z6630,Z1939,Z1939⟩,⟨(R u117 Z2789 117),(R Z7486 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4353,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1276 121),(R Z5749 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,Z6973,Z2225,Z2225⟩,(R u57 Z3014 57)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z5074,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 Z1433 96),Z6090,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z7197 u80 80),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3352⟩,⟨⟨(R u15 Z719 15),Z5354,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1788,(R Z6410 u94 94),Z1788,Z1788⟩,⟨Z2699,(R Z7357 u94 94),Z2699,Z2699⟩,Z3595⟩,⟨⟨(R u68 Z1010 68),Z5529,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),Z6725,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2859,Z7612,Z2859,Z2859⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z5578,Z1098,Z1098⟩,⟨Z2072,(R Z6897 u110 110),Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z7784,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z274 78),Z4420,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1339 u94 94),Z5854,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2274 112),Z7007,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3087⟩,⟨⟨(R u4 Z554 4),Z5112,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u62 Z1509 62),(R Z6194 u94 94),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2599,Z7243,Z2599,Z2599⟩,Z3467⟩,⟨⟨Z859,Z5419,Z859,Z859⟩,⟨(R u68 Z1848 68),Z6506,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7440 u80 80) u110 110),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3970,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u23 Z1146 23),Z5683,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u121 Z2126 121),(R Z6917 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z347 4),(R Z4552 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1375,Z5982,Z1375,Z1375⟩,⟨(R Z2321 u61 61),(R Z7043 u94 94),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨(R u15 Z612 15),Z5164,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1592,(R Z6294 u80 80),Z1592,Z1592⟩,⟨Z2646,Z7265,Z2646,Z2646⟩,Z3531⟩,⟨⟨Z916,(R Z5456 u103 103),Z916,Z916⟩,⟨(R u117 Z1903 117),(R Z6557 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7465 u80 80),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4296,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1226 96),(R Z5722 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2193,(R Z6940 u80 80),Z2193,Z2193⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u65 Z421 65),Z4706,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1416 u32 32),Z6050,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u15 Z2417 15),Z7180,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3317⟩,⟨⟨(R u15 Z707 15),Z5321,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1735,Z6358,Z1735,Z1735⟩,⟨Z2677,(R (R Z7297 u80 80) u94 94),Z2677,Z2677⟩,Z3570⟩,⟨⟨(R u4 Z980 4),Z5499,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,Z6654,Z1949,Z1949⟩,⟨(R u53 Z2809 53),(R Z7526 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4360,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1282,Z5804,Z1282,Z1282⟩,⟨Z2236,Z6980,Z2236,Z2236⟩,(R u121 Z3028 121)⟩,⟨⟨(R u106 Z482 106),Z5080,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1447,Z6114,Z1447,Z1447⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z7204,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,Z3359⟩,⟨⟨(R u15 Z724 15),(R Z5370 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1813 u103 103),Z6426,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2705,Z7395,Z2705,Z2705⟩,Z3632⟩,⟨⟨(R u68 Z1016 68),(R Z5537 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,Z6753,Z1984,Z1984⟩,⟨(R u64 Z2879 64),(R Z7650 u94 94),(R u64 Z2879 64),(R u64 Z2879 64)⟩,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27389 ok27389)
