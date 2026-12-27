import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s37719 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440987) (lf 855768597770256410) (lf 90119)) (node (lf 130304007577741) (lf 15435874356) (lf 140750642446404) (lf 130304007577741)) (node (lf 114912724033677) (lf 999877189246369806) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788341934) (lf 7231916387398939181068) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13758472331) (lf 3473791) (lf 8191237162221244547104) (lf 13758472331)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 1022431475360464928) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 8191048001141289992206) (lf 8121147479) (lf 8121147479))) (node (node (lf 1548443) (lf 14362001415) (lf 855775194840023078) (lf 1548443)) (node (lf 32439015923739) (lf 1035940071326990412) (lf 32439015923739) (lf 32439015923739)) (node (lf 139652943790294) (lf 1022421581366280248) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304358953199) (lf 999877188910809102) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059360931) (lf 9371783753541599313964) (lf 936849883737489464) (lf 100617059360931)) (node (lf 125907840311491) (lf 9298276031209849946212) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 999917871176597592) (lf 893003) (lf 893003)) (node (lf 3359023) (lf 846759199492243478) (lf 3359023) (lf 3359023)))) (node (node (node (lf 188423) (lf 3359079) (lf 140747823874074) (lf 188423)) (node (lf 34637770711055) (lf 1080981565829988404) (lf 8191327260602071187536) (lf 34637770711055)) (node (lf 1712209) (lf 891795196235792406) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 7674692288364302270476) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1187857) (lf 1144008872412823596) (lf 999887084515459104) (lf 1187857)) (node (lf 1499191) (lf 9372026955618059157562) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510664) (lf 882795693562429476) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577781943) (lf 1153011674090078222) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858209) (lf 16912449541) (lf 828759095439196208) (lf 6375858209)) (node (lf 9224218816401005428890) (lf 9150621000632472748108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 1022421581634715708) (lf 827491) (lf 827491)) (node (lf 141304358969585) (lf 693636812966674454) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 7046766629) (lf 1026915279751987244) (lf 882808887232200764) (lf 7046766629)) (node (lf 1035945575462789254) (lf 720652912837263372) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056431) (lf 5534662810227242549260) (lf 2056431) (lf 2056431)) (node (lf 3227961) (lf 7674737329858134196246) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598057) (lf 3539307) (lf 7674638256163890004000) (lf 598057)) (node (lf 7010555477762724118670) (lf 112162400469046) (lf 140752387375198) (lf 7010555477762724118670)) (node (lf 1080978823225868432) (lf 1022413882771505178) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 972854491500707852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 1105972) (lf 6936804524210208047140) (lf 11879456909)) (node (lf 135802102669463) (lf 16643981390) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 1022420480646676518) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812229816) (lf 7305739393590442262542) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2617548835) (lf 126452897726542) (lf 8191246178216592326704) (lf 2617548835)) (node (lf 4228341807) (lf 1080989262411497550) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 138001460723774) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227913) (lf 6789140491931134230550) (lf 3227913) (lf 3227913))) (node (node (lf 11611234467) (lf 117659421818926) (lf 103361073086524) (lf 11611234467)) (node (lf 14027399365) (lf 1022431474018287628) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 7674521151578461880332) (lf 7315693613) (lf 7315693613)) (node (lf 3293509) (lf 999881587628425238) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10403029131) (lf 3424633) (lf 7674692299359418548256) (lf 10403029131)) (node (lf 97318524526737) (lf 9150566945342316298294) (lf 97318524526737) (lf 97318524526737)) (node (lf 2007257) (lf 140752723329050) (lf 2007257) (lf 2007257)) (node (lf 2007157) (lf 7231799294908138962958) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 1135007170716205110) (lf 90166933553188) (lf 3825475609)) (node (lf 66524279136297) (lf 126459138850916) (lf 66524279136297) (lf 66524279136297)) (node (lf 191323345494092) (lf 1022420481317765168) (lf 191323345494092) (lf 191323345494092)) (node (lf 14020088513050675347516) (lf 7305793436785970806798) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 94569275629730) (lf 1135032459483644004) (lf 1153024871048380472) (lf 94569275629730)) (node (lf 1144019321196298414) (lf 9298185951520720978006) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9076870067985174806694) (lf 124807858061382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 792716004769005590) (lf 3211553) (lf 3211553))) (node (node (lf 33538124849165) (lf 9150566940944269787182) (lf 140750239793214) (lf 33538124849165)) (node (lf 44535388921869) (lf 1022408384407977998) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 7674566187574735667212) (lf 7584211047) (lf 7584211047)) (node (lf 3244369) (lf 7231916395095520575514) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3195229) (lf 7674728324857902694426) (lf 1138823)) (node (lf 8707709976289488486564) (lf 17046683700) (lf 936857580318883910) (lf 8707709976289488486564)) (node (lf 1062963875027697804) (lf 693636812631130134) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992464) (lf 1153018271025725452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918828891648401546) (lf 139647037456389) (lf 7969885240535582031904) (lf 918828891648401546)) (node (lf 102266796662946) (lf 1026922976333381690) (lf 102266796662946) (lf 102266796662946)) (node (lf 118211661586583) (lf 137999447457824) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 6789122473134578204686) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894349) (lf 14630838362) (lf 8191246172719034187814) (lf 12684894349)) (node (lf 94905178115550791936065562) (lf 8486466156383682871372) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248805073) (lf 1022425979412856888) (lf 17248805073) (lf 17248805073)) (node (lf 141304358887615) (lf 1153043559927758862) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6715398561535624495238) (lf 119858310889516) (lf 8191327247407931654200) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 137998105337868) (lf 15369609413) (lf 15369609413)) (node (lf 909355) (lf 140751984681048) (lf 909355) (lf 909355)) (node (lf 3522863) (lf 7231979443291280621590) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3506535) (lf 6789140497428692369440) (lf 1237127)) (node (lf 105015240155307) (lf 1035953265466703924) (lf 114356189364304) (lf 105015240155307)) (node (lf 62127843434513) (lf 1022435872735952918) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731607728) (lf 8191210129628363997196) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5435957263) (lf 918829990555516974) (lf 1153043561135718432) (lf 5435957263)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601495359512) (lf 972867686110003236) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 747675609643401230) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228079631) (lf 17046683655) (lf 7305757426680649449520) (lf 4228079631)) (node (lf 68723570860085) (lf 1026938369496236110) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 1022431477239513148) (lf 1876195) (lf 1876195)) (node (lf 17249050873) (lf 6493974572352735019030) (lf 17249050873) (lf 17249050873))) (node (node (lf 11342766245) (lf 9371909854331165917228) (lf 7969885255928744820796) (lf 11342766245)) (node (lf 5436416071) (lf 1022408384273760268) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 6789041407241773760524) (lf 1859755) (lf 1859755)) (node (lf 3359035) (lf 1153030366324899862) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646727) (lf 3441009) (lf 1153018272367902752) (lf 1646727)) (node (lf 8781505959783715618958) (lf 125356540198966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586627) (lf 1022420479841370138) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 140746884349964) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 138547525812276) (lf 7010609514903689986084) (lf 14027202705)) (node (lf 105015642742935) (lf 125358687682646) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 891803992328814630) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 828740403741523982) (lf 1024123) (lf 1024123))) (node (node (lf 11476983971) (lf 139647037456462) (lf 936845486496284720) (lf 11476983971)) (node (lf 69823216672815) (lf 1080990361923141710) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 1022431477776384068) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 7010510428015306260502) (lf 3178765) (lf 3178765))) (node (node (lf 12550791339) (lf 131953073193006) (lf 891817185998585918) (lf 12550791339)) (node (lf 1663051) (lf 1022439170599796748) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 675616916899020812) (lf 16175177957) (lf 16175177957)) (node (lf 3227975) (lf 6789122479731647971354) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11476787339) (lf 3219847) (lf 1153024869437767712) (lf 11476787339)) (node (lf 132503030833321) (lf 9150620988537844842550) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106587207) (lf 1022408385615937568) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566565) (lf 675618015605342222) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107127827) (lf 918836587625283642) (lf 792724800056721446) (lf 6107127827)) (node (lf 11511025036863824265240) (lf 139653278580836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087639) (lf 972874283179769904) (lf 6376087639) (lf 6376087639)) (node (lf 141304224653501) (lf 7674737325460087685134) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125355869667493) (lf 1144046255204073479) (lf 855785090444673080) (lf 125355869667493)) (node (lf 13624713411) (lf 9298239994716249522262) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 124807858159686) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326241) (lf 7231952421693516349462) (lf 3326241) (lf 3326241))) (node (node (lf 90673421238059478307651620) (lf 9298276001523035996206) (lf 7674737355146901635140) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 846754801915494414) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 720652913172807692) (lf 8523735143) (lf 8523735143)) (node (lf 3408215) (lf 6936804518712649908250) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 936833391063072794) (lf 1597579)) (node (lf 8707709976289488437388) (lf 1080976068271767604) (lf 972886377337913414) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 1022408384944848918) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312604388730732592) (lf 7305739392490930634764) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5301723147) (lf 918828891043889196) (lf 7969930276531855818784) (lf 5301723147)) (node (lf 33538930286629) (lf 9150548933142830039098) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 124805308022816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 7305631307199385174030) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214813711) (lf 15435874309) (lf 972868785957175334) (lf 2214813711)) (node (lf 105016045559963) (lf 9150566957436944203852) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564335777) (lf 1022435875017654328) (lf 14564335777) (lf 14564335777)) (node (lf 140203773386943) (lf 6789095455934860443670) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8486322024707295297670) (lf 136350985551916) (lf 140749837140024) (lf 8486322024707295297670)) (node (lf 56630687883331) (lf 138001326563388) (lf 56630687883331) (lf 56630687883331)) (node (lf 614443) (lf 16845176924) (lf 614443) (lf 614443)) (node (lf 3309873) (lf 855766398747000854) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335879) (lf 3260777) (lf 738678306798600224) (lf 335879)) (node (lf 105015240155279) (lf 1080990361923141684) (lf 140751447851088) (lf 105015240155279)) (node (lf 12396716465226540187664) (lf 1130525562327777302) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958547) (lf 8191237151226128269324) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 1026916381612605486) (lf 1153012775078117412) (lf 3288604689)) (node (lf 93696104730988573316399126) (lf 136353133035596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885015) (lf 90166933610532) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543862660726840) (lf 7010555459613533536270) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375530511) (lf 1026932871938015239) (lf 1153024870511509552) (lf 6375530511)) (node (lf 139100906021037) (lf 1135024762163740750) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 124807186972732) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 7231844335302459260950) (lf 3162371) (lf 3162371))) (node (node (lf 12416524453) (lf 9372062976718496792620) (lf 936852082760745020) (lf 12416524453)) (node (lf 5973286981) (lf 1022418279878557708) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 1152999579327774732) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506491) (lf 936831192845123606) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109962438246534) (lf 3391859) (lf 7674674284960909033504) (lf 109962438246534)) (node (lf 62125695688721) (lf 138550679928886) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698602707) (lf 1022425977399590938) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 5682272792713718054926) (lf 2023635) (lf 2023635))) (node (node (lf 5838921751) (lf 12214255623) (lf 855774095328395300) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 138552827412566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 124805710577702) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072827) (lf 8191201123528620867598) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 1117010364392734806) (lf 140749300269104) (lf 1351717)) (node (lf 140200551866551) (lf 1144050653250650190) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 1022439174357893188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 1153012774138593302) (lf 3326221) (lf 3326221))) (node (node (lf 1417261) (lf 981880382318821422) (lf 936853183077679166) (lf 1417261)) (node (lf 6107521091) (lf 675618016075104270) (lf 6107521091) (lf 6107521091)) (node (lf 16980484325) (lf 7969687071156861091852) (lf 16980484325) (lf 16980484325)) (node (lf 3457357) (lf 7305631313796454940698) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7453250302387237781643) (lf 3441021) (lf 855771896305139744) (lf 7453250302387237781643)) (node (lf 8855234388183685070992) (lf 12482887738) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 1022418281220735008) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 5903651735997144842254) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111115) (lf 1135009369739460666) (lf 6936804525309719674918) (lf 14698111115)) (node (lf 12416630952) (lf 139653412798566) (lf 12416630952) (lf 12416630952)) (node (lf 69825364418639) (lf 124806381764656) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153060609606910140) (lf 1153030365788028942) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88859811084653856798556166) (lf 95669054717996) (lf 7674728341350577111096) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 9298185953719744233562) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 1022435876628267088) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 828744800982728726) (lf 3162407) (lf 3162407))) (node (node (lf 90673421238059478307602444) (lf 12482723892) (lf 7969930296323065118788) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 882783598934523918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 6936714439023520940044) (lf 8523735087) (lf 8523735087)) (node (lf 3178841) (lf 8191183115727181119514) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 303109) (lf 3424613) (lf 972862188082102298) (lf 303109)) (node (lf 34637904994343) (lf 119852807864372) (lf 140750776664134) (lf 34637904994343)) (node (lf 52232104501263) (lf 846759199962005526) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419347153) (lf 8191183108030599725068) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 783705509597364358) (lf 1026915279751708679) (lf 1153035864554209312) (lf 783705509597364358)) (node (lf 11363716799950966136882) (lf 9298140900131284402234) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798001593970114710) (lf 828752498033885220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 8191075022739054264334) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128791) (lf 16107233392) (lf 7010591507102250238000) (lf 4228128791)) (node (lf 105015911211163) (lf 8855464088253328293964) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060287901856) (lf 101162049888312) (lf 122060287901856) (lf 122060287901856)) (node (lf 9445881521099197104318) (lf 7305604289999667413014) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825541159) (lf 8412634126500250615852) (lf 855787289467928636) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 675616916563476492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 124809468772446) (lf 2056429) (lf 2056429)) (node (lf 3522869) (lf 7674728322658879438870) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335889) (lf 3391851) (lf 747685505248051232) (lf 335889)) (node (lf 105015105904783) (lf 1144046255204073524) (lf 1153043564893814872) (lf 105015105904783)) (node (lf 16174948557) (lf 720660609418657818) (lf 16174948557) (lf 16174948557)) (node (lf 974899) (lf 8191246158425383026700) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 1135002772669693998) (lf 7231916400593078714404) (lf 10805715087)) (node (lf 105015777091751) (lf 14630469710) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1022413883576811558) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 792711606722494478) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10551960982613441822734) (lf 1117004866834595916) (lf 7674728336952530599984) (lf 10551960982613441822734)) (node (lf 1564735) (lf 1117012562409111630) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 124807187071036) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3547567) (lf 720658409925640214) (lf 3547567) (lf 3547567))) (node (node (lf 3154485291) (lf 100067235512366) (lf 8191327249606954909756) (lf 3154485291)) (node (lf 7047159881) (lf 882782499422896140) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 6789077436038792790028) (lf 7584194637) (lf 7584194637)) (node (lf 3178821) (lf 972859989864153110) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3539315) (lf 828750299346173984) (lf 2885787659)) (node (lf 91882494582086001678942224) (lf 963870381587415094) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777875) (lf 1022435873004388378) (lf 1777875) (lf 1777875)) (node (lf 1859795) (lf 6493929531958414721038) (lf 1859795) (lf 1859795))) (node (node (lf 117659959222406) (lf 963870384875814966) (lf 1153030367264423972) (lf 117659959222406)) (node (lf 9076653868811560468630) (lf 131956025983066) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 140754334040102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7674701296663068655630) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 1135026961925505114) (lf 7674692312553558081592) (lf 88255274414891845003001860)) (node (lf 1144019321196298414) (lf 9298140915524447191126) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1108016365720846534) (lf 140752723673156) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408159) (lf 7231916392896497319958) (lf 3408159) (lf 3408159))) (node (node (lf 24741897609229) (lf 1135002771931119662) (lf 972881980096708670) (lf 24741897609229)) (node (lf 14698504387) (lf 720654012348891150) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 6789122472035066576908) (lf 16980484269) (lf 16980484269)) (node (lf 3457359) (lf 720660609754202138) (lf 3457359) (lf 3457359)))) (node (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 7305793446681575456800) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 882793494539173920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 7231817309306648477710) (lf 2007269) (lf 2007269))) (node (node (lf 1319067) (lf 13691314252) (lf 1153022670817132582) (lf 1319067)) (node (lf 16644513960) (lf 138555109113976) (lf 16644513960) (lf 16644513960)) (node (lf 14967070935) (lf 140754334122032) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902529086) (lf 1153035863346249742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100616656707747) (lf 9371765739143089799212) (lf 7674737348549831868472) (lf 100616656707747)) (node (lf 11953940559313576148996) (lf 9372063002007264231514) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 124808529248336) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326247) (lf 7010609507207108591638) (lf 3326247) (lf 3326247))) (node (node (lf 103915728511141) (lf 639028) (lf 972885277826285636) (lf 103915728511141)) (node (lf 114912724082885) (lf 972855591482097678) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194287) (lf 1153011673955860492) (lf 16175194287) (lf 16175194287)) (node (lf 3293529) (lf 846761398515499034) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 548871) (lf 3473755) (lf 8191210137324945391642) (lf 548871)) (node (lf 103915460010125) (lf 16107044916) (lf 1153043563551637572) (lf 103915460010125)) (node (lf 130306155323533) (lf 124804100063246) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 7674638245168773726220) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 3506559) (lf 882793494874718240) (lf 112711552835723)) (node (lf 12550856883) (lf 8412634134196832010298) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 972865487086747680) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 693632414920163342) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684845197) (lf 14362402902) (lf 8191210143922015158310) (lf 12684845197)) (node (lf 94905178124558541550665770) (lf 1080976068271784012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967054545) (lf 882806688678707256) (lf 14967054545) (lf 14967054545)) (node (lf 141304358953183) (lf 78072305647630) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 127005338427555) (lf 112161729380396) (lf 8191291218610912624696) (lf 127005338427555)) (node (lf 15369543875) (lf 9298240003512342544486) (lf 15369543875) (lf 15369543875)) (node (lf 892971) (lf 1022439175700070488) (lf 892971) (lf 892971)) (node (lf 3408175) (lf 8191201127926667378710) (lf 3408175) (lf 3408175)))) (node (node (node (lf 319495) (lf 3408231) (lf 999883786651680794) (lf 319495)) (node (lf 91277957943850287122169894) (lf 1135024762163740724) (lf 972891875701358672) (lf 91277957943850287122169894)) (node (lf 44535523156041) (lf 1022425977131155478) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153054011731837104) (lf 7969840193544191967244) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1140973581) (lf 11677319173) (lf 87967910297632) (lf 1140973581)) (node (lf 34638441930791) (lf 9298276008120105762874) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549287205854838808) (lf 1022424878559035428) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577650871) (lf 6494001589552452780046) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127759) (lf 16912449543) (lf 1153022671488221232) (lf 1812127759)) (node (lf 9224227823600260169882) (lf 9298239989218691383372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 882808887701962812) (lf 843875) (lf 843875)) (node (lf 17249067257) (lf 1153006177068728342) (lf 17249067257) (lf 17249067257))) (node (node (lf 3825606697) (lf 1135001672419491884) (lf 8191237177614407335996) (lf 3825606697)) (node (lf 1035945575395639430) (lf 1022405085738827788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958091) (lf 5682236762817187397644) (lf 1958091) (lf 1958091)) (node (lf 3277113) (lf 891795195766030358) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 792721501521838112) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 12214452278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 828747000475746330) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1153040261258608652) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 9060335668) (lf 7674674287159932289060) (lf 14026940557)) (node (lf 105015642841255) (lf 16912449614) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 1022421580158320678) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531563521802424) (lf 7674674275065304383502) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11208532131) (lf 131950455947342) (lf 1153030368069730352) (lf 11208532131)) (node (lf 69823216705583) (lf 1117018059967332430) (lf 69823216705583) (lf 69823216705583)) (node (lf 1062975421309026468) (lf 124807321288766) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260681) (lf 7305649325995941199894) (lf 3260681) (lf 3260681))) (node (node (lf 12550774955) (lf 119858445107246) (lf 140750105575484) (lf 12550774955)) (node (lf 14564270277) (lf 972854491970469900) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 7969669056758351577100) (lf 8389501005) (lf 8389501005)) (node (lf 3342661) (lf 1153043560464629782) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11476770955) (lf 3449251) (lf 7969840204539308245024) (lf 11476770955)) (node (lf 132503030849709) (lf 9298140897932261146678) (lf 132503030849709) (lf 132503030849709)) (node (lf 2007237) (lf 738678306463055904) (lf 2007237) (lf 2007237)) (node (lf 8389599349) (lf 7305586271203111387150) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 12482723845) (lf 140748494962724) (lf 5972959257)) (node (lf 66524279136281) (lf 131956697071716) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 882802290632196144) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 7674728318260832927758) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1026915284316102818) (lf 1117019160485757030) (lf 7305766438277950718008) (lf 1026915284316102818)) (node (lf 1597507) (lf 8855473100950141190230) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 999907975571947590) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 1153018271696814102) (lf 3244321) (lf 3244321))) (node (node (lf 59927477723173) (lf 9298140893534214635566) (lf 999903577860980798) (lf 59927477723173)) (node (lf 51132458688581) (lf 1022413881966198798) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523751535) (lf 7969714092754625363980) (lf 8523751535) (lf 8523751535)) (node (lf 3260753) (lf 7674638252865355120666) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 882790196339834906) (lf 1335431)) (node (lf 8707655931444491223180) (lf 112155421147188) (lf 8191291226307494019142) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1022401787874983958) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 6936804511016068513804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 11543085061) (lf 8191246169420499304480) (lf 1171471)) (node (lf 33538930286643) (lf 1080966172667134010) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976533143) (lf 1022439171941974048) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 6936696425724523053070) (lf 7986798679) (lf 7986798679))) (node (node (lf 1548429) (lf 15301640197) (lf 1153030367398641702) (lf 1548429)) (node (lf 94905178124557991190806554) (lf 8855401037858544992332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14966988961) (lf 936849884207251512) (lf 14966988961) (lf 14966988961)) (node (lf 141304358756543) (lf 140747018665998) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8486285992611741450374) (lf 125355869110316) (lf 972878681561825336) (lf 8486285992611741450374)) (node (lf 1026932878649893058) (lf 137999447515168) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 811083) (lf 140752723837016) (lf 811083) (lf 811083)) (node (lf 3211569) (lf 7305766419586253045782) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3178857) (lf 7231862355198526914592) (lf 1368199)) (node (lf 97318524510351) (lf 1080989262411497524) (lf 140751447752784) (lf 97318524510351)) (node (lf 62127843418185) (lf 124804636835862) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011597390000) (lf 1153025967607234572) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 2214731789) (lf 95666571952174) (lf 140748226625568) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 125358016593996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248486395928) (lf 1022435873675477028) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 13872496543863466164312) (lf 8191102044336818536462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375563279) (lf 17046757502) (lf 7674692308155511570480) (lf 6375563279)) (node (lf 68723570860077) (lf 1035945568885194830) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 972880880249536572) (lf 1892579) (lf 1892579)) (node (lf 17249050865) (lf 6789122477532624715798) (lf 17249050865) (lf 17249050865))) (node (node (lf 11879653543) (lf 9298140892434703007788) (lf 8191246184813662093372) (lf 11879653543)) (node (lf 5973286983) (lf 792710506875322380) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 7674485122781442850828) (lf 2056395) (lf 2056395)) (node (lf 3391803) (lf 7969930271034297679894) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384593) (lf 3457393) (lf 6936804522011184791584) (lf 1384593)) (node (lf 8781505959233624260750) (lf 126456051843126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 882790196004290586) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 999876090070286348) (lf 2007219) (lf 2007219))) (node (node (lf 7674638256168252850316) (lf 139646432870405) (lf 7231970443788607258660) (lf 7674638256168252850316)) (node (lf 135802505322647) (lf 126458199326806) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 1022431475763118118) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1040507) (lf 1153022669206519822) (lf 1040507) (lf 1040507))) (node (node (lf 12013854883) (lf 981902375571374166) (lf 1153035865627951152) (lf 12013854883)) (node (lf 8523341879) (lf 1144040757645852750) (lf 8523341879) (lf 8523341879)) (node (lf 61029942616103) (lf 972885278296047684) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195149) (lf 7305658333195195957270) (lf 3195149) (lf 3195149))) (node (node (lf 11745452171) (lf 136351119769646) (lf 1153030369009254462) (lf 11745452171)) (node (lf 5302231115) (lf 76972794077196) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 1153003977374351372) (lf 16980517101) (lf 16980517101)) (node (lf 3293511) (lf 6936696432321592819738) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624270987) (lf 3375485) (lf 7231979448788838760480) (lf 13624270987)) (node (lf 132503030833297) (lf 9371981917422762115126) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587159) (lf 792721501991600160) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566517) (lf 8191029986742780477454) (lf 8389566517) (lf 8389566517))) (node (node (lf 6107127819) (lf 102263641718842) (lf 8191147093527231856678) (lf 6107127819)) (node (lf 94300641405253634983526424) (lf 131956831289446) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451407) (lf 124806381666352) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153060609606975724) (lf 891790797719519246) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1368103) (lf 1135043454599921784) (lf 8191210153817619808312) (lf 1368103)) (node (lf 13624729795) (lf 9372062999808240975958) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 140750776721478) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 7305739397988488773654) (lf 3195173) (lf 3195173))) (node (node (lf 90673421184014633310388236) (lf 9372080992216517935150) (lf 8191246189211708604484) (lf 90673421184014633310388236)) (node (lf 59929625501773) (lf 1022420479036063758) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927759) (lf 1153009474932572172) (lf 7449927759) (lf 7449927759)) (node (lf 3424599) (lf 7010591495007622332442) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 8191291202118238208026) (lf 1597603)) (node (lf 1433647) (lf 1135019264605519924) (lf 8191327255104513048646) (lf 1433647)) (node (lf 44535523106831) (lf 792716004433461270) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363537) (lf 7674674273965792755724) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5301985295) (lf 94567060324396) (lf 936836689597956128) (lf 5301985295)) (node (lf 64325524332597) (lf 9298122885732774887482) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 140752723378208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 7674566188674247294990) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128795) (lf 15436144742) (lf 140748629180454) (lf 4228128795)) (node (lf 103916399648923) (lf 9298140910026889052236) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248755873) (lf 124806918537272) (lf 17248755873) (lf 17248755873)) (node (lf 9445881521099734106334) (lf 6936669408524805292054) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1384489) (lf 138550008840236) (lf 1153043562746331192) (lf 1384489)) (node (lf 56630687948871) (lf 138003205611608) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 17180680284) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375413) (lf 8191210135125922136086) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598023) (lf 3309929) (lf 6789149504627947126816) (lf 598023)) (node (lf 131404458762415) (lf 1117019159478976564) (lf 999917870841036888) (lf 131404458762415)) (node (lf 12396716465226405969936) (lf 82470352216086) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958515) (lf 882782499758440460) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 1035923580867362862) (lf 6789194542823244169252) (lf 5436088337)) (node (lf 105015777091763) (lf 138552156323916) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777865) (lf 124805576458276) (lf 1777865) (lf 1777865)) (node (lf 13872496542763149099064) (lf 7674638246268285353998) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375858199) (lf 1026932874287022156) (lf 855780692398161968) (lf 6375858199)) (node (lf 16980091067) (lf 1144031961552699470) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 999902478013808700) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139))) (node (node (lf 12416589993) (lf 11677368366) (lf 936852083566051388) (lf 12416589993)) (node (lf 7047028805) (lf 846753702403866636) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 5682272791614206427148) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 1153035863883120662) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3424627) (lf 7969822190140798730272) (lf 1138699)) (node (lf 62125695672361) (lf 139650191573046) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 936833391532834842) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 5903633721598635327502) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 12214919222) (lf 1153025969217847332) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 139652339056726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 91266445238310) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2089211) (lf 1153024868229808142) (lf 2089211) (lf 2089211))) (node (node (lf 55528894308389) (lf 1135024762902249558) (lf 1153043562209460272) (lf 55528894308389)) (node (lf 140200551866543) (lf 1144052852273938510) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 107759119654980) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 6789194535126662774806) (lf 3162383) (lf 3162383))) (node (node (lf 26941055131685) (lf 1035923578652573742) (lf 1153035866567475262) (lf 26941055131685)) (node (lf 13758980291) (lf 1022399588314824718) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 8191048000041778364428) (lf 15906676941) (lf 15906676941)) (node (lf 3490125) (lf 7674566195271317061658) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155085) (lf 3473789) (lf 8191210140623480274976) (lf 1155085)) (node (lf 1080961229026328720) (lf 117660227125306) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 846764697520144416) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040053) (lf 6493947546356924235790) (lf 2040053) (lf 2040053))) (node (node (lf 14698373275) (lf 1144016568994218042) (lf 7674674288259443916838) (lf 14698373275)) (node (lf 16644513974) (lf 136355548954736) (lf 16644513974) (lf 16644513974)) (node (lf 6376054863) (lf 140749300326448) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054703804) (lf 936826793993306126) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88859811120682653817520134) (lf 11543150636) (lf 882806688208945208) (lf 88859811120682653817520134)) (node (lf 55530505183301) (lf 8855473103149164445786) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642313) (lf 124808529150032) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 8191183113528157863958) (lf 3211559) (lf 3211559))) (node (node (lf 103915728511147) (lf 102259816349748) (lf 8191291225207982391364) (lf 103915728511147)) (node (lf 100344827885064449117683724) (lf 1022424877082640398) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 7010501415318493364236) (lf 7449731119) (lf 7449731119)) (node (lf 3211609) (lf 828747000811290650) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 565253) (lf 3457381) (lf 8191327230915257237530) (lf 565253)) (node (lf 26941189316623) (lf 138546787237940) (lf 999907975907491910) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 1022420479572934678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419347121) (lf 828739304229896204) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 79174434898054) (lf 1035922481355735084) (lf 972865486616985632) (lf 79174434898054)) (node (lf 11363716797751741530148) (lf 8855464078357723643962) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777753) (lf 1022418281489170468) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 720654012684435470) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612439) (lf 16643981317) (lf 7231952435987167510576) (lf 6375612439)) (node (lf 9224227824150620029098) (lf 9150611993433217990732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752388292768) (lf 124806918635576) (lf 140752388292768) (lf 140752388292768)) (node (lf 9408965512754617893054) (lf 7674539171474529533974) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046766631) (lf 9298077842039919706156) (lf 8191210156016643063868) (lf 7046766631)) (node (lf 963880284776317062) (lf 1022399588180606988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941707) (lf 140752723886174) (lf 1941707) (lf 1941707)) (node (lf 3408183) (lf 882787996511272982) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598033) (lf 3441003) (lf 6789194540624220913696) (lf 598033)) (node (lf 105015105872015) (lf 102266795671606) (lf 140751984722008) (lf 105015105872015)) (node (lf 14027432081) (lf 1022405086678351898) (lf 14027432081) (lf 14027432081)) (node (lf 811091) (lf 8191291194421656813580) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 1144009971924451374) (lf 7674638258362913259556) (lf 11879456911)) (node (lf 105015777091735) (lf 15301640270) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189211) (lf 828753597545512998) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956054201) (lf 1153018271159943182) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1318945) (lf 1144026464598868044) (lf 882802290162434096) (lf 1318945)) (node (lf 34638576148527) (lf 1135026961187029070) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 140754334220348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 8191075027137100775446) (lf 3383707) (lf 3383707))) (node (node (lf 3959791659) (lf 102266258800686) (lf 972880880585080892) (lf 3959791659)) (node (lf 13490512069) (lf 1022424876948422668) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 6936651388628737638412) (lf 7584194605) (lf 7584194605)) (node (lf 3195205) (lf 999881586957320214) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 3252619) (lf 1153022670414479392) (lf 5033271307)) (node (lf 11216124826914795094032) (lf 8412679167994082541622) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728709) (lf 999883786316136474) (lf 1728709) (lf 1728709)) (node (lf 1859763) (lf 6789077437138304417806) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 981884783385329718) (lf 936838889426518052) (lf 2214797335)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 828759095103651888) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 855762000700489742) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 95119098552483) (lf 1035953267681312868) (lf 846777891189915704) (lf 95119098552483)) (node (lf 139650796044470) (lf 9371927891819419615318) (lf 139650796044470) (lf 139650796044470)) (node (lf 1108016365720846502) (lf 1022431477910601798) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490079) (lf 7674638250666331865110) (lf 3490079) (lf 3490079))) (node (node (lf 33538393350181) (lf 9150548926545760272430) (lf 1153040264614051902) (lf 33538393350181)) (node (lf 14698504331) (lf 1022405085873045518) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 7010483400919983849484) (lf 15906480301) (lf 15906480301)) (node (lf 3490127) (lf 1153009475872096282) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9887797121270128132100) (lf 3383707) (lf 7674728328156437577760) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 1022424878290599968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 7305604285601620901902) (lf 2023543) (lf 2023543))) (node (node (lf 10805797005) (lf 638981) (lf 1153024869840420902) (lf 10805797005)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 846777891659677752) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544902398014) (lf 972855591012335630) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100617059377319) (lf 102266124582956) (lf 7969885253729721565240) (lf 100617059377319)) (node (lf 11953940561512800755716) (lf 9372081016405773746266) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807751488355205353373736) (lf 140752723771472) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375405) (lf 7305757412386998288406) (lf 3375405) (lf 3375405))) (node (node (lf 97318390243469) (lf 14362001460) (lf 972885278631592004) (lf 97318390243469)) (node (lf 114912724082829) (lf 1022435872199081998) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 747674510131773452) (lf 17114718439) (lf 17114718439)) (node (lf 3342681) (lf 8191201130125690634266) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548875) (lf 3490139) (lf 855768598575562778) (lf 548875)) (node (lf 130304812884133) (lf 16643981364) (lf 140750642544708) (lf 130304812884133)) (node (lf 1062963875027697860) (lf 140752723230734) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913457) (lf 7969786150348663422988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11611021453) (lf 3539327) (lf 1153029267484344352) (lf 11611021453)) (node (lf 12282388643) (lf 9298077849736501100602) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 1022435873407041568) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 1153006176531857422) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319053) (lf 14630469637) (lf 1153025969352065062) (lf 1319053)) (node (lf 94905178124558541550665754) (lf 1117004865827618892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248805081) (lf 1022424879901212728) (lf 17248805081) (lf 17248805081)) (node (lf 141304358953151) (lf 140747018567694) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 127005875298467) (lf 11543363628) (lf 936849884542795832) (lf 127005875298467)) (node (lf 13758963909) (lf 9298276032309361573990) (lf 13758963909) (lf 13758963909)) (node (lf 909411) (lf 118754235932760) (lf 909411) (lf 909411)) (node (lf 3457327) (lf 846759200297549846) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3424615) (lf 1153043560733065242) (lf 581639)) (node (lf 91277957943850287122169870) (lf 1144031961552699444) (lf 1153040265822011472) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1022431474689376278) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919390896) (lf 846753701934104588) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731791) (lf 11677319175) (lf 140748226527264) (lf 2214731791)) (node (lf 34638441930775) (lf 13690847308) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549304248486510616) (lf 1022425978070679588) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2039929) (lf 7010510423617259749390) (lf 2039929) (lf 2039929))) (node (node (lf 4228079639) (lf 16912539772) (lf 7010609521500759752752) (lf 4228079639)) (node (lf 1548349) (lf 9298276018015710412876) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 891816086956720188) (lf 811075) (lf 811075)) (node (lf 17249067249) (lf 6051252714582900473878) (lf 17249067249) (lf 17249067249))) (node (node (lf 7046832169) (lf 1144008871808450604) (lf 882808888037507132) (lf 7046832169)) (node (lf 1646665) (lf 1022407284762116108) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 5903597691702104670220) (lf 1958059) (lf 1958059)) (node (lf 3309881) (lf 8191246163922941165590) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187975) (lf 3375473) (lf 8191147090228696973344) (lf 1187975)) (node (lf 8781442908838841073806) (lf 117659958689846) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1022418280818081818) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 999876089399181324) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 117656804573236) (lf 828752497564123172) (lf 11879587985)) (node (lf 105015642841239) (lf 17046683726) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961242) (lf 882796793074057254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315055288) (lf 828740402936217614) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11476967587) (lf 136348502523982) (lf 936845485690978352) (lf 11476967587)) (node (lf 8523341883) (lf 1135032458745249870) (lf 8523341883) (lf 8523341883)) (node (lf 1099004218327990436) (lf 891820485003231300) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293449) (lf 8191093041535610290198) (lf 3293449) (lf 3293449))) (node (node (lf 11611234443) (lf 125356003328046) (lf 1153043563014766652) (lf 11611234443)) (node (lf 14564335817) (lf 1022435872064864268) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 675616916093714444) (lf 8389500973) (lf 8389500973)) (node (lf 3162439) (lf 140747555536918) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624254603) (lf 3473785) (lf 846764697050382368) (lf 13624254603)) (node (lf 132503030849705) (lf 8486529194683838267446) (lf 132503030849705) (lf 132503030849705)) (node (lf 134154915823812) (lf 1022407286104293408) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121131109) (lf 7674521152677973508110) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 12482723847) (lf 140748495061028) (lf 5973155865)) (node (lf 66524279119913) (lf 136354743648356) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232909938767) (lf 891809489886953520) (lf 52232909938767) (lf 52232909938767)) (node (lf 14020088513050138345532) (lf 8191237152325639897102) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125355601207458) (lf 1135033558995271782) (lf 7674701319752812838968) (lf 125355601207458)) (node (lf 4765294659) (lf 9150621006130030886998) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1022439174492110918) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 6936804516513626652694) (lf 3277089) (lf 3277089))) (node (node (lf 59926403915789) (lf 8855473078959908634670) (lf 1153043563148984382) (lf 59926403915789)) (node (lf 42336231399437) (lf 828740403405979662) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 720652912367501324) (lf 7584211023) (lf 7584211023)) (node (lf 3293521) (lf 792718202986954778) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 8191246166121964421146) (lf 1597575)) (node (lf 8707709976289488486540) (lf 963882476215304244) (lf 936857581124190278) (lf 8707709976289488486540)) (node (lf 1062963875027648652) (lf 720658410395402262) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510795824) (lf 7010591487311040937996) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3154255887) (lf 11543085063) (lf 891800694129475616) (lf 3154255887)) (node (lf 31339638579237) (lf 1135009369000886330) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 1130525562998865952) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 7010483402019495477262) (lf 7986798647) (lf 7986798647))) (node (node (lf 103364831690892) (lf 15301640199) (lf 8191291208715307974694) (lf 103364831690892)) (node (lf 105016045559987) (lf 8412697194487219961932) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248805025) (lf 1022431476971077688) (lf 17248805025) (lf 17248805025)) (node (lf 140204310388927) (lf 5903651740395191353366) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8486322021408760414342) (lf 126455380754476) (lf 999900278654992440) (lf 8486322021408760414342)) (node (lf 1630279) (lf 138000521257008) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 124809468690524) (lf 811051) (lf 811051)) (node (lf 3244337) (lf 7674701301061115166742) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3211625) (lf 7674584212968361459744) (lf 1630343)) (node (lf 105015240155303) (lf 1117018059967332404) (lf 999913473465630800) (lf 105015240155303)) (node (lf 62127843418129) (lf 999881587292880918) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 7674728317161321299980) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 963865986829303854) (lf 6494001601647080685604) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 126457528238156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777879) (lf 124805576359972) (lf 1777879) (lf 1777879)) (node (lf 13872496543863466164280) (lf 1153012773601722382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375858203) (lf 112159246368844) (lf 7969840213335401267248) (lf 6375858203)) (node (lf 68723570810925) (lf 1080981565829988430) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859779) (lf 1022435875286089788) (lf 1859779) (lf 1859779)) (node (lf 17249018097) (lf 6936696430122569564182) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416524455) (lf 8855464070661142249516) (lf 1153030368875036732) (lf 12416524455)) (node (lf 7047028807) (lf 1022413881831981068) (lf 7047028807) (lf 7047028807)) (node (lf 2056363) (lf 639588119074684940) (lf 2056363) (lf 2056363)) (node (lf 3440955) (lf 936831192039817238) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646737) (lf 3482023) (lf 7010591498306157215776) (lf 1646737)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 1022424877887946778) (lf 1794259) (lf 1794259)) (node (lf 2056439) (lf 1153043559793541132) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 139647037456436) (lf 7674692301558441803812) (lf 1812127763)) (node (lf 135801968320663) (lf 131955757547606) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 972868785621631014) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007707) (lf 7010609502809062080526) (lf 1007707) (lf 1007707))) (node (node (lf 12013887651) (lf 1035945571099918422) (lf 1153040263674527792) (lf 12013887651)) (node (lf 8523341871) (lf 1135039055815114830) (lf 8523341871) (lf 8523341871)) (node (lf 57731273252903) (lf 124807723843652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244301) (lf 7674593214670058078230) (lf 3244301) (lf 3244301))) (node (node (lf 12550758563) (lf 138550143057966) (lf 936853182272372798) (lf 12550758563)) (node (lf 6107537483) (lf 124803965845516) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 6493947545257412608012) (lf 16175177933) (lf 16175177933)) (node (lf 3342663) (lf 7010483408616565243930) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11476885643) (lf 3391869) (lf 7305766425083811184672) (lf 11476885643)) (node (lf 797232803100295312) (lf 9298276005921082507318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 1022413883174158368) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 675618016410648590) (lf 7852564533) (lf 7852564533))) (node (node (lf 6107389979) (lf 963872583899070522) (lf 792724800862027814) (lf 6107389979)) (node (lf 11511308765289750265880) (lf 136354877866086) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6376087631) (lf 999895880944042032) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345131196) (lf 8191246159524894654478) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 56628540203047) (lf 1144050653854679160) (lf 855785091249979448) (lf 56628540203047)) (node (lf 14161600707) (lf 9372081014206750490710) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 140752723689542) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 7674674279463350894614) (lf 3227941) (lf 3227941))) (node (node (lf 90673421238059478307651596) (lf 12214255668) (lf 891820485338775620) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 855762001170251790) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 6493992581253686394892) (lf 7449927727) (lf 7449927727)) (node (lf 3473751) (lf 7674674281662374150170) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 106663500660870) (lf 3375461) (lf 936833391868379162) (lf 106663500660870)) (node (lf 26941189349415) (lf 1144026463994478644) (lf 972886378143219782) (lf 26941189349415)) (node (lf 52232238784527) (lf 828744801452490774) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363505) (lf 7969822179145682452492) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81605370723237347941498886) (lf 963864887317676076) (lf 8191291205416773091360) (lf 81605370723237347941498886)) (node (lf 11363464596172608782372) (lf 8855419042361449857082) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076770979996205891734) (lf 1022408385884373028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 7969714093854136991758) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612443) (lf 16107044869) (lf 1153043561538371622) (lf 6375612443)) (node (lf 103916399583387) (lf 9371927886321861476428) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248690337) (lf 138001058070584) (lf 17248690337) (lf 17248690337)) (node (lf 9445881521099734106302) (lf 7010456384819777716246) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2751782949) (lf 139649520484396) (lf 140749837238328) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 16845176931) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 17181728860) (lf 1958125) (lf 1958125)) (node (lf 3424565) (lf 855766399552307222) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204805) (lf 3342697) (lf 7231871362397781671968) (lf 204805)) (node (lf 131403519221903) (lf 1144040757645852724) (lf 118754235875416) (lf 131403519221903)) (node (lf 14027432137) (lf 124804636934166) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 1153029266142167052) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1080959577141149742) (lf 6936768495413189017636) (lf 5436219409)) (node (lf 101717107957927) (lf 139651667968076) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040025) (lf 140752723410980) (lf 2040025) (lf 2040025)) (node (lf 141303956299961) (lf 792711605917188110) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6375858191) (lf 1035940073541779532) (lf 8191210149419573297200) (lf 6375858191)) (node (lf 16980091053) (lf 1035947767908483150) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076773038304280644) (lf 1022439173821022268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 7674566193072293806102) (lf 3416479) (lf 3416479))) (node (node (lf 828759099802173604) (lf 1026916379263402030) (lf 1153035866433257532) (lf 828759099802173604)) (node (lf 5973352521) (lf 1022420478901846028) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 5903633720499123699724) (lf 7584194661) (lf 7584194661)) (node (lf 3350935) (lf 972859989058846742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3473779) (lf 828750298540867616) (lf 1006739467)) (node (lf 62125695672337) (lf 918834384776822838) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 1022431474957811738) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 6051207674188580175886) (lf 2056419) (lf 2056419))) (node (node (lf 12215050374) (lf 918834388602028086) (lf 7674728330355460833316) (lf 12215050374)) (node (lf 9076626847213796245654) (lf 125358956118106) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 124805710676006) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056411) (lf 7231979438893234110478) (lf 2056411) (lf 2056411))) (node (node (lf 55528894341157) (lf 1144031962157006934) (lf 140749300367408) (lf 55528894341157)) (node (lf 140200551833775) (lf 8855419057754612645974) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143297191) (lf 124807723941956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162391) (lf 6936768487716607623190) (lf 3162391) (lf 3162391))) (node (node (lf 26941055131661) (lf 1080959575597367342) (lf 972881979291402302) (lf 26941055131661)) (node (lf 14698520779) (lf 693632414584619022) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 6051252709085342334988) (lf 15906676909) (lf 15906676909)) (node (lf 3408207) (lf 720660608948895770) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9887652990688889487364) (lf 3506557) (lf 855771897110446112) (lf 9887652990688889487364)) (node (lf 1080961229026295952) (lf 119859250413626) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232641372183) (lf 1022420480244023328) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 6789095451536813932558) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073868939) (lf 13690830853) (lf 8191183122324250886182) (lf 120409073868939)) (node (lf 136351858475176) (lf 138554572243056) (lf 136351858475176) (lf 136351858475176)) (node (lf 8523604055) (lf 140752723509296) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 8191291195521168441358) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952419553286) (lf 94563234906156) (lf 882806689014251576) (lf 88859811120685952419553286)) (node (lf 11953832472922519257092) (lf 9150621008329054142554) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642281) (lf 999913473130086480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 828744801788035094) (lf 3227943) (lf 3227943))) (node (node (lf 97318390292621) (lf 1026922976333217844) (lf 936856481612562500) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 1022425976594284558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 7231862344203410636812) (lf 16175194343) (lf 16175194343)) (node (lf 3227993) (lf 1153022670011826202) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1105927) (lf 3506533) (lf 999883785980575770) (lf 1105927)) (node (lf 34637904994319) (lf 139646433083444) (lf 1153043563685855302) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 882787996981035030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057660081) (lf 1153022669072302092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95667176464518) (lf 1080958476085460999) (lf 8191327234213792120864) (lf 95667176464518)) (node (lf 11363716799950764785700) (lf 9371972912422530613306) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66526426882121) (lf 1022420480512458788) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783927) (lf 1153009475066789902) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228128783) (lf 16643981319) (lf 7674674293757002055728) (lf 4228128783)) (node (lf 9224227824150620029082) (lf 9298185946023162839116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752388227232) (lf 140752723574840) (lf 140752388227232) (lf 140752388227232)) (node (lf 141304359002353) (lf 693636812161368086) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3288670245) (lf 9371864818334892130348) (lf 1153025970828460092) (lf 3288670245)) (node (lf 1035937878814244998) (lf 693631315072991244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 17181728872) (lf 1941675) (lf 1941675)) (node (lf 3424567) (lf 8191237156723686408214) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335897) (lf 3457387) (lf 7010555469509138186272) (lf 335897)) (node (lf 131403384938639) (lf 7896044233139708969014) (lf 140752387293276) (lf 131403384938639)) (node (lf 16174948553) (lf 1022407285701640218) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 936825695286984716) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 425989) (lf 792723701350400036) (lf 14026940559)) (node (lf 135802505339063) (lf 15435874382) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398278171) (lf 1022418281623388198) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315284696) (lf 6936804512115580141582) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 158331889188880) (lf 117656804573262) (lf 882802290967740464) (lf 158331889188880)) (node (lf 4228341815) (lf 1144034160575987790) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 1022425979815510078) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 720658410730946582) (lf 3178761) (lf 3178761))) (node (node (lf 3959808043) (lf 112161863598126) (lf 1153040264479834172) (lf 3959808043)) (node (lf 14027399367) (lf 891789698677653516) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 7010438364923710062604) (lf 8389501029) (lf 8389501029)) (node (lf 3227973) (lf 82470352158742) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812062219) (lf 3375481) (lf 7010609512704666730528) (lf 1812062219)) (node (lf 11216124826914660876304) (lf 8486466144289054965814) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443449541) (lf 84669375471642) (lf 16443449541) (lf 16443449541)) (node (lf 1728691) (lf 6936651389728249266190) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 1035927978913873974) (lf 1153035864822644772) (lf 3825410071)) (node (lf 31339772813353) (lf 138553095848026) (lf 31339772813353) (lf 31339772813353)) (node (lf 191321265094732) (lf 1022418282294476848) (lf 191321265094732) (lf 191321265094732)) (node (lf 68726792364093) (lf 8191210130727875624974) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905692565667) (lf 1117018059967332359) (lf 8191201146618365050936) (lf 125905692565667)) (node (lf 139650796044462) (lf 8486529212276024311894) (lf 139650796044462) (lf 139650796044462)) (node (lf 1071983720075411622) (lf 972886377807675462) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3522847) (lf 792716003963699222) (lf 3522847) (lf 3522847))) (node (node (lf 26941055082509) (lf 9298122879135705120814) (lf 999903577189875774) (lf 26941055082509)) (node (lf 981896882577490058) (lf 1022407284896333838) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9298240007367613317292) (lf 7231844329804901122060) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3178833) (lf 6789194537325686030362) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9887797121270329483268) (lf 3408255) (lf 7969876233336327274528) (lf 9887797121270329483268)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 891800693793931296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523817079) (lf 7674539167076483022862) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894363) (lf 1105998) (lf 7305766428382346068006) (lf 12684894363)) (node (lf 34638710399003) (lf 139654889193596) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 1022420481854636088) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 8191327224318187470862) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005338443943) (lf 837764093925867564) (lf 8191246182614638837816) (lf 127005338443943)) (node (lf 13490495683) (lf 9150621013826612281444) (lf 13490495683) (lf 13490495683)) (node (lf 909421) (lf 124809066020952) (lf 909421) (lf 909421)) (node (lf 3457325) (lf 7674692293861860409366) (lf 3457325) (lf 3457325))) (node (node (lf 103915728511117) (lf 14630469684) (lf 999906875724759108) (lf 103915728511117)) (node (lf 112713566560397) (lf 124804099964942) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 6789194529629104635916) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 1153024869035114522) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 1153025968546758682) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 16912449588) (lf 7969930297422576746566) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 140754333843470) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 792710506405560332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758734477) (lf 1105925) (lf 7674737335355692335136) (lf 13758734477)) (node (lf 12550824099) (lf 981886979388588090) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 124805307924512) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 6493974567954688507918) (lf 8523800663) (lf 8523800663))) (node (node (lf 1548449) (lf 14630469639) (lf 1153029267886997542) (lf 1548449)) (node (lf 94905178124558541550600218) (lf 1144026463994495052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967054497) (lf 891813887933464632) (lf 14967054497) (lf 14967054497)) (node (lf 141304358887647) (lf 999877189581914126) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005875364007) (lf 117659287601196) (lf 1153035866164822072) (lf 127005875364007)) (node (lf 15369576645) (lf 9372081028500401651824) (lf 15369576645) (lf 15369576645)) (node (lf 909387) (lf 124809066119256) (lf 909387) (lf 909387)) (node (lf 3506479) (lf 1153024868766679062) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1171591) (lf 3457383) (lf 140747823972378) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 1144034160575987764) (lf 999913472794525776) (lf 91277957943849737030778894)) (node (lf 44535523155985) (lf 972859989528608790) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107209818288) (lf 1153024868095590412) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288473615) (lf 11678048302) (lf 999887085186564128) (lf 3288473615)) (node (lf 31339772698647) (lf 117661435084876) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900403601495359512) (lf 1022431475628900388) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528305946681) (lf 7674593210272011567118) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6375563287) (lf 17046683653) (lf 7231970450385677025328) (lf 6375563287)) (node (lf 33539064504365) (lf 9372081008709192351820) (lf 33539064504365) (lf 33539064504365)) (node (lf 811043) (lf 936852083230507068) (lf 811043) (lf 811043)) (node (lf 141304224751857) (lf 6125039690877872898070) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 7046897705) (lf 8855401020266358947884) (lf 1153029269363392572) (lf 7046897705)) (node (lf 4899528773) (lf 747674510601535500) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 6493893502061884063756) (lf 1859787) (lf 1859787)) (node (lf 3326265) (lf 891795196571336726) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1384583) (lf 3408241) (lf 792721502327144480) (lf 1384583)) (node (lf 8781505959783715651726) (lf 119858981978166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151171) (lf 846761398985261082) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 76972794019852) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 136347495333895) (lf 828752498369429540) (lf 14027071633)) (node (lf 100617327796375) (lf 119861129461846) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 1022424878693253158) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180837560) (lf 8191183109130111352846) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013838499) (lf 138547525812302) (lf 8191291214212866113584) (lf 12013838499)) (node (lf 4228309039) (lf 1144039658134208590) (lf 4228309039) (lf 4228309039)) (node (lf 9003074083391570215076) (lf 1022425980218163268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326217) (lf 738672809240461334) (lf 3326217) (lf 3326217))) (node (node (lf 11745452195) (lf 126455514972206) (lf 140750105673788) (lf 11745452195)) (node (lf 972891882211819716) (lf 124803965747212) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315497005) (lf 8191029985643268849676) (lf 7315497005) (lf 7315497005)) (node (lf 3211591) (lf 6493974574551758274586) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10403045515) (lf 3187075) (lf 8191201133424225517600) (lf 10403045515)) (node (lf 132503030849681) (lf 9371972910223507357750) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 747685505717813280) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 7969669057857863204878) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 12483354682) (lf 6789194543922755797030) (lf 1269787)) (node (lf 66524279119897) (lf 138553766936676) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825364451415) (lf 1022431476434206768) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852565098911132447113276) (lf 1153029266276384782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125355869642914) (lf 1135039056553410672) (lf 7969849224932702535736) (lf 125355869642914)) (node (lf 13356277955) (lf 9150666042126304673878) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 108858631282758) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293473) (lf 7010591492808599076886) (lf 3293473) (lf 3293473))) (node (node (lf 90671650296583557193433100) (lf 9298239972726016966702) (lf 140750239891518) (lf 90671650296583557193433100)) (node (lf 51132727140421) (lf 1022418280012775438) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 8191075021639542636556) (lf 7584210991) (lf 7584210991)) (node (lf 3342673) (lf 1153018271965249562) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335435) (lf 3342685) (lf 1153030366593335322) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1026932871938015284) (lf 1153035867104346182) (lf 8707709974640019669132)) (node (lf 44535523139599) (lf 1022405086409916438) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488242360368) (lf 7231952416195958210572) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5301739535) (lf 11543830572) (lf 1153030366995988512) (lf 5301739535)) (node (lf 33538661834789) (lf 8855401027962940342330) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571270) (lf 87967910354976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7231844330904412749838) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813719) (lf 15301927012) (lf 1153035864956862502) (lf 2214813719)) (node (lf 105016045559979) (lf 8855419052257054507084) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248755921) (lf 972878681226281016) (lf 17248755921) (lf 17248755921)) (node (lf 140204310257855) (lf 6493947550754970746902) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8486322024707362447494) (lf 131952938975276) (lf 101162049830968) (lf 8486322024707362447494)) (node (lf 56630151028807) (lf 138001058127928) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007659) (lf 15234564188) (lf 1007659) (lf 1007659)) (node (lf 3260721) (lf 7969849206241004863510) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204807) (lf 3228009) (lf 738678305993293856) (lf 204807)) (node (lf 97318524477583) (lf 1144039658134208564) (lf 1153043564356943952) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 1022439171270885398) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 7969876222341210996748) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 981880385338818606) (lf 747687705076613156) (lf 5435957261)) (node (lf 93696104703966975552176150) (lf 131955086458956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885015) (lf 1022439172210409508) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466033208) (lf 6789194530728616263694) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228046863) (lf 981896878013235276) (lf 846773493948710960) (lf 4228046863)) (node (lf 12685107373) (lf 1117010363385823310) (lf 12685107373) (lf 12685107373)) (node (lf 1859747) (lf 103360737542204) (lf 1859747) (lf 1859747)) (node (lf 1157564759124410608) (lf 7010483406417541988374) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11879653541) (lf 8855473077860397006892) (lf 7969930291925018607676) (lf 11879653541)) (node (lf 5436416069) (lf 828739303894351884) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 8190993956846249820172) (lf 1663147) (lf 1663147)) (node (lf 3473723) (lf 8191291199919214952470) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646761) (lf 3359091) (lf 7231952427191074488352) (lf 1646761)) (node (lf 62125695688749) (lf 136351656640566) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 891797395259047962) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 140746884448268) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 12214255621) (lf 1153024869706203172) (lf 1237015)) (node (lf 7010591510958326464662) (lf 136353804124246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1022435873809694758) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007675) (lf 846754801445732366) (lf 1007675) (lf 1007675))) (node (node (lf 8338730055520019054755) (lf 1080981567373705302) (lf 999895880608481328) (lf 8338730055520019054755)) (node (lf 105015911309487) (lf 1135043453861691470) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798918) (lf 999906876060319812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 8191102048734865047574) (lf 3260685) (lf 3260685))) (node (node (lf 12550758539) (lf 139649654702126) (lf 8191291221909447508030) (lf 12550758539)) (node (lf 6107553867) (lf 140752723214348) (lf 6107553867) (lf 6107553867)) (node (lf 16175177901) (lf 6789095450437302304780) (lf 16175177901) (lf 16175177901)) (node (lf 3375437) (lf 7231844337501482516506) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13624369291) (lf 3416479) (lf 7674701306558673305632) (lf 13624369291)) (node (lf 1080961229026328744) (lf 112162668904506) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775720983) (lf 828750299010629664) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980582645) (lf 1153003977508569102) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 1026922978682372154) (lf 1153018272770555942) (lf 12550627467)) (node (lf 136901614297257) (lf 138553901154406) (lf 136901614297257) (lf 136901614297257)) (node (lf 8523604059) (lf 96764003377200) (lf 8523604059) (lf 8523604059)) (node (lf 1153060609606975676) (lf 891790798524825614) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88858040197222780681601030) (lf 1144052852877934716) (lf 1153025970560024632) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 8486529214475047567450) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 140754334302278) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 7969822184643240591382) (lf 3309861) (lf 3309861))) (node (node (lf 90673421238057828838834188) (lf 1144014369366392884) (lf 1153030369411907652) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 1022421578547707918) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 6789140486433576091660) (lf 8523735119) (lf 8523735119)) (node (lf 3490135) (lf 828747000005984282) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 106501) (lf 3391845) (lf 1153035864151556122) (lf 106501)) (node (lf 26941189349391) (lf 117653516173364) (lf 999907975236386886) (lf 26941189349391)) (node (lf 43435743043599) (lf 1022418280549646358) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191877809) (lf 828739303424589836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 96216999387275) (lf 981879285827190828) (lf 936836690403262496) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 9150566947541339553850) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 1022413883442593828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 720654011879129102) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214780943) (lf 16107044871) (lf 140748629278758) (lf 2214780943)) (node (lf 105015911276699) (lf 8486529206778466173004) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752388292816) (lf 999900278990553144) (lf 140752388292816) (lf 140752388292816)) (node (lf 9445881521099733975230) (lf 7231817313704694988822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288670247) (lf 8043699245025388494892) (lf 7674701321951836094524) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 1022395190134030348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 122052770816094) (lf 1941731) (lf 1941731)) (node (lf 3473717) (lf 1153025968278323222) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204817) (lf 3359083) (lf 7305658338692754096160) (lf 204817)) (node (lf 96218744414351) (lf 1117024657037197364) (lf 140751984623704) (lf 96218744414351)) (node (lf 132505178579145) (lf 140747555495958) (lf 132505178579145) (lf 132505178579145)) (node (lf 974931) (lf 891789698207891468) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 1116988374160179246) (lf 7010555471708161441828) (lf 9731956877)) (node (lf 101717107957911) (lf 14362001486) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 792724800526483494) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 8191147080333092323342) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10551960982613844508686) (lf 1080976068271767559) (lf 1153025970023153712) (lf 10551960982613844508686)) (node (lf 138551150198956) (lf 1080983764853276750) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 103361073143868) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 7969714098252183502870) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 1144009971319865390) (lf 972880879779774524) (lf 1400875)) (node (lf 7047094345) (lf 1022421578413490188) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 6493929530858903093260) (lf 8389533805) (lf 8389533805)) (node (lf 3547567) (lf 8191327228716233981974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812045835) (lf 3506547) (lf 8191183119025716002848) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 9150503894947532996662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352197) (lf 972862188551864346) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 6124994650483552600078) (lf 2056371) (lf 2056371))) (node (node (lf 14362534022) (lf 100064618463286) (lf 882795693897973796) (lf 14362534022)) (node (lf 9076653869361651826838) (lf 126458467762266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 140752723427366) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056379) (lf 7305766415188206534670) (lf 2056379) (lf 2056379))) (node (node (lf 88255274378863047984037892) (lf 1035947770123173978) (lf 7010609525898806263864) (lf 88255274378863047984037892)) (node (lf 105015844192430) (lf 9150566962934502342742) (lf 105015844192430) (lf 105015844192430)) (node (lf 135805189808295) (lf 140750642503748) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 7010555464011580047382) (lf 3211543) (lf 3211543))) (node (node (lf 33538124898341) (lf 1116988373153202222) (lf 8191327250706466537534) (lf 33538124898341)) (node (lf 13758980235) (lf 1022401787338113038) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 6493974566855176880140) (lf 16980484301) (lf 16980484301)) (node (lf 3440975) (lf 8191075029336124031002) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9887797105876965343236) (lf 3539325) (lf 1153025968949411872) (lf 9887797105876965343236)) (node (lf 1080961228892078224) (lf 125356808634426) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151174) (lf 1022421579755667488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072821) (lf 7010456380421731205134) (lf 2072821) (lf 2072821))) (node (node (lf 119859250946186) (lf 13690830855) (lf 828753597881057318) (lf 119859250946186)) (node (lf 136351858475176) (lf 139654083887216) (lf 136351858475176) (lf 136351858475176)) (node (lf 8523604047) (lf 140749300523056) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902529118) (lf 936826794798612494) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 96218610196643) (lf 100067101294636) (lf 1153029269094957112) (lf 96218610196643)) (node (lf 97926681079912863791333380) (lf 9298276025712291807322) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 1022439175163199568) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 1153022669743390742) (lf 3309863) (lf 3309863))) (node (node (lf 103915460059301) (lf 13690830900) (lf 1153035866970128452) (lf 103915460059301)) (node (lf 100344827939107644646129676) (lf 1022431474152505358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 7674584201973245181964) (lf 17114734831) (lf 17114734831)) (node (lf 3277145) (lf 7010609509406131847194) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 122887) (lf 3539301) (lf 84669375414298) (lf 122887)) (node (lf 25841409253391) (lf 981902372551442484) (lf 140750776762438) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 1022424877619511318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419117745) (lf 7010609501709550452748) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 95667109314694) (lf 1116987273641295879) (lf 972865487422292000) (lf 95667109314694)) (node (lf 11363716799950966136868) (lf 9298239979323086733370) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 66526426882073) (lf 1022421580024102948) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 738668411193950222) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612431) (lf 16644104312) (lf 8191183127821809025072) (lf 6375612431)) (node (lf 9224227824150619963546) (lf 8855473095452583051340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140751985574048) (lf 855787289937690684) (lf 140751985574048) (lf 140751985574048)) (node (lf 17249067261) (lf 8191048005539336503318) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825541157) (lf 963864884029276204) (lf 7674728343549600366652) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1022401787203895308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 17181925480) (lf 1958115) (lf 1958115)) (node (lf 3473719) (lf 1153029266813255702) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598041) (lf 3506539) (lf 7231916398394055458848) (lf 598041)) (node (lf 131404458745999) (lf 9150422830154240180278) (lf 17180721244) (lf 131404458745999)) (node (lf 16174948497) (lf 792718203456716826) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 1153035863212032012) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 425991) (lf 1153018272636338212) (lf 10805715085)) (node (lf 101717107859607) (lf 16107044942) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 846767996055027750) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153058410315284664) (lf 7010591488410552565774) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319057) (lf 119855827861582) (lf 1153029268558086192) (lf 1319057)) (node (lf 69823216705591) (lf 1035953265466703950) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260036) (lf 1022435875420307518) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211529) (lf 1153009475603660822) (lf 3211529) (lf 3211529))) (node (node (lf 11745468587) (lf 11677581358) (lf 999902477678247996) (lf 11745468587)) (node (lf 14564270279) (lf 1022425976460066828) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 7231799293808627335180) (lf 7315693645) (lf 7315693645)) (node (lf 3260741) (lf 140747555438614) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597722763) (lf 3408249) (lf 7231970441589584003104) (lf 9597722763)) (node (lf 97318524526761) (lf 9150548930943806783542) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777861) (lf 124804905369626) (lf 1777861) (lf 1777861)) (node (lf 9224480056518695862450) (lf 7010438366023221690382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 1080963975187660854) (lf 972867685640241188) (lf 5972893719)) (node (lf 66524279136309) (lf 139652607492186) (lf 66524279136309) (lf 66524279136309)) (node (lf 191323345494106) (lf 846773493613166640) (lf 191323345494106) (lf 191323345494106)) (node (lf 14020088513050675347548) (lf 1153025967741452302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125905692598437) (lf 1117018060974129252) (lf 846777891995222072) (lf 125905692598437)) (node (lf 139650796011694) (lf 9150611998930776129622) (lf 139650796011694) (lf 139650796011694)) (node (lf 1108012517094375590) (lf 1022435875957178438) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178785) (lf 8191147084731138834454) (lf 3178785) (lf 3178785))) (node (node (lf 33538393350157) (lf 8855419035764380090414) (lf 104460584714302) (lf 33538393350157)) (node (lf 1679437) (lf 747675610113163278) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7305631306099873546252) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 7010555466210603302938) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11610988683) (lf 3441023) (lf 882793494069411872) (lf 11610988683)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748119) (lf 1022425977802244128) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 693632414114856974) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269901) (lf 14362001413) (lf 7674701309857208188966) (lf 1269901)) (node (lf 33539064487979) (lf 1026932871938031692) (lf 33539064487979) (lf 33539064487979)) (node (lf 140202699612375) (lf 855785090914435128) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 1153040261392826382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875314855) (lf 8043618180232095678508) (lf 1153030368606601272) (lf 127005875314855)) (node (lf 13758931139) (lf 9298194966416557129828) (lf 13758931139) (lf 13758931139)) (node (lf 893027) (lf 138003205554264) (lf 893027) (lf 893027)) (node (lf 3522861) (lf 7969840199041750106134) (lf 3522861) (lf 3522861))) (node (node (lf 130304812916909) (lf 15301640244) (lf 107759119597636) (lf 130304812916909)) (node (lf 130306155323589) (lf 137998239498254) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 7010555458514021908492) (lf 17114718383) (lf 17114718383)) (node (lf 3391835) (lf 7674701303260138422298) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p37719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x367e6cf84e72739367e5ac84f1167535be062805099b3367c66c854d1add4ea61e286bc818f031c0284085810a08329d3c4e709d62ca29d2c3ab274712ac3a1c0430e861fda9d0c7f510b61f829cfc26b00a11db642d876ca73b13ac598539b8b8a262a9ccc1bb06560c1a9cbc263272b17e4123524f8da2493a9c3c307270e132a9c9c45106da0e6a9c8c0d705b14e3e0e281c100294e361b6836708c9497e197925ea71703f48385389850e4c2a98fc6d30bfe4c7a9c3c7b30f6e201a9c2c6d30d3217ec38a536b8d1e4daa3e7c6d50f9d4e0e36887cea69f4d3c38a47eb90c61faa9c0c44d09a120e62f284250b2620e420d537f90261f6a9bec5e309ce1a1c98b537b8366032402853798f6e1eca9bbc79f104f213441352e18d9e0cfc97048798d9e0a0419e83028df321e43d486cb0df218e418144978842125a9bad28310d54bae29192eaa6e71a142f486f6a6e3061c122536f8176026a9b6c5a70cb2135a9b5c0d105614da61c9854ea6cf192c143846526cb0dfc00a536383660be29b0c3d5089a135a9afc6d724920c849258287261949f636b86ef0de2192c93e535d8e86010a924c6d70b5e07340e792488f43216c3d0535b81263c2241cc83910de1f529acc7f90f4b20443d25357888a11e299ec4ad26794d5636b83530e314d4e2e68620a6a3178c3fe534f8ca60c6a9a6c5e30ded20f641e8592a69717dc38953498bf2090a9a3c69b0e254d161c9921c90db1b5c43684d2a6871b5c07984d509a616bc436c65d06451cd639a886ca683109430652fb8d9a0f342e192fa8e771cec43586e0a67f07242d853058dae07241a985ff0e36194c19147fd8d9a4cac3fe9304a6534ca43f5533d8896124a99dc6d703920d4c2ff831b0ca61c6a99bc5db266d4ce60e1832f266f021c10647fd8ffa1bdc39d862d10d61b7a99ac87b0ff94c1636684c7098a161c98246fd8d961bf2999c6770ddd4cc62f786fca4f31b5c93c532f8bee1c62996c6890df54cae364887910fa1cec39a886b0ffe131c26285810c621b7a139c44f002909be139804b04dd125e126860c8923125c3288490a653218c43f53278d961b7c3c493258d961a142f486f88aa7148c2a95323895a1462990c71d0e294c7e1a98714a63b0d5438a531b8352150298cc52b0a5e062a98bd2590ded20de39d88370b2520162c9886b10f620da39bc73710094c562e184db262713ac36593110dbe21ac39d87fd10f249ca988c4eb079e17bc365862d0c621bdc93f84c2a61f21bc3ff530d87b60f6400a530b87ae0f4c00a53098dee49fe93f87fea60f4bbc43f53058c6e1bda981c52d0a5e0052980c68709e21bda3e8c84d0fa14bfe2eb86f0a5fb21b44378846a5db494442247818b764bb4305878110f6211297dc87d0e6a1ffc43c873b10d6136c36f863109854be62f192f78d961be297ac5290cea17442a052f38a52175495652f1810e082a3c4d2db10f11ce639c8788a5df218c41252ed8372093c1115257a4ae164a975c3930aa54ba610792e7818209d2972c5931006213441e52e3810e083a970c28106054b7e2c185910c1a085c20e46f78d961bda3e7c6770dd50fd626183f50ffa21ec3e752dd8ffa4b6e43d886a8f0b21343c252d98d9606f41a182270dfe1e144268880a5af00ac0c485fd25354b5617680430f461d0e4218742a5a70d9c1ce52d18352050c0b252cf85760bc2966c02b035608b40c452cb90d21d82964c45109a54b1e06a86a301ad491e3509246a58b0ef422052c381c2039474a52c18ca6197424752bfa57e40ec0d39046a57f068c0d29058a57b14ac2aa85b0a577050c0b152b5805a4ad295cc32b0f554ade95685b10daa03da959c1ab03520822846d2b321060ebc84b5079a0f242341d39082a0f30eb41d99078a56b0dac1cd52b3876e0ecc83d52b1a48a0e84957c3bb077a1012956c6d7038616c2950c1bf25414aae01581ad00a14aa61ab85ff06b54a9e26785b0a54b06fc2ed92a387aa16c2950c5fd04894a7e855860721314a7629586d30d32197a3b5c8690ed54a6e0d4802b0286063294ccdcf1fd203ec7054dcf821203f46e75297845a4a5601581ab031d1f1643387c4a52710d402852918d924a3c26383050ffa18cc39d886b0dcd4a3e36487a90f621cec39b886b100a131426386310b021b9a946c341012604da376c6d10ba219d4376528b8d961a241a586fea5134a24373886b0e761ea442783030b1a1902944c57f0b061904181928790a6218c3d65285896a146a941c87b0f514a0636582810d120c2c93586f8a4ff1cd443e52638a4219b42e09262a4fb167418d527b8a5214fa93cc31d063e192c2ce86f2a4ef1a8c32f41ed849a07b293ac6d507aa135a939c6cb0bde0f3c37b8637098549c61e186bca4df03b4185526d8a520e242a352678cd6171419686e0a4c31b2c93647ab8d96499c39d886b24c21eac39a887d24db1bec37e862d0afa1b82930c3050c664982935c87d24d321bc3d552678d961ea443c83050c721bea932c27d0605498e0aa853aa4c30c1c2c186e0a4bf070c18f525d85060d7a92dc6cb0be206e437c92598b2621f492bc86f1071495633185c30dc1494e36680ed060d494643d8878a49f19dc379524d8e6e220a925c4d70cba0c82924c4d708aa0052923c52b0bfa061c2b0524586d60e8a921c69d0e35) (ReplayFast.packedGroup 6 0x1fac23b5369817602729a7c1b910794cb68c986a924714c861b3839ea63b005c9ec52e38d9e4e1a96fc6cb26f920e61e58838a5b317cc96f43f58d9a0fd2944c6c925114ac6013941ca4e314a49385281a7e24e423c0c24f0f0114fe294853ea4e71a2c9b4526f8da64d3a932c5f125b1493601692b0a4971b5c925487b89d649ca437c6cf24dd21a619f928090cf148c92648638daa4fe2430c6d327c5216e369931c90b31b5c9ed48578d9e499242ac523278d213e01593c0909b06cc6b7484b8d9e4e62421c5db25c520ee369932090631b2c99643078d9e0c1a29ac5210a69153e291854e82af00640ab4159803205621bbc01b06ed0dd600d837486f3006c1bc4079802e01e203dc01700f501d600b807480ef005c03b407d802e01f2069c02101a5025600f809482e3008c0b84173804605ca0b7c02302dd0dee00d837a82eb008c0ba4397804a0e5a1ccc02507310e5601283948df71b2c37d45518a46154240bc86f102d20be43d883a904321ec41047bf90861efa3a7c8430e9d204e42188308f1f210c3c747e390861f8a3e4c85b105d1ef642d87bc8eeb216c3ba47b790b61f223ccc7b70f311dfe3db877e8ebb1edc3ae47ef90261fba3e9c8130fa51d6e409875a907b213441e4835909a212a40cc86310c11e564318794901f218c40c47b58f6a203a3e1c7b50f8520ce3da88348ff71ed43fd47e78f6a1f9a3e6c7b50f99204640888328f2320443c8477790221dda3b7c8110edd001e4348006901321a440447bb90d21eea398c8670e611dc643387708c832164320484190ae190241fc8550c8120ee42786408b2721042c94747907e164a3a2c83b0b25010e3a380428e7f1d14021473d8e7e010a399c73d0085001e3998006a84f054429d47b38f661edca12c8850dfd508e277834501da0c1431f86cb060e164431c85890dfe508643e87ff90de1ffc26553318d964cc2181c6cf06050c2e367830a860b1b3c18243098d9e0c2236fc6c90dbd1b9e36486e68dcb1b2437252558d92495237fc6cb0dfd131e36684c689971b3426544c38d9a130a262c6cd0989132636684c88a6f148429b45398a4214e229dc5210a755036016940ca813009ca0453d78da64f5a9b7c02726dd4f5629593d4a673176c99c5393805a4e4a92fc6d724bd4e5e0df9396a65f1b4c997534b8da64d2a9aac5ff26a94d1e3699346a58f00a496352d783524b5a999c6d126654c6e294931aa5a700b496952ff8da24bfa980c5ef26014b2636a92c8a57706a495d4189805606220c5c02b03150636015818c832300ac0c8439f805a0e7a1d1c02d07450e76016839c873700b41cd43a1805a0e82922c02d24891c5e36987168e2b1b4c38a47198da61c62389c6d30e251c6e369871aa4871b4c921418f8056063a26ac6d509a9134e36a84d286471b5c19144d98daa1362268c6d509a1135e36a84d6a7031b549c046ef8da21bba0a7c52f029d0dbe296836e813f009c04f45618a56158206bc02901ad036601480d8813b009c04e4099804e026204dc0270135035601480d48a8314a42a045458a5215122afc52b0abd1576295855c8ab714ac2ad45598a56156218dc6d706350c7636b831c863f1b5c18f43218dae0c82933c6c924cd150e29485428a8f14a42a346f38da21bca378c6d10de11bae36886eaa81f009ca0754058d925012a00c6c928014d8636a9360a6db1b549b6531980564c626fcc1df03b637e2398c731000d507e0688acca83b0264034941b80d616c2a0cd1170c0e443aa0bcf0b0222409aa0acaf5139a093c4c9436d873e14b41b6865ea82716a40e781cd0cbe114c00a54118b52169c0389302a49b17a42a847db8d9617bc20e86ff249a1f6aa07c0bd281150361b5839ca817191c32786bca81301ac04d5407804e00ac12254058d9a1b3c54c54038b8205540f454018d9a1b2c5bd53ff805a1242938c52f0b5205941055107a20e481229fc67124e214fa9fec6950ce612bc36053fba0fe14cc81746c783860cbc07d820c8d8b1b1432186c6a7f319cc226865ea7ef0bbc02853f595de0e4c56853f3808e002c0b253f1805200ac16c53ef9d1e3cc40918fcea7db3f5479c81231d2d1cee364873aa7d7494440a53e98a4617b434693e8a1a7055486953e982da154237cc6c90df14f9e33485bd0dc31b2437053e58d224c7a3bec84d0ef91b8e36486e2a4cb06f493241f383e616c29f1c35127ad4b6e0d392d48df31b8496d86f88fb321343ec47a989ce1bda39dc73b0f51441e883854d23dd206e14b8797903621343cb53e18b4a189a429c8630886214a9efc3b527754a1e9438640a7bb065466a53bba776010a9edc22b04620c8a9ecc043277601f29ebc5f70e294f562fa855aa7a71a549e8c4b10d79209641288630fad4f3e257848ea79b213440d53cb8da61b5c118835ca7930d2c51d53c78bd2153a3a0c85b0e82010a9e2c81910c621c29e1c0bb00a14f06116818a8eab1fc4433875490a321bc4288640a77f098c44753bda77a25ec1948972a77b0cac19689f0a7774e7439f47f58fea216c9dcc76302794b2e23a841912791d2e965874aa76f2bf41a189cc8f3b218c3ce53b58cda4ece431885390a619029d8c43f00a14ebe42d87f48ea7219c3a94d9f86b6090a5b6cd9f16f62d4c2728b6ca75b29fc19f8a50a7571f7c9cec8690e95)) (q (ReplayFast.packedGroup 6 0x52a23c5c0ad04ae01d49ce878aabd31aaca39854eabcf4bdc2c48302abcb1a7c2ac55e385060c6a180c58d06022142af0c5f50c41577e2fb9346907f20f441f481daa9a4bda3e9c53507e21f4c40e55dd89f61c4aaedc27b105d57661c9930109e222043ec841a8cc318cc31686310cc21e743f582ad08f20b6c24d86c0abaf06ec18155d58e3e4e0aae9c14303111ade2f1867d0ada1adc97b54ab8cba56dca558320ab8f571c44055d1902e211aab4d56910fd573e2b685372b961ab2ae6c56d0a69572e40b885eab93494497b55c7906a182aae2c6510d85570e92886f6ab8319ac19486e0ab7f4bb437b55bd86e2509aaddc0f326c11ade9768608881b1adc2ad82bf01b1101e206859b080d56e614282f0ab6f0a1c0e68320ab6b1dbc3e055b382ba56c62ea8540ab5f000403b55ad835a0afc17a55ab8b3a16bc20455a9808200f401c95a78fea128aad2c36506e9568e01280211f4956862fd871aab3f0dd4acec7c30ea1566e02782f0ab3309d40d986c4ab2f0f549c055958b2a168c20454ff8bb653faac9c56316c956463039240ab1f0eb43a0558d809e09d2ac5c6a10bfa061c2ad445d8b3616bc10442d7805601440bd80d4859f0b5c32982ce88af115c22e865eaadb02dcab6558983a20582ac3c14702c9561624280d6ab070b0415b865eab03122c1cd557f80aa0252abec05f016e026aabdc65b0c9e0b52abcc6350c7a55de97b9575a4d60c0aab9c1af02c955c636b86d12adf4ef45038993064e29faab6c05f011155ae2288492aad3206435655678afa4bdaab2c82f10b9558e9e28534aac318e4181555f857a0ae49ea555d814e0294820555b816602a47435559876a35e23f2c8110fc9555e6af8ccf0a9a361a9e5c0bb04624f2c95855558e7e20442bd55538d0a4c949838854aaa3194c32e8492a6430eec990554f8d0a4c94a33954d903221faaa5c1fb02c5552611880bb04d9551e36b828324ed54ce1419532aa8b02e404e55438be21bfaaa0c1231d1954fe3ca8298aa7b0a0c169553b83424d72a9cc35303924c7c3298322aa6f0a0c1a895212a4554d618e831f0ca6169438a5533869e54c60e483228eab1d54253552f8cfa1beaa96c883106149be1a9926e80f302bc21993ab00f154ae13d82acaa5306e4a6d552783860cbc18d552581a20ab2a91c69d06a21c52a90c5a50645547e1a28a7aaa3b0a0c32f5511900e1cdc9bc88832a21546e0db8320aa330554336853690630d2c418551784f64ecaa8ac5910615544e1a686faaa230d1437e86fb0b1218e4185550f869a5422a86c6390dfd542e1948856aa1317c437e485b8d3a17fc42d55078cfe4ecaa82c341037a21baa81c1bf041954060df8246a9ff06fc2d854fd815601f2a7dc139044e02cc1d4819704ba036ca2f54f981da0c22a7bc155052d26b62de85c5135953d634894f3896a1af2a78c5ff06a61c6aa77c1af04e953b61e785f3083d1ce6189865e8b27024c1e582270e72164aa75c6df0f121beaa09d413064152563389494a9c719ac2e294e2a9d31a4438b54e780be00524f2c5f113c9538613d866b29c151462e19450a9cb1a7c2ad5377a6ee0aaaa71c32d0dcd5386291868d27652a8619e8aa0a69f17cc9a754df839e0c7aa6ec1bb065621e2a6dc0930be60892a6cc82f10d5535e31d883ca9ab0a049b554d38b5e08329abc0d10d1e4d5aa68c3cf012617cc20e54cf85020c12937c5ff039249baa66c5850ded532e2c884caa9934b7426354c788e2485aa62c37f08c951961979464a9873edc08b8efca98303cc9af54bf87aa5282a5ec1bb04fa0c22a5dc5d929730cd437954b786220d6aa5ac1c3063552ce19081c906bd52c643e87350dbd52be2de86690dbd49e61999278a95b01a404f54ab839e09caa54c3d509a152563499494a94f11ac9d954a5a702166c3e754a38d3217ec38954a18bb6021c204549f8f6e1f82a20c3cd01da5102a4ec38d0ab1513e1ea85d30712513c2818404a92b15642af85950bfa4c6ca4a8188a937113423254998f121b82a4bc5dd0b6152560a18540a92709f4a48c3292919523e1b3839aa91b1b849ba830490831fbc420548b8bf61a642ac5489827e147aa43c371290b112c2325483821e3e5a04bc1cb012e091aa40c38b08c951fe84c908f08263a72a3ec8750dbd51ee98784c2a8f30dd43e18042a8ef199429a5475a4e61aaca39c82110b951c6428887ca8df1cdc42054498ba25122a36c067013112de33984b70d8151ae39a885ea8d319bca0e54678cca1594356546583860c82a31c1b305e151861e78445104620a4987937f0fde132c20f812308f9517e3c8873ea8bb066c3a0545b83920c6aa2cd451098d47661a287b32845427e84f8fb902324762a2bc27d06095156033809ea8a71cfc3c8825aa8a34b74373544f889a51361c48464a89719e493d54498cea49eaa23c389089612b433c8464a88b019c9b7544380ce026aa20c1bb25c550fe2ff86910e2550f625a86c4a87717fc9a354398bfe1c62a1bc27d061550d62e186dea867174c33c838924f550c62e89382a85f198ca16c5c309b64fe496e86dea85702f404e54298fb2200aa0ec5d70dd54fe622284db27c70f3426153db9d3a046473753d9835e05a29e3c66f0d7d4f061e784c2a7330f34263539189f211442685387837a0c2a9bec7d708ef) (q (ReplayFast.packedGroup 6 0x4ac21f8c3cb07e12d6e296852b0cb2193c2478b3d877a0e72599cb3d166613b45ad4b3d89e613a459e56f78da617fc389864f0b6109262e59382848309242d28240adeb179c11256f38a46178441b46758ba219d2b78c59d0de55bbe44286fcaddb3bf42388eecadd705740a756e58506516a09bd6e5026d5ba605c9442adcf114427f84d0adcb1d6c44156e38b6e5702b70c6630c555b7e04181c500e121a60de8868a4273bf4910841324255b762fa8558ad430ebc1b284112d415b6e24580d6ad2f5a442089696adb30aec06a56d7a6ba5b563fb84a8ada74e74b5a56d18b921502b67c40101115b3629989fead970fb4b64c0552d9149b62e9926cad870884b6156c9814601da1cac411072905be0a0816ead8f006c1d7935cad8b0efc02856c38a9a05d2acfc3e92b3e5aeab60c0bd0135084635282f2840f081c2ce8210891b123425147c787321f1c1bc56bf877a0e6ab5ec1612c620592b5dc0af07d201dab5cc3ed00ed5ade1f696b580ae01dab4bc7e10fbe1edc9ce9697072b0ea41ca56b3889a135ab58c2bf2d5f06b417856ad8172026ab55c5c90c455aa61d796a5ad325a92165c2c50596197ab53c3bf07355a963b0813cad470f9c1ba56a188ea0e52b4fc2bd0566197ab4cd39d0f765a62b4ec69d0e2d5a6e22684d2ad330fbc1ba9697800a01daac7c0252b1d5a560a38288ad270024028569187521044217568f87de01dab46c36907155a2e012836528f1018e03180650b61589e0d49626ac8b173cb2247c78f761f1ab44c6630dc15a1e11582350b6107c606183fb00ca02220f3c1e70b0607c23d2c48301ad0ba639f87a505d15a1601183ad0a9a1cfc3bb8172ad07121c06b568180220262b3fc19502820562b3ec1b10a8159ee034822b0131523e1dd948eacf3006c1d8935cacef11c461a56758a6e205c411567380ce4c0ab34c5a92cd159c6014802b2af559be0138045049609d2b36d3c915020cf452953c9868a4f22b35c0a517ed59a61078b670419598e3038c80a973176432394b8945b159c5704a2b8ac62c82514c5290a5628a4516856714555986b308d55075e35e29eed66327ba32cab33c2bf0319596e05b965aaccb02acac9c05700e92d9e294852f2ae52d7e294852b16ce564c5af4a37946e28cab31c1a103363252651c01b0032328ab30c3b707663522b2fc0ab01662f02b2ec023003e2f82b2dc05f013132e665c8cf1032e335265cc1a5033632e2b1fc3bf2c7d596641e87af0611595e02582f899d7086c6014b65809e0be25b1c60719d52d76294852b16ba2d942b68b628d6f16d435b56558ac62bb251bc563146d594e051935caca314a42978c069afb344c3548d7cac9f4a0c3c9564d8a6631eab25c0250042308ab24c64f0cb214ac296839d0929362e6ce8d8b0d523472b23c591099159161358626ac87012c06180c924e15906408873eac7f14ac2968481073d58f61e0838aac7709a4311563989ae2b6ab1ac0430f860deab17c87d24d20c12682cc9b0a663412a2fd45f04ad58ae9688242a753193c32393a89b071dc43994c07836205924aec66d0a660a5a463cd651b0611c4617489f8356062a3dfc061260502fe02580c5017e49c23d3c80726f20c123aac3931ad119d633a86f28e8703c400a45578bc619f497b44b785e20be415086a50eaa034a019c021006639ba253c7430945115e1769359094d10362ca859d048d00ce01280231de23ab425b85550aae58bc01986bd0d7e12142064033980a301c0118ead004a3bc425b85572c5e1efc0198eff2c5a0b1c0bf845724f615142ea962680671efc29880231d5a56b476584b71e161524017803300621aa42bc883310261e9c3fb962b01b20a8417647bf80463ab4ad68ecb180a301c0128ef1096e155cb178f0b25a23a84b1a8eff0f7e1aa4463895d05220554769889f08b60cbc32f82c72c6f052c144563580463ab46028c07004a3bc425b85572c5e58b416384590cbd58be0118ead1e1619cc33c95ad25a23b2cb1a8ea0896f008c75680251de200a46038c0501aa0b3416382bf1d9612dc24284891dfe19e49688ea12c5e3c2a25bcecb00463ab425b867925a23a847859635ac5e118477f44b7804a3bc49908ecb00463ab4603836d009e0efc25b8eff0f7e58ce96896272c63175493d47bf9e163b9c75085450f7d58be33c86730f7e118c773562d890a0362b15c0251de200bc0198467090a129c77f47bf8d5214cc4ae448d8f7e1fda244c489091a197ab14c1ad0319589e0a18160ac4b19dca0e49b58cd619a44da5623a5a2156ab10c287039a0c6aa6fc5db041d03d607a94deab9b1994ae6561f8d261562b0ec0b928d9586e30e86170b6158661ea84d4ac2f1114265561586a2490ab09c68925ed570eae1885cac2306c40b45451a7f2136ca28462ba9321bda314c62b0b2a18a2b07c5cd08721882939c52324e5583632e84cd2c17492419152dda5ba1322b04c6df25ba4f02a35c6df28d61aaaa3ec7370b6e51f2b03c54f0d560e3424d848eac0b0ef41d054758bca148c2b39474ac072084435560190e620d430455ff88a2123a3d4c6870f514ee63a093b8abfb1a5ca8e55fb8baa0832afcc56d0d5557de1488536aa3b1b5ca8e55f590fe206435555f3a6f2221497b526d8cf249b2af8c4f9259157beae58536abdb06bc13655eb89f2) (ReplayFast.packedGroup 6 0x60563f087bd06ed604e2b3867f0d59548614183512a425852bd3c3512f4d1fbe2f2860a8e8f1a2c29183cf09ca0e4c3f78746af170a14bc558118396071c00a43f1884a0fc2c07c37100e6101ac06c5230bd620f2c05c4510cbd602627c95feb00f17ac41b5805ac4e1a84a47855eb007164418358018bca5ff2bffce1307ce383a40dc5bb02aa15b4ae785370c72206abfec4250c115feeae695d1aba21822264c7ad09925fe62c593b2afef203c3a257f58bf61a642ad57f38d9e200440393b326f2163418557f182ba0822bf7d18d02563b12a30c39328c249cabf6c4fb2f095fae03f810cafd3429c74d81311e795f9e2cd85af041d5f96abe810c85ff0bfc9d957e38bfe0d5492157e182d6156a1f0c3e10c195f7e08f8eb0963b16e42da8b1c9c2f46041f48e16a547173495155178d06545abeec69f27a95f6e8218eb5022e3d72becc0c101115f5e2e3883ca0cf3cdc0988e949d173a2c796813120cd5f561b483dcafa73a5c79c8131214139767688f83023e3972768c11b022e3b42ba6d74d20ae3cac0988e88ae9b5d347b9811f1cb55f467e49057024e3caabe7c10f1ecd4d062f29340af9b047c72c57a582da5e92be5c5670c155f2688f811b1ea55f1e1a997c583920c7abe1c4d309aa19742d78320af8315b45c2553186a654c2ae7c5b52b9d5efe2ca97bd8b461012bddc3712b995bc6b788320af73179c30557b78d26156ab7acecf20ca045c7c056e5869e5b92676c7850b76179c0dc883d2dea31ac08f8ceca96752cc18e57b5821e410abd9c1510a815ec697284c89043208442257afa88609028bdd1891ede11d48bd4b7980de01842044b6b819209da436c86d0b5e13525a8cb7916a213945b543138cba0c4c26b57ad84864dbc12557ab8022026abd4c1610a815e9eaf185a524855e9633f85e10ace1544a3986acaf474c2c20457a187da5a5abcfc5eb072651842a9579d849602ec13b47ef8fde11f2bcdc8270aa551ee3d4844509ce51ec43e5799906e2112bcbc5cf0c4d088e0b682ab04465e563c2879eaf274f3441a853703b6182abc8c5fd0ab5533e14080ed088a4a1ca67543b89fa50eabc7c5f904c65e362e78622af17071c0c0814eaf13162497b57878b7a19a429b5785aefe1d0c26a978387b60052bc0c185029d5dfe22a83d909a15df61ea80870bb6102aa64c3cd09b65324a5755bd8872021cad584072b7a210a949c43b25255dee2da856d279a20d4ae683e70c115de6370937510f15dde2e7977583860822bb9c56d2ee355a42ab56598d9e5962ae3c5e30b6a155c2b695c6aedf548c2d2974aa7d31c8c3488714a6ef05b49bb856527d15db62fc81bf04c6173c12192d104115d0e43585892e855dae0e195e2aed306fc2e785b0a5c713bc07686fd0df616242c3863725c55d9e370878910615d9693387892a1d5d8e336856d2e9104de2f884f7012604dc37f55eb88a257aababc283064155ce2ed94df2ae60832a2cc3cd09b65162ae5c5c10cda15b4ba495cb2a3159d62da85632cea5d5abb0d54d0aad5d7e19681b9049e499ca01975d8efe21daa4cd49925ed4ec621e93b0aeb716dc335867d0aae15b4440887f10fa4f3440c87350a6e1ab414886e0aeb357049ba950aaeaf158c9f455d784fa0c9caeb574985be1a0c35645938be6164ab9ac2832e69115e0728456a8271b5ca0953678cba4d9aa58c5b729615cb62db9748891b0ec42465697815e5a5ab45c3a72d155a160cd9684acdf011cb3754758d1651d2a30c4ed28c10db6016836c907316e441c43f5879a0fd2af9c6892be556761d7959cae2f0394b9656e187725c5ab61c19b2d855a6633e96e0abb302acb4c458f8bde5762180c58f060155e62c29578a3b313bc8ec52718b2e49c23c0c5e70f01584e2f19612ae230ee4b8840c78052031ab1dc5cf2c75519e33f9466a9eb1c8ca7a41fb818207eab6fc3d72dbd02fe2cb80beac87165cb2155cd8b6a5732b34c5972cd149ce2f59272aeab1724af05581877a5602abfc0a32afd552e0d7954aaabb02a4aae555b816a556a4d6c5b71359219e342886690ab1a1442a484f8356213a41dc5f71075218634e8860a8d31ca4a3457538e560922ae9c1a92ba559ee05d967a8067007c01955a18d325682ba8c5d7249d5d3e1de940ca5af050c96b52d387764b4aaf9c33f2be64b82ba6c11702363b1aba5c3512bc552c6a589612ae935264b09574784c6540aa68c4ed29a15d1619a86f0ae031a44b805743a5060c0aba0c4eb098d5cfe2be85832aed5cf63508560ae7706cc02844a58bfa15720fdc1af03f609da250c4a1007e1292b9cc3b5016a1ccab9bc6790a895cd61a7946504d95cce2eb86f2ae63204c3fb559d815e0fa41bd959d00f95cbe22d84630cbd5cb635482ecae57008406f8740ae53013c026826d0bf209dab93c19b0a665c960a08156ae4719c42a05721808200e403e959d06ed5c7e0e5823d28355c760158015030a0352b8dc0bd28855c660d982f6ae2f069cb8ac0e50e815c4e2e78624ae23039435484aa8007006c3de874100060dd2b87c0bb28d91d2e3a5813cae1b1d3c406570b8b2a1694104478f8f1e1d92b84c0bd01315b3e06196ceae0f02f4958406d80de01b42d857058cf25b42b81c3af07ce12362468374ae031c849a556ffa8ca4ab4b7ec0ef26055beeb4396f98176)))) (q (q (ReplayFast.packedGroup 6 0x5d2415682ab0d5e0ee40cd80df09461fe414d950502ad21a643498cd90fe1e7419f868305022b440689921055921a656e98cd10d257c2c66c87f0f3a114419f86f50d061a9414082fb05420d6cc66872f09f24e442fc84d90b5e5eb40b59921055521a607388691399633635282a105e66334503592185be281ac8fc5e30c1164760ef878aa54b1b5429585fd2549646e33c97b332331e5414d59178bea1892c19c3892ef90ac60118021056159e6c1983f285c3198ca58855710fe206444093cd0bc61a0cae397730d6e5734afc977b016a0b8c1709679101a1372c8ac33f0aae21fc40c8881279a1a0c14086cf0a421994ae397730d6e5734afc93b3016a0b8c17083b1088a129aa8ad515099527462f789d0b05f170cc1745bf8a4216fcc88544fa89e565abc4c0e726c1559e2e184bf89b653aca1a9567097e21ac92892832f11633e0de99110792633a429c81910a5644e2d1840ab2231b3c2f881bd1079214e290866510a65ef2c87c6672e91643636781bb0b7620f2c85c42b085a129abded5cd2bf20dc424d8464abf31994afc57938cca5e4aaf9c3c32f7a583aabcc3252be663ec5038325067e0a0434195790f2a0b7c333829882af05040ab590987721d02971d42324d64b8ac83c1bf0bf2098c1215905a6f222143d88737088a139c37f99038b0e132ac80c4930d3e4b4ac7fc5f9048963f6256851ab1f71a0c33192e0b1f3159c93955f3abe663ec33398f8b1f70c9419f82810d0655e43ca98fb05be0a62c7dd8f92be75d4c19281bb2be617bc2f18abeb1f30cd44b941578eee1dbc0b8946702ad63dea1886eb0b962b8ac7ac4f1158d63ce2f784eb0dfd63c62f784f10dfd63ae2f898eaa5c30a0419f973f0dc24b84c6f58ef837e0912c76c59b0b46188abc8c69f2f2163ae2f789d8af135e2418558e98bea1572c73d48f0ab921a62f88868aa53093ca9458e581020f5c20443818ba64c2c1c08014abf7070cafd58e3812613dc76e438187021012a76c09329d954ae16f952ab1c3070c13658dfae7e5262970c86b0b124a0c97047818ace05b43c058dd837a6372af2c5fd2bc9635ec6b86eaac8f0a0418544c985021b3407698cb0992591ac6ed8dd0605537619594dd31bb4dd4373570b8bea5aaaae4c1b12e15559eab3857f0b0a572436f58db8b460912bfdc56d2ff55cb62f1972cb1b317ec34c97e0af2715b4bc945938b6e1b7a1f0c3470a46164a0f5c5b9049e0f840f5553faa7e21c2c57d8af0aad635e32484d0b19f0cfc14084d109ae138c07398cf0df520ee321883ab1ab15942e098beaf3706ecaf9563b83625c2cb1d549d8796527420d47edaf361fb2b9cc7312e71634e1969498a963178ca5858ad837a62b22c9c16d0b25606627f9818ac8f591c18558d1866649f2bebc3cb2fad633e935830a90df16442c5928710dd633616f916eaacf1b2442893b310fa21c4ab358cb867a0a0407697f2b193159c2a741e58bde1bda0ecc1d903ca20f2c63c67d2699631693f87a8b187178c3d458c181624ee2c5fc1552a321e5e3cb829cb17b0d3497b564f84fa06ec0aa83092c9e0a72c5dc3452bad55de13e867d068617c40de9576851b14dc14686acb173022c12558b7861262d6941881499db093c67658b381da1b3ca8297f30f5a5fe426558b1900609343ec862708425342c57c87d24d2575ac56c5f3079620da22ac5f90daa173422a5829879e60a223bc47710fd62ae2d2820cb15317c4b4c58a78b9249eac52c5cf0415559eab386deaf075dfcbc184d0abcf494494195e689b303c41ed84d883030604bd658a38bde13dc37b58a18b9e0832c03c523300d627e2b295188aa717a42a954d984fa5364ae0589d8b6a20f2c4dc3412eb109c60d58270b13303cca325897828e197ac4ac2850029624eabe8244b0d35b9c2d19868b1231a6c32f471d8b961c74375588f82a20a5ac46d03d1eae045c758588b86466226329871ab10f21d4a1a587b8d9661eac42c5f125ed620e9288556b1031a849ea587f81e654cac3ec5e30b6e5262ae4d5c910d555e63d69578b0f7163432093b326f255e643f95e68b1b1634abc54ffa9fe0cdac3cc5f9267d5da62fc976888a7124c2488453073961de0d5826cb0eb1b4c2ff933eab1b0134ac658738da617fc952587189a2194438d586f8bae61b619986f0b0d703cc924586989fe4d1ac33c69d0e2960468e28ed302623e1a77ec09309e63bf222ac3d524ea4db422a98110b61619676d8f91022e41c2c31c26330c306fc99b585f86665b92c2ec1c32e95616e0df8842b0b30d4ca2d55db8d06576ac2bc69b091d615605c92b0b0a704c4788585181aa5d32c27c439297d61360df95012f5a55f40a1820ab09710e4c24c5cd07aa1022c23c5230bd60f3c41e55078a46541a43bc79910ed61162fc835eb0871424a5058418b1a18f4181583f8c0e478ac1ec4b10d2a55aac1dd1bf0a1a4192c1cc7bb0fbd0dde2998376b06f0724191831f050e0c4c2d183db07b25eb40158014ab8b1924ae258358d1e5492c19c37124f560c632586530d8560be1e5883cb05b048c780582b8eea05cac14c5f31079609e015802d0ac160962d7820aaf971784be55823809e062aa78c69b09fa53c2c10d3ab085d607e19794c0b03b050c16a581b8286062a2a8c5e10ace19fc2a858198d3657fac0bc0f32be1) (q (ReplayFast.packedGroup 6 0x1624ab0598b837a60a2bf9d7f3099565de3929976b3132204a87550d8d9617bc1e5883d0f5e2204a8683028fdb1fb423e59878bc61bf2cc2c56324e551863459460b3075634cc0c0c9088165fe27493f8b2fb21f4a8752e18d124b82cbdc5f9254565e601280230aa565de2fb95dcb26b192432184fb326a5772cbac5cd30f1580e1a28a76a8d719fc2db856728d51b7e2db85512c061b7acb9d42929a165c605c8098b2df17bc27586f6b2970f3cca5596d869628faab4c67d2ad2631acb5d2ed25ed65a656d856d15a9659e06d93b8b2cb159c2b18b808a7f19c42fb86910a7d658e08e8f04b2c3178c27a86870ded6336b4d938102026332cafc37f2ef94deea2981a3034a1ab229fc5c92d5614fc310937b0d7d02162e78084b2bb01b407b595b80ce03dacacc4f72661655e22684fb09a25a6c25698192e9e655607c8518b2a7104c7d95951834e4ee2ca7c439080d653678481171f85652e2f7947ab20f172c3939906b2931a1c9a6594789ca50b2ca0c4b50a3d64ee33e86f6b26719e42a0592f889612bc249591b8fb2107ac8cc1f92c4d641e33786eab0d70504b4257778d2e0bc2198c331327554960938f70a543030413b524b86665d4267fc5cd08721892189c16d15e103d607a8afd0afe2a0434183330cea2ba4332924f326664f42e5899515ee650cae74297b0d6492a07ac6a505420bccc99829715be2b142bf8a81062603d44e743138afe2a0414b8adf01e61a0c504827b19fe21c43ce98372be20c4a67fc29715be15fc5408a091256607c933899486272b4c19c952481eb03cc150821301260d1cc83835f1d7e073c03580f506260c8a14bcac5052e2ad41e585c30d9215fc54086a50542136c179993314124a844e78347320e0d7c077925f19fe26549a7887329c54a86504827b32660a5c55a84db0b86198c95083252e1754fc37352a1958a13b42bf8a8103922824c9982a10d4a0bcc14b8ab509b6456c8c6832d132a64642e78263041a5ddc95085f92536624a950c2632eee173c0e4820d2e1655f496892a0b2331b643529918ae1717542fe82630c4a1424b8559078542273c1af809f01260d1c75f4297b20e26543319933141209ec196926710e21e5414b815102aa49b457459198e5e4642c83c57f1502070c197884302a2198c4958683054264ccc478ae9320e573c57b5907865e070c99b8843035e618cac39886b11f176c0e1832f1086021c1c4815d2616102ac43c35f2a4d5de6274942ca8a31cdcc43544d888a13949e04879af0e4f14a5741ed80e607b23ccc4e528a119062e6992e8aff055c2bf9907139e0cec0ab8a092eb216f42e18ae928662ad22bfc157320e198cc90977902ae2824c8399213266198c3cc82810d9e1a0c2e7944d15a621e433c857f0c82111456f9833156a4954c8d88708aff15fc3708871311e150243cc79905f60a8443c544d82ae2824c83992132660a04c8c8ae90cf2198ca268ab5327f54fc92a591982ae2824c8399213266198c140953f27cd5de64ca85c503765de2c83c79902ae5d4c57e57b3879a20f243cc263037e173c2fc835b320e5404968957d04151e660ab82810f32198cc99992114122bdca9f96e28f33055cc999941327e26545048afd10f22ba2320c6670c821e64bd948798cce06ec193828125ea0544c8c87ad10f1623e3ca988eb27f055cc9986830cca64fcae79945932a650e0aa8a08b283055cc9e8afcaf675ecc14b592186522822971c34525c558ee134963ab13f1704c4f58798dae61e21bbc3b306ed4a8e36a92a2ae2f069cb8b59178b92645aa27c679289d63c634398f08aa71a142a9583d89f260f258ec5b716395e061429780aa331704a8c54f58ce653d2c6bc71f31ad301e0a38c06a4970ccc07983210c96648492544b781be12dac9fc15715ed64f619a993b8bb2493abddd3cd2f75513622584ad2899635e27d993b0dd6635c32185a32bb964ee27d85950b365774c9cc65109a14d1e2ca9346b26f13f49a359358b461342c99c2df14115d162ec9744b26305f4bc8592f8872189ac96c783044d4aa627e869b255153762e294dca5531c4c9548716b257024c78259298bee583ac93c71f0e4a2bd2c92c7251599648e38f9430b243166c37955798e4a55e2c8aca0331f726cc1278972b19f0b7c4d944c9867a1322aefcae90ada2bdaabcc4fd2bbd4d060de830285c316e49a0415785c255e4ab3833f0d06055c97b85ef0aae2afac66c59b249d5db61dc84a690a7098cb8942e1867e1a0c0ab92f70bde2b0c4fc832931f5055e170815710fa49a444093cd10fe55e419f86830502214aab3c5cb0e561bc2429c6770d9e493c2e885cb2ace214c4c795d71405559e4c595d713fd0b860ab85d92af2493a0abc2fb02ae63ec17093bc897f50d4a578aaa85c3055c17082810d060cfc3319567097e63ec194887f0f3a0ac444093cd2af227fc45e89f70b7a6454ade8a0285c3055c25f98fb06520a04341833f10fe1e7415888812af21bd417d82a113fe27f429085bd089a633c4d9976d05c2280abb6c35b2ed912fe1408683067e63ec19486790baa198c2a0943324f623040ae89f70706170c25f89fd089a1d0c98684d6ae930d9c1c5415782ae6332a8ad269261e5452434c6792c61055e2338869140e21f4934887f10321e743ca833f0d060a0416f86672bae) (ReplayFast.packedGroup 6 0xcb454096ff1329691ed2c832f017e69646aa9a46b4b3696419b5a5b83564c62d2cda592ce24da4d1e5a59820254cad26c0fd2a6568d69de8afcb3b3067c0d18c969aab59c405f864f0b3e169c32d85290b2e14bc6aa81af02c6098c98c9a3505a163061e799d89aab691405f859f0a52165c2968d1b0c4618946788cff087a068c1c59a4d0a1e2ba44948927156a35546488d8706e6038cc605a4d8b3e165c31185150c4909760d180b104b9691605f864f0c8e6914d26872d0d7d695e65e854d1a1169562d48597021604041059533066d1006200838ab4a714a429781af273e058ad28c26700a1331e295852d090a0e7a64acc950a66331ad27d6fd0645691e327865b04c609a40fe9319328a0b42d22c52b348a692c2cb80bf0b3e691c3968622b49b14a4574852b34972bc42b28afab48f24ac2948ae9017e2bf4d2382631412273cd108a810b7a626ad23c2db348a19a45048995065a499c438879502aa0a7ad1cd6fd06414ea62cf85970c424ea406493f6b46f193c32d852b0a5e0b4c427957aac9b59346325a1f820a03e4a0859458b52165c105826306b9590e00c819f27714db6297852d26d92d2e2f085e516954b3e2cb86470dd502fe57b9a27124e24a4495852915d26514b288a09348e52e4d1c82ef346e1aec6598d8702a6692c9679a4d27ee590caac80bea59f193c32c9a2d092a32449679a1eb49b0eecd205a4bb44e14acd258d6926426902d25cad30a5669265788393158902fe05080bf1922038c9dc5a4794125944d13852915d226540aa8cb296c72d8c6c75a37b46e2bdad21c1551329690632c864708c94db63a1936cb44f14a42959a4115d168964e7824f13296516d229a43344e32ccd129944b48b14a45745a4395ee14acd20c56315e168f6080810b282133d63038cf4b44b193c3239a25347968fe2998ae8b47b52e4d1c8af6b477042c1055a2795ee14a429781672972689cd1cc72f346f14a42958ae915e2158c6ce5a35adfe0d72d19c4b10d8568c605d8275345f193c32d8231045e0b42d16c64f0cb268ae2868513091d68a6294852f03f206bc0b14747888a1d1ab31cc912cc631b2d13c64f0c8e689625a86c2b44714a46ce95df15f568862cf85a70cb6165cb7f4cad995a14cc6a65a1f9a8604740898c032ce6317a675c5651b3933566758cd4b43b09ec1555a1b8d460d44d0b5a138a52684ad0cc59d0b4a188ad0bc4fd0e2d68561e683cf1549684e22586792a8d154e249849509c60e342a953138b6e4c4a2a9d373260e154a817d02f208607746f25a119386093c4c45a0f802606141ce59f5889667d2d06c44b0cee551a93bd89524ed682e34887232bb968262e186630ace5804a1a5a07a44e3c042099216b40b3be420c920ea8d7198ca355a03a45e48742098f08b4030f2c2c7593b8bde64eac13c5fb0d32609acffd417215566362e2998cae1b5c3426e59fd805200b424c494392860052cfdcaf7165b13d427b8b2cb3f31a8c142865eb3ef29ec55f84f3302e2b32cfac6732a8d0f461e884ca826f0d3409b59f38d2e218acf8c46d08e23f0ab62c02d2d8967be06080c92b5567b62ec86f2af2b03cc92f4227a6d65e5411358b982d662e2cf5c87f0f2a09f4193866d02aa0a72c01d803252167a619392e2b3cf03849dc59e58be21be29e0d3350c764f02c69c5c531a5641626d9434a9ab0cf4a6a5325879e5134a14841e8b13044476e430b89ce1114c829515061621f42c486fe90cf4c949838866b3c70ef41cf59e18d0e13d437f52eb8d164baacefc6850dfd67762fd81852e79676e12782e0b3b313b4263589d8a426272cebc0bb04e9675629085bd100a4f9a39dc73b06114a2631d862f0c6a18f494459918a76203c43893e6aaeb06f4cc852f790e64f34a8c46f98df24bdc3199574a5ef4bdc31686f8b3a70cfcb0959d18b6e1b82ce7c4db0dcd673633c85290d3a1b4c2ce81cb04e6197c93d838331295c1e2fa852b0b925c1cc8b59cb850e073419159c987a665d2766cecd20ba045c7bc59c78b9261e4a2d83690c9649eace2cf87022e3b4ace1cebd022e3d92c81d251266a111427399030f514bae2f592eab3831a1431559bf8d0e18aaba0c3cf2e8154b639b952cb0171b54c0547b38c7e18dc1a187b3270d5d0e1a284f70dfd5cfeb9f98df2e861b8207ac0f514a566f69ba9340b3771c949a559298e4a64a274ace9508264222959d2b3031d66e62b6856515d566de7658f77022e416a946c6cf25194f5e39293d6a6a717dc9a959b58aca49cacd9c44501da132acd8c5db25e14a36276928cb15b1484c5688452ff94a3607683cf33161ebc40195050c7e132a3acc0ed079e4a343ac930f24d2132c31f9386affb1794bfe59af8bda153accac52133295d1e2e79746b15b1b3cc5656078cfe581acd6c5cd08720f5420259ab8b5e1012cd4c0bb045e61dacd3c4f3158966960498e6eb3470e34a4557618cfa5d8242ac56510a966861a183491475667e1a58a46aec35d84afc599db2222202af4c5652bd1666e2758a70b17b17c4c5e57fd8ada5ff2cccc19f2f0d665eccb850f0a2242a2ccbd22f0a264252bbdd77b28f566562e0934eb3274bec418448d81ca1232aa6c67d318e5534afc4d83a3ba047478041759b0605d23c4c7890df966461a08306b31f0d0c37e598d8372495aab0c6fd0df6))) (q (ReplayFast.packedGroup 6 0x2e7c095850b179131361d59714934714a42968c81078210041c58ba307be005c02a80a300ee1d3464889a308be32124d1c3ad0eea007cb708c712ca231940d0972b181e0354b6c82a1057e31dcb618c68812b025464389a316252a1e19586e69347022c21089f292fb268c194897c812b022c21083a91626025454389f3820a31324bac9f314360cac4ba4c4d8b4e14a42cb852d08120e2c0249a1e950f30ec07f80a9174601541f6982100ed1f7632786590e1614042828494812b022c04a852d0a520f7c1c580490fba68f4d0f8c748fbb19642d380e709ae16a432d85970c8e0c9419086f30fba2a340768b3a8fbb136c54383291431025632c85a701ce135c1d485a90cb604a404a8325064229c40768ab8812b02a402e842f0fba1d4c04a821302561f7c9ce80770246039c2d4865b189a0c8469a8c1b1a420d7463dc4fd01ad31360858107174530ae29592d2983f367467a8d7a880314a429683c108012fce6c68d6108ea30aa463c8c717e611b42378c2297e7357c23a8c28977700a43df4b139776313458980f918f52c4e60f8d511626047c5f94c1f96262fccd2085070f4a31ec08b8c1e977769045dd8b1317e604ac6a84bbb8a0a3562589cbbb183e009cb398c4d021e2c4c63d4bbba5e235240139a411a9a1e949818d5100a6017c5dd9a21015e01dc3a887e72d22351c1df8cc6a5e369042878d58962735342d386590b2e041407c84d7081631349789a211ab214346a884bb15512a1658980ed150968ee014802d0929689e3aa8b40b447009cb3959e38a5614b4cf15943835608bc98c56c580ae02b403a52fd90be1aaa97bc05500e94bc628a8d58a52f08c4a36407d87da01f26cfc0a10135356e295852d167934a611893689a0b008c0cd873c99fb09d41368725065e0d62661c0f9198300a4a084c9f9a3632cc1488d3897c702940588be2992b327c69082911a0126962d4859734b923ce2948d9d15ca1d562b2856315e5099e479810f02222f4a05fc26706721d544e789a5017e16a432d833d349e2a024d2c59f0b522286013802b04951d5605f834704cd1c9e0ee878a8d7f182c97e99d086270aa460b40bf817e294a133c0bf14a602fc9e38313139e1afc39388a10a562bc42948ae915fa16f405f8beb3452093419287550c9e191c9f38873106a330457b826304ca099c36189a508be0354b628c951a0a0a9c51749a58a5226946594cc18a562bc4d138cc297d714ac29781ab03191afe35f8a0891e7303c0918bda8d7f1c9c57e88f30d7e68fa479c8a1064a14a4479832f19811afe35f872d17d51afe3aa864f0b3e165c32386bf0c46688a660cae9132a4bdc9f348f38b5223cc39388a1017e165c19b9a3b0b3e16a4295929b1b3d2fae05f93c691e70c4c4e7472791420c9450485970c8e1baca5c8529017e09ec57493c7132a19b42e0872715ee689cc5f48a1862622844798d20934b2824d218ae891e728243aa8cfd11e602fc295852f05ba2694660819104764a5c94d8beb19c2327406a8c1b024631243df8bb503ba01543c549a58eaa33f405f82a701aa306a479c02900562692450c5290b2e34a49f988cd249e25bc1968329114223ca694cd29297228244ca832727522a02694da5915f9330e2f0860a945f304461a854d18450c4e10980bf0a560c4c295852f017e084c0c8835f1985269660d82a719811d5605f8755134a688cd309a6c934b12d4a054755817e0bcc39686bb017e566c32786590a5614b41ce875501aa12523aac52b15e214ac05f959b0a5a0e743aa82f1036614a4ca1838b2ca22b4c2d485290b2e2ba45178cb31ad205541c992f1134928be2948ae90ac62bda3aac5290a5628bc51a8a39143a28942b1875480f334e46988c9d19c22ed469483ed03ba181c03c4ccb9996356ad34da6918fd69b62cf859728165c643115559aab20ee41db8d70aab355646c35a6b875a0eac6c34ccb9af215346655a6998d215346484cd799ae3672b14c52b0a5e58a2d31cd470a663292d30c59f0b2e12d4b8c86230a1e189266bccd70a9a35b2d25c3ef2639650eb289942b47f689c57b5943817e68fcca15a4583662daad1fc6590c8e1194d1cc6bb05e532d66ce8d590a6632d2b26d64d1921650e2948d9d1ab268fc65a53c781ea2bea189c313139d22862d4865b0b2e0c8407f88a0a75316a432d9a3886270c4c5294d5595020cec52940bf9aaa02fc327859f0b2e650c393892b0c464ea49e358b5aa3262d4aeb5a2197760fb46a459438a5214ac5749a4b1aaa52e4294852f3286059c6595943a9722654294994315d135566aa9a450a5259446598ae9141205544ca9a611aaa6914b288cb30a522ba45048155132a24acd105a619aaa698cb2880bf0b52165c495810b0416698439693a8b4c769142d4865b1a72698c07f832134cf2bf4d32d9211501698ed228d552ca232cc69c85a90b2e2f3410781e1132969866aa9a450b52165cb289a6126c6082ad30c33715fa4ef469c5a5f986a043c62f5a47974631b40ee8c649143083c45096fc988330f462081dd173d59c62d48597347535566aa9a472ce216a42cb852f0a5a697c105807f0029697e5048afd0a522ba4d2289952a32203c4389266b48f3554b3885a90a52165cd238ae915fa28249819a59193a05544ca9a5d80fe083ad2cca090b3e169c32d85973242) (q (ReplayFast.packedGroup 6 0x3546054361816659aa189c41312e905c6d118b13004e02540278c2b26da01e4327865b0a5614bc296801502e20c4c0c5818d04760b4a189c36134be167c2cb86250c9e196c16a8659092a191c36185290626266c5af8b5d0aca296a189c64f0c8e1b0c32c84950e4e231c3ee831286c3193c32d82d50276013c1d288c71342266c189954904621c2ca3283609343361cb3b8d688627193c32386c30a560c4c4d089af05be2802189ccbd062634024d7c52b15da2686aab8a2f08e20a9469e499b8c9e196c16a86470d86293c514899b0d5234242388c169337043c61443a580be0434327865b05aa196424a804f009a191c36183a513e61464522872713331c942804727935e2d7c5ae82df34ad0e961188cfc82e3688c03c80270a5a14bc589801500be014c04a804f0a5205941c2804d18564db40b880d501ae0a8423389990e160b241d2954934625cd4ca243a588ce193c32386c30b3e165c312809d04260e9439380b3134223cc1f68bbf178a2ec45d28ba901ca0064c3548f38a5223cc3aa8aaa93330a84297852902ca193c32386c32ab201e42cf85a90cb6165c295832305a2650c0c5862524e2084c1d287271342266c479875513322c3454180ed1881268632786470d8635f45b18af28e4f2f046738ca7034a1c9a4cdc0b307da2efc5e28bb1174a009407281a70d52006496a48f38a5214ac58f8b210ada2c5a1d2cd8719e22f3465995a90e4d05c63278659091e035a04ac5290b2e14b41c598e5260501e6589852b11e602540b8807925a60e9203cc0270172144c08381052cd2594428a89a100f2013c13b872d05f101e69d4852f0a5a556400a805313364ef403c499b8b3e165c31286470de6266c5068a1715e9266e2cb85a70812191c3798d8f1a7235e46788bcd07da077c4cd4a178a56158c5774a0d8a522b9a1d2c3a50a2a26821d2ca0d0a5e009c2898107020a59a429481670c9e191c36193a90b2e1bcc2cf852d074a0f043128a31193e1434d16801501ae014c463807916be2d749de856516c1283629780270172144c08381052cd214a40b386472752165c3799a230a2a26840278a0d04da552413b8c95345e035439280bf275a4ef460d812518912836083802701720414b3485970c8e1bcc9b685a7009e0f041368277081268bc06a850d345a1c944638a0d142e02fc50f9315144528c632786470d86167c2cb95590c4a26bc6c38d8f1a3634e46b48d7919e22f3407281a3004a02d40ef83ed263928a662c8c5f0d5231124f9cd4318be049461a49af8a5628a451b87550ada28c20b8c09511e62c4c28a89f2812b02545898bdb004e26bc1e080bd02e25cec22f8c850a564b4c0b8994334d22d6c6328c910c9e14a43238c710d861aa45948b7d02aa28ca0b8c401174631b40568b5b348e324429592d30a5214b41e0838b07be02f463281a108be688c5948c3b18e2015c03b92ab0e9a31a4d348775028205c4109942a935f32445ad8c6503420064013859f0b52165c295852f19020edc22f8c8518a231b4b318625189a02d463a972b181e4c0c02f9a47041626bc63b81ad2ccd31de29485970a5a69a41dd98e5071531d605a80270fc2321c219930307da017c5d14c519902009c297852d18a202bc63a4c5196b6650c05d80270a5e14b46288c75a9ce2e8a628cc690046117c6428c9119020edc63281a1003231449ae87f718ea5c446384c7599223194634801918a205040d98051077631fcb4282a105e1314622f8c8501ca31c40d98051077669a41c2852b190e0fb45564c4d98e23244327864709361aa43618c4c96b759446388c9116b6193c294852f0c8e117cd118c850d861aa4626954b34520432626c59f0b2e598c3128af296b75944294852f16b607440b34b5b98e2117c594c5290a5a0f041c583df08022e8c6429a231876015c03d874d275e5c42479c09511e6324a4d1c74f0fed23ce5898c4d1626268c4794a378a5628dc51449a18b4e14a42cb852d1341268ea058b13134614a4295850b25a62d6c06b88c716522cac6758b2e9347268c327859f0a161c4c05f84f71b35313628889a388be23ce2d385290b2e14b447989a18716041420448f3980a04fcabe809b00a6165c2cf862128160e940278049027e4b3c294852b0a5e041c9d4966902ca2d9413b8d8b00f223cc9de8b84812b2c4c04a89a31341308e2da97fa93472c4c04589a313e530460cb81df04361e2a544cd79082635a24d1cb130802022c6618b1308be14ac96986590c9e1254045850b118e1454d0f802b19ae25324d0c52b25a631fc20989a2812b2c4c295809513424b4c63f49a1962630ac04589a1184600a4d0f49a1824603e46284753968a26841958a88812b022c5898095134627cc22f8c1118ea14a429683c107160f7cb6487490ea655fc1098401071a022c6268c7701f25044023864f0c8e0be4660c5150d7931de2958cdd1a36696cd2b8941343d313622f9a6b18ea14a429683c107160f7cb6487490ea655fc109939d0e9a028c00b801f0a5e31dc063931902ca4f7439e8c4d01ba30a263bc08b008e687a608cc750a5214b41e0838b07be5b243a487532afe084c3a6939d0146005c00f808b0a5614bc10d8c1119aa062c0d681931a36313422f8d8698230eb40d2873d080203e4660840108be50440158ccf01be304263ac0f90802) (ReplayFast.packedGroup 6 0x1e43ee8c030a5e14a4aa58bdd0a6600ec01c80a10c9e14ac3238be10a9a25f44cc8b7d0af21af4416861f0ed669140e89726933306cc2cf85a90d4a301430f9a4504ea0bcca5c824b06aa1cba4becbfb1806193c294852b0c8e1b0c5f386a916f925d605288c71ab62fd403c87dd180614bc294954b17ba14cc050852b078a25f45e9897517c215344ad973b346e2f9c1538a6492fb0f1403c80a5118e356c5fa83650fba300c29785292a962f74299803b014200a4b9d805117ce06ac5f0854d12fa1f041bc497d828200ec01c87770ede20440b9967f05be15e24bac02b17d65cecd1b491d8d120a0418548c780be4dbc3eec9752afa2f8a3d1c0b1027901e6589845f00f11c9e294852f1972552c9ee440181764a5a189d6d30e790bae23884a285af19b4c5f4097876a10bc9d084a2812b04f43c7825680f301e45898095078210041758029012e035416b80a1016202ac0288b97175a06ccd17942a85af2c4c04a840107820bac06a82a10a5a14bc014801500a614a41c583df00f214ac16b803d01c60c4c5e29651057e4b4c03b8cab199e555c3a6814130550b5e589809508020f0417580d5012e14b42978029002a014c294838b07be1c9c16b9a2318062fec5cb80d7077201dc23387539346128a16bcb1300520f04200864f0b3e16a432d9411017a0144a1582d705a206cc121472781aa00a458983c1080201e432786590a56191c15082bb05921b0c3939411017a4b4c06b8051118e123c0c985091b16247448d93b88e4f688c6018bfb172e2f9cb2e83b9002e1aa496d4097962602541e0852d0a5e0bac01480150a520e2c1ef840100f214ac0459a3d2cd203540b380d708ce025c39392d3118d1c9e3d180a5003e1c9cb64874d0e82038c18996d9023a34fa04bc0290b3e064c9ee83a500a20b2406480968e4f1e8c5e68bc5174a038c3a942eb962602541e085290a5a0e2c20085a90a5e0bac045872702ce4fccd1e95728e4f01e4052852b16260f04b249321118e1f74b2584010f461c9c5e68bc517362efc5d284710ea706842534727962610043d18079014a14a429683c107160f7c2cf852b0a5e5b243a6874103264f741d2802b031a005402880c9012e045ccec82b9182d0bae2958b13012a0f04b249321080201e4294852f0e4e688c08082eb2cd2059a393c079162610041e0852b2c924c8446387270a521d4c17593f328211d4e03c80ab002e14ac58983c12c924c84b2585290a5a0e2c1ef84010a5e009c05e801500a2014c0c987528e4f2e5c5cd9a230e4d25d605880ab17591d4e3ee8752918f69ac6af83b91ad11f7607180db18511d4e39e939d00ee2e6c393c10f173d0bae3d1964b18062fec5ee8b9717a62fd41dc80e3034202ac0b8c471094d025603c8b132ab226844cd82eb06c226b404a8bfb17ba25d4463409580f204ec28f8b131342266c17589a502e214a42cb852f0a5a1c9c07180db141635c46558c29005200549b6809531ca0eec6af9a3d082634b49d487530fba05544be4727935a01e409d851f0a322c4c4d0899b05d626941b081712ab2193c32c8727135e4f740d081a5005658a464b936d012a0afc02683bb04ee12544cc49af962626844cd89af003e4ee403c49af80321e8c07f8c3c935b01e417581711806045c08e8c352db2350a463c0e30032231a4d2c5a70a5214b4a50838b009268f44d2930285d701e40b88b1305d6009c04a89ad017e1c8c5b249ad962626840b8807905d6282c29589af15de26bc03c813b0a32138c589802726da26844cd859f0b4e196c2cb852b135a5bfc53c9303134a0c944f293e710d6494494183452ac12796294852b25c62dba4d6c9af0a5214ac5708b13004e025402689a100f205c4175813b0a3226bc5b2872d04ee14a44d68a0b09c6266c2d4865b0a5619a41c29a232b3655b40868325066e6954370832310d60ce4928998713ca1bf24d7c07902761464271817116260bac013809526e6220443e88270e6a65e44f989af141a2d945898027012a01e409d85290e5a26b41c29a232ada043419286e10cd627fa506c02727ce0c949d493bc935f01e409d851909c605c417593731102209ccbc89f30b4e165c50689af162626840b88027012a01e41758a0b027616a432d956d16ca688c086872d066e0c8cb6c9a5f0ac62bd24f9c9f3162630ac01389a11336556403c930300be1e8c938994327ba332caab80b301c64e8a506cb1313422834505c72905f127ce0b88b13004e02543528b64935f55f420442eb8276147a0b8cb131342266c03c813b05d605c428f49a1809e011c04a499b8a5214bc0b242eb80f20d84189955916260bac6018be717ba069c00c93b912eb009400e8bf507760252175c07906c20c4caac801f0e4e25d41758c5918be30f40d3801926ba1fdcb8842ebaab201e418983610e4e25d4175801f020203fc64f87a332a125d600f8d0d1a26346c6228c9b034203fc00c873d17624e74b65431381c6038468842eb803e01e41b086472ab22c4c2d385a90a52165c296872705d6040407f86f3041e10241c5804907764db4b7e87a306261f7454488c783424ee23eec5970c8e1bcc50589751436286426d8d308627329c652831319391e8e00c801717491c9e0888078874b064c98c93dc85d7007c62f8c45145230f40d3801926ba1e8c17582a1022e))))) (q (q (q (ReplayFast.packedGroup 6 0x333e3469376998f1b24c174cc3869a638a65ec66d2c9d32ce36698289957199caed4ca58cce545a64fc6652b9d327633e9770993719f4bb94c9580365a2a642c02b2cdd31de1b396be87e316e41f84bb587d2000c3a68077000200145da43038e6a49a413e95c10b060c0a041c38904e64c2c041840a98eb3efc7828117214931c67df81231e0931b60888e6898d3631c9f595cc98cb0ccc33a4c5f823a04bc79a4c5981fe101a628c6430c921252626cde521260fa483f4c49805a00a42578695092931161e58427011e1072620cdbf07da3e6261ec02d0052045c61dcfa508263eba618c11d023239aa617c02d004e425474c8413211530ae082851e985352a4b0c95eb291e4e4c1de83bf080e03ec28c4c17ad06560c06a4bbb875a2eea189c0170625303e1b283a706f1302e1d7801b0166038439e4c0586ca5a8a5fdd74f2c352fd634b86c297df112c34a93ce904b1a042f283930ace153c412841a97d703e4b4d4b758cfa1a145ba4be7a3923b6c20991cc97c70ebc1db91ec97c317943ec842529392f763ce868305be63641554bdb8796179420d4bd781f2146a5e9c0e5016a129a10dc21d043644025e4ceb51d52086476d4bc58d2a19cc9e84bbf8cae4e2499f4b0984f60b7c5844bbb803254ea3a5c74b2cc92ede103820d028a05925dac01b07d20ebca3c4bb18b2a16941074ba9a6ea49525d1cdb3022e368a5cfcf0b23ce088488b4b9b8cd60ca4c6e4b978cd6164a5b0c5b731352d7e2db8b5d86765d625adc32f040d2ca608e812f1e512c868988e0903c242fa589c5b531592c2633694f686c30d847718ee508223b823bdc5c10ef52a0e33787290ddd299685981e11bf9296e1f6913894670ca41a18a32946f17d4b0f4a33837a679237cc32b0df128c613d8a16945f19c42a24a298a06101a511c5e30c15287e33984b50e5a1af250dc5e30b6e18aa50cc3cd09b651ea4aec95d24c5285e29093b4908311144209356941b19942f095e8941716dc37249f38b8651624f2c12b02463cea4d7ce99024e394a4d6cfcd2a823cba4b4d02d212e14cc83d44c581da1e9c26249318bb6082a44ed3fb2145226634d956a8ef7148441b877b280515560df827684e30d1413e832931bd08f601580270b5e168c125423789ea13dc49e418f89de13dc49f4149ad92104cc1040318046007c7a78e6b029200c411b8dc7047a063c2e685d325763d147e082711ebe077444e8899135a14cc7d783ff1f3909c605d8270831f0524ad185550b92063c4b48faf00463d3c11e81490aaa172495d8f45046e371c1f489310a663f024b4c0231e9e08f40a485550b924aec7a282371b8e568c1de861d2e923d7c7e08f9d03ba14cc44c4555803e39acad185551f5e24de05e92c48aab3f044d682371b8e24dc1f68fba847b08dc6e381492b46176c2e78fc10aaa0ef411e8faf135a24da2aac1490baa173c2ed801f1cd6568cba48f9d0aaa3ebc48bc0bd088115560a485cf1f82176c11b8dc7135a0fa449b42378062007cb2d8e6a806300c411b8dc6806300c40e8801f1cd6008c7a7822f1ebe0774b138f44846f042c11b423d877a0eec7d783e91f3908de7c180231e9e007c735822f1ebe00c40a4801f1cd6008c7a781d103b6077c7a28dc72576174cab64031803e39ac0118f4f045e3d7c109800100621e2cabe8dc6831f3e740c5c3bb2e91052600f8e6b00463d3cad18c31185e26bc02680bb017a3ebc0a48237047608f47c985b1281a3f04312958b2b4226b4526834b12d1052600f8e6b135e02f47d780b71b8e02ec7af804b00463d3cad1818b0312063cae981490aaa3d141058fc10c4a07744d6889c8317007c73589af017a3ebc05d804b009a008c7a795a3341e062c2aa89171f8126be00f8e6b00463d3cad18c31135e27924d6c9ad0c0e3d7a48bcf5f0c4a181c48b49e581320044007806900d64af4c11839c935f007c73580231e9e30c4617971f013526b630180231e9e007c73589a5845e06acceb49a3817a0ef4b40839c9343005c00f965293374b4cc98948e9333273c4bec345137525d605496c6918f1164230865e893315b42f185bd0cfa4d3444096992ad24f34afb4457afee54621b0c36123e6104c8f54361883210548f442678d52115a02fc03906c2041407f805f04ce30ea1b0c361015a028c057803900f20dc42d385970a561dac24c88c70a22678c2818c0f17b631b463f8c871916650c23a83ef34d2102c58448c7815e00e44634499918e193c32c85031ab61262463cc810a2635ea3f8c5a70b2e102a3eec7f109451dae03c8371348116a61df839c86c30d845df8b9b00722e8c03c83710cb2191c07c8b9f08ca58fc3ee4361973600e45d1836108ea11c42d48bc886c301e41b28b9b06c22f040548b9734462e7c3b587dd824e2f223b5c039174600dc03c8bc72e0616a62838bc486c300e45d182fd80f20dc432c86470a22119201cc0ab007202945cb80272ce600e405587dd014a2e5cca18ba92cbe2f346ad8bbf0a9a16a432d852b173e1dac5da832114f20bf41b08bb68ed700e405587dd014a2e5cca18ba92cbe2f346ad8bbf0a9a01e4294852b34522e942998ae086c308c4a15403980720d8402fc02700be4c0a01cc52f0fba029429588c70072213c5f7876b1776044c5eb476b97de04645e94039814a231c4ba8d5b17ea) (ReplayFast.packedGroup 6 0x48aaa52da03082a10447784df9875e2ed2590cb211a9b37e46a6422782da13cc1c982269e9305b40688f4897532ea4184549d86de0052929c0ed266a4a0ca65925289931a3c22284db09911c862b396068a7f1c8429f491d81da2472a3dc1bf28c314a42ea85b0977f196c5df46f983761be23cfc3cf0bca3482113c0930be64dac113879f0b22646aa2fc1af03f209daa2cc3b9034e1aa4b6b5411828a058281cc64b0cba119281ac45f206a301481c540d8d925362a05c5fd2f6d279608889e49f8f1e14a944e739ce63f1c08b8f0ea7f7003c14453dd829606329edc0cf27da043c08b8e7ea7a341ec1f78de0a79f09f414089ee8f9f1f3c2cd96b294bb1a24342868714b94eee1da84aaa76b46341f69182a75b00a401582cea753051c0b353578376591a6a8cd5126ad4e8604987da92bb0c9c4ae539380424ee29bec1e10a66262a9bbc695325d4db67f390170c0e409a9abd0cd03ba3882698c3931a614cfe0998f22914316742ca88a09beb006c00c80171be94c9694a814ea6431a24155495d84fa62d4aeb87af0f5a1b149e6879505b625720c7c18f16654c660098288a60f3c7c08b8e80a5e308e4a0785b0a5c319ac19492e0a5bb03ccb0552db81b23e5a0c4c09f013a003c0258188a5ab068c9dc52bb8cbe11941b88078a52f158ca8c44698d024bbc40c95070a9e11a4355528585be1a0c35751458d9a5ec25cdc5fd03920d3c0c395332f5a019c125433b86762e6a452c27d142d228e0ed829112e5115e0e096ea87eb0774b324303836606c410341d586520c0a0e9c56d0b6a199429088a5114626fc2f281d5139e1b2c33e83f513860f3ccb784eb11025534ab493cd106a20f407285350a6e647c51183b1033a074c214945e87eb07544e7867d137e19dc22683f5137a346c424880f10325ef21fac3f503aa273c4df95eb0bae0f54acb89c10a124c0420297bb11010fd60ea89cf137e5294b1284e3137a631c9768d1a83ab1c7cc6b89c30a6207544de856d0b6a1b344df83cf0bca26cc97f852130de0cd44dd89710376115a0eac9c50ada16d43668521079a075426d89cd327a4ccc19989b312e226eca8c81bb102a20dc2f289be83ab271433281d5139a641443988351a3626fa0eac9c50ada16d43018665270617644b8826f250a138c0ea83f50fa710944df43f58cee0f343e9837108ca110c2618803279a54644d941d589c60f342da86cd0a42140c25689c1088a130c4df88030bca1094beb914503aa0fd2942c9c5079a4a1425689c123da273ca5189bf138e13942128824a50b4ccc938c1070a3547b61e685e30f525dec44051ebb34226e419f89baa3d306ecc8687af060d4726557824f1379439601581432f0942ce0d39998a1631754b914f998686550a723c5e933bd38de2ca87129c1f13b47078abc85d303941744e2f879a641426d92dc9c1f138ca518e0f09da1c7c5614e0f89c617ecb0a95a11c1e0ce4a5197e309da26fc3928abf0b6e5d644fc4e0f89da29c26fdc1a93035018e0318088924f05fcc40491b849e5ee247dc6cd2f65221e00b801b1c66383c3548e2e8a7338dc6fd854d1c8d0fde29c891b110e0fdc47a8911216223fca238bc512161c8c7cc8927102a1a14928996f11f542c6858887f1e8653d449350b1901e3e64a19890a87ef0fdc3e88873117a19acc8243f78b860fda7ccc019003614ee2de853a9e8b439486c854d21613d0e2f487a88107057404184648d8319cc25a87230d221b0248ac0c30881233e1e08440910f246c33984b50a722444482949b25a636fc8598f9909c613ec46785b70bc2221c45e88ff1e8a249a467c4b51b7e42cc06b801911f623fc48a8393143e1b1434b82f1119e06c40688f42a27706c417850b38e5a245439185e10b6e221c47d88bd11fe249c2788f458cd61a2c3158271064a3d127cec43f29113e665f592849e8b5304471481f872613cc90e477f8d2265da29cc9111242246c29c87292e8a222a29cc729002e0064c8389150b764ccca188325121614e440f877f03de06ec19988e29dcb10fc13586288a7316d429c4ee3a4e64c1c9804ee189f6682c6e2c5a327011da641987689b7f1a54c0443f7802e006c1e684db07ed14e600c801b0ac614e23cbc79724c536ce27d95969b4703ccb59453b8cd214ea6c5ca6f065227da6c3c0ad032e4eecb624d7d8d160e4c2f584e5079e11149be841a9ae3037c0b84a5b9ae2296c8a283e92275296e1f78a5a9ae3381c70183e71c01357e1f48dc49ab325644a98947197a25926a8c1df03b637da6a6ce2703ba433a6a4c5f730892176c878cab10b9351e36998909a874bac98398f09a7f1484336827b10a134f63c499d09a734f6c097811d1e7d34d62e097928e8f17ac3a34c3d823e30f23a5c0ab0e952e6e13e8b9a9a6313949924d2d8d926632690c6c933a90c2e343830a8eb30d043ac4d1b8b6a5ff2689c6cd33150b5e2e082d6977700945dd4bdb884a2f6a4bac01f12e925f61a6897c950f17145434d118b46156a684c52f33f11ece2f887b29a0317bcba14cbd8bd6518236fc6630dbd326e1938cbc9133199464d416f832a05ba27fc4ff1131112634d9a1687a311241e84cfd8a5a6722624c44b189100c6010803099eb173431241eb8b2207aa675c6cf299d339e1a098b299bb003cc264cd58cce635240dc6671035)) (q (ReplayFast.packedGroup 6 0x25d68218607214502de25980ff016d07d6b13886925a102de28780b708be26bc759974d13ca556c07081a3027a1d940fa8f4a8a8f008472b42019cf2045c78b41f5840207d21b0c11f1ca1080630389751d0507d68058607201102de05b80ff03e907ee7328c5f1f1907d685c89ae816f03fc05b40c181660edc9dc40b78c0612d422f91f7275201fc38287092d36118422c82010c0607ec2a380c12b6a07d428786d3016e4b9c0238193260616c41ee836b2e9a279407083611576328c7a5d01302363c6a651c01b0166417a55dc0211e950d861b0900b157615b456041fd883245e205bc0c12b6a07f4369825f016e014432f801d00be328cb30872723014ea607f89aea3ef1c24060850f03f61b4c95097d9032606ac03097370e3e573c02f8ca32cc259744d79181b3ce5d32759c0b11d6542e689e90b8935b26b48fb8e71025e3c328bac2f305f25724921513d821e046408d9002a2730c5c893d78501ed0ace15982f2a18f3dcc08a8f10812b02c404a50b9a3ee533c08e8e509d633ac4b23811f1ebd41063698705061a197a1b1c37506c60d941cd8f329bbf000cad78f5a800b006c01080dd192a51e40018363000a1d3403b839b1bbd38ce0d2819d034646048634e2d9c66181c716503f8c0e386a7f0c60722e93d6e00d87410e9a0fbcb47800528f13d6603c8e011eb2197c0108fe1263a04040e891272752078485c4db79c0600840008db71eb63d84b3b8f589c0744f489c4dcd81c2296c7f0801b000651e43a680051b9a01dc7014dcd81c22ed4b458dcc9fc338041898fe09baf375c81f8f29211a59ac82055af8e9a56ba85ed181217958ce9d481672a7714bc32f50d7a1ae228c8d25181832658cc873513d875e0edc89e50bd833e069c85e505f875e4ee2815d02b1146417a862d09720f640b4b9b90c4a18740ec30390589c273db48ac918522e2430c70991810042036c0f083b3034202acd254fedaa763fb29fdd3fb01ed5b2614896739402158c4ff40b783ea0304ada85ff04be5f1c05b80510496002cb3956c385224ef45035635803214cc1d99634ad6f3f4c0918e929e9700940118f4a9caf008c00f8e56a18b0a44b664f47a18a06848c74e9f833e069c7a381171d3d59ce1aa82889bab375481580af176959be6ee96b71f9d0566210908d1e723cf4b518158a063067c0d390309d1f2d9c0d798972d790dee7478db506f53c96010966e9d1f108484690551bb24164b649029209e0fb43a685332ce536d6210840701ba3ce46da8f3d1e4a3cc41f6853315550dee6fa84211b4a423402187410f861d34b61907f1d1e0dec5da8dd4a0ff37945da907e86f70dec747cddd2d963a3a1bdc53307ce0deaadac02b035601420accf251e4e3cc40a0853307ce0564ada837aadaf3cac0918e88ad9341546ec96cb1d115b0e8518e9b2d9637a2b51cf251e560a4479656939d7e046472d568b9bae043c6db56839d763f9c0918f62ad03412475d81171ec559fe824810f1ec558a6b148eb19cb2591c08c870b1d6134e669c8edf20ee045c7cb567787d25aec5da874d0ae259ce3de837aacdf007c7294dbd822e04746de8f6699d733ac385955aacd703745da456b8aea15c42b58b7cab3b14ccace53c3804e4f0ab33c0a11b4a009c0285665ad26022289cd149076644e28a3d1f7299e047408c8e509fc702bc7f180af1eb6049c8a3565facbe48c41d6920eacbf0edc1d4921e9b5736ac05580b31c0536ae6eb80af2081369e6d38e870146375a6d2cdab1b4a597ab24d6491d25369605780a91b49597e6f080a31d2536ae05580b3014a36aab29cfdb1d3a048c79f564f9e6a04c484a564998be41bab23c11702363adaaaecef9022e3eca05bc027016e0142aadc9e51ce53aceaae955b1d65395628085189b43368473296b91cd12eee72a8e6d1776398ab21ce871e5204c482256299652045c7ab4da7815602946d34ceba3ee39ca308c68f19d5183e09f80508afb18442be860eac332b0c5778cbd15b91afe2db86630d7d58564e189c1138e32f44df4a5d8bc6647c52e996a8b5716642d58408aac74f9c3349562ac1747244c15607849e272aafbc8a7049e223aaf4cf771fea048c76555dba02e42640878fb2a837093ca0d89b9050226ea5d4d41b12f6260c4b88991037a2ea2a0dc603049e47244dd89cb03762ea20e5c1cb283609123e9c7d3130610944c247d38c06093c3e991c8ab9f17740315215875248527dec02d077601427c2c5730ad22bb26e4c0b51f0a37240ef8fbcab47045c78d4fbd9b9201f47de559f803e398aabfc0a7015a3692ab5d69301ed35c60108d70aab33f1408b8f0aaaaf077c97b5549823e045c7e05543822e04747ca55419226159c48f553b821e3db2a94c23b2ba5545e8f589cea1ef1754338927aa1db015c1d783652b3d439e87690e7034a065c87b50e7a1da439c0cd9120a1db06640d381a321d93e2687c8197224536f600f8dbd1f123e547c68055034e5aec9ce8c0aaa0f0384b2154f78d3e1252a73c2df02da4c82a6cc2e3055a037c35754cf9e2a3f3408b8e76a4030d1c4dd51f7a3ee04a408981251ca547de4d68111021e397a4f2c9af13ca043c08a8e6a9c9308e4a5649af9c9227944d74e499ce23c340988fd69c6b47dc9008e4907ce38d2a65c1070ddd48061f483ed240147de8fb8e3f07de) (q (ReplayFast.packedGroup 6 0x10ac52a422b896a000c74d84ad0a1e12cc38f800508be101c0ac80411bea180cad086d304de0cdc2ee85ff0e36194c327806d17762f347098e79045656846d2813d074236842b58be2979b180c38f826f0bfe101c2ee86d30e36193c036865314aa08ae01399a90456053c8934bbb81b603846dc8f411ed23dd49be8f6494ab02cc6fa95a11e4e0e8409e856f1b7a5d343b28bbb1d3e4e4a0acc603021a056419b842b13590106001850f08be180c74d84b5000a5684809804102b20b0cb87836321710b0e080933a82b3497c982826e8083117c74d84b5000a56842879013000612cc2568bcd0202010480482c306c5010630195a1211a101c13797e31cae180c52a826f0426404c1b18db533520e84020815894ab413c825905920524df46ec4159a02605640108df51baa1cf439f80430f761ddc3e68a55206605bc81a903694ab41b483996a120d501062168429008240cc52a4bcd8e3e12cc001810d066e26bc215c0bb2786097c04e42c380ce02ec9e1825f0131010683690731e5e376c23a9696800b1c7c259850f095a3a6c00184b50e0a118422c845f0082001421582c2976b44ac85d96c3223910ae080820701ce1b4c2158353062e03bc32f93032bee2eb2215cb6306721b4c758842b06db38cc2b5836d22412d8e798900a8857081c6d58407163a37d42158e131cf22e946a88eb316c60dcc4c54ba59c0636dc9dc442b9b56101c58e8ba5179a2ed4701842b16c52ed61038dab080e2c746fa8eb314b6260a5d2cf17075e2ed45d28e1a979b081c5e68e030ad20ebc86b4bcd9b5637d49dc88bf121a326c4724ba58c0e296c6db8f592c6a2ed46f642c38e3e0b0c0864b63812a29bc4fb975915650e9688d8bb51bf90b0e1618f4a86db38cc85e42c39b561c143698f3105860d4c820830d0a5601e4b308b63074a0db45da83e72c962f34b1a8ba485873cc42038b1d1bea1c1419c86d3066e3ac40e896710cbe3f3c792819321ce0b0c9ee4fcf8ad233c2798c0db01c23d4c3038f749e4b36ac7688f17176a40fc6fe4ed19b5638b4759c0952772239445f9759124538b66d58db71b9938067168e00800b0104001850f08be3a6c002810119d7081c87984071bae42346758e57a05a425a675d2bf040e395c86189750c0e00846da902b1eb637a2002ce9b0082117c25984ad0006143c002805e97473f3c84081271e610016879908d0009017eccb8ceb1fa5001695f8df52186317c6da802100090106001850f08be37d422c84610e0a1c7c25984ad1d3612d430189691d62017c5d18101080236941d08ed12016384c73c813d0ec236840208f470ad6576471e4da18ec21d8c9ce8da121aa3acc3a04ed19bea1c1436986030ade3b4413796690cbe3c9c7928e9f2e993c9e070974c9e4b15bc1ab82c30a8e4ee2768cdf5045a151cba680e11d3e4ee25d1c10d066e07fc7a58ba30ad633c25d1c7090da62e8c6f0c2312df268dc1ab4ba381660e842b789e52e9a08040708bb5174525a6369835304de0cbc08696691da1017e22f84b51d36143c846845908c2000c758901300be10046d28363212637848288f3520f603741bdc3ef1bbd0d8e792837a80bf118422c84b51d3612cc75880030a1e117c203871f095a5a6c086833703a207fc02f99971fa6424c6f0907b12d212ec1f78b0c80bf404c8468df50e12017c4d780bb2b6a0d8c6da8005004600847934363a09e4164814959d1bb1001683f873d273a1eecb3783e7176a0d8c0028dd880bf017c9e58da4a2f3019c11d809e9b5702c46d551478096510a879cdab016a02b46f04da18042007c0008da0a1c341841ee50d58ad615a43a05061802203da534c5630ada29a2816d06120f637849be902ca0473a0c7a54ed1862e197a6ebd2bf1b56375c81d4eb1afea4a740a5c14b05860a22741c60719e333c408781151f8133c6790811b204533ae0938f3499c327946758e830c0e3d2a60dced11835325eb269a4713152eb603c8207175a3384678937d192d3a6e22f973696bb040418d433b8c060cdc08680e716ba296ca0a9a11277a506c26d897b12e225dc19d897296bb26f45598a4114de2d744fb4ba997523ac4b214ba9a82a4ef45d44b7d9d362df479e4be39f6204648e84b7d825e41d22b7c3a917c515a62b785730ad22df2862c1191ed93d1e7a3819f034e4382819d013206605627a6cf4d22ca3e3415390fe9e9b43147b682a31e99431615282a921e540ce15282a9206542e6b278e92a0bf5a54b31865ea0631674cd55013a06215ac82c500b81b603847b649ada28e26b2001c5050005402682890c520c1000e07f80029fc315b4b2a4003800612d417982f9008e4d8c3698fe100fe118422c810b26064022741d5491d054026b4f91749fc312d400182f308be143c17c80472fc61a749b186d31fc2118422c900901024c0c32f969f050a1c6c985859508094026ab68f4b0fa6556a7f0c4b500060bccbf1965b135d000e07f80029f9704947e54003aafa000a05bc25504a225c2001c0030a1e3d2c4d74003816e0f7c22f8603135e02cc7f0974d13ca556c10080e1034604f41d780030ec53f8604392a10356064c2a3974d13ca08040708ca29e973d2c08781151f5d3c5e7f0911a9d670e9c9064e79a3ea467cb6490d4816f55f405b4e579e623ce4b5183e713ed317e79486071e79) (ReplayFast.packedGroup 6 0xacc75890e716c60efc2b48abb06263d6c62040418da60bcc34e80410e2937e606b8dfc9aa312d428185071bf2000c6a8965705e6216c04e4d5188b2118422f8003096a140c2838df92afa388400b856f26da37a460f80d70da62d8c1b9870f0cbe0c340a583371d620744b1883bf2b2615a46a8874c9bf3000c9b68de901ae37e2710ce091c9e181c71f4e1b9c36401c08c8f229c37044ca414e1381665b1c1f3880d09c10dce1b98de89c07044476f4373a6da0dcc65181130c0e474a700d22b22a2181c91f4201a7de0804088810f1cc137f6b298df91d0a045c7914df98222043c7374df79ce637b66f68111021e39626f6ce8702463ca26e4cf5d2f6a3f92686d6b71e69131622284c498db59fc7f34bc99a1a4f6c63693ec8437086c5e48dc9226537a694f90489bbf40740878fba9bb73ce40978e969947328c802810f1f29375e8378f35024a3f4a6ddc3ed1b753686aa48da11cd9018603080889bab042c203407187ae01c2202c5970b4e10126e6d30b26ca07da6e4c22121d136f679e90a7024e3f626dbc6810cfe2b2a6dac22d04e910ae010842a9b5701bc8704da182363c1a6a8d0e715761d02686d3db1e3933aebbf906083e707fc0f94ce181c2325265ccf3920e204947ea4ca382260464790421b84362f2264dc1ab27b9325e96882d4990b4a6c22e4c5f8b36534a60dc59531552146333885125f91ace2b68567162d0efe1df83a08d631ac431686b280d701ac04f4be3837659625e6cbcd132127162da86652bde57e20e9c1d313892f364bb857f12f52eeeb0389909697178c5a540038a26000a3cfc1bb06561e7a5dac6792b612eb6196898297530cf49004ba5a77a0c9c4c94ba386a254f25bfc0ed23d12c764dc824f12ed28362128aac92eb27b4451c32d12ed1c267648f7502463fca1d2c4591d610e7e2cd982486df16dc2da8ae6867729e42b18a76858746cc86d918511464522102d11f1fba04ac75741f7802a09cc1b74145a7ea2b0a001c003019712b406b4075a12a3a4c20c908680bf6594be08b7e800b19acce84003896a001400181b105f1000e2828005000612d424d845f00ea56840fa82cf08c21164256850f09661c7c0fb833b00be04040658f4d045629145258a4f149248b47d8868108ea2832065d5a103ea439c1028b630ade032c303813d0ec24e746e48021194638048ff91a503be0fb4a7e40cbab4207d4873820503ea0b0c369804b01965af45d181450e02090ca2a42c3a88658a2102c56f1bae42344ba820500423cd202fc50f21ce017c81182c280bf15bc8738dd7211a017c102cc5f0042081219dc1f5059e1c7c0fb95a1035e4f0c19d822b07490cee1158b7c83ef101c301927b2c6216542cd859d0b661c6cc38865303ee090c19d8b5d311507de0d7979d04dd01d622f8005000612d436987090e0a118422c84ad0a1e12cc5d292d127e658cc0e881f7021a59a432f81472b0e44e4b118193035e00440298067073e15bc2a3856912ea2d8c09e87610ec64e743a08075003638024bac56f1bae08141159096840b430c4ba8c5f0c0e03746f48f5b210507de36980050e0a118422c84b50006117c2878ba52c660744203871f163a4b443848339020207e40fb8205065e2ea4abd82d50b62561c025940919c226ba5d4c6d320be5a5432f80792cc232e400d8b631da23c946864ba58e3e1c1436985290cbe2e9408683172d2a5f8c36987050a52197c18b80e7028e09e420386031d1e58c4b5e804b28da2ea25d2c52920820cdc102927a97475af4ac3953a800b1414002456f9b5643ca2b4c5690ade48341d391f494ab046408b8ed8945b420c8518de91e7a416483c80dd1bbd10ae012959e86e70dcc089810f1ead0dce7ef81191e1d0db6a0496b285872d8c6d58db71c063734161911c84573f845168ae4800b0014115836d06e50e96aa4842b1e0d0dce25a800308be180c5b2965705e64d8c8ba92ab0d3a5f8c92197a7021a0b642ca85a301ce09e404e871f08162ea21b6c4b53472595cbf1809d020226b2115c4b50006001422f86d30c06595c17993632fc60d44b9b822b021a081c020946d0b2e2eb464b924f282a4ef460d422b896a0014179835126c61b4c38f83372ce2010623084592d3d001600184b509363a6c287871f000a5684020845f080e0dcc115820719d65884bd3933b177611840c8836d074a384c7a68be31cf229045258a4f14a20fbca3543738006143c22f84071bea010474d84b5000a568438f822b040e33ac5dd84611b560db41d28e13176a39e46a8813d131622344c1876506e64d721d2cdab040e37d41d28a55174a10ac86b8df91c95295678b8df91c3510ae090811b1f290e966d58607174908ae22f80411d3612d400295a10a1e000c11583a502023d2a1d2c101096a000c74d850f000a5684020845f04563f3c230836d1d060b0e5b18dab1c5a0e92115d0f32026375c84681011746017c30390c312ea37a46da837a82b30dc403c968d292d010600295a10e3e12cc25680030c06117c0ac804101de0b0c137832f0386549c1d0962117625f9c642865d2939010625a80031d3612b428784b30e3e001422f8159008237d4ad0822b03a20404bf3938114aa384c73c842b17992f8e7108df72d9238f25e6d00b2b42369409e80f707421d846d08053273a15ac03a8e3c94ab)))) (q (q (ReplayFast.packedGroup 6 0x45c7804f2382563a3278ccf191e4604940948e6e9e473a140978f229e333b7c7cb8123200d35568f58d552a2d3ace3e283989cf726bc7488f3302463f424d7c9af1cf6045c78c49af8222043c731436193ca26bc983811b06c13a4e7498eb3329934f62f18d3c82930ea40a44f41838e6732745ce5d1d151d1e36687468d670934359407d815e01f26dac1ab1b69279607389e4923b0cfc48e4f3f8d9a611a79ec5bd2ac53ce607193ba9e6313b4a76491b8b76246a794c4eb31e93c9e345979e8eb313b43ac4ba38d3a2e8a792c1952e4936fe2588dbe9e4316e4b3c45878a52671a0f5c58703d50526057814884e319ac13844998cce126278bc66b2e153c3e2f09a089da343148b24ec9a26e3f9c09691529d373e44800812723b9396608f81211db52ca6c468b291cb204647434e8f8236047c7344d839b064282686cd0d23a53a0e08a811f1cfd26664cc897d06822a0273ed1352fbe40f2722c025003e3baa19ac3352ad938f633199d08e731b5c39c4e3b8bb60e7c2054e379f4a3f042a68f4e9c63029c74b4dd5a81213525abd22f2b22454a5a8c0a501623ad259cd5d10a6d26066ea92271c8a0fa48fe4979930215fc4bc46b38b4616bca0395f682971acc0a54b2f96a22ce427584e7165d2ce659c84f116ad380697c92ed1445377e07080db1ee531368e7983f22692ed65da8c4c9bbb5ffc1f683ef22e137566ea8e3107ce38ea6eac3ed07de47ca5dacddd27a1057e0af8bb49b9b430c828447baeae0d7a12fc26104be0142144c6870dee4ca423d414dad2a0a240a6820896370c5c1ad4a2ba61a5aca514c15f2161245eadf860c8f6b16d42dd898a8ad715ac6ef811502363c722b5cfd51e72049c85043a5874a3f6c79f812721510fee1fd90a48ad302f4a3643a5874a043c08a8fc287f737ac1f79084829728ac58d40418ad2000c0a580410f6a180c1fd814b000615ac28e47b58006052c020856b0c063a0a2b5c1050ad3180c001814b096a010406b85691d0650cc74794a31d3515a622f80030296528c02083bf0a223a3c2038e351d5e2a922a2c6ef0de2190c71b40418006052c02080d72afa151407f8a288a8b0414020c0d708be12d4001814b29460efc2a28c71080e1fc4288843b008215aca2185688ad7101c3f88c712c4a1b4c0868a29013a503c9aa94fe8ad310ac6d3856a8a8b180c001814b294612d42a280d708be0efc2b483c5122e11042158da72cae15aeba68e931c7a038400d8dcc8ad3000c0a5851d0a8b12d407c80030a22035c22f814b29460efc7008e2126da39f42a285690456015c90283ef2d1e1d343a887bd0f6a0dd426e83650976486a2a2c00301f212d4288936d1c4238040a5969b020e1184a6580d708be528c1df963124f615142ca859d03ea1c4c2b590e70ca60c84764920507de3752764cec91f66049c9174ec99c6a181c54293bd2261245e1e2891696cf2d9c9044eb981fe37f2201c9c309b627321fdc3fb0806021c137943904525bda759c11f023639ba758c4e9156d3abea529a0534053a7e2ec95d49d3708ac6d04dcd9bd2368474981a51f0a4ee2651cdcd02b6328a6d0cda12fd13a4e79f90a902623a72747cd2928724da2741c51d096666026ded2f1256133c66788dbc9cfb02b47f14e73815a02bc8a54e619dee3ec409190149c7f1a741ab4e139c7e442a6f4cde92c85369e7098da69bd3591cbe68f5e983f0ecc1d691ee96cf10647794a29935e27941d2cf23023640920a5c14b01fe0e9422f8a28909f411c7b081171d710e960a580ff0296000c1d2945509f6656c080926e874b13ec22f850300060e94297852b0a52167c327963f0e2a307c4278e7316ce307a1d2c3a50e1e39f21d2c14b08b21b4c230865f0202000c999845f0c0637a42a283a51cfa17743888e609cfb1e9428380031a710e96230845f0a8a052c25a85030f4a141c0018bb10e2a0c5c83096a7074a15a471a8e330456556473e4de988c2116422f85030f4a1b4c28380031d1e37a26eec3ed07ce377273ecda51bd63a740a4908e9cf367148344e739c6a32d466b8b169cc3197c18b995c8a7b504429e85b09caf3d8c08c91369bd337a4aac96810c0e38ca725c0a5015636c271fc2a71f5138f677381171f3d089e1a382269c67557484c4e2d81ae26b2709c0b12afd37862ed820c9bab46548aa9231243e48147e280dd016a32526a8cfc51ec6181c7d94d0d8c0e479a673c45f1ba9328e2ed81c1041531c62ca991296c70aa4153916e85473e5c7a882a31eed28b66868a2d0222568a516ce7d021e39924b4c32b14f1052e0a58507021a035cabe80031bf915ae9b18c1f00810dce77c901702463eca1b1c44519cd0ace75a8f5d02463f920ffcc712041052e085850708b211840a580030c0607fc9c2869912d20e920ffc14b096a4d8c085850701ae118422f86030a06000c1df81ff0db250c4c9e93d904de0d8c159823114590d8e2b58313046210ac5e482012bb60d8ccdb80e11c2507fe369860306e607e40ff9631065e08ac15987111bc228b66d28a2d202a425c0888ef6945b08045e483e7282e404c516437384de54e419b43139c363f6c79f812520ed0ace65190751e7a04947ed414b8a0e12d428180031bd24db47008c1f1aa250c406b86d308be118422c8dfd06e6043cabe870f1c4215bc32f83330296) (q (ReplayFast.packedGroup 6 0x293a8fdd3a913e147d622584949dd72eec57946498c8619242494e919372633c4e54e3196a238c25b3cb670822105477540759d2201d28f8d1fb23ea488c1d991f0910f221c1fb53bb8c0e10ca8fdc3b523f54b5ea8092d704810bd60d882f4a0f7038c83d53ad94e22b042bf8a42a64b4c9410551fb875e0edc8fd51f587620ee48fa52dfa5be26522ecd4b90bb14ea653e82df14754e7e55882df14814e6e1da84a69fb33f645605387876a12a29b2c6bb05f117660e185d91836317c2d851b9a37211c47c1535d80960bc25dbc5db176d07be0aa85c103dd481e2f5920710054d4602382f927594d3e0dd86cf300d4d1e34c8be0a6830d0c7e99340a4d70efc935522ba4562bf2994cd172ac94c46575816d13914a163339284a61b1b2c2f8930783724c5a981c4e3318d4bf6d088ad8a5d7172431052e788da11d47bf4b398b6a2ce287bc38721ed41662229058a5cb2ae42128aa8a5bf25dc1a48970a5770b6427592b189ce2ada16cd8f515710b4e16c82d316ca4aaa42ecad1324e281c5288add15de2be422285670d9a148c42e52a18a4617b447d529f95b22b5435b8adaa53727f452382df15b5297e3438a5ea4df1a3c518526ba71a0e8a917c67329e548ae4e6834914a1489e2e2934ea43310e42e68408a41317ac903c3930fb2209c20f98b925d548162e18982a40349fc99840838ce612d49368389010547fe2fe961e94bf1a2452f51fd83a627228fbc24f1381074e0e989caa3e7172c39586ea938b15b44e251efac5e63c27c2c5231f0947aea399812a3d336d4bfa417d82fa5eda8ebc4e72a99474633186aa94bf19f452f4bdd867e291a35fc67d3109153e5ee87ac885320d4170438f8b6e198c2b3867f33a21afc4398871104e20d440c85510a9e1824c0986ab032e0e3c21491a981ca129a7bdd1ab235211bc7bd485184fa214288ed11d292946ce2fe81830ac10a3640c86670b6a15b41468a1690432084be54fa388de11b47d151a58cf2629a5eec27b17b9467e0b5973c888f149422393b2a30b0f3c972944ca30319ac4f95175889e53128b8c677293545262b69518a27346f47c3846f238944d634991318bfa2f82185c27d0615196e327865aa2574f9c9cd86e0a24f159c35f51218cd6503288ed48f21ed446e34986710d851f960e498e08af70edc2bd87e508653d762fc82632f2d215e1a18f5d10ad432e335972c9f333e64550d26b154137c60e68287029d08866f883e92195087610e822121d542362cd85a30c41406e84a93949a1b343489b4f0da03642348394c11a1263f340998f0c80ab015460850f38332068c87750e99c96028c74e41f383e61874114826ca1c309bc19b953328c5436eb0684d6a1af08ac57199b915e5196e323865b0cb24aea78dc1b102c1375e78d8dd6a1ab2b44539832913f5431618182f8a17342e476e81251cd5430ea3d81bf2c5542f64cc8edc9fff3ffc744405d80ae01746d850bba81e187430b96faa17304a476e50798b36168c312501ba11a41e276ecedd2006048c7c94fb7a3ae3edc092901a8de3172c378487b8b9a21ea858c34514dd42be114835ca14f5b0400896be8b13429c0898588a14f400c08e8e80a11b423489e8f1f02423c5284ccc1b2e2542562ce85a50c49424e093812d1e5d3f6e7ed8e9d025241da7ffcfc90252413278dcf1b0226043c7c64f1b9ffe046478d508d8226043c7c9508782b6053a842cedd1f26045c8394fe1834602526edcfe11bb66192841c197012921de14e88770dc142062de8669332141ee06f907aa0ff069cac7507b81ca3caa7b7c0e101b63dba7dfd2371f7e11c490c50799fae049479d46578c9a195c1694dad815602946d650758ca21192550c343270d07162ed8c5f266e102c0e281c126c905360a6865e8a7314e45508a4ca0df0eb49034a5d8ac6297229cc34b1499030e00b8539122101860618060a0db037479b506b822e3b127abc16b29a9071e2e28f5682ef071c0bb50618cfa570c356505f8cca1ab282cc5e3318a132a452c6cf1149411e339949aa083192432886bc992f60c434b8c96a07f560c5fa503d8ce65312031c0c300c540de1e7942131e540d64fe832d131140ce29085b525bd40b633589f0a0570ca44fe50059d3204bc79d46138c264012814c59b0b46189a811cd292856189a80bcaf3149a0b7c5015015a78e29d4523815715b5404e0d2819d032e42ba805c6132f7d2f0603c83ef07ce2f02804cfbb305a4072802c6190b613d467d48fc50a9a3d427f9d21d2482153488a4fe58316645c9694fe38bf2188a651d6df1945381e7888e75022e3f2239dc5c503761cea65cce0719713f867f08119022e3b6a7f0cf91023a39a2703ce070232043c8004e079e3a044c7c84de59c0e410c0568de49c0f02c40558e0682ef05dc1224fdf94f615fc5264fd994860b7c4fc4fd3a6f25bba7e8cf01022240727e7c1351d2d3f061329a509f3f09a49cf4f95868a29fa7c2c6cb0d0a51c49b9487bab2a1892371d3110dc621ac99a925110f53d861a28f4e9ebf29ec1a189c89ebb49ac7cc4f5b84fa1a141a18f9924d64d027acc88126613d5e2de898a9e9f17bc2e381bb2bae54349bc863528493d3666b895a9e974d1c3754f3381765024b434235846a4da2748c41508223a42119c5b726a108a611482330b613a3ebe98e8f1f76) (ReplayFast.packedGroup 6 0x1fb23c4c5e30f12282a3f6c67f0fd923ce072939a846713bc1194841a8fa63023f8d36900723cca3f6c5e131911efe3df9067023e046c73347bfa98642723dbd58b14f11dae2d183db2e3a156a3aac039207d1c9e16498ef06b91be61a58a508de747dc4c345339e1a14cc608913d1e291a2e34389da8cb7048460845898cb616240968121026a39c22c4c65b0b123f5c0948e988cb7196c3458f231f991a2e08a811f1ced196e2c490728cb300e4165835a8cab0d2c4dc4377875e0dda327c3391f91191e1db93ba80eb138c03a4611809647a22d4c4e720b1020e2ed80828b4f17c49a0459f81ce42e22cbd0db10d90e5e13d83968a670454849452f889e40f21fec2fb1749019603283fc8a5b0ad4b57417d8bfa05f2295c4db25f64d3431683cd0c6e51442614529875e59da202c68f10810fa634194d8878b005c6c343978692539a1cac68b0fd90cd61d58d7085fb0cf4308418f81c23f8203cc5c50df100e601c80790b3e165c17e818f066a1daa0c7c18f0ed50dde1f480af2d764eac21942fd807201e41b882fd08090cd628985110c424a9c3aa418f8072144c6ca40bf9d661cca01cc07906e202fc015802d031e1dac287833507be1fc46498727007259447a64335817e063c3b5850306ee0cd42878079072e0fbc5e7818f017e1dac28785970b3e01140168049088214bc3114377805a009c32c864f33fa00a461a8c031ad24b2c6cc43358cb2193ccfe802d005600a42958d8f19a235845f989b0831f02fc03c83710c9e167c2d386590b2e10141ca86210e4a1dac19a850506ee1344cfe839707ce063c6bb43979bee14a42958939126a15944994395817e01e41b884050ed600a4013833506ee0e5c1f38c81184a045c5fb4377804e00b403c8371080a35e460183e7151224b219ac0bf004e00b4014864f0cb2505c6c68bf316ce67f449e40bf8caa02fc96783350a1e196a19ac0bf259e191c8f985970de601e41b884050ed6141419a8377072e042c5e0437780f20dc42028d790a5614b42d4807907ce36646b4841115490cd6967850500f20dc4202864723e6165c3798d731b1a363c1cb83e9178e0cd45fe841506ee3f8c65643779bee14a42958b3f1686159c5a040bf8ed60ddc2878c93072a167c3b583770a1e140c1e285970a6610fc3118d5b095a694cada859f0c9e1c4c05f85a70cb2134403c83710a5214ac6cd8cd7196a4e9c5b745338b4e165c295852d0f6e4abc3db843b00f20dc43f883df0a1e140c2d3865909a20f14294852b0f7e4a4c0c980392ca24aac6cd8cd718c232d429947b78a1e0f1403c875507de24545e74755872e367201cc03900f235b46708d1c872b1dac1bb850f1b290dde3b5852b0a5a16a41ca807906e210143b58df70b3e14a42cb852b06ee32446408c7f07ce0e5c3108505191610445808aff0aca2c121cbcdf711e50dde1ca80790ed6167c2d386590b2e00e458c851d09a212b425987550c061c943129a531f8202fcd2d837707ce1eda1bbc07906e2598420285290a560ddc6bc8397194d0dde03c94110fc21ef41ba837706ca35a23aac03900f21d545e083e70f7e315408780d718491d562d3865909a201e41b89661080a37dc294852b0eaa35e46bb814b16162c0c2728b0e8eab37dc03c85290a561d540a58d691b320d94b48983906e914ce25d8b6e872f14cc6658b1686ef02fc2d3865909a201e41b8852906ee3594d3193a716190dde2d3865909a237dc03c836527de0ddc6578b2f082215941cb4b1980720e5403c876b0a0a4a9c2cf85970c4201e41b89661080a37dc294852b1b3a35ec0a587559bee01e4294852b07ce504458c8b1f0fc21d543de95a51ad11ede95d8d76872b1dac295852d190e00e4a0b851d0b52363403c8d73075e35841b284112836180c3928431017e1f843db84f50729506e6b984111b1e506c6fb84ad00821cbaa0dc07906ca37dc2948af3072e15945a054178a0a3652a08c3e7086514be01585290a5e552c7a652f381920f14b9d52a787ce35ea7a6c07906e214a42958cb51e99475626880f69fc714a4297820302cd37de25a876a935f239c4608329124908064d78df71c0e08040d18f370036514a6fdc90f123e159448949b18a9a25324bcc3b92e5510364bc89b0855310347f142a59bf60b3a151c2a3054a0aa2844c5c90b9a58f431449af84020ec41d389af21113cde0708f36a1e70af41ad4fdb8daa4a9a7c4d0f31f113f267ed811d02263a120b2cc1b040e317c979816480d701ac2d84f3781ba039479b4f119e22049408c8fc89e233cac0898f109c0f381cb6b8111021e396a41dc6d70fca186c2d8471d90761c72882c6a9247d41768ef91d50d5245a21cbc3a9072e527c2184fcba0ba50447e58f2c96c744145b18f96a827670c825506dac4a41b2a08c11902263c4a82ed05d1ef2043c7fb5215876e0ed490a506d8cee50c4a404f6fa0f63dbc836905285ab1a8c16a52afa55e0e72a06d0c32c4d4fd6bee86290a22114a40ec67d103a1aba9f7c3af302a10ca5b5cb6b009e660287cd3c3278d0aa615490f8a73f4e7c4fb53ed95f2281c16f8a50a1d3392c8748deaa7c31dd43c642258be208929eec59d27c14f6e24a818b08c940be0d381a121810ff61fe97d4913b40bc44e898aa7a3124c324865d28254e26ad5840927120c8a9e1c67d0d12))) (q (ReplayFast.packedGroup 6 0x19bc52086f5156215fc5378333327a493c33a89830b962aac55795cb13ed19be3378a41320e2abc2f1993d130625745558c650cea29bc192979a92bb27dcc9e898315061ca4202833314de0cfc4ae466f8d2e19bc39484050d793f5e1998a8288f711ec18f4fcd8cc619f4c3e406ba95a01aa7b0c6950ce63d7e225865e99db21acce84ce7888a13a49294b2d8cd6499c196953e90a3171437047b591ce2494195888e880b12b4ba9867729763f342878fe303d6263c202867518ca0c945018a7b19ce2abc5968f61157d10167f184b52ea607ac33b84ad159a52ec4c78fcd0e3e141424d98cd15b2280c2228af315c619942e085210cfa1b2c2028a7b1fbe09f4193987b10a23d7cac590d6880b139c36583332ea22abc1e6930d1392617c526827b080907ae7f18fcd0a0a19dca5d84b5095a126c81f98cd03d626244c3899123ae262a0f5cfcd0a0a40fcc66867729761ed47f186cb096a12b46768a05159e2b9456d86870a420554c61844509ce220443f99eb0efa20d49378a7d149e0cccc2f975113962ac40f5930c99db3f34282903f319a3f8c365871f0a2619dca5d9753096a12b424d867d207a33b41798fd720ce27fc5648ad50cce0b7c942827b088a139c99450678cfa55344e2815513f6139c4fe4ced99da0b64aa64ced8d962b2456a8a7731860cccc2f88812ea247f41378aab069a0f34676503d9fc619f481f8fcd0e3e5d4c25a849b0afe3f5c81e887f103257e44ff98af0cce1aac115958b068647f27ebca491fae27b282cc345315d40fe2e8867708be49ea81ecfe30cfa0d1497c4fe39f9a1c7c287867729765d4c25a84ad09362bdc4ca8ad315f64f1c3408a090cce3f8c3558865279a4524574867519ce40f27f1caf71fc6577a81ec6771f9a1c7c55a975315ee2824a5d8995096a2bec33384ad15a61a042dd849b0d56219441a980115893f8e2e8856725ea49ecc028af088ef1a1c3d484e7088a11da4cfc4f509ee267a7e6c6770dde1bac2cd8fcd02025aca41bc6cf0a4231a4ae68ab5132a2b1440a81bb0796179441b4fe194ee29f46348a809f9b19dc37783332c4a50c4a5d9753096a12b47f080411f9a29bc53a8a7714fa29cc8f68a809f9b12b425a97530cee52ecb1286ef06663f8402086eb0b6650c43678fe315f626445028ab1159e2b6c57285e3037609f41e68687088a14847e64fe3895a12d4ba986772976589437783331fc20104a188fe313f628244fb89fd23da27fa7f1c4ad096a5d4c33b94bb0dde0ccc7f08041064a50c47f18ad515d219f42f191d89fc712b425a97530cee52ecb1286ef06663f840208fe3130626244ca91ed130d3f8e25684b52ea619dca5d86ef06663f842b6827d064a0b5a7f0c6ef064a2bcc5018a7b31ee263c56c8acd04fa199c367852102aa1114340882f0f260a727edcbf705e53f5e0aa89c49f9b19b441f4fcba4ce4f148a44fc9b2be4e3a7bdc3ff07f216c2237c47108de45f27a7c0d50a653d3653a8a73285e29ba794c5c524093c368c9905b02363dda6b6c1ad2f5d35963ce8dbc8cb7192c16845339e1a196c2994b339ada359216cc2d916652a265448a4285b30b645998f2925612dbe2e78b6e99a30d5c7ae956e990b0d5c19293bd0b9e098c6128cd1190a63ba799c32914753c8e27799929af317246bc4f0f868a65b25eecbdd14e93ace7ae8e71984a503c9cb49978b8a170c4cb48458b7227345778ac314fe06f42b396f3108a6002733c3271e9d38be1a189c29a1713a42768b308183342c0608c6e9bef0d344e14dbd8d0654aa6cec34d1379198633088009b3729c42128a7a8cc31a443304d9993925b945264d95837a541431e88fa9b1f3dec97391b89b1b112cc2b4d8781a229426bdd883108935e60db85b09aef30b49d94d73869a4e826b8c7e517e535b627a84f7156d332ea15823f199535a62b48e929acb669c5694d61ae36035c7494d5b81da4a4201cc0391fb501ae01c806a9a8f00e4c2a483b807220ea0a6c039029907ce01c81f2859700e41654d1d807242ba670c0392175335e01c997a80c700e403146138072184a114c03904511ce601c873899a300e46de453d807214f20e5c0390395332e01c92f0982f00e460b4bfb80722fea65ac03932e932be01c9582995b00e46a348c78072231a653c03933e5324e01c9276992300e4d064c8b807267d2643c0393015320601c995c98ff00e4c3c406d807201b2630c03930e9315601c9872986b00e49514c2580725da2608c0392e5d300e01c96f897fb00e4b434bf780725a7a5f9c0392c35122601c8488979f00e4a8e4bc7807257f25e0c0392a8d2e9601c93ca90c700e44314b6f80724ab25a1c039256d16c601c85b08cbf00e432f4b41868e294a4cec5c50b86267259fc1bd286d2cbe1c98f30963f02d41744b198b3a16943104b1782663caa429c5f910a50d264e18349148d2c3640996d496170d2cb0943958c7e0e52580c11d1ecd2bfeb0c8ad0951329145238cbd14951bee57c8a510afe29fa345c6fb2a1e54bc3454a0f81b234e24edc35b1f95274e2f785e913a526e6335866913fd23ce3358669141d1b7e331859310e2206443988350b6e51ac36f8f0f2f96604c0118197085a23ca4d8c3cd0b6e1b242c98e2f29ae21ca49cc4ef0a5524ce15080d101b23cea410c67f0ace2084cd74915a3d6) (q (ReplayFast.packedGroup 6 0x5840e88753005600a43538e6f01ba3c144048e9d01f23a1409380cd1e12034c3ab939d00fa142c77c4809808e002c3f18ea102c264f49f98753005600a435388091da6210e4d788d33426240a404c0291cde04043f9c10f1d091f8e01482911da6041c0808dfc8ea700a4737802d1de211d478484711dfe140c3a98ee7005239bc0168ef108ea3c242388eff00563ab40cc80331df2141c4218e9d0f76302a3a9c0291cde00b477884710a53117c77f41f38c2e07ca240c02328b90ebe0719908858b081c60d8c5f2185032e16280d480b7028c00b93df2d9501661a48ade80a7014c7b1805b01964534071904901ca448cb6c80591fce33e41d7850b2db6305c8a5914308c6041489f90ed1c110ebe02c8ec88197014c0658f6280b3016407c904880b7016c8a68481075e014c7b18503090b63f406b4481875e016c8a680531ec61e9428e43af875e014c7b1805b229a1204242914308ce141c8a98511229645440958ebb2f4239aa02dc0531ec6035c02d84670a521d4c25183b922a91d4e0298f6319f203e48a88fe722a612ec3f9880909ba035496381051c120fbc89f8c11058a3b22294c0531ec6016c07c8fe722a2035c285846722960ed408284a31c121fcc1f68e732da5120602980d71ec5014e02d848100a639cc3f14053890203e48a8914b019e14a4b41957d2d5a382402996b88a53120407c915118764534294914b076a037c3a94529a2960ed406f8fe708ce11c48a181051c1239cc02b83ed00ee1d443f3948f086644fc2949154987703e47f38507024e454a3f1c1051c1112062859153024e0ebe07c8fe680b7412402cc13b187631b4b408ec11ec6046c8a9971b22960ebc0338d9f0042395c8088cf719e612048a893b9203a04f485f8e090ec21d941f6939d0fc653f403b842f086616ec02d80590fde1794bcc50bf8342066c85f90ef057254a280ecc3b027655f4b404481827630ec63684811d83005c07f8e08890330ec7b1811b22a604ecb408c6d00ce367c808971b22960ebc0108e57277245e47c443af876a0ea41d7914d228644fc240948e987704ec80e851b203a453406b84670916450c7608fe7004a404407f8e09002e02acad48c3a9d8340748a680d70916450c1d58025090e119c8088cf90222044c75d91372db2475c06a82cb08c644fc00d8ec1094d475e89181a722a945161b39580a03b407489b8cf920d70354810d2c7058a231a80ec1210f4a454a808ccf901c6038406d914d22463d8c761c0d508ff035c16082b708c211fc32f4ec1815639aeabe8e0898770eac19a84a71ec6301623380d690873c147738ef9075e30120fec1fd1d8e460c209917c83fb07f476084111d8507f620a81fc88df11bc8bd4817987639aa3ead06b1ee1051e3ea81c3065e210c0a388169d3f0394a2c4817865e070c4219339035e021c40b860f252636ae1c28406902f0cc419781c310864ce40d780870dae4a4c203838508be304412f8f9f0a32147c381872f0d2e621a3eac1c3065e021cc4795728a7f4c5450488c12af227ec2769947285e19a4502853f13fd0f464fb93151412136c501842507a213b43ea80ed13e2205c4fd869b09fa4cf4a9080d4902f13b421285e5262a2824ca3942f32fe18bc5028803198e1c8c9f287d9106a4b644d947d5a03a4044284902087a327dc0738a030bca4c5450486d309b6170c1e684b907a213b442098c113e236aca6486310c5e200cc868d1313fe45144b989b3036e17fca3043d181ce280c07783d10faa27dc26d823314121c8c9f289f913665154c9547d5896a1b5c46093671ec227ec4fc83cf0b5253d450443d181ce280c3668a050cc627e442083cf09da136c4fb83d1141250cc50189f90bca281433185b713fe15b424687d51046211c305824d267225cc12789b30bfe53c41a981c9048e27ec04599b5083e668c500448d8a42205c39a92570a6e3a7c9f343d193ee16a4c6389fb10fa511c98789ff07a231a42b6954d091a55a269acd3512e53a7e19281b702a2075c4218972984727e44fb89ff0b6a15b42f284250cee101461189fb1d3e2824c8f84f125da64ea74fc42507961b6438f98d71d3e4ccc4fe8973064a111427288251402475c9c289f106725102611c9ff290a0dc461151d9884a27e28ebc333140d189e2fc93b11f82189a8e4c43f2c8946e65e483112de943362748aa684430884866513d864603f4af150db8e5a2f1285dcc490a0142e685c872d087242340829218a1731cb421c99408e8f06e43a34f7d8bfe1c526ddcf7d1b763e02353cead054e39ba23cc4fd0a350ab615686a708f142be0688dbc8fff036473c436389d20d8a3c1d4db079e1ffc3c150938082146a839c4fd0735419e364922683d31714428975d03d1379e01493fe9ba7379c6e981131c512fbe22584ad0ce62fbc3aac75501a92fbe2568bef08961684339938d08ca03541dd92d30716446c15f97b6a07f519492e925ea07b10743ec99889fc702d4543c2e727352a0e2dc9800907f17ac29183cf0d9e17140dd8be3269e20fc43584bd150d25769ea96272da119be33a99ed13150d0ec9e89830cde25745589753155e0d0cc2f8c6523922aac6ce95c686875d4c55789f70cde2574558993d130629bcc578343137a562c541856715592a0e5538aa52b163b8c55642d784fa0c9c2b682d692bb) (ReplayFast.packedGroup 6 0x3474c3042618daa55f41628261288a0db2400d56f064a200445ec1bf04c65d1cabe939490030c94400957d28aa20e6aa2810c900326640399a672ade613c27c84e310024354c78868707d62202400c5ef2ade613c2e784f909c60ca46c589bb21aa0f2c04998f117da220466387d91dbe06dc20f850d072638b453c85f500710fae53f8ab3139a0f2c04983ea8b7f027c661414383825d1c2fc957d02850fae76d87db17da0facc8841438b9e098cc778143041112362848ede88bb185c60d4073891a020c4fe86d5140e55bc0398a090bee13eccbb8725265e1a7434c91c9190a3342100cfc9186901ce4fc848d010627f450386c913e255bc192834509ee613c6c585c310023d6421083cb09ee17bc37a86030daa22fc46087d10fb216fc622841b083a26cc1c6808b184a098cba385f91ce20f6422e807331de0d6c1f9814321ca0ae416483710e86142c2818200900327e4503956f010627f4246984f1b160f2c2e184f713e20d1436a86c910022814a9788810b7e26cc612826320f116fe3c283cb13e20d1437a8213037a024c2df991106ba6034a6d89ff17da2804126970690030d142e7872d2bc23d7450089b30a466674723448d93f2020c4fe8a0313e2281c24699210bc616dc460956f064a0d1427b933111024f3440089f730665df42ed80871f9227fc1b8820f0cd2509a400c8350fb21f440e883cb084a2f6c622980105c210741d681a5012602444d982570f161e341f987bd06e20d941bc88691a3659cc89a8a04891b27e404189fd140613ec24687232efe2304bf68a071002655c04189fd0d365b9c27d876ba67a5dfc3b54801940a13ec36489f113f601042798801103e358c9c095970792362c2128839104a06f450089b30d3246ca40fcc290736362c5b283bd084a460c91686a924411d7634c875c90030e341c98a010f671a64ad0875da36667741ab448daefe61a4a5189f913f60e8c40f8a0087a364d435e408393f2281c04189fb091a2824abc848d1412281c04189fb14060f442db869b13e213f4a23933d13fe148494689b30eb35f8c06a448d940e020c4fd84ed079e27c407686c92ade0c941a293150bde544499889f72e82132c440887d010e511c36d86dd0c761ecc9e689ff107a26ccade848d036e616c50196732ae6050cbc8408389ca0f3c22289f1117a22fcab781d1064a03b4b0b8803100e1e143ec875d0106280c29f89f730c626cc0de83410be6024c3c1875929a253ec79840838c060f44ab7844513e216dc36489f901da13a41e785e52c2e200c400873710ea220cca48a0901061b6ca7a8a050d0250cc4ff852105fe6272041c8c12c1252bc33189ff0106281252ac46701ae523c6c749ef87aa610ca5446498922192422599012909210e07080b125a920de09681271ef120267f481271ec91fce8588ab483f7592452a81fa8fc75d4433a838a8ea7112c33b86d10d363d2c001948530ae124c06a82cb2b424b4a2ebcadb15be31a456a458d95ca27fc16f8a488a53068c0d3860a881b1034632840d080a19dc19992792ea25bc43298528881b19dc202948506e213f427195f108961b443a99469283a5ccc2eb838922ea142428683250fc62024c9e810b31ca56ac20495950eae0f2406a87f30cf61a7c5a5858d0afe10346348a48881b15fc9e78a67081a27bc66a8a6a8b1b4f1c37b8f0f11021634c868bcc901357c427e87530fc651a42718677080a52141b8838909fa3f823f9c35b0cbe58dcbd6809f13591d5e3519a3b19251d4e27e95f10eae1d4c3f1c67723e629ecc9e8af715b2280ccf4898e8eaf1ca45e247538cee1014a42837109fa138caf887530eae1f8c3f984e3318e21f493498bb13fa308ca1183250ce91fce3a98677080a52141b88c690cde0c94c9e92e313111f8e27195f109fa19dc202948506e21d5cc638881106a1f643f1993d12f51f8e2dd8a7114de2f6cced9801071a26ec2b395e514f11d5e5408adf158a2ad4c9e8995084a17941e685b901da138c504883704fa0c9c5748be328621424629475395f629f43ab8b0516220f3c3a9475795b60f343a9c5e3068a03b4c9e9511330e132c440863b321a2642376d0771c06401a353ceeb00a514a60658202896f01ac0e5809a874f0cf453d437586665bc2101c44b27b50656257804082e366f43704141879a16a2069c64320e9017602e8ed30202017476981071d0a00a4737810f1d3901760b88e9d020a017203dd41500a501760b88e9d005a3bc40158ead005239bc0058047006636c400b80f91d0a3c1402e80cd01a63b9c1d3836507de0dd43dc87bd0e621d340a0807b2b123a82069c0291cde05c474e80f91d0a03340698ecb005a3bc4023820308be3bfc23884b682e305c475081951b62392c00b93f30a62011c005816103a200a473780db005a3bc40158ead006614a4773845f1e163bfc0cd84712ed914a60168ef10406005c0198365181e1eec39e86a72e4105c60b88195805239bc07f87f282e314a4773802b1d5a065400c80291cde036c0168ef10066392c101845f02e23bfa294c02b1d5a06540148e6f01b600b47788033074e14a46d88e4b03c24c74353c3ef1e0914a609d80291d71080e1d383ab0a523b9a069c8c10ea600ac01486a70016011c3f18ea127e6058406982031da61bb442140d39b62011c00587e31d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c0918c2f201a03ec21d805b1c711046013802d11fa01d42a785911dda144c61e908a80eb23f4213813111fa13cc013802d05fe23f4392872308e610447778427094a379c289811b00e912964a7856712a111ce016802b004e1364753854d1dd1109e016802b004e00a471b8427083210447324427805a009c0148fa1082a398a17fc2ff09aa240a17fc2ff11fa00b4013802909ca205c49584eb079e00b401380292602111443e930f0996279409185132dd90bfe25288fd005a00ac013802905fe25bc4ac969b270211cc07985a30a2612d425684f711e230bc4b58953102e055c08b88e11dda5cf41c9896485ff1354484802d11fa009c21d95972d3603cc239851311ce0bfc4359251005a009c014861112762554279860d102e30bc1f6811701fe36ba17fd69b01e611cc47384b50a26126cacb88fd005a0074013802905fe217c43e8611111224ec4aa896d0d0213cc30686630d5e474440b8c2f0846109c06e99508c230d14cac42ffad3603cc473959711fa0bfc49d85c32b82233217fd69b01e611cc47393810792039c0168027087608dc1a282ff03aa2312239d9552d350bfe980887f0d0e009c0168029102e17bc364851311ce30bc1a287ab022e1b6c36e8c011dda495c23982fe8c1b009c0168029102e3bd49058c3d08e2665c90945bf8bc6002cc618a1910fa24b439a88c324ce5b8c002889311d60c9404381c3080e0e24ab945918056009c2a68eab082644322a7c02d004e486c7838413245913660168027241a106477b44a58e521cac38f8405005a00a428c8491094a08dc4a484f312a9129601680290922240c26c84a511f91366013802d0012002c00680291286484c40b84711dda048c07c900c894b0114016802b003a009c01480470876484c40b80df08e23bb4884920b084a041c33a921b0c0e066c8a0805b04ee09d471c84a5010e052a26ac4ad1bcd125e016802b0bea5cf2246c02d004e00a473d445181e65a6a21dcb67340d107627b84ed16f50fae33e95f50aad0e8ebe890c70236043c7f8436d90321ac20f4c15103d105c6308827480e75d640398170867727ec52282df159d061e27d81430daa5dfc0c394a330d20e8c1e88ac315a205141b6804115ea1dfccbb932f0c86194434e8fdb27da0cea1b6c36d0a350f4627d84d509a6168c32895dc86db035c07e8d8e867713cc8be4257a2fe464c23a8f76830f13ecbbf938107920f6c27d969b01ce565c22687230286281c53f992715f22acc333818714a24fb412b8aef122a0e340a284ad3031095e13e95a10672153c182418794fe1b3c56189252fc662544e68845253a2c4c33c8ae68287050c27d818727221a6c3b59956830f08040488a0704fa095c559818715ea26bc0a197ed09f65dfc36790d500822b0c279833b15f21c8c34883d086770f2c21280410cce1a044128aef2b421d741c6839b17b60ef43eb80d71aea4884a538fae830f26bc19d8143812226bcab7832507d6699c19c835d06b606fc1b68af50bf25d1c131957d1586050c122978502d6061c27c8aef1a8643521b6c09134ce178c1f5835b06ba0ce412b89af2ade2b0c27b8ab3084a0db486a99e111021f645ed838d248e05121b6c3390daa114427c97851a125e2c0ae8ae70d6e19cc57c4257812226bcab78325309e095c1b683ea86cb17c4cf0420194fe02460489a6500e60ca41008a7b135e0ceeab783252fda13ec3929977028638fc9974201812269944d7956f064a180c10082571b1508060398329040229c212bc25703825fb2100c42507960244d328073065219ac4d7956f064a5fb427d8013001e0cec86a804109e6080453e881f104a1ecc53c433b89f61794228869b272261a42cd872314fa0cec42492ef10321c843b58a78867707041708d1b049a5fc453b425798aa095a130c5e50796109420e4257810e52fc21d933729de537a100c723287e26ec04f935a812301cc194956f03a229c42f782011b160f2c2e184f704c229ec6cd841b137612345ed841d188a0e34048849711021f4441a98010c1a06941d682570f161e341f987bd06e20d941bc886909320cec8ff8a7c892f01cc1948a710402362c1308a7b09ee12345ed838d329264ec86a8dbf14f91236039832914e208041308a7b09ee1f6444099493276435453e84f917de4dda20dc4f70bde024c81e426194e21bd44d7826113760d7440085be84c30c94ab7826114e21bd44d7974704c617e40a1957d31de5404bc2816b06b613e4ac590d51a8629e2130c33912fa09849cb420180e60ca44d7956f064a021ca5f841b14f61174100441baade01cc19494bf07aa29c42f786f5135e0c942db939106da4354cb08881106a106c4dd942b12fa024c24685be883752fc24b986087d755bc53f83eb037e0c944928afd1f2a0984561939709ee2bd420d90d508a257ac9c884f909b22acc2d197852f5a10940c08183239e1becba78dbe883709849cb8af5158613dc2f781bf08ce63c4440887f10fa1f643ce926908362acc5ed838d028a17f4923824b1eae294220dcac3140e0f54a5f92a52d6610840a280e708361644a1b43eb80e629fc9db956f064a699c13e8925139a2b0c27b85bf09f24354c78868711023e6407383eb2afa20e21f5c925139a16fc27c84f707d638b428594be8b7f5e1400785be86db0d7436a83d50bb6) (ReplayFast.packedGroup 6 0x23f2214c8c11232243c9f9849709b22494495802d001a009c02488fd1d5e138c24c891f0a9e23e41c584288a9f52fc85d4497804e01740168497111d1366013805d005a5d14a1888c127e6223c487849782aa436486e841311f9109e33588c0843f087c45c43739f8e220203ac8fd00b6002c03a421f92ca05b44704075843e01d41b9421f805a009c7574075892e609c015802905fe136410f823d0892153c03a89411e9224f203ac027005201d4049842701a2397a2a7c02d005222cc45688ab072603447c5421f86a6229c26c98271226087c47e44d991a60bfe34e835105fd125e48c84d90672125cc13854f0056009caa08b9e8a9f0ce4013869105fe0d1c24688d6843f05b410f44d98672125c11e84d9116e53a42a784fd1159153e19c8497047a136445b8691116a22acc1388b3004e00a423380410a9e32f445780f31e31153e2b186bd0ce222c226cc339092e08f445a88ab304e22cc01680270052159c22488ad07263bbc0978fa6847b08f44508c60892f125c453834111cd125e19c86d3008a00ac0138047048208f445085ff0aaa16c2213c8d902da2532005c00b11f901d6016802b004e01d220bc02700ba00b401484168017002c02d802d004e00a402e840f025e105eca98fa8881f474c20991ca8403136c6ad416389b623b444a94dd11b100760dc92a08017016c005802d004e138c75784d5127a08dc4a484e9040224fa005c8fd0016058c207805b004e01740168eaf0e1e00740498373263e22e2207c01d12dd058e005805b004e0174022800d008e01240b1840f1292024c45d85f91eba42e497585911275103e0b1805b081e23f21b9c02700ba01140168029008e012427d956b06e6104c7d48123201d103e2fb92eb2e0200b451b802700ba103c473809327ca229a207c6d9004e017417d8913121e024c33488a710b63d7427d88d3111e1ed448482810d1a20fa10fc02700ba00b4015910b0826443a0b1c00b1256016c0b1820191fa00b401384fb1d5d058eabc816282eb009c016947f00ba00a4719811708263ea20b1c05b26a6609c013805d005a00ac014816312a224f4553894b129a198c1e584db320a21ac99a84c702463d420b1d827004e0174016802902c624b449a83931f52024c06888a910b623520b1c009001a0f74c13802700ba00b40148163127e255c1c98fa901260344457885b11b5058e2fb98270da650bca1693f9128a258c3178669100617ac6638d7912bd002e005801d80b60922005c42700b6009c02e8339005600a447e9331110221f441384d90abe153c0058961003a104c7d9910f054e238424b860d12c90076016802b0052384c42a88e1092e2592005c735279a016c19c800b0e6a17bc365802700ba00b401580292cbe63a4488895b0a424f9c2de90b3003a483c7d9910f082e0a9c92b88dd043e22ccbc7834f04010076013805d005a00ac00e80290152104c2078fa92216384c92b80dd043e05d2005c663104e1b2c02d802700ba00b4015860d0b7e1ac4907840f02c6002c895416380b6009c02e8f5d012622c2005c02d0056002c02381c702c6262cc0681d71e891ac6209854d221d16fe2df95528c1b159442a85bf882648c22c8c38b2cca38d22afc339266221fc40c85ef123e00b4015855f0cc64184c748dfa8abf00b4015896128ce63a44b244d980b65d5426c89128a9f109c48f44d98b92016c26c8045005a00ac023862919b24234114826c89b3016c7ae88a7004e1236049805c884f016c016802b004e28dc2138eaf1fe62502213d0b9084d10a625a8c2b1c69109e37a805b21b614040068049096a411c28f80f92d660e2c2d192ea85ff0a0c9f842d5889668ea100c969113501d675290fd082643fa02dc05b04022464395892480b7080402d8075084e10a4271937310fe20642828047123e159c17f82f905aa3b8c47e42d58da22304016802b00120034014990f1206234c62882d50cba1d5a17fc56726e621fc40c8881104e00ac0148947119263e4333990f12a655a447082db05aa1a8c32e9a3a840323f403a805b084e1bd410084b905fe109c02d80750852247c02d8075084e080498a805b00ea109c21484e326e622049e685490a0a00b4014890311f2112c628944708ca37ec48783710b7a51da100c4290a1a080448484f91205080648f839309c64dcc43e87351102209c2f48685336a242436c848d01e61364477943311d2080492a44d984e22302214c7290e5a246449284e326e622043ec84290ac6243c252890909f223f4481839317b6513c47c44a58a5611cea1988f88853138c9b98881104e10a44848c4912063b8c2df442989f223f49398902884f109c391892a884f016c03a8427085224ac2a4871f09f613f44b589670ace3562214c07500b6109c286850508521c2c27e891f1232159c481802d004e00a484f8b7d2a8639b42388eee88531b6439784278e4a24aa03ac8fd005a00ac03a98e9122501d603a802d0056244c208c6930abd01d602d850500ea104439789030cee00340249485081a04043f14411b04e13f44a640759232016c03a84670a0a003402482ff089a1cbc33b993d29361f8c495810126025acc93a88810d6610a41a142ff88ce140203ad8271225016e17f98271226009c01688fd0056007421380750a9e164477691092416066c208921301be)) (q (ReplayFast.packedGroup 6 0x14023ffd18b22220a9c7dc47e381ee0432308c6111571054e332856d0b6a19f4440887f279a20d440c88a52b9a14dcc8f8a232bf2417c22283b102a62f4a104c22d04111ef62778ad886870d0c55a47b581a23dda3d9c5f5087a18823d3c0ed04fa0ca43d396168f575f8c286885a8f33138c19296988f17109c314477f84de014a3b5c6670cfa634a3aec3b5077248323abc5f1331d1d1e21092512606145a3a1c3830029051e5eb83d0801300240a346278012189a390c0091f911c76004938e8de3002497946b380124e22358c00927a1165e0048596838b00240e2460f80123f02306c009194517ae0048f9e84bf002412f45bf801228aa2c8c0092f4507de00481f68abf0024307455580124b722a7c009177d13660048f4089ab0024bf6429780120a5a1c0c009070112960049894892f0024bc1445580121152246c009303d11ce004929288530024bc2442780124ec220bc0092e750f8600494c0871f00243a142ff801252aa16ac00927ed09ce0048d6e847b00244264237801249220bac00926cd058e004935e80eb0024985405d801209ca00ac00900290146004805080b73cdc83d905280935804b4440478bca0e3a022c12f1e3d00b608d8e8c805317dc2d840278bc6245a006c1510a75002e91c99f124390026004802d001a009c00588fd087223e4460802911ce24943358045120613c434385c30bde1bd4315805b02c640fa014c925008a240c2e185ef0cd60ca40144045abe24c544844027801a002401382fb124a24642db85e3084e23044d792e10052234c48186a3095a0b52013c0270ce6312425a800d005a0024023892511ce246448185b70bc6109c460802900b65194329828300570bc436140298d0e13d43154027801a002437a80450056009c023872f124a247c48c86630b6e19f42f182f9118200a413b805b00a65264afb8339048100a6473802d28ca0a0c46982df004e01740148ff502463dda006c02d080a00344739753327a01d40168405001a01249a883390012247c460888f315e2462024c1750011003633b800d00920cccb7887e3207101d6202872900e905d646988e702ae247a0b1c1bf04c617e4a03402d82ea039c004800b005a24940b184d5120608dc48484db11f210e411e8918846f00240b184d512061a1c016892501ce002c21080450056009c02480f32702565c47383c90b5e168c47e823708820d1468087db10fa024c93488a710964efc122416382c63124016892509c6002c284850302c60bfc48c85b70012178c37a88c10cd6240c343862b135e0f76079850085ff011c50f97770d89058e004802d123e138c492800b02c6246421c88fd11f217bc98a85c312125a64079814282c723040168925123e002427185e30b6e1264b4c890f135e03cc2528908805b039c004800b005a1424ba2943105fe2304447890f11ce0c9c29085c111fa09f42f78be30796589447c402d81ce0024005802d005210141ee84910a2a1ca43958903123223040b18909047b16a41e788fc82c70024343891f01ce00b4079816311ce13d40ab827d1f3208f21eec00b080a0114024851b01fa1bc497f844085ff0ccc999423d91a6491c453417582ea002c28581750016009c014821f8a1231d20bac02700523a3c004800b005a00a428884910a2a08dc91e40099256002400585150a121c8c392982702c7009c01489192a82368202dc32d111d0026495800900b60114023816304ea0bfcc13800b0056009c489891911a6229c0b68175267223f4afb80931d4505d602280490881058e1a9823c80b700240ba805b064a0cdc0b198270056009c49289131232239c46988c10a4617842138b5f114e17fca1d98ef1206093417e91271212682c48f416390b6009c453848d11f9016e004817500b626bc42d9827124a244c48c88e7114e23f429181630b6e4a344844163804e00a427d981080b700249548175001626bc02382f1004e00a402d88df11b2010489c850b0ffd016e01580291f0e43ec1539160801355e40058163001213ec07c8d608013058cabc85f7001610e40ba86d3008a0024006804707ba03dc6b88b6f10c20f8410f805a87c300ac01383530481087e3488a1e82c755e42fb800b087205d4004800d008e058c430953907a20f745b7805b03e70bc43604163aaf2002c21c8175004e00a410f81f306c214441e8934b0d3a4cbc1ab804705ee609c3698009001a0f74612891f02c635644ac8d0b2659058e33183e11296058c55343e18cc6242447c88fd0f6a1e620f9c00b0a1607ca10fc00b004e00a4b80850b1bf907ce01380291bf9016ec1381f300b625944a38953043e3c9a02dd82707c224d45538891125a016c45485c50e8d0f862e184db085211cc1f088ab127a4a84401997e87c3148c26d85c30d9a17ac2769185082e0f8446c44738d9a009c0148941129a237445980d10be6024c5e89184885310a445581b9112510a601384ed091a105e456942f116d07ce4ac8957112e24fc497899711b622bc36481b907c105d60ba800b008a0124b12844082eb635c369800b008a00240068047087217dc2e586f10e3a0f742d881f3343101d60068049208241b202dcaa701a22352005c05b001601d448c892b09b224942148473005a009c24b890911fa3abc20b842509f2483c481817508e2141c9124497a62a) (q (ReplayFast.packedGroup 6 0x16e083801700b635746838c2118fa0ee483d80210156191a02dc01707f231e46068c8318de016c1b38021007e0eb441580a3033e2f6461c96bf25a615a4117979087f31bc4317873f1a96309c0108b9301561bc400b811717f224dc1ff83f9021e2ff42b4847e8e7f02ac00b874906ce1dcc60a873f171e24dc1ff83f9021e2ff42b48c428ee70b1c23396be8e93340c60e8021075918be05580170de21d243178b93184e338408b8bf88e932e3c60a8ce10e7f045c5f2462f875a0b1c0108467291e307223fcc4318ae0eb61dc8646833702fc6a98d67020e066a1ccc75f033e040462e419f8042005c293852508fd066e647810118ba04540878d97228a30ca05fc4170192066c5e58d531b0a346400b83c101ca067c05f80ab020e323a0cfc19f033232c4c8c8cd2817f0eac01285270a461cfc05f842f0eee119c61980d92b6a0a840b98cd28337105c06485270a4a148c1d68585078218bc0cd8baf1786069c01f882b0f8a1dc41cc877308ce2e6406c95b5054205cc5d3419b8de20eb401280c9002e02ac3a486470f76066c0d08cbb323232623ddc025075a191c29380bf085e119c60a80d92b6a0a84b428cba8e9302ac1d680250192343c6c4861f28be541c65446f181c2038c6874647834e590401f462f8c5e041c641462f875a1494291810718de00fc41587c507321dcc23380d7181916161d685250a46340c6a5803f10561f141cc877308ce035c60e44178192149c08084170de206cc17883c1077a352c1508bb91aa6312c6a28017020e31e405580e3021e5a1460e82bf198910be0108471017d09ce0d782728767180c46741ab821600ba01ac023003e2f949558bde805f00bc0d588b1005e00d460c810f18e6049c2858d3283571f04639402f805e34ac1d988b4805f349c2178c73035616141da802f0e921f722c2c017116510be69380351832043c6238d2f01fe2ecc21781ab8766348c01a81ab183110be01a8c190232347c0878c47022e2fa42008cdf023602cc1da8021005e18d42c2858b0c5e005c1f687bb25aa1f9c3e687fb085e191c3b99387083e1ab440c87d68ee714942918471073106ae233847103550ece3b985250a4234dc1d983788f8300d460c810f022e311cb8d8be88ee71dcc1d98d368ee71dcc63987c300361eee01a8c19004200bc08781170232311c5f48d1f0802337c0588043034a34da3b9c7b900361d2601a8c190042149c292810501f22ecc623847f80ae03343984035806a0352166c467291d02fe2928523075602fa163c6a907722c3401f42c1807e5cc4b8841aba91e349201ac1ab1a4600d416082b7172230420d5c2c7197e0b340cd8d36806b00d46958cfb0542149c29182c7197e06640b98779106606aa166c2a10a4e148c1638cbf02e61dcc3dd80351a56149429083b106f10b1e01a8d2b1722149429082bf058e0b3467d8c111a460ec41bc87c1102206ae69b803f8a46148435481a7077215e201ec1ab04e500d601f803519f62e440cc803d197d00fe1508b910a4e148c290845f1a4600f465f81730ee61eec60795851a4900f616382cd118d00d65c88ec2805f2e440178c7301c6038406d8d2b19f6306423f802f18e6036c60c80e31a5600fc29285230a420364b16846708be34943e38d22805f03e4623803d006e00d401785270a4a04146978bb300ae035460c80df019a1d24695403d806e00f4293852305421f2c69580df01ca306467d80f9056e0afc1608c47197e05cc3b9939d172204146978bb300ae5a3c6088d228f971f2c60c8037006a00bc293852501f204146978c471766033402b87498e621d24b4788b588be348a459c105176522c607c8c468f9700fc01e8b910a4a148c06b9585258e119c69283990f961ddc4588cbf058e231a458c5270a4622be0b982a101a922b6117970e915745ac0988ebe91533b74453c8a70256049c72f48a79cee04c478a48a58ce6305c9fe48a19ffe044c08e8e748f1f61642e6854e872b178c2f28ac484bb09743c787a2844f089c06884f307260e5244dd48525a647d244bc4fd2591225634a9a329127372c6d881171bd522461a28e66911f0d041e784ed01da4a3431d862f0c6a18f4bf94079868a01e2444c519020a101a42fc4f917ae57c242ac5cf0966143c2f58624909b04142054181996a33f40e485f9069e0f5c0c08014909713a4cd94845859e4b1c168483f82aa327c59c89c501ca0b94c854839839e03bc18f44e5b1760d147e9409181221c7c39184e490375f945e44091a9ea20fc0488a7e849315942b38a9a8123024442d9431327a29f441c824926660c9453b89f1108a206c4bf484594761114366852119561e4c584897a90374a6c40d8a94907f1b642724839a87629ca272c4d514fe024453e83df09c91d663358663140913965388f4d14e6139453a44d5889612b434d84fd0eb2124a048c09109a91f3e33b86ef02021f3a26ad8d7030d0246538883909aa13ecbf184ff1522024451e44ff895a035427f409193e20b7c13d86630db20244c9f44d589e6135423384fb32ee1c94321869924d64d1453c44d5907220fc53d84f308ce0f2c21284fb09aa4e0406c884514f249141c988251f4a034451f48458d32060c688483f89f65f8a41cc5ff3415207e22284e71f0905e60bc9086902f0ad412f82408eaf2a843ab4801881a) (ReplayFast.packedGroup 6 0x37f2160c40f1dbd0a8e2f5978c851b224c0ef8052845317dc3c7407b90b62734561869d04524f5c19c84e309fa01ec55983cd14fe17dc568888f0b6606f40768445109662c43c1422989fa01ec55983cd10b608a41468b4d13b22a342dc85e71096200c40393791b290a3642d89cd156601ec57a85b9111e29fa114cb691662277454985b9111d01ee42d976f10c20cbc137807a84230cdcab78006840308a413741f5948e034456341b582ce06d20e2c5c3079a08020e0c6f3159906b6067846e83570a8480b41a9810e0712056c04f0159067e36b85d883370eac3ae4179838205e20bfc1c126490456407828c819b14f40b440bf80460f12058c2a316c502b633c83872d7a5cda055c6430cb501de8c89105246d016e02d8f831ff604948cd405b906e3fdc0998f12807f13f41d6403b895a192201ac4eb17b900961179368800f009401a8025007646d40038f87024e142c8e2403b8076016c2838024807746f41da80071f0e037c01f8ffd0042470c01d8e27002e0fb405796b50e9a1d449d787410fce10cc2558575238d016e0128035238a001c0938f86807f03e4012403b820a009201bc0ab2d49009601280071f0e41a406d803f238600dc713803b08be140c8d396a9236900ee83480071f0e147c02d971b0075016e0038e788077043c7fe4037806e41a4003810f1f0d00de07f8ffc804b001c7c3906902364712003c0d7004a001cc7e4025804a00d607c8ffc804b001c06b80e72592470c0128007238a12ec69d81051c4e4b1c01a8c11234e0fbc5544035800e47140658034804b0f7c00391c5004a46f406b91c30976119c26e880b101a4ebc3a780372d6a02c201bc03b006e128a01ac12d2339009606a8007238a34ec81080f9233a04b47fe40078f4a01dc00380251c4e02bc28591b4804b041403b400780ee02c402d8007006a035c2338024806b001c01a4025a37a0eac012801723524582003d6d9233a001c76980ad02523ff2058c1051c4d02b607c8076800f035c03b8d3b182e55f44528679218a0be4b08800680ef035c241848b235a41a401f91bd075641a407184672b4d00fe05580a5007e389a02dd6db235900feabe8ed2806b45840d391c6800f433c0d690fb238e013c11e80530032064c07c81051ffa389c59080ad2d8a1d343b69727234e118c0038f8708be25e48de40079a76116c03b4001805e06ac02d800119c6001c6a5810718f200d460e803f0202312a01fc1150f4a353a01ac10718f204040878c4a800f001c0838c78800f354c1dc81a51772148c29080e3000e340c0808c4b006a15e4352965705f22d9495581b1198a328401181dd078900d66a981a5015a005c4168833273a010c1fa8023194207d4662400781c60ee424d8bb9015a005c16d803f0c8e16144168023003e35149ce8cc517e20ef405e8051288606a462583f51941000601781ab00b600045e58bab000e00d45d78107174202c41fc40359756041c0808b9d179606945c48ba101c6043c5cc80cd08c6116c3528caf05e5001e0d5845f1785000601781ab00b602fc0038001006a117c687403588c6116c22f8b9300ed000608380010202118c22d8035172a33bc6478c5d195e038c3d180d90ec21d8c233939d275e0fd42508cb10d4a0bd201ac45b08c600d45c68076806b0ee422d84630a4614840d2803501c62e2c65780d908ce08442bc9731094101de65780d4806b069405683b908b6118c00b8035171632bc06c8467094e00940118c7d18ce14b42444035834a02b41dc8017019a1a94ad687a30ec64ebcac78481094633242338c768003126c1e0810719b6346463783b9034a1bc40008051017a2f944d087650335000663780ad034a126c37883b9002e0f042918521009605fc2bb860303361d843b1939d075e563c00080351a0e01dc1ef8936833731bc24d86f10f4505fe4198043004a008c6838cbb01aa05fc96940cd8772148c290857910261fdc60284a8800f0b1c0838101000e31ac61f810f1825001e00b80ad000e33c41dc81a5019a008406f8733033e30e408d8c5a819b303460481151859001e0038509186d001e05680170a4e149401080df0336015c08780cd191e001c1dc81a50e79066e06f83c11872317408b81a517aa10bc05e942b189e266c02840bf805e06ac02d819b05820b1c24d8107002e31ac0568c0d004202fa160c02f01560b1c07282c118660e6409e43ad8d364cf2163c3ad0202117c613810f18ad066e163819b075b041c22f8c828337066c00b83c101ca04040838c39191e31ac01f80ad105a0eb49ce801f2b262f640ee80bd18c606a402842cd804a0eac42142c78336040422f82c701c202ac09e87610ec64e743e48417007e31741fa874b059a32c220bcc5707ea1d2c65482cd83a2589a163c0e10156005c6748cef075a009416382cd19c9066e0cd8cb719a602b40838c6707f2117c66643f981c200fc3b4813c83370b6c87380170046041c22f819b18d602b405f419b8156066a165c2cb01a9066e07085270a4604f43af8771115d02fe6478c8301ca0eb202dc05b0a1e117c6ab405b882e02fc0cd805b175e2f0c5dc8bbd01ca00fc35483b910261fdc16684a880b7041c1fc805b08fe142408082c118de345c08a8c4288ff146c6ab91451ad50fe602d8d4b1aba0d9cac08d81020e320c080811518ad)))) (q (q (ReplayFast.packedGroup 6 0x198c2db99d110e621c441a88193026383c4f9960b0812102c1c4842104561822038c7230e4a4d8c17992430bbe5684bf1871f00e24bf4a0a86cd13922bac55f898f1406148c1e781b90b8a201493340718e460bcc39297e3165239f4b588ad913922afc276821880635a4c08b8b0080071c2c1a8803100e2000c06a872305e60e8a001c3510e4a1c8c80b800306a201c401883530e16146406a942b06c101c61a9954500e102de7ee911f024e3d4a038c5130a2a00c41a983510e0a1c2c392871f0e4601c40fe80b7040b09bc1798205282a582c3a784db2d364bf205bc13f06a60d44246832f01aa1ac40b2958d02e20e8405b41fd80e204fc289851500620d4c1a887050e161c9438f872303fa123419793ed01aa1ac40b2958d02e20e8421d939e83fb00c438581fd2d360d44391929a83fb01c4018835306a21c2c392871f0e460acca0a960b09b6405c06a900903fa1d76093812b1cd10ace159835101a90ace392835304de01c401883510e3e1c8c3ae82b280e3144c28a80310e0a0414038476184de081497e81c109d215a67f88ec702463dca038d5ab080e01c43698175182100c607c803083fb1c8c38f93ed007e1d6474885e7273e136cbbc89b10372261a05bc2f307ea07f44fc8ab7154a2b0c56086672ef100c639283530ec203cc369870b06a2035413787230e0a0c5c2b48de925fa00fc0e084e9006209bc6f48eeb05e65d3480b8e9103463f6400180b7049e3bf40498f6f111612749dc8e988ad315a446385188ec30c5c079835306a20024382870b0da6231c38f87230a3215a406a875f85e63a3cba6929b0ebb4fb426d939e8e9f5fbc7f7474b9fde54948c64749a62229323a3c6032b191cf61a68b408cab19544e743278ada178c333914902aa20543a38b38861306ec13e832707ca0c245a387af0796179439e460581262a2a1f2c27d229206ec19398b683df1df49e6852103760c9c9319519280607bc30283e532191cfe79f888126e51cf6193802f32191cce1ed80148e131c942fb84fb028e4e04b4d871909660c4426e83568de7499c4c546f18646040c18d46eda942021c1cf465b8b8e496a327c0a72aad191e6c38ad0843b503c05e8c7f0139086610e8eab04323ada0e7c1cf002907de2d781cf039a07da287c50f1d25032606495ec8c5f193c37645d9a20e24422c2c3b106f515e62f597968a8f1294608453d889632b212ac44b17820352129c67d0cce16ec2b3881f2f96604cc8f86ab04aa094c543452d8d2648ba292c30d10c51376392860f31d913469b081012ea112ae4f5809316a512a627684ef158912864538133026a04b47284489826a04cc734448386b64dc41ae44818c920b6223fd751071511be73f81311e3910be4cf89a887f347740988eda858b012c6b6420d837e08342cc82c482cb04140b243f5a53607f455c419f9fb213b494d418f81f60c820b2c18f096a070cafd8207033e301c19080f902ca14620cfc1650a32070c0c79831033d05960c7816507ea145436243f5840e57ec0e18165180e067e07c832082cb063c36b816530623d8410395fb25a2063c0b282072bf6067c06b8c96833f063c3528c1b2f6e0fdc0e1816530620c8462f95c531421344afd819f1bc20fd418d80e70672108410685b306be63bc85383f9085e11bc1e684db15fa2b442d48af488df2ad45568aaf14ba2aaa217cad915be2b5452e8ad687f30b6490b90a12466453c166918c82cb063c35283f50386306cafd82070606301c18d83212db20fe421796e5057205942b497b70026369c2a383f7167a03cc16c87bf1bd236840d283b908de4e8c7d280db211511be19a83c11e750fe660381c306365b649bb419983460664875439995ee67dc3de42cb8732433458a418f87ea070cc50819f0e5e014c86282072bf64b441fc865306420c6c328864318361b5c07c82cb21ae539435081d101e6621c16c82132152063c8c942cb81f2490485582cb02363f121fcd0c507ea081c0a881c33142067cafd83f90e5e4654920846f06425f0c813828327da163494d84bb10f111be92080f901e663f416c43f9983657ec103962303866284afd90d687eb070c1fa8653064203e41fc4417a1ae2b3455f8ad9197a2baa1fcc3f530ba070c32983210d36036434c869126766284afd846e87eb070cc5084172bf6081c60d985d2676574c2ad819f1bc20fd41fc832101f20354237d45508b7435c6d0443ba5363f6426d843a885f0c0c178441798361c8c38943f982a20c5c603962301aa5f0c389933b021a144c358810d2a8a14541fc440f901245721fcc72321ae2174730961515121c243ac81ab0b1a3f64b3a8a0c87eb6224a5a43dd8b9a57ca014c6d300510f1655384f3160d0ebe4558f66873313d455342f58b9e083a154c2f5055206cc25a86730e5a5ddc35e42a987320bd41d784b50e5a436c50f94f5208218a4c769a190ca61a5c28580d909a203e4083832105b243cc15490bc87330bd41d784b50ce61cb485c80b90d7a18a4069843d07325eac1c543af85ea12d433999070e5a42e486d851f0a3610fc21e82d50732014435e92ab29ea4104d0c80d3071600441d785f92d8209121d7c0d931da02641d7810109ae14021e0c0e327490ebeb1d96cf021a0f741d6d56f1aaa0d6476643998ce61724b3e805085eb1cb4a1e42c78622) (q (ReplayFast.packedGroup 6 0xcf433180ed01065232128c5c30b6e16f41288acc88131c8c001804700e60abc1eb833d0d06198c36480d105a610246d989fd012f0a0419e8096881301cc3918003008e0abc1eb833d01a20b4c4fb8073067a034416982810cc6000c38f85c3099227f4b4d80e7028652321ebc3d714ea36cc27f80d914de29c4539809109e603441ab8ba91f250f5e1598a7309d2034406a82f313e20b7c7b942b381aa00fa157c0730d061b24001872509c61c0c27e870709f60acc53a8a7114e60344a17844514de086453c89f105be09ec1eb97e1055d0f5e4f8879b1a7e0f4ea198a76856713ec27e8073008e0cf415981f513fa0b4e0ea879b1b790ace140833d09fa01cc34186630d9203b41248097888a21bc04b424980e6198c001871f324a16dc86a948c812f212c22298ca80e7011c00187250e3e1c8c5278af914fa01cc27d809680e71c8c0018a7d0e3e2be40238a4f0e4a2bcc3698ac104922ac4212833d00e62b6cb4d938109fe03642cd8acf09e603447c98faf19961454499810102863972124c7230e3e2be40018a7d008e293c3928db3012f2b6c039c28115e616dc19e80ed0eb25244502404780e6000c3928723008e2bccc938a7b159a198c340809715b203b42748249139217fc1aa8abf2b160f3c20b8aeb2c2e13649034249812e2b641b1827d1405025e27d8db32fc62abc4e48a030b86626a023c69d00061c7c39186d3012e16dc02384fb2efe5a6c22693811b665f8c07385a300de050c92184a50672197c3ac867933a221cc43588352506092453e8a7114de346c53b4249a91a55d413e89b2808f01cc04b87230e3e000c2db82b30492011c53a989b13f9011e2f385b70d920a8436982d314e629c434084e9088a50bc1e7804714de17ec4f8943314ee15b4baf811506f625ec4248871036e176c043860b000a16c4126832518bd0dee29081150e890b4e2db989b05a5092656d824914f90ace2db86c905662b6c56789cb14fa2b0427485ff06aa562c2f283cf15da212c2918803107a06dc90442b385420accac58046856726fc4dd89c113860f3c4258737056626ca023c04714f22b2c55e8ad7079e212c39b8a01056721d4b7140478cc616dc2f08567008e29d44838905158e2ae4c7c94750726208c977849d122a1cd442485292dc65f2c58f8608808f159c6db82b3120223fc55b90d5008d0ace29185b7197a1114538912113f1025e039871f0e462be404b89cd2fc613ecac58aef0ace2bfa04bc71f00e62b44001872315f21a0453f8a07030e09f4333836315b901ce00187250e3e1c8c27e97e3012e12b46c6838d056601cc4e68a07030e09f456e95050f5e1f647988ac280e713f42568d8d071a01cc4e589b304fa5b8c194887310d6209c94187ed138e568419c830501ce03b444b89c280e716dc1a08b61140a198c03982790a7a19e44ff837b13ee2c4c4fc437b9b6627f4169c88f13f10ace391871f0e4a000c04b84fd2fc6649c4e48a033136170c2de8251955e511c5714249911e2b0204bc4fd2fc626ec53e8a7b14fe27c41598251049213f42568d8d071a198c2f385b708ce29e4cab867f0ace1fb448a8a75104620a4977882705ce1cd49bf884910ca64147988609012e1aaa124c03f09fa0922159c4fd095a36341c6803f2fc626ec53d85b714fa208453c8249ab420b24bfa4219997a50cc1244071afca38b2024d4a1010e101c1eb83d30a8d00862db80488007000c01082db174631ec03841ad9cb2360a038c00305a65482001c0710042000c392871f0e4603540d68219253614cc28484fd135a32e4abe93ed09b64e7c0869433080e0c942c68371291e3cf4a4590d6843313ec43641ad835a1c8c38f872500060084271850909fa13ec073901727da3f6494d83cf0676585c39b8875043228143358005065a5de44c88009273d086694d833b27da50bc9cf80ef01fe0404b1082b3002906b606a80710042000c392871f0e464d0c80b803f00821464b8d95a10ebe50cc22d407181aa000c28680210e4603e44368071033e01162cf88a9008a3a02010c0210a1a06b4a9080fd2f4d06b606a80210e460bcc001850d0a261c9407c930510da01c40d685a50e020c8c32e849324be1d820d6c86d260a1c6cc45869b03861d82038d3052a8900860388021043206b4ba680d505a70404bd34219804201c400184fd04323a24826812f01ae3caa10cc4fd01ae00c20d6c02100e2000c0c6cfff11423fac0888ebe804301c40018021031a13f406b945503f90636001818d2a423d3a0c6d4550043008499d8101043100de0d6917b1ee611b47b5402180e21414a7882192886035c7b78ba300960134284957d288a15bc0e480030bfe019cbd687250da6063483992b506ce50346fa91f1087629340109055257e37641bd904e804347c41698ed10812069401b8021023203449cd9166806f3dc46dc80371ed106365d186b129160632358c1012c4110ee6e682d31da2181c204d16d02323dd2169cf5302324462159c37f080d0866a788071000654cc06c81fd9e223facbe7904c80e31c8c001807109fa0bcc141869d2cae035c16940718e460bccbd3832f0e460bcca9097a7064a039c00196572686040ca2187230e4a4d8c17992430bbe168c2ca95a12fc61c7c03881fd1cfa086409a81211d0d086675b811d208907f697e8bbb282a) (ReplayFast.packedGroup 6 0x521408381010216197c1b8840d04f25544991829d0cb200040ec8dd282a71ca400180c1019a64f412285d104a6054c5028adb33d226420a9c0c10e52000cc9e82450ba2094c2f185b30d9e0674066815313ee27fc4b989fd068a14840dd83cd24b2155a0a9c72900060304c9e82450dd2174412980cd0cee09dc446888b131219bc0a9815684ef62bc16b960284a72bec504899505ae2ba2122c19d249e0914001993d132a06ec504827d0e522bec33380cd15be0c9433b84050d9e00d439586d129f21eb43d8873708da2b4c351844b290a041c0808c11081a554499192c10cb224dc2c44245a49e0c94c9e80cd01821ca412241d389d61cfa0cec1d30182000cc9e897b13e21ca453e8a81019a29d427798c711024f348a4819d14ed074e060993d019a1ca4ba8832503a609161a292e313fa2b6cc57898883a71b3c00180c1327a03343948afb1412265456f81bb01da0f945749447019a000c56f8ad3088a1ca457d8681018264f44ca85bb072a2b141e7837b15d206761c49448819b000c066819d09a20d0a0cec4f9319903360ce98cd09f21414284850d04a60a5cc9e84b9018200d439580030e521b64a4780cd03a6190c328867b0d422d2c13b824521ae425c90692232452137c06b83ab01c6202c7d893af05d50916c9e8297169609dc2dc85d12f52012c98d82c3048a135c1c1838e848b0f242d785a328120b8c122824d004d0b0e1ae809d01ae07ea0e9d48f06e216e414b993d0da219dc226865f04f216fc073838f02020e0c7f082c30bc609dc0e942c395f62824184899483a7178c1a28757330e074c4409247106a435c30440cd806a1b441428c11319a13e4284850d04a60f7c14b993d018200d439580030e5219ec3508b4b01ae0334b5983c904ee28b404582e31bae0ce416142e395f62b4c578882515890b0e3ed8ac113f229c4c57898484ef366c2128ac513f213944c240cd801e004cc9e86d1099e040433a924f08fe435c2ca804d009e2d94066827701365e2c42787d30585094e27198cc833b10148b841578cfa4be4c51834514e103063958a030e5664f44c780c114f6000c57b834531764de44429959157d0306395800315ee1ca4579867d006a0a84c9e8333052e31944c78d9915b22b8cc5e81b90a4217044408cb3157d00d639580030e524f1c01a825302ae03045798acd05f6280c1cc834b106203446b2887e818300d4632872905e6055c1298035000643e49e382e310fe067440c890b15ca24342c689ff15921024356857505d22064357849f0d5a1b2c2738445194a345c286850901810b8e0018729278e055c87c834b25f106760ab8253006a000c39493c721f20a5c43f88190fd6220441a93cd10fa16d4365833f0cca15b4ae697630a6e288cc8f905f13fa27ec0ce80b505c60b6422291ed01a2325423e433f940a2b3c56d84451a7d0ba614b8ad482af000c39493c70e5629342f18253148a293c01a86cb21f227b40ab8a49052e291c3d48445022a21fa129c03504a60ba46328a4885d3094c0018729278e1cac5268a4f13da00ec52382e909de631a174c56d0b6a199c44093cd0a6a101433b948685632264ae386b72ec20b947f1425380061ca49e3834b02ae00ec01a872b0666101433b844b290a5d44927825506e2062c2d9849129ee138c20690d71062039c440887f10fa4f3441a879d10324c3c1298af3321e280a129d0f9278e175cd0a84cb0c6218fc29a82b112162b9433789ff04a62b820abcc65006b1ca400193c70e560ba433a8325067e3f7c2608157006a21fc3ca89f10cce0b7c13d8298806b4f1c0ab98c70aae4eb49808035007629ca260c9ed0e52000c39582e90cea0c9419f8fdf327a28ec5e69059278d0cfe9e38a7d149e2bcc2f1979b09b10ba60018729278e1cac1748a7d149e2b94579833f33a614842f1888110fa49a426484c109b364f44c844c1888664349ab83c90982039cb1c44c980061ca49e382e914fa1cac5798a4f33a621fc57282810d9643e450b8a0485d3000c39493c70d9643e43958fdf09924f2444c85572b8e1adcbb0888110fe068c21083b5016a126c9e695cd06e2006c33b949b290a119480a8443022a1364174815714e647b453742e991a20ba226cc0030a022222264ca770afe292224bcb9b15d90dde02b8376883b107459d84ef16a50dce001872e86170d14076830a86cb0d341b983648927581428f446d8d021114bfc884a88b70d041c980931dad0d8e333827d06c510ee01d84fb21251026332866713fd0f5e32e8285092d0b4e93f99e0856705ac79342af8bfe53bc5d842518cf200541c1927a84933d9c826811b22d500ee27c80d50075061e0e0805280e71a8c643404784fa199c9d9403f812226ea001c073008e000c38f803f14fe29443678683140e061c3338add012e0acc568403f80e6011c0018725007e28ec52682b3148a092427d8a43148e0f3c425873710ea5b8c4f64249856629144f686810b6e28ec33186c91e665b8c13e887310d6209c1248a472d36039c521948d31f20ce4ad08a4a84934cd4222884b0b1620ba01fc073008e000c39182af07ae0cf414084090876092401f80cf05a609444fe4249958e03b4124443b80e61c8c0018047055e0f5c2048281067a5a6c27f80e704910946392840904a201cc391871f0006011c15783d70502))) (q (ReplayFast.packedGroup 6 0x2dda272c0011531137e0008b5889b3000457744d780022e12268c00114d9133600089e88993000453f44c180022b0a25dc00113b111fe0008b6888db00045a643d98002279a1d6c00115f90e7e0008af486fb000454f433780022e0a181c001066d0bbe0008a0685ab000459142c58002284a15ac001135507ee00085dc83d700045b841a180022d120a6c14d0d6a1ae40d081eb03f6133439c41fb8342053435a852502b206820f5c1a1029a1ad42929343034305340008337089a0404085846d09ae0b8ca31839e829f44ec0a74159b396165c1ec8732829b000c000847f07c21cb436a86b50d721aec226949b03424d84b5982e30b3616bc2d1959b28c615040a681588343000435c86bb0e5a526c22686d50d6a218c3aa983d291e0dc423f83e102861a9407c80ff058a4c6467583830a5e0df41778bf7056a138c28482d508222aecb3383f703d602ec0d0901303f646ec8318f7f089e659a0fdc19b2746038c06f8f2c834344b489790b522523d540d0833483d7000415a841104f2050c16d81eb102e12ea0f5c1eb075a0c0c51c8a1503f628721d6c001170e2c9c5a981fb884a07ea181cb2d132907ae0008143060629e49b98881279a07ac4f84303868a3b32162c00101e20e3c16695b926ba2c6ca31830328860b141d644bb93323b32252d1af236e0fb4711447f8d7211b435d80f12276526c65382cd0706301a236c2e32275113e1db83b920dd053eb57814e888f55f411a8c1a81533b7c05491d2888314340b2441b80022b72206c00115f10a16142981c82f30a140bc4405800613f4abc9937294616542d184ad1b1a4b4c09f8517109a4b121f2c5a30b2a1b4c10080c5055d0f7638c87170b4664e21ebd1b91bb50f461e794e310e621ac9e09066875750acaa2851e87335c6cb74851e8723000c07983d086f70004d1a4211800208421bcc439329e30ac2fc86410b9a10e413283dd0c4d0dd600086fa86d7000456843638796106a0bbc5f90c1e05da0f0c36303c237fc0ed8df283c307840ef90b686c7432489281dd1c3d0d0e0779464867f09bc353433382aa19b43cb418784de061a00ec5c700390cc60d79586864f0dac00a43098e7a1952175da4915a5073ece581cf06450ba62fa82a285c7329c14285be85af34e4a2a8312859b12946534297895e080e12a820283d725ec9318a7683b31b2c92894cd105d07067178a74833b1a8c7af403180623cac744812f2099025e3668096800307ac0ce829732460004c9e98d7059a014cba98af303b2216c0ab991505ae64dca9181c123fa1a041b18a7a85af000416b41d98002076416bc59527050766000819d326e036414b800105e65d4c0f590171eee4ccc0ec810120b6043c7fa42cdaea607ac0ce8297000264f49b1826f10b650ec526901701b2507c7bb42c3a322461c1f68e1c83d719dc0ce82c303d60a5c3019923000264f4a0e86eb0dde165416b81070202035c085851f048a2dac17c816900a60b8c2328df5089e5afc2ac90d72476465490f82cd21550b8e46780bd1bf90b5e00086ef033a0b5c161870f01ae041c080831285af07ac0ce800124e21512161c19d09fa1d4a14bd4f5033907be8c98ff5097646420cec67700021bbc0838101080a146c0ce84b91001076600081072665067620281d903de2b6cc9e8297033a000416189fd15be2b544c4832715b2172cc36835d0bf21882161c2c303de64f414b81d9033a000456f8adb14ea0d144c48ad513fa62bc8698ad927b218a2161c00131a107be0ec819d1fae641ca34993d15be2b544fe8a7513122b6455498bb03de1eba14bc2c3327a0a5c21081d9033a2b7c56a89fd14ea262456c834531764a7c3d7946903de2aa2161c297084207640ce80011fae0ccc93e8339253e2b7a14ec5e31af6182214bd56708720764c9e833315522b7c4fe8ab914ea262413bc4f71121094e70e919107de45da122c04f009611020f3cddd1c2e45ca0ecc0010f9d0676000943082af09bc97e805282a718dc99a84ca80e713e41eb807281d71a1c278802681d30554931980f03cd03363db89ba81834b8c4bd40358b4e272a000c0cd018200d400187290002324419880e915f626540758c6515d103ae569868115be11143668a090ada0454424891b30be273a074c001006a3244060872901d22b3c075924b154d03ae33e8331130e23fc48089fb0bc603ac6328ac881d7199c2b6883e81d3030400080cd066200d464880030e5203a44fe8adb1312319456a9149102a494416c98c681d300d400080e901ce030439481410b520f3c0a980eb1581054e92589f681d7030401a800101d2039c0a085e30f5221fc22286870d9619dc08a83330cea5ccc55540e98cee0a0c1ba400182a60674537993d12f6033453a83cd018216e43948a7d13e2199c0018a810cfa178c36588e311ca00d427798c7110221fc9e68827106a1e5440c914914ee19d40ab8a73028203a407580010c7a09fc98689bb0f6e199c33e85670fda1544be59813323e1aac1c8819705ce5ce2000c0cd02a629d40018a8101820674537803513e21b2c2f1872914fa199c1e6993d12f613bcc63888110fe1e549e6914914ee19d40ab8a73028203ac0748445080a19f447188e5088e4ecc29387310f7214041928d81093a0de400081070a31055e1928677080a000c36886a30896) (q (ReplayFast.packedGroup 6 0x55c0f78041006e002c001931f0722070c004832f01b201ac00381f3027e55140b2822704461c540828171040e57ec02995d30ab608aca0c8e2100aa3c2a0b8cdb52e3209d40b881af041e175486b8fc5232a445c1538a88844f000c005931f00120cbc0b2815703de010428b41658a16660c0b241f38a36147c27183ab048a31d417b86db336e0cec94d942d273d01ae004815703de0104001806b0a3e09140f9406b8016000c0ab81ef008201ac98f8009044e0cbc07d820722761b02035c06b28c9089ecc194892b31088e19785950e22497c07d82af0d8d07be001818989fa1014c7e4157806e002c001931f0722055cd0d9937089213f42fd833913922afc56c80930bbe16942ca83cf09da2bac3a4852303de263c19792b3088e3aaa0abc00b0722055c0c4835105064a040b586bb159907be0dc8d2d3259067e5aa89df166e089c5b941898006055c005931f08c22b320abc19f000617eca91800b263e03640ab832f03121b040fa8186833f000c2fd952300164c7cae997f4831353d41794157afea000c2fd9523149a002ca519385263e036401b81892d5e1b040d581572b6e381ca4592cd0a160414a478007040e079c2038bad1421055e0d580f9336d01ae32586bc806f002c001931f006e0d441418222806f002c001931f006e01ac0cf851f2856055a0cfc003001600dc98f954500d6055e06c84c10c8e66942a8406b8006101423c40378016000c98f8037326e13f42028131065e03542238e92806f01041cf400b8d361a7400182470e1e0d4c00580d90a3a35a41d2400b82ae091c34e869b01b21c3c001806b0d321a441c881ef087a14441d0800b05e6067c01b41ef848e1a7434d80d906a61c3c001806b0d321a440f7961d05e6145c1df8eaf1fb2095a0f7c391048e0d4c38780030d3a1a64348869b05e6145caa283bf07ea3abc7ec81ee8003000428b415781f2055a0fac2f3149a405c3da41578722091c34e869b01b20d4c387800300d61a64329855d0082055c0fa84e9204a002c0918f091346145a2aeca4d01a2055e7e184e928ca055a230ca4d13922bac1138abe848f1184001806b0d321a6c31e85ff03924d5427d855d0486091c0b5971b0732010431486bb95d62afc7938ad88c7b1184001869d0d360364a2a80f91a7115e68b78f770232416a2aec0030d361a7406c865330b2511407e8d388a9b45bc765812f1eed1186001869d0d36194ca9884610967036478c441981e605621a3c373067d088ea93813080d7088c34d865300d60d4ca93898680d71a6c4e0869b0d3a000c1a3870f0da61c3434c8223130e12cc2e7806b16de49142ae854d1d5a442c88a8419156d15362bc8acb01263bc42a68f0a8af32cac0b68a588abb4a54c7644b38d361a4434c869d09660dac5228acb159e2b34331833b2f4912ce34d89c088eb136c56343478d3a1a6c1a380030d3a1a4434d82f3067645ba1a3c9c1068e2912230c6b528aa0c8a111c4610d3a1a64348869b148a2b2c56789c1000606e41a38781159a17dc5678a45067627ec13d8223199e0934b558ac888c3194ca98810130b1061e1b9818688b31b849f3866b13e90ffe05e8ccb07fe233a205c0750815105e2fa85c90cf2629cc9995d32fba639a1f2c5f52fba4f542ae948f01a5089e0b685ed044d0c76361814d0d790b5606a864880e701cc01d42038d2a19cc10142739f7e14341398fb51f463eea139c273246611d490842739f46531a100cfad1abe3e6a0a5c4b5000100f68128fc302463c22000c105020e03e422f8511080e144c28386bb2d36118422c84b305aa080401e953500020594a32857907ca194c38940018a2603e4a9c95352ede010423084590402035c283969b0a22052c329870d064200042ce862104dd052ecdd90172a8a1d82000c51301f254e4a9a976f0dae144428388c706421c342ce93dd1a8e405c000403d8966141c31e803d0295080636b82f31fb607ee141831c8297144420385130a0e18a40298e352c160b2ca998b57202e464a01ec4b30a2614442838273007a5cdc0a5826f163211ea0a5c6d7080e183cbe2953303f60804a598e350ca60b2c68892410296105a31ec16504be40fa16ac511080e144c283863d0c8614442038513008215e471a8d8b05a915e62fb85788c7b19ec95d8e35204a362c31e46cd85b20d748f246bb8a26001a35cc9750b151ade1f08142826317743bf402d826200b235ac1c929591ac62f293cd106a14dc30487ef02a2108412686ec82f3176c043840b080e01d40bc84728d575024a2196b28d1b0d6c65a835e844717b434682228d4f46dc8fc8e41246a4df486f42058d925382000c00104091076000841c8c8f000432344ab800212aa03dc00100f519ee0009a66828700040a140838002020a33bc00127d919d600086f88cdf00047ca466580022db232fc001276d1966000922a8cab00048704643800255ba0a2c0010289100e000840280bf000402f436f80020dba1fec00107f918f60008a848c4f0004c7545dd800250522ebc00128091746000940086e700041b945cb80022b9a2d9c0011241169e00089928b3f000455945978002248a2c5c00114a116260008a628aff00044f14551800227322a3c00113b915160008a8c8a830004598453d80022e0229ac001164914a60008b4e8a4f000455144ff8002) (ReplayFast.packedGroup 6 0x13e02781768877000c21d442b80065772183d28f060e160cc0143ff879a17c437e887d261e130c31d86370cb50eee393835a873f14fc177430d8cba1d5212ec0e104b90bc627487a684cf0ee413341f5850644f20d5c7f1096d053e178814f01da0c340d5839f15ee07d4501802503de19ac13e8339159a52342c087a6861b053c1cf82f105f60ca404142f188c206ac57b41f5829e13a40d58af703de2b320d5c1ab029e07d49718a7a83eb06aca8f814f09de12e41cf8a7b03aa09d20d5c1ab0542053c277839f03ea21f497d8735155e50cc571852127ce0c946cc8009131e05c455f41f58356053c277950f26e627245cd8aea819f033c8fa41ab949a0d2c0a784ef0dea0e7c0fa883110fa4bec39a82f1061a06ac1b9916f06b6280c9338aaf0012263a186c67311290bc60a781f50dea12e417982dd895a112c34a8673290a03549bb849507764e3444d935d05e25abca7293d32f2216542d0850d0a120d7c04e967d1ec226b41c593fb16f205d20faca4d029e13bc1cf81f5159a2abca96997e83eb29340fa814f14f6247456641f5801250cc5268689029e13bc1cf883110fa1cd40fa8445140608de39a86c91a7e1bca0fac39f1442499c4d3414f88fe2b3423c82a108fe03640a7837303e9053e2378ad90daa1a9423f847905423b8425a80d9208e523c259815907c208dcb4d835f061a218c34983f7065e041c08585bf029e3dbc1ff850902ca0b7442c823b0d5615bc55d8df121ce012c0b493a30a6255543ff42dd9ede381c5e4842b145a369416e93a30e821f8421983ed1b8637440878de287ff65041ff8dfc89672b64079846e85bb0b74501446f89661a442378ad8896711fc566847905420d6c29c8ad90d4a11fc0688493029a0364cfd8f930a1a14147b78f8f1e5e67ec7c985091f1a02cc3fa8f388927034415092da88ff2b6423c82a1007511e623c8ad9149a1a8caf584f9095a4cf442f8bef06e511e656c8acd149a11e457b8abf0bde11fc1418ca715e6124c19c855489270e7c501876b3132263a23fc4f514f6547c1cf81d5140511e634e846f800613ec6e295dc88db0d140ea4461806e29ea22dc5c524da0544335827d10ed115ea99903f0261113ea4a97b7223a523cb138a2e8893189c37f43278cfa1a1c567406fa57a01bc193401b80361762223c0f91e31101620d84c1111e13221fcc41b09821324447855087eb01d465a43ef839e54ca1eec30302190f6607080e521390f164b8834d1329073e08096e4813302e404c8011039e0a0c06a43bf84765f121d3d65b02190e9617785a702aa172a1d0c7a51a710de681281251f8508061bc8200873313d41e24383895a052a106c20d0c850df632f84c886f331041f783e71b8109669f0825886a71a842ac43518bf20de432083850c1d094603f8250868f16bcc6d434189d664ea19bc4510f320f82195c32b0e750c4e288850b2696034c0838a5485ef0d44012414789f6051a157c98d14020cb426c426b87f23e420afcfed20a102b62ea944b02be02b41c1855f002a03bcbf542098baa070c143962102ba115c1049886810b09ac04242a78abe1f8a145c5a713062624a64898a84eb020c4fe425784ae39fc0968eda84af04d40959000848f40243ae846e848b09147ea8e9702564282122ce831fa108aea998550844f2704a998a448447036473741978b6e1b2433f85670bc2199c2ab88671c020a7464e83eb10fe065c05a82e7051611a49cd41d583aa21f4194956126ea498210cc1c30baa28a49749774842f18ec31b9316842b066c10a848d15b508565028603081a066c1978373049a4ce4558819f172e21cc4e585e70b6e0cbc1268d9311f6085410b91131e0a596c5ad95fb25a1067e26d83e115b5066e3018346830f1c2427d9381028e4234288971b1d1505c61e785f11a5a65f20abc353004902c633c895c804b055c00186d3004a3acc7be82470421009600181571efa091c42d844901b2009452683a7283e3e5a012c00302ae3df442d943908924e1436980d9048e17fc9f48041030e0e64189850b02e200940cd8d0c804b02e4a0480252e3202c41088a6928f629220cdd36d024a35420b8d1e71f8a04948134157800611240ab85f730ce061c06b94552a8a0c4a0abc1570336000c9c28449043205c40cf8b5513be2dcc52683930126619cb4e82272a8a142c01b8222844f089c1df8492844f3bc484780d728aa386a10cc157033605c459b41578336055c0018449270a066c115821916922754545834123c2136c58191e7286653d4d134219833627240018449270a066c11585f30126091453c8a8f044e136c537821929ea2bca122c34101da3b7ca2a9006845711b423f83d9066e0df41e78b2f2852212a111c595152a277c59b82230682024ca47924d1db63b6476a83e7161d089e4dd8a790c0a2a2c6988a8e84472a545aa89df166e116c5b9419b8006112402083ab033607ce06b8d388337000c0f99867006e04fc11180fd0335088e001844900820eac06b8f1883e7000c22480410756061a0cdc0fb04220abc60d41878006112425980f9141d05c600184fb07b9059690a844f0336488a035d0a532c6478202ad0432266047475a4037800600dcbb781012a6d00de0ab81ef0016000c98f803729ea03541378187067e014c1799915163a034416f8f76806f))))) (q (q (q (ReplayFast.packedGroup 6 0x82c89d86c502fe18340ad819482ff11cc72a40f78072041c20480390d261a4434b86530c9a021c2ed84b50a5e034c1c2871d01ee24c412f84d502fe3dec2c840f7896a14bc38e80d3070a1a5434b80d9020219cc349926b0d2219343528389010e176c0e892d103f244ec55d8f6f01ee18340ad86c5032b16447bd850909aa08fc29940f787ee0f7c02884730142439c0b2931d2746381201cc00908120e2404385db035212d429780390ca21a5c069838528c61c7410795730d8a06bc00789ef054d00e60d48389010e00e42d08bb118e20cc460840398bb603dc22692752b2e1c8401c40f793fa00244f88409018a2824004827525c503163398389010e1a440ca80c5040e2edc0d886c2818b03dc0ca852f0d22021c06286d30712176c38e820f035e0cc40288c11086a101a07bc1950a5e1a440048389010e176c08681a90e3a083cab98331001e218c07b440b871227fa204c38913fe0024204837304ea001a204c5b5140a15b41c48409010e0c9424494770a6e0dc40a884071c761084126857d108e1cd42054489864a16d4407887108171b841774389810e176c936838902ba102a010c5e10ace0082165c66525760b2c26d8ade87b3035407f836081bb038406e83d9191a41ac79d42e98a621c94174426b84d61224780812f1f75115e1ae835b0592053a1c8c02d024204d472943819eca3fa40918ebc86a30c0c3f142db899e13ec16d433b85524d8a098c13110b6169c1d685e305de0844a9980e7173603cc26c841b0d0a13bc37b888110fa4f3498792970b960cecd09836a8677585c1e784c085b717e41ae42298abe1462111c4b506e61c7a0e2c37308ad062602e874308c9061e2e998e52c420e020bac14705b61b020a3c08300060624048929b089a13ec1c8814709a6050c06c8041030d024604180030312088c048939f0676009419c86770eb208a48fd835719ce33b41a840839fb24f1c39e873f25361cec33b87590d9217bc98a83cf273e13f4a1984390b1a639429085bd21f21bdc3158881064a088c04193cd107a17ec2568175038a52cc4b981d70a760dc462c473f8cee1d64301803b1fb2297c2f7862b0b7a170c2c6944f273d1cf69e384f71fb11cee9e385e30cee1d6439d860321f24a6c9a6852b010622049cf8009286607142c68d3514091cee9e18a1a8d6f170cce74603864a1ada0a7d8ff029d00de301803688af180c22b43138626053a1a8c351029d0fd61fa814e816302c40a74417882e053a19fc603067d0f961f2814e8e735c140a742198c06086239bc8bd029d061e0c3814e8e67406c0a7468d8d1a053a042c085029d04c63018130809f013c0a741818302053a398c853029d0ba6174814e8e5f180c4d240298052053a154c2a9029d0bd617a814e843b08740a744dd89ba053a151c2a3029d1cb658c814e8e5764a40a74729b096053a393d94f029d1c963d9814e8e4762940a7471f90aa053a38dc78b029d117622e814e8e3342e40a74717a1b6053a38ad349029d1c4e975814e8e23180c6cd470da34a053a385cf5d029d1c2690c814e8e0f42240a74703b092053a380d3f5029d1bfe41d814e8df762840a746f9adba053a379d08d029d1bbe670814e8cab180c32a46eda132053a375d079029d1ba643d814e8dcb42540a746d999ae053a368d029029d1b3e9ca814e8c27184c0a746c7af1a053a35ecfe5029d1aee805814e8c1f183c0a745eb8bd6053a34dcf9d029d1a66772814e8cff249c0a7465fb14e053a32ed8ed029d196e5fd814e8c8362040a7463d9a92053a31dda19029d161e2c3814e8c535d1c0a74625b376053a311d9ad029d188667f814e8c3f5e3c0a7461d99ea053a30dd917029d186630195de8c2f55e40a74615afba053a302cc7f029d115622a814e8c0330d40a745fbab7a053a2fccc25029d17deb07814e884f109c0a745f5ae26053a2f3cbf3029d1776aaf814e8bb3180c2ee45cfa72e053a2e6d34b029d0dce30183728b931cb40a745958c3a053a2c0c61b029d157630c814e8ab7185c0a745598c2a053a2aac5f9029d14fe2fb814e8a7317d40a745318b9e053a27ec5cd029d13d62e4814e89ab180c300426f8c0609ba131c263029d130e30f814e887310e40a7443f887e053a134c269029d0996132814e886f10dc0a7443d887a053a25bc625029d11be311814e873f18840a742938c52053a114d929006d088e19286770676020c1498a050cc60e7c9cf846f006e08a474885cd0bee27b406880250006408c7ec8093044511be33b833b052627b406884e9010628143318681064a111425c86c9278e20c41a5887f1fb2140423780e7296612ce13c80d91aed0e7ebbc86768527020c33b866b038a0024bbc939e838b19dc196899105be1ae2048c677012200dcabc8fd9067612ccca38293073d024604180912af2071419d40918106009419c867709b6024494485c3029e12dc50584d510e63f646898e90812300940488356810719dc04183292751071601283390cee0d5c27481c5012112de19d86770eb25de2259c6770b86136c98a86e5278e21acabc9335289a0cea0f0c34b03c112564e789c3137e4c544de447f850e005223cc9c30aa226f44e089b52ef10c1e076830688df13ac81b446189ee35ca0a3c003028d099e0d3826684eb050c13a41778a223302016c1330059) (ReplayFast.packedGroup 6 0x1bcc21e84dd06ad01c60ac8071135a0c0c04f87f119b902e62cd87f1023d02be29f842a808b0c94be2820c802f011405c9003002e55f40ca4017817214cc022812d0a263edc74d8139239e0ed480180af07da5ad43a887e7002e10ca05cc025008a14cc05c812d1baa144c24040179d363edc6268f93239e400c8f1872f01be0ed48818017020a065200bc017015e0fb4b5a939d1a09065e398809c82731454096c12d200e3e5c09391e4825b0de40968138832b371c0928e2882831a742e64139a67e401a04cc0992a66035209bd8531ce904d62ae821c823f503c368402d872200b472f811f1e5d01162508044826747644fb4121898210942cf40498092421207acf610ce60c32042c0d509c60ebc09a81331cb50196271824902422c5a02fc0d50a9900a60e1832f00be021429880650a7e5d2c005814705e600a400186170c4a0364cdb850b073d00a6a048028819f0354018406f81aa3dca032c0cf01ea04e433e848d00120cbc0e1806501ce05040ca806f028e578c19c819709b6100c483890513fa17c435f82e705ca22043ec8ab909ee04dc1b18c4508464ee20cbc0e70cfa002447b88f5137a2aa44fb86bf05ce0b9444087d9154a534409b8f3101660ea49dc406f865e002402f80f5091a04e40678065028206543ac853103861b5c0cb95e30672067c4de85f1103a126c1038aab2a9e01bc556419f865e070caf183390a621b5c26d84030be2207424d820715aa553c56b806f8d420f9437c818500dd065e0e1832f00be021404e848d00120bcc1af8309092a3afc0498aa509b62ae20cac759032a051c179835f061245a20cac0e70cfa070caf18339032a4aec345932b29d6170c55441958386578c19c9a13092a1afc43e8735097d019602f9465050601920a0c05f065e18a4b728140819f03d409c867d091a002419781950506519407381c32bc60ce4b72841b0b3e154427783cd310a21f4987961706d6033c260419581ea04e402f848d028e0bbc2c5827b083619f4298832f0dae19d4277952f10fe1e7440c8dbd05564a14c87864702d6126c30a84d9072e15942a885cb04c6155433c8209039606220a0c05f01fe019209cc40d091a03d40048ab115b64c5456040f581ea0eb2032c48d03860cbc04286d728ca40fc17f864b04c617e431480652812119430f84410a0a0f6207ac759032a123457d8adf320a136c435933501ea0a0ca3280e7273212342548ade80bf00dc09c805f0282626202fc03702722b7c004805f0eb200dc09c819701ce2ad426d88411589065e01b813928ca050614193c68273017c3ac85b70012178c09c819702820ce4bca925f01ce0d2c52b8a6109de136c3fe4141865e05040cbc037065e0a0cb72903f1562067cc4c80e704662b6a0a0cab1033e52c45274139832e0cbc02f875902825d6c2ab887d0e6a164c1f0813909b606820a0c141065e5b9419c9795333e5e5402f84ef0a5604e20a0c05f065e05040d983392ed65e5449c8348836705040cb832f00be1d64bad855710fa1cd4c8283e10343081c56a4141865e0f8409c405f8012167c19781c300be578c19c820b091a00dc0e280e7081a065c33385b9083605040d08c9d053a0fac17382e5085a16cc2cb939a834316e401b848d0ba2082c2f1805f065e5b940d0841b079a070c27781c501ce578c19c840d0aae21f498784cb042e050444088350fb2181c26092d9019e151a0d0c32f0386578c19c840d0aae220441a95c705c2081c0d0405f841612340cb8009036613fc29a84d103d6017c275852880bf1a2424684ff0bc600dc2e886f7110221fc10388350a7a017c5188445159e1a7c2948be105c217f410a41eb836613441058689001214d424684ff0bc613bc37b8881106a2a0c29441b3841612340cb8667028e06cc0a3820b032e083c2b6848d040e07aa107c5730ada19f433381d109de631c43f87950f3a2064357820f04f60d2cc1a932107d2128c3fc876f1e4a0a6a107c207149106ce0d98c9d06961622105c0370759065e1778a05091a04e401b832f032e0ce4bb58a09069627b20cbc759006e065c4658a2709b66414bbc86df10e6289451a87d90d3e2874276842517c253442fe89b6832f155c43e8735320a27f2056c5e3065e13bc945887d261e132c07395b7015904e600481390cc6199c16241398012065c14189f70272167a0cbc14700122aa40cb81b30ada002455582078cf2081c43495b306861d0a103c287065e02b20d9c5e309de41820cbc037032b002455a4139806e002455a952706720d0c004975b027200dc004832f1556082405641399f9a5d6c47b88f51556065c33c8aad2b661a8402e8bce819f13bc19c92010d460f3c27780e706725b94265863731e6220444187d90eb615442568f3101260e34067813882ff28c42e541799c66224c63a83ed2e1a01f20adc5eb052503de079835c81bb03746ef9056809330c48024039881212d4204803901ee19cc04386c30366518c23985ab009100e604380391c7624c41bf871c8073056c0bc837100720544192840b21020bba0adc40901ee19cc25a913b0d8503de0048409010e176c32886970d221a4c07b824d02b649d41ea8721297e03c45a1835b2e36082c96b84d482b703dc12684090d261a4434b86950c9a00e433980870bb612d4935852f01a6041c08080d90e3a)) (q (ReplayFast.packedGroup 6 0x5d601b800a82b741548b481191ee105664d98551065a25c2096ca05065a1032065c729007502f628e87a50a3d02e619381e481530a4487140a389f200b204fc6d901150136381808a80030134000803d855200a2000c04d0002041c01e82a90a16002c027872d01f211ea027c1c92dca0bcc041805f01f20c8406595e8807b141c36b80b90d6a5ba4aa296ad063e0c84118860500221c1c81c4001820e000401d800b000e00f420e84a9206900f621381930a22013491e9239007a192416a810501f20954b7281fb0576393423183ab2326480c78480e50146161201ec511009a1b5c06b80f9025a00f47248ccb2d5a0c8427a80112c7a40e2000c517096a12b4000404d8076002c108804d0a0e1444256870b13321b32026c211009a10f42f58105020e1174363404d842204fc005870b0a2e26641ae91e123b6474c1da809d1dbe02a4026844709160b0421887df273a5b2c0828e2a809b145c01d800b0a0100ee005802d09f2022c0ac804d009e142c06b81430422001c38580fd0075013e026808b005a013c28187a5013e37f2027c0bd009a0564045802d09f2002c28f80d71bfa34e4213838f009e0d7205ec04d02b2022c01684f90daa004c2df821105b607ca04fc0e702b601340ac808b017a00b427c84e30972147c1d080d7013e0ce444981791c660fb453792b90b3d056e026808b005a13e407f8df8809b022c355804d087e056c0ac821082c713042cf83630aa10566045815907c200b428384f90daa03ccb5980d70172058a0acc17501e605620bac02d011613e428f843f0d56035c04580f31bf9058e16383a0822f0aa401680bd09f2138c19380291e52045c2f787590c0618aa08bc0291e522b04331802d09c605d2045c0bd005a138c2e4808b022e2b0455286630b86058c5388175866e180c2f885e92ece26fc55e958b1485058e23689f8822f022c05e802d09f2172419385ef314621f439a811702861d6437085c314de09c44fb4117805a02f427c85c9064e628c43e8735011600a4794860301c71d64370408b898202f401684f90b920c9c28484e3001617bcc51888110fe1f643ce817501160dac2cf83cb083e0e340a280e30aa2491c33a858b215e0bba071c5390bde1f6420f838d0f0a1b2c1a680e30052169ccca81b90b960894126861a81c713241ba919f24c9022e0b1802d09c613e405e85090a0a17241938175022e038c049808f003e022cc51887d24d221fc40c879d0a1a0dac24e8198822f045c2f7836b0512104c06b8faa82c700b427c85050a1a14240d0909b02c6167a0d0c02d0126023c00f808b02ea02f427c85c9064e628c43e926910fe20643ce850d06d6127424f81998aa216cc01684f906d6002c17786030cce4dec0cc8339083219ba0ccc2ef0aaa42bc2c5987f0992575ca2b85a704c6173c1dd8dec82eb17242064163a1220fb41f38de320fa55f4a478e9482b3041c0b140bd801602f40ba861f091a26641ae8699013a3b7c0ac84aa82eb02f4246802d0016142439883ad02b32ad44cc85c301ef2a044e79759141102f615480bd01e65acc05e80f3005a13e436a80f70de602e42858df881ef03cc0ac8339005a002c28486eb049a4f1c1a78ac5139e002c4ca81b90b460f2401684f909c6024c2f994db0f0e4dfc20f838d06a60baa05ec02d04220c0c284850d017a5acc08683db2fb21baa05ec00b132a002c1d6800b01ce08442e48afb0286267433186e110d62824941800b297a2a02050d71126b25c5a04fc0d718e901ceb94871280770d7478c402d97d600b401d86a308524e44bbf80730b5e168c99184ad0cf257fc59e96232f0100b606b80a10852003c04f9709005a0d8407980bd0a36000c1ae40bd814210a4007809f2e12035c287409f8a3a000c0508429001e035c04f836101ee00b2050c1750852003c04d80bd0a3a000c28c80d72d36117cacb84512efe003c04d804d073602f4050804b26de050c9b281012afa06840d9915d234646ac0cc87f32335066611d80dd033232520d9c399154d0686599898082eb035c2148361005a03cc0d0978b02e9068606b90e506c203cc0a18e8b060607e41a3938082eb0d6c21d800a82af67bc3f2414b8cd6524a0a0d1750e3a66c203dc4e901da11143408281012e034419e95150f361fa4156406d83de2b6c01b8a7d159e009419c840d006e047c673886b000a2812005c2a900160bdc036807b01aa000c17b82f302ea66da03dc157000602749b4804b0e3501b600586170552000c0ab954505ee036407c817505e657a2005c6170006009429f806d01ae052c08380f90552002c03d835707560504091850b0c8614c41cf407b8006216c30f817505e6190c8ad400b8e56185c005807b154e11d41b5419f87da456203dc06d020a185c0a582a901f2041c06b8003004a01ec1ab817505e6187c3218313070208c4149407b8552009419c8003001614fc0a087ab0a161c4c0cf807b0835067e2eb8759032a2b6c5548a7515aa270c81589fd0d0212946dd827d2a1614842359286832b136cd0a8a6f05e227da091cf811ff2048c767406d80da0094001853f032a55f4694810d0d8e0c0a0cac0030c2e035c0368dfc823f0ca413a406d801603fc08087e30da614fc0368531015f000c1084049aada0f72016c02d0091002e05780250e0a1c3c005869d2702) (q (ReplayFast.packedGroup 6 0x56cc1c3818904be01fca814041881a0bbc33383ad0cfa178c365837306d60204440887f106a206402086ad010604c401484c904fa11a426c80d30616106c30184c110ae2a0c2a892a5016d034e27184e7005a106a020c36b075a13042788040812f65bc2604081a6021302021c2ef081a199c1b9836b00860f7ca1985cb0ada48fc0f795eb095a13841d6841d2476202c634956907624ebc17384a28087048405b84c10d3e10340f780a3075a106c20e867d32de058c8988880804f010c34a8673095e0c7420d81ef112a0eb422580b70b72020426c8685012e226c260812109d6074c01381b7049a5b6407a81630b42090a04bc16b2d62154a040c12101025abcac581628103502c0b1404383de0eb426086950ce612bc18e841b09d60f3c44a94330b960dbc2b184d90086562c64583f8808750cc2e585210b165abca31913b0d125e440a08551261a169a020c46700860eb401b804100f650cc2e5856d0ac6103426c86730d2214bca4597f50d860e6ca4792d1077a566c81884652f02101c040805c8087130417785b30b2e1bd43438097081a199cc63856d0aea15cc440887f0b961f443ec88350f2a206433c9433016e04842dc83cb17b6098417080a701a61abc24f958f00861d343e18c0f07e64bdc32781dd053d034e206856d0b960dcc17785b305ce020c83f81310e9a07442ea92f71e41025e25a86730982025c18e869309b2158c2e59433016e0484d0040978ce61a1c36584c10bca0bbc20d8445079e025c1ef94330b9619b42b1857109b21a4c36186f7329616a4819887f10fa138407381b7060249bc50b880b0992162c13c827f0eea00245cd8323064205cc32a83a52c22176415c90ac812f0484260841b079e19cc34386f508ce0bbc06f80eb027e14041858461099215441f78647012e034c0bb40eb824202dc26085b90ce61a9434385e50b66165c37b9a0101d6220426c81a50fb21a4c2968bdb04c21b0c1c68471014e10441e096b11e76142479a40df824213042f28d7d09b211dc1c691ff02c501ee03d83ac812f03647d7407b804a07bc06f80b70b72046c2c5803f0672045c001836b0c8e106c347807b09d20f3404b840d0cc2212a08dc025022e0d541fc40df822e02dc2dc8404816f167c05b8ab501be29bc08f89f704fa046c55481ef004a2a9c19c84e9032a131208dc0b7156a045e27d802c81bf02dc0ba8ab481bb3ca407140b782f2037c08b8aa70e2e037443e8735016d037608d819901ba4dcc4188aad1736290208bc117023606640bc80df01ba0aa405b886b24a2640c41880e72a66290208bc0df01ba045c2cf41998236066208bc117155106664de81790b3e260cbb289f682f3037c01e80dc816f167c3ac859f016e21444c1412d8ce61a5414b40df8b3e037c47985b70bc6037437a812d302e180c55381b3337d04b606f859f01ba1bd45558aa90cd213bc0cc8a4102f226f46ce950f1a7a21f49878735016e04b481f8673178e039c2219a150995066606f8aab155203743658689161621fc43e8735025a27dc25a8a310406111455341798b3e037c55586690b6e178c06e96e517360c94ce08aac81bf167c06e80df069636744fb8a410cd65b94a998b9b064a03cc5568aa90d0a13bc50d40df81ba037c22884e3091a167c0bc866b13ed05e62cf80b71a7904b62cf85b7025a037206fc0df330e21f439a859f01ba27dc0028207175904b601480b701c5037606e811b89c600b406fc4ef15510376537859f08da27da069c3b301a5028619280690142121474940a18c860c9403480a12dca0bcc0a380db81aa66da050c4e30c8601a406f80db00a6039c30181790c860ce41af82a101fe0374d0984ad051635340ef96111c3a390c0508e4e81bb180c034817901ae0a344ca80dd0d15037e321860302f201a406d833906be14040bc826f0c0612b434d98770c8202fa06dcd3901aa035cb6d82552bc6118c0fb40bf8ba2056415785230bda02dc05f840d075a106c2d3867d09de0f342e39306817f02dc3ac90351e52641426d8873264e00744ca40b793ee2eb42cf4069812a05e432180b72c3a65c4034847a816f0254a2a83a6812b190cb7280d50c86015cbf280ef2d82190c0e480b7063608ec02b97e50802025405f8df1047e046c8a38168812b190c0bc96e505e6051c02b97e501de084c1b98f891e1a014c7bb905b09c65b049e386b901b6147c8c38831012a126c303887f06da04b205fc643039202dc18d823f02f25b94179814700ae5f94200823b01de180c10983f52ada02fc27196c101be066453281df03b637ba0ccc167023713d425b40df932a25dc41880dd9306262497d85a6817f180c0a382f302f202fc06e903b1bb2077c4ca84ef206a0ad206ec11b2f9236e40ef93c709de262205fd05701ba386487a911f03be420a05bc6432dca0bcc0a380572fca03bc18b828708fe019405b80bf20ae092408c8f72817f190c2c381672ae205e4b7280572fca0fd407780e70c0655f405f80df278e1ae40f0828a81bf16043f840bfad82147c2568500816f0dcc2bc40578c865b94179814702f25ba4a5983bf2f8a035430195b7046202dc08286432dca051c17982131c3a3fd47c4805300ae647205bc3730a1a144c28a83f50e965544ab682cb016e3fc48c191891ee643d470c81df01be0ed405f41798c86) (ReplayFast.packedGroup 6 0xf3c989850106ca16a44d980e7039254cc4f680d108fa0e4c50085fd00ba2144071844f1371017636483250db612cc1904005804e00dc1ca87a910fa1cd444084450d0e00fc00486c924ce00144c28325079e16a40739433046e262c4bb989d0506546a021c03f0012009c01b84b905b20e5455b898713f60f3c3359267065a01744398a1b01ce18d43449067044d0106a9996e501fa4292015d02d004d009601580270b6e01044fc80250cd60ce407694928083010c01582fb0bca0f3c02081d1060600bc012833916fd01060208039807e00e44b940418056009419c80ed004e16dc0a5402b808200aa02ec05d0c6218b498484ca80bb674450d815310d5010e01382fb023d00ae17d867b007e009c56280430b6e00ac57d86631c7a21cc1c48ae90c321ac2015c03f004e2b1402185b700720e2433984b50cd6001457488730a421ac46898563139e2bc4349958b02fa00aa021c03f004e010456282fb06f626543cf8ae908b62822020c2fb004e047c971403f808600dc013803f023e010405b84db01da017427683070672009202ec9f903de3ac48c0403f816e009c02084db008600dc01f81ef14e629c438899732899010602194f500822ae402181ef158e00dc53a84f3004a0ce405b83cb25ca009c81589fd0b6e01b40719759104a21cc4e18ad70bfe4d1a021c02700ba178c0218041016e24e44fe898924ce01e44358a7524a22c2ccb08a47158e322cd098adb1f962b5202ec0b700822b7c0218995004e136c50494e310d64cd403d802709b62824a71886b266a65fc56988730fa20f342548ac5098e0f441f884ad01ce273c1b89533290a19cc9e34043808601740208adf016e009c26d8a81023e282433585b70dce21ac99a807b950203b4c608ac480bb010c02080270b6e01744fe8a7500e3570443592510c2101760138939016d010e01486d7008202dc01380431372017456f867300e20a0c0ce977915a501c6021805d15d2148401480b700822b7c0138a091372294c13d807101022b4a038c6c9088a1a3ca37997e80bb010c0138029065e1b5c02080b70b6e1b2449c89fd15aa19cc335805d05062f1cb72819d088611e46fb8ac72576658434394eb1436220443f93cd142e0a3c29d83e307ce118455c405d804e19ac3398041016e24e456a86c9148e667c13d868916165cb4440887f279a1e7450b812d096a110c5638465306a0dc4148853a808700a4338832f00860a0c5e396e5068608640ae805c808700a487b8a290baa19c41978209096a09442af818901de0432020c0b7004e180c0518117005a138c0208673096a010c5048ac5000a21cc3ec8bdb063a1a4c1754043805a010c284850d016e180c051811709c601040a684b50ce6035c013807107c201ec07f8bf5005a138c08b966d06b61e2470f83ed232d01ee1f082e313b501c601680430a1a028c05b8603022e138c02084b50ce6526ca4780d70daa009c08096b30b7e166c2d183db00e20ce469e961f0cd628044fd89f902666802021c0a3016e180c08b802d09c6010425a80d7000e041c080851f2d66503c6fe4041872a009c2db80e310e621ac3ec9251008209845ed8093071a010c9e382eb248e273a021c5b732925a645674041958a652455b4027808201ec20d860305de130402183ad004e0dacadd84c90cde09f4bc491ee8083130402183ad004e0dac05b8121079601042c784d8808301ec20d812100860eb4013836b0d0e130405b83cb08c2154417780410d2601fc2d38277099203cc1f08525306d01fe03d841b0242010c1d6802706d61a1c26080b7079611842a885fd00821a4c06985e3091a01fc26499e1110221fc3ec879d17b6562c1c6858b1eae158203dc02706d6111402183ad01a61a1c2f186cb05de0c2c264807b001202dc1e680c50506162c945887f02fe002405b83cd01590316a32952701ce0ce4169961680f7010c1d6802706d6034c17785a700860eb4013836b0616132422286870bc6010426083650aa201ec2c586750c8e09ec945887f0f3a1fac9b5847d02d6502c0a2407b86d61a5c5cd8283069e4a0415984d8804f010c1d68027014613bc20d402780f6009c26480a30836010c1d6864325c5009e0208c8b004d020e073822a804f01042c58043075a178c945888100f6169c41a93cd0b760bbc0139519323e172ca19812080f701ec051841a80ff0ce4bca866e80f70bbc020804309720204264827d01da0eb403f802709de178c03d888110fa20d493492e3064a2cfca1b95150aa2160c31b8e010c120934c308120810319cc25886951916002412a812d05ba446c44d407f8cde322c33a407b80860eb42f180412516661c2c58c8b0cdd010e0f78037022e106c02086f500f6010c062832507120dbc2e5852105de19b41b584c902360bf42c54043806e1324177827d022e106c2d383030c8616ec0dd802f098217941e780ed2cb1010602086f5006e01ec1b9840d04220bbc1c486670b960dbc2b680430b165d8c43286b10981010e02086f5006e01ec1b9821107120dbc08d40418082119c20682ef0cce0eb433e85e306e6028c20d84ef0dee21fc40c807f005204c40a398130086136203fc40d075a19f42f183730082028c20d84ef0dee21f493484ad08ce0bbc2d9859709920844337827d25c60ac4a8283250b96154433c85d5290a)))) (q (q (ReplayFast.packedGroup 6 0x5ab411d800f0369046e08d850b01aa04e208dc0d5028e0bcc0fe411583121542058c30322ad025e08d80251e46228a041d5330421013e26d8174807f050c20d4019823e034c8f040098032002200ec003015a1724177841b022a00fc01085a7009e119c22284e7003a136404185cb0a42170404b858b173615440dc81c0812f139c222926f10fe20c2041c003015a103433e82ef0cce02c439c86a102a2162c0a3827b03b21e4c14d401d800602b427385c9081a199c7a1881f110221f413d93cd261e162cc4f85cb286602dc1e6801d0106585a027c4c106d602b4206867d05de0f3ccb7888110fe1e7404b8551332a172cd0981a90266162c02784d8812f02b4206867d32de21fc3ce879511024f341b582ef0cce025c2c58675028e09ecd0e816b2f220a6414d84d903c6075c0e94097b4262e6c2e5989f09b100fe00180ad0b92103433e82ef0296132413e803f06d612b4351844b09de4b8c07683250c863e6429885510aaa098c0df95030e6e624cabe814f02a605ac2a984d8807f000c264827d0b92052c056840d0cfa199c2338445103e13643508097142e00fc2e54097800602b42e4840d0cfa21fc04b41c1898217bc1e79259017106ee5e4850d048d06ce659806c835b17bc2f48b348353000c20b412d825a136c0a541a18dfa54244e9419d8c1e1cca0cdd7d5078d06660e08174817f0a8c108400b801602fa07bc00b01ed0656005847a8313002c24a417f8016115a0bec00b06f905e600583c482ef002c346417580162b7a0b9c00b2cd90586005866482bb002c21741538016120a0a7c00b07750536005867a8297002c1ba4145801652da0a0c00b25bd016600580588267002c32c413180163472096c00b202904860058d54823f002c4cc411b80164f1a08bc00b05b1045600585d081eb002c49440f180160d7a075c00b06b1037e005835a81a7002c1ae40d180162bea062c00b0a0102be0058a80815b002c1d6409380162822040c00b132901fe0058a9c80f7002c57440798572053a038c00b130a27e42609765158901b60058ac480bf0a44bc3405d8016273a029c0fd035a4e2a005c003001500fe0018679007d013e16f868302da6872021c0290991009e20d8027205600a453a403f8cbe523c37c402b88be00aa01ec28502c100ae203802a807316642d0839e806f10dc6d5402b9c6a02da013d03508350086001803c80130a54319829e800b0fb405b40038012001401b8003004e00ac01c8adf131227f4933886b24a200fc6fb958b004100fe0018039004e001401b8adf001226244fe926710d64944cac8ab880730014add803e8057001401f95bb004e000c0048005006e009456f89fd148e667c86540258c0640d2010cad70d0a0036c518ab880130014004803e800b00fc0138005004a003401081d12b2e00e4271846c801b0034010c02b042100360218025001a00fc00280270b6e52fc21086031412013c57d989b0042273cac58af0809f010c01f8025005a52fc281804e8087009400680a315a600acb368a5306b6124a015c025001a001401f8373029a00b42848505297e00ac1bd8995008621ac94180532b8a49d2029c0e7297a2822027d3610a5e03c41664043801a00ac00280270b6e5704504402b807e0094006802d0a1252fc2718395000a009c03c846d12e50096006800500062b7c00180270b6e01c44fe400d804e16dc0028117000627f4ae08873157202bc013800313fa19ac01f85b707122b5435894f532d1001601f800314ea565c27186030056009c2db80a3022e29cc5408395337d000e01f80270b6e1b2425c8025000a0034540800314e217941e781ef13e229cc22294f500da08443408087071229dc29081150ada212443887450c1611640db824d064a3782006c025000a013c5398043004e178c01f802b0b6e511c25689f114ee126453e86730a5e52141b8800d0c72014c4bd86430665014e0028025004e16dc01f802b0bc6010c0278a73288e29dc25689f1093229f42978673290a0dc4006868514f21a2451d838509721c7402983251a7a562c4be4053810e06a4a6f9573035e003c153400d8c561bdc19286431102021c38e93cd001a537a027c043004e178c01f8025000a00ac2db86c90d0e1ea4222862b110221fc192882713e2190c043838914e229dc1e7849924de40cccc285a914fa28ec0db8a7901ce12d43398697266e1b0cac5810d0e8e08f2021c0253336001602184ef004e01743ac8373007e002402185e3000a16dc0279a1300a65a64315833f0d0a125a029c373007e002401383252dca09bc0cd815900a60d34c7d824f2eb6262a027c02700ba1d641b9803f0012010c2f180370b6e4f0c04882f30c560c94034805f06be013c06d405d800a00dc25c8695095e322c33982dd0d85010e01b803f001226540138a0924ce00dc504803f00122654002802700862bec7e5944715d1010e43993cd141200244ca86d70962511c57492631ec20dc481c4005806e00fc01386c9072a001456283cf00122654504866b065a010c4e79a2503721dec57481e924d9010e01b8005004e12e416c8ac5007e00244ca8a0915a611141e786c924ce21c443593350996039ca998a53278e08149378af115d217f42274005804e00dc25c82d9072a16dc02186870f52111443f887d0fd61cd400289f90072) (q (ReplayFast.packedGroup 6 0xc600191a11c4a3fe41bb91b0801f000c0188293002e0aa45b29657000a55f404e809b0aaa562c39895330022003c31084b70606190c78d839d016e13d440d838b02760e0c286827314b60884c1d8e25092207740ae4031a8565c6c01e80030092001200bc0030062001400b8039052650acb8d80498c3e020a01cc0030062001401c86ef1a52195a01cc003000a00c405d8197335234a41674017800600c4002803d002e00e42c08559174a0b3c65c8657045e351a01ec5090a2a5c6c2b54017800601442e48031000a55f402686e9016e0124aa2809d0ad637246f28cb900961414062801701a63dbc35186d700520a0c608803d040247c45da8df5272501260018031000a1cc4a9983030c8601247c08ff90276049cc1d4051800600c403396ad2afa515402687310062019c00281cf06a100e620088ad059d00c601c80311bb6015c02883030c865bd2028cddb1d1e00141a783d718ea011600185c9008a056201cc051007203e40dd40578006008413180d280a3142c02b4039800600c401c872d00a203f40ff40518006001407c810502460bd4bab86428073000c01c86f3000a014429880210c3e0ba409882a480a3000c09f81af00a201cc9ec4031800600c402d850b0a1a0a4a02dc03100af03e412340319d1e000cbed8e31006214142818292806300c400b8f6f00060aa400282a1008a096c3c687910f421d9c09e90a32e2e426a022cc751792039c6ed833909c6084c069802907ae03cc013801d065a4caca84808080631f5482a4017834a068c8c7400580060aa4002400980060aa2002c005001200a402b805b008a005c1ef814705e600c4ab680ce8063051c17980d50062056c03483ed1c15005e02283df0012001402b88390052005c06d814705e604fc2868089058501160018009000a015cb108045002e036c05b80750e12019428680fb0e5a0652032c003016e015c00480052c4201d43848029028e0bcc032915700d203fc0c6406580060024014800500ae588406d80b7030e059c02d8045002e138c0a382f3028204cc2e2832d22be430482583b7205e055405984330af629243f087c90aee15240c890f102da152cb4c805c80b7015c0228005001200a406d814705e645948ac8141065a04ca02bc045000a002406d814705e6015c02d4059acb6063202bc045000a002420c8057026619ac01481410b8a0164192801709c6051c26d86b710d64cd49f1863f1e2d015e02280090052001406d814705e645a48b2805700b702dc085800309fa1acca2a80fd019d011600180050012106401486d7002e036c0a382f30aaa0724032804500b645a48b28057016e13f42fb854f018a143437886210fe200c47068ebf091605248b1405787be0fb402b8e0c80cb000c00481c90aaa00a400280db028e0bcc192945b2c4220e404a865308fe1b3c12583f52fb2326c05b81e706ce1be202dc003001207242aa80050052005c06d814705e6011402d84fd0a9e0404191405b808a02dc02b805b00ca01bc06a815a80df01bc76280fd01323fbc0928f7080df04a408e8fef01fa4152032c3ed00ca414408c80d51ed90196286918680b7016c6d480651bb203f404c9299024a36e2032c11901aa36e202dc129023a373c6ec4057aada040c084818c808b000c0e496211072456c8ac83f5016e0fb4705956d2fb21b3a004c003000a036c0a382f300121cc4321830302e6455a004c005028e0bcc09080090c8602c2004c003028e0bcc00280db024245948b683b722d2005c0e8916f0a1a4134059800907be021c2198e0d0fbe4e7403e400980060bcc0a38121000a45a48b780b7011604b2002c00301b60014398802101d500160788003000a190c0048555008a18841fa822d04ca37c4a198168808b000c30180b7012e007400080a0801300141928095002e051c17980570a1a050a002c0030aaa005c06d814705e600140228239046208ec1498621096e439c286809f0a0a02dcab684f5003a079c2b7818b01ba0354438815f021e1e541f680091c2a384419a8db8808b000c179814701b6005c0028555008a015c28681090bee0b0c05b4057828e0bcc0a5404581aa0e02002c0030aaa05148ad9159000a03fc001915b01aa382ca0983ed0a1a17dc05b400580061554118957d0c42001470540178006036c0a382f3002e011402b84010dd6051406f80f102ee00a405b956d012a382c0cf915a80af011400b80db028e0bcc02b851900ca0e8a02bc14705e6041c06f80f101aa103c0148056808b051c179804500b5019625680d880b7016c7638e75024e035472d405b81aa15a40958136808b051c17980f930a1005e0a382f300de019400b957d1e9e551402280d5020e016a032c003002e036c0a382f32dd255f406a86e900ca02dc9da8e18802f0214a2280db010a051c1798003017655f4a04823526d21c2413280b703ce035429980170abe05cc1e186ff0a2d02160a382f300df0214763916b025e01ba06dc0db0006145421c800081b7000c08d843f028e0bcc09a85092886036a09ac003023610fc0a382f328866142087cf7120aa043c7f7411b800604e408d8439016e10fc0a382f301be052c694957d0136087409a80110e0e094a0a5c0d51c0d04e6001811b087a051c17985150abe037c31e80f10042183c23784f50272050e06a95e88273) (ReplayFast.packedGroup 6 0x4c35d837124c601ea011c003087203a403d4015800610e40db95ab03da1b92006c0031312499c435925102ea0aa456d867d0019002e00e8005002a5b94011898924ce21ac928800a8047000c01780090552136c05b80170b8a499c439801900ba06e40d940198006499c4359251055213bcbb289cb068226fa00bc081132213bc4b89433038e62a200ac017002a03040404015803a005400c85c5023e03da00cc00324ce21cc3be93cd0012136c05b84390aaa188412680e9003250cc03f40198cd609f4076832a802b499c4359251000a00641098015019a13bc9b94019a4ce21ac941942309de5d944dd4017803a26240ba8a75002b499c43592833175004e0018620801f000c2bf84e509be1c5c0074011800612ec2a285410e2e55dc294400faaee13fa005c175157237dccac400980060024007800500220aec15f8013087210fc005859d0b5a169431d81ab0116090410d81148017000c00780050022004c15f82bb0872002438a942b043600540058603022900560018005001e004415d8009057e004c38a942b0436109c0d88193056e0a8400a811f060644cc88090d11db607440b780a704b10056a1581f50646006400b8d828027000c0048011001e001415b82bf05760a4c37282a90e2a595c00986e9009a02dc01181f52bc60c8c19280e728da005427180179cb23f3c0294015800600743358005001e0afc320801513e6005a011c0030022002400782a905f206c437280130e46001415d82bf0e2a0c0c321800a8027000c0088009001e0aa417c81b1000a0aec15f86e50e2a0adc15086f12cb6047c10d913323be473476d910121a20edc05a816f0ef21f9c218841517ce5b6c8ee401180060024007800501ae119c25680110dca004c01880ff2afa042cbab804502fe0744398805900aa097401140318006001400780d70d4612b400880090026146424586f909c6028c149801d0cd61b9438b86e9016e170ca1a886b266a00c4073810127321bec0ba8025035a2dd431540318006003c06b80a300120044149801d0cd61ba405b943510d6494425680130a32122c0b280050d461be42718717021a00c418185f50e62177c069811f0dfa4174068403180061ba405b851909c61b9400286d7050654cc1918c1106722ed40f38a5b110e068407a88428027000c14986e5095a112c00286a301f204140839a2b0dd21bb435e903900620c843214011800610e40088515000100460018005001e109c33f843f01ae12b422586a3001200e428d848f2e9e2cf4969801100264e34386809b0c8a091430980ff23aa0c640e18d8302ce396444e40398006003c06b8509084e064c25684670012008c01c8de52afa2d4201cd191000a0a84070813d0ec61e8403b82ec8047001415090552146099c84d40198a1201aa00bcdf702e9002eaf18018801300240838003001e00e40048023002e04fc09d800501f2035c08286a3089600f4d15800b04ca5b947de86430061002e00480170016190c00c400b8006001400780090072005c09f826d0cfe035c051813b004603e401e85810d461c5c08286d7050656dc0fd8c110b220ce40058030807b000c00282110e5a01040ca4023800610f406384c3035e46440548006803f6934b724019823e034c8cc4017800604fc298802104c609a402b811f084e065c00c80031a821564286802d23ba320412b4015803a19ac2e1943510d64cd49cc817516ea53aa004c003002e003c0048039000a00f400a80492a66008c82a90a321363f5474b81a701ca1aa4094801f20e20b2432083f700a2023c04689d68047000c00b800f001200f400a80490052001436b803900963b147818e7f1df64b0c0d386a902263b6c16486411d520fdc01180511b5a02cc779805b887216542ad806280a30ee49d1404b8006003c002801f023a04440528fef203e400480c81a701ca1aa41dc82c90c820fdc9d14049800601141318057023e400483881111db5011618186431d9e3fe40889064802b000c00b8045007a003c01c8015009202f42c08559001e001406b96db08ce028c7228353190234545ff8d7f1912364405286a907ee3a7a024c003087a130c2ad80be808b000c28c84c30a35005600180ef01e60014141800900521b5c00b80390542031423386a3008a10e421f843d098616542ad842700c256d40d782d11be20c4418c80150b620da42a180a10d4e456c13391c0808b000c00780f3000a00f4062848b0d461be42438bc101de005c01c80bd0b02011402580ab0092073444f404b81fe000c188800f000a0b2400b80f3007a002401480c50916059472286a30df2119c14186d7007236940618c110e4e684c05b93d90d4e2ed40f38f4701c2129a024c00505062d72022c003000a0d3c0c0819d0336181201ed44500064da413180052a660c0cbf24017895a035c007c00f002e00e6001833a801f003c01c803d0a16087a01ec003002e00e421e8005001e00b4747826b0a2a0ae415e8701022e48f201cc003001e0a4c0dd80030526003c01c8ddb0a1a09aa01cc003000a005c00786e500720a4c15480d3005200f4286804507ad00f60018293002e001400786e50072034c0798311055200a42ee82bd067200f45b28e8f01f6114c3748117001646fa01ec5050a263a3a01cc00300f21b3a007c003002e0aa4b2b9443001d))) (q (ReplayFast.packedGroup 5 0x400a802d003a187c00980188023000c0008015005a007430f82a9005213ac2738010802f000c00a802d055200040148017003a149c272801309d6151200bc00300120aa40008029016e005401684db14e9005600180090552000401484e3002a14243988017003e02dc045801d001a136c2e18175315207544dd401f8006000400a85090e6252fca50801d0792007c011805d00da06f42f994331a4201ea011c0030002007c1548029015d007e00180150a120004a5f801d002e1cc427182a90052007c4dd98a90b7a0f4a00fc003002a000428494bf003a1cc427182a90052047c0ea40178006000400a85090e62138c154802901a2005c13e8034802f000c1548a7c802b000400d8015002d006e043800a802f000c0568009016e136c01d8174802b000c000861f09c6002400b800b002a000c000861f09c6006200bc0030002187c2718087002e00661748003016e002415480010052006426d801f0036272a00fc00300762a5a00dc0030552215c3428aec8033000c15480010052149c2668f5b09ad005e0018001010e187c2718009002b004c00180b709b6170cc54969900762742009c0030cfa000430f82a9005205f4224887f10fa49a4264800300120aa4000802902fa19f4365827d10ae61040238305097a00ec2bf400d82fa136c0cc400b800610e4aca85f68003002c108800300161b5c006800101e6005400986f32d65005600180ca800f000c00282830dae004c39680150212063a000c00d0dae002c003800102120056009851f0a3a12b406240138006016a000c00b000e00540068013002e000c38480010dae0c3c2f3802b0a3d005e00187090006000436b80170bce02f416b401780060004b3d83150c5d0056001800d0552004c9b186d7001600142cd85af0b461bcc0f885f7180610fc21e80c9084e02dcc3b8739032619fcb46865b000e0004019801b07f6094c87480e1002a0c44cff8c1f277100561418844801b000c005865d1b46000c0058293087202dc004801509b6003200ac0030026108421c81630159004e005800504220d3c0e49533003e03bc0018555000a5eb40bd80132e3622b41494013800634e421380bc8017000c005803b0e52004c07f84548027000c005803b2866000c005803b0c460dc401684e301460aa400980ad0c4e0c9c37b8881279a169c93185ca8027000c005802d09c6028c154866b038e44ac439886b279a1df49288013010202e44c24013800619ac01d802d09c6028c15480150c02177c00983270c55002e00180090552001400e866b00160c0c00684db016e0604a19912b10e64f343be80170032004e0018023049a) (q (ReplayFast.packedGroup 4 0x60c24d83e4800300140008325000e190cb72800a800f000c00480010c06001c00e82a9004e136c05b86dd0cd600341928029029a29f41e98a710bf64fac1a0400b800600240008603000e0074154802709b602dc21c832d0c8655c40408159132219f4a19898b02f213bca898881279a002c157800f0a721872007c003000200243018007003a0aa401384db016e0014320818500ea19fc27e855906a6055c95e400b8002180c003801d0aca017caa740078006000430180090552003c01384db016e10e400d800b0526001c321400f80060004301832505520014056800f0022190cb7285a7081a106c0ac81b90cfa13bca8988810f0a1f640098293049a536c260401388425344260401180060004301800d0552010a007c003000200440078642802302b40008325000a5b941a68550801f187c0be400d80060004194801d015a09f417d82a9007e0ff4206861f003619f408a84c109d603b47cc400180060004006843929421bac13485a30036021c00a8037044608a2006c015005a002405b800d009e02b2006c003016e00540168009055200040148005002e09f4007866b09b6170c51980e310d60034ac58b75068a5cfa006c003055200344f0867d2bcd003e0018015005a0aa40008029003a187c00981610022119c00740138006) (ReplayFast.packedGroup 3 0x300020024002802104ea27c4049803b000d00260018001000a008413a89f1012610e4a5f8007a5c627f2002c0030002024c17789730b8a00140038719140a038c33e886b24a2628c4fc40078006000405b800505de024c01d89fd09b61b8c4fc4005800225cc04982ef064a09d40128005016e001c4d996e51e461ae2003c00105de136c04984ef069a0ffa002c00101260bbc01284ef12e650cc4ff8521000a26cc0b88070800b000400182ef0126009438c8a05286627fc3ac84fd04ea0c9430296e500ea1ae404889f90696553c2f782af103a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37719 : (runProg 6 (evenMask 217) (s37719,get4 s37719 0) p37719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h74 h78 h79 h96 h103 h106 h110 h112 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s37719 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R Z7366 u110 110),(R u1 Z8 1)⟩,⟨Z1118,(R (R (R Z5347 u32 32) u90 90) u96 96),(R (R Z7814 u64 64) u110 110),Z1118⟩,⟨Z1963,Z6089,Z1963,Z1963⟩,⟨(R Z2857 u103 103),Z6821,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z263 78),Z3884,Z7465,(R u78 Z263 78)⟩,⟨(R u57 Z1248 57),(R (R Z5520 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z6326,Z2220,Z2220⟩,⟨(R u57 Z3002 57),Z6929,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z4435 u32 32) u96 96),(R Z7601 u110 110),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1464,(R Z5658 u103 103),Z1464,Z1464⟩,⟨(R (R Z2453 u79 79) u103 103),Z6498,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3242,(R Z7031 u110 110),Z3242,Z3242⟩⟩,⟨⟨Z954,Z5114,(R Z7719 u110 110),Z954⟩,⟨Z1744,Z5860,Z1744,Z1744⟩,⟨(R u53 Z2724 53),Z6677,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3536,(R Z7253 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R (R Z7394 u64 64) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R Z5386 u90 90),Z7834,Z1146⟩,⟨Z2030,Z6205,Z2030,Z2030⟩,⟨(R Z2906 u116 116),Z6842,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z334,Z4188,(R Z7483 u110 110),Z334⟩,⟨Z1341,Z5583,Z1341,Z1341⟩,⟨(R (R Z2263 u42 42) u48 48),Z6369,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 Z3040 121),(R Z6958 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4461 u32 32) u96 96),(R Z7641 u116 116),(R u15 Z715 15)⟩,⟨Z1498,Z5699,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6534,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3295,(R Z7186 u116 116),Z3295,Z3295⟩⟩,⟨⟨(R u4 Z986 4),(R Z5142 u103 103),(R Z7744 u110 110),(R u4 Z986 4)⟩,⟨(R Z1816 u103 103),Z5969,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2743 117),Z6714,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3583,Z7272,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3809,Z7428,(R u4 Z157 4)⟩,⟨Z1176,(R (R Z5431 u32 32) u96 96),(R (R Z7852 u64 64) u116 116),Z1176⟩,⟨(R Z2079 u103 103),Z6246,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2929 57),(R Z6874 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4264 u32 32) u90 90) u96 96),Z7512,(R u68 Z372 68)⟩,⟨Z1377,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1377,Z1377⟩,⟨Z2313,Z6410,Z2313,Z2313⟩,⟨Z3101,Z6985,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z814 1),(R Z4536 u103 103),Z7670,(R u1 Z814 1)⟩,⟨(R u15 Z1567 15),(R Z5739 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2608 u116 116),(R Z6588 u110 110),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3353,Z7204,Z3353,Z3353⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5238 u32 32) u96 96),(R (R Z7764 u110 110) u116 116),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z6006,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),Z6758,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3639,(R Z7290 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3860,Z7447,(R u65 Z206 65)⟩,⟨Z1211,Z5485,Z1211,Z1211⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6290 u64 64),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z2946,Z6909,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),Z4364,(R (R Z7562 u110 110) u116 116),(R u4 Z563 4)⟩,⟨Z1403,(R (R Z5638 u32 32) u96 96),Z1403,Z1403⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6454,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3180 u64 64),Z7009,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z4688,(R Z7696 u64 64),(R (R Z911 u66 66) u90 90)⟩,⟨(R Z1605 u79 79),Z5805,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2665,(R Z6638 u110 110),Z2665,Z2665⟩,⟨Z3470,(R Z7236 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z1093,Z5289,(R (R Z7793 u64 64) u110 110),Z1093⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨(R u53 Z2807 53),Z6787,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3691,Z7335,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3743,Z7371,(R u65 Z24 65)⟩,⟨Z1124,(R (R (R Z5351 u32 32) u90 90) u96 96),(R Z7819 u110 110),Z1124⟩,⟨(R Z1974 u110 110),Z6169,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2880 u64 64),(R Z6828 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z277 u66 66),Z3970,Z7469,(R Z277 u66 66)⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z5536 u103 103),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2230,(R Z6336 u110 110),Z2230,Z2230⟩,⟨(R u57 Z3012 57),Z6935,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4440 u32 32) u96 96),Z7615,(R u78 Z692 78)⟩,⟨Z1472,Z5675,Z1472,Z1472⟩,⟨(R u112 Z2488 112),Z6506,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3246,(R Z7035 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z964,(R (R Z5119 u32 32) u96 96),Z7724,Z964⟩,⟨(R u106 Z1755 106),Z5874,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2729 53),(R Z6685 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3543,Z7257,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3791,Z7400,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1157,(R Z5403 u90 90),(R (R Z7838 u110 110) u116 116),Z1157⟩,⟨Z2040,Z6214,Z2040,Z2040⟩,⟨(R Z2910 u116 116),Z6853,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u4 Z341 4),Z4208,(R Z7487 u64 64),(R u4 Z341 4)⟩,⟨Z1358,(R (R Z5590 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2267 u48 48),Z6381,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3072,(R Z6967 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4467 u32 32) u96 96),Z7645,(R u15 Z719 15)⟩,⟨Z1507,(R Z5719 u103 103),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6546,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u112 Z3302 112),Z7190,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u68 Z999 68),Z5164,Z7749,(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5978,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),Z6720,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3589,(R Z7277 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R Z7433 u64 64),(R u68 Z163 68)⟩,⟨Z1180,(R (R Z5437 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u57 Z2100 57),Z6254,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2933 121),(R (R Z6880 u64 64) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4308 u90 90),Z7522,(R u68 Z379 68)⟩,⟨Z1384,(R (R Z5619 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2320,Z6421,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6990 u116 116),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4552 u103 103),(R Z7676 u116 116),(R u65 Z849 65)⟩,⟨Z1571,(R Z5743 u103 103),Z1571,Z1571⟩,⟨Z2613,Z6606,Z2613,Z2613⟩,⟨Z3372,Z7218,Z3372,Z3372⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z5243 u32 32) u96 96),(R Z7778 u110 110),(R u117 Z1064 117)⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨(R u117 Z2780 117),(R Z6762 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3645,Z7296,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3868,(R Z7452 u64 64),(R u65 Z213 65)⟩,⟨Z1221,Z5500,Z1221,Z1221⟩,⟨Z2191,Z6298,Z2191,Z2191⟩,⟨(R u57 Z2951 57),(R Z6913 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4376,(R Z7574 u110 110),(R u15 Z612 15)⟩,⟨(R Z1415 u32 32),(R (R Z5642 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2414 15),Z6473,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3199,Z7016,Z3199,Z3199⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z4719,(R Z7701 u110 110),(R (R Z916 u66 66) u90 90)⟩,⟨(R u65 Z1692 65),Z5812,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,(R Z6646 u116 116),Z2672,Z2672⟩,⟨Z3475,Z7240,Z3475,Z3475⟩⟩,⟨⟨Z1098,Z5310,Z7797,Z1098⟩,⟨Z1937,Z6061,Z1937,Z1937⟩,⟨(R u53 Z2817 53),(R Z6791 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3718,Z7343,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7384 u110 110),(R u65 Z30 65)⟩,⟨Z1128,(R Z5359 u90 90),(R Z7823 u110 110),Z1128⟩,⟨Z1982,Z6182,Z1982,Z1982⟩,⟨(R Z2885 u64 64),Z6832,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z296 15),Z4144,Z7474,(R u15 Z296 15)⟩,⟨Z1299,Z5556,Z1299,Z1299⟩,⟨Z2237,(R Z6342 u116 116),Z2237,Z2237⟩,⟨(R u121 Z3026 121),Z6939,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4449 u32 32) u96 96),(R Z7625 u116 116),(R u15 Z707 15)⟩,⟨Z1476,Z5684,Z1476,Z1476⟩,⟨(R u112 Z2498 112),Z6514,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3257,Z7177,Z3257,Z3257⟩⟩,⟨⟨Z969,(R (R Z5124 u32 32) u96 96),(R (R Z7729 u64 64) u110 110),Z969⟩,⟨Z1779,Z5914,Z1779,Z1779⟩,⟨(R u53 Z2735 53),(R (R Z6696 u110 110) u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3550,(R Z7261 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3797,(R Z7409 u116 116),(R u4 Z146 4)⟩,⟨Z1163,(R Z5408 u90 90),(R (R Z7842 u64 64) u116 116),Z1163⟩,⟨(R Z2055 u48 48),Z6224,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2917 57),Z6860,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4232,(R Z7500 u64 64),(R u4 Z351 4)⟩,⟨Z1367,(R (R Z5595 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u112 Z2274 112),(R Z6393 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3077 u64 64),Z6973,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4491,(R Z7651 u64 64),(R u15 Z723 15)⟩,⟨Z1535,(R Z5723 u103 103),Z1535,Z1535⟩,⟨Z2560,(R Z6554 u110 110),Z2560,Z2560⟩,⟨Z3317,Z7194,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1010 68),Z5191,(R Z7755 u110 110),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5986,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z6730 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3595,(R Z7281 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3835,Z7438,(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1192,(R (R Z5441 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u121 Z2121 121),Z6266,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z6901,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4319 u32 32) u96 96),(R Z7535 u110 110),(R u15 Z512 15)⟩,⟨Z1389,(R (R Z5623 u32 32) u96 96),Z1389,Z1389⟩,⟨(R Z2342 u110 110),(R Z6434 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6998,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,Z4612,(R (R Z7684 u64 64) u110 110),Z864⟩,⟨Z1592,(R Z5751 u103 103),Z1592,Z1592⟩,⟨Z2635,Z6618,Z2635,Z2635⟩,⟨Z3380,(R Z7226 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1076,(R Z5260 u103 103),(R Z7785 u116 116),Z1076⟩,⟨(R u53 Z1888 53),Z6033,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2784 117),Z6774,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3675,Z7300,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z225,Z3876,(R Z7457 u110 110),Z225⟩,⟨Z1231,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1231,Z1231⟩,⟨Z2198,Z6306,Z2198,Z2198⟩,⟨(R u121 Z2974 121),Z6917,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4416,Z7578,(R u78 Z634 78)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5646 u32 32) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2418,(R Z6486 u116 116),Z2418,Z2418⟩,⟨(R Z3208 u110 110),(R Z7021 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z940,(R (R Z5060 u32 32) u96 96),Z7706,Z940⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨Z2679,Z6654,Z2679,Z2679⟩,⟨Z3498,(R Z7244 u110 110),Z3498,Z3498⟩⟩,⟨⟨Z1102,(R (R (R Z5327 u32 32) u90 90) u96 96),Z7803,Z1102⟩,⟨Z1945,Z6069,Z1945,Z1945⟩,⟨(R u53 Z2821 53),Z6796,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3725,Z7350,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R Z7388 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R (R Z5365 u90 90) u103 103),(R (R Z7829 u64 64) u110 110),Z1134⟩,⟨Z1995,Z6193,Z1995,Z1995⟩,⟨Z2899,Z6836,Z2899,Z2899⟩⟩,⟨⟨(R Z328 u79 79),Z4167,(R Z7478 u64 64),(R Z328 u79 79)⟩,⟨(R Z1311 u10 10),Z5564,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2241,Z6357,Z2241,Z2241⟩,⟨(R u121 Z3036 121),Z6943,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4456 u32 32) u96 96),Z7634,(R u15 Z711 15)⟩,⟨Z1487,Z5694,Z1487,Z1487⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6525 u116 116),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3261,Z7181,Z3261,Z3261⟩⟩,⟨⟨(R u4 Z978 4),Z5132,(R Z7737 u110 110),(R u4 Z978 4)⟩,⟨Z1789,Z5961,Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R Z6702 u116 116),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3570,Z7266,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R Z7419 u110 110),(R u4 Z153 4)⟩,⟨Z1169,(R Z5414 u90 90),(R Z7847 u64 64),Z1169⟩,⟨(R u112 Z2070 112),Z6233,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2922 57),Z6866,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4248,Z7504,(R u68 Z365 68)⟩,⟨Z1372,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1372,Z1372⟩,⟨Z2295,Z6402,Z2295,Z2295⟩,⟨Z3091,(R Z6980 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z731 15),Z4504,Z7661,(R u15 Z731 15)⟩,⟨Z1553,(R Z5729 u103 103),Z1553,Z1553⟩,⟨Z2583,(R Z6562 u116 116),Z2583,Z2583⟩,⟨Z3339,(R Z7198 u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5209 u32 32) u96 96),Z7760,(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z5997,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),Z6753,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3632,(R Z7285 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3841,(R Z7442 u116 116),(R u1 Z181 1)⟩,⟨Z1205,(R Z5455 u103 103),Z1205,Z1205⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6274,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z2942 121),Z6905,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4336,(R Z7551 u64 64),(R (R Z544 u76 76) u79 79)⟩,⟨Z1393,(R (R Z5628 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2347,(R Z6448 u64 64),Z2347,Z2347⟩,⟨Z3158,Z7003,Z3158,Z3158⟩⟩,⟨⟨Z888,Z4644,Z7691,Z888⟩,⟨(R Z1601 u96 96),Z5794,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2660 u116 116),(R Z6626 u64 64),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3462,Z7230,Z3462,Z3462⟩⟩,⟨⟨Z1082,(R Z5266 u103 103),(R Z7789 u116 116),Z1082⟩,⟨(R u117 Z1914 117),Z6041,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),Z6782,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3684,(R Z7305 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z251,Z3880,Z7461,Z251⟩,⟨Z1235,(R (R Z5516 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2212,Z6317,Z2212,Z2212⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6924,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z4424 u32 32) u96 96),(R Z7587 u64 64),(R u78 (R u74 Z679 74) 78)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5650 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u112 Z2428 112),(R Z6492 u64 64),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3233 u64 64),(R Z7026 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z945,Z5101,Z7712,Z945⟩,⟨(R Z1736 u42 42),Z5836,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2690,(R Z6666 u116 116),Z2690,Z2690⟩,⟨Z3506,Z7248,Z3506,Z3506⟩⟩,⟨⟨Z1113,(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R Z7808 u110 110),Z1113⟩,⟨Z1951,Z6081,Z1951,Z1951⟩,⟨(R u117 Z2836 117),(R Z6805 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3730,(R Z7358 u110 110),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3738,Z7367,(R u1 Z11 1)⟩,⟨Z1119,(R (R (R Z5348 u32 32) u90 90) u96 96),(R Z7816 u64 64),Z1119⟩,⟨Z1966,(R Z6094 u116 116),Z1966,Z1966⟩,⟨Z2859,Z6823,Z2859,Z2859⟩⟩,⟨⟨Z264,Z3885,(R Z7466 u116 116),Z264⟩,⟨(R u121 Z1274 121),Z5526,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,Z6329,Z2222,Z2222⟩,⟨(R u57 Z3003 57),(R Z6930 u116 116),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4436 u32 32) u96 96),Z7602,(R u78 Z686 78)⟩,⟨Z1469,(R Z5659 u103 103),Z1469,Z1469⟩,⟨(R u112 Z2485 112),Z6501,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3243,(R (R Z7032 u110 110) u116 116),Z3243,Z3243⟩⟩,⟨⟨Z956,(R (R Z5115 u32 32) u96 96),Z7720,Z956⟩,⟨(R u106 Z1746 106),Z5864,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2725 53),Z6678,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3538,Z7254,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R Z7395 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,(R Z5388 u90 90),(R Z7835 u116 116),Z1151⟩,⟨Z2031,Z6206,Z2031,Z2031⟩,⟨(R Z2907 u116 116),Z6843,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4201 u32 32) u96 96),(R (R Z7484 u110 110) u116 116),(R u4 Z335 4)⟩,⟨Z1346,Z5584,Z1346,Z1346⟩,⟨(R (R Z2264 u42 42) u48 48),Z6370,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3041 121),Z6959,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4463 u32 32) u96 96),(R Z7642 u64 64),(R u15 Z716 15)⟩,⟨Z1499,Z5703,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6537,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u112 Z3296 112),(R Z7187 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u4 Z987 4),(R Z5146 u103 103),Z7745,(R u4 Z987 4)⟩,⟨(R Z1817 u103 103),Z5970,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2744 117),Z6715,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3585,(R Z7274 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R Z7430 u110 110),(R u4 Z158 4)⟩,⟨Z1177,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1177,Z1177⟩,⟨Z2083,Z6249,Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R Z6877 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4272 u90 90) u103 103),Z7516,(R u68 Z373 68)⟩,⟨Z1378,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1378,Z1378⟩,⟨Z2316,Z6414,Z2316,Z2316⟩,⟨(R Z3102 u116 116),Z6986,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4540 u103 103),(R Z7672 u64 64),(R u65 Z840 65)⟩,⟨Z1568,(R Z5740 u103 103),Z1568,Z1568⟩,⟨(R Z2609 u116 116),(R Z6594 u116 116),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3355,Z7208,Z3355,Z3355⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5239 u32 32) u96 96),(R (R Z7765 u64 64) u110 110),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z6009,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z6759,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3641,(R Z7291 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3861,Z7448,(R u65 Z207 65)⟩,⟨Z1212,Z5486,Z1212,Z1212⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6293,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u57 Z2947 57),Z6910,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4369 u32 32) u96 96),(R (R Z7563 u64 64) u110 110),(R u4 Z564 4)⟩,⟨Z1404,(R (R Z5639 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2401,Z6461,Z2401,Z2401⟩,⟨(R Z3181 u64 64),Z7010,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z913 u66 66),Z4700,Z7698,(R Z913 u66 66)⟩,⟨Z1659,Z5807,Z1659,Z1659⟩,⟨Z2667,Z6641,Z2667,Z2667⟩,⟨Z3471,(R Z7237 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z1094,Z5290,(R Z7794 u116 116),Z1094⟩,⟨Z1929,Z6054,Z1929,Z1929⟩,⟨(R u53 Z2808 53),Z6788,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3692,Z7337,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R Z7375 u116 116),(R u65 Z26 65)⟩,⟨Z1125,(R (R Z5352 u90 90) u103 103),Z7820,Z1125⟩,⟨(R Z1975 u110 110),Z6170,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u64 64),Z6829,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z281,(R (R Z4137 u32 32) u96 96),Z7471,Z281⟩,⟨Z1289,(R Z5538 u103 103),Z1289,Z1289⟩,⟨Z2233,Z6338,Z2233,Z2233⟩,⟨(R u57 Z3013 57),Z6936,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z4445 u32 32) u96 96),(R Z7617 u64 64),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1473,Z5676,Z1473,Z1473⟩,⟨(R u112 Z2489 112),Z6509,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3247,(R (R Z7036 u64 64) u116 116),Z3247,Z3247⟩⟩,⟨⟨Z966,(R (R Z5121 u32 32) u96 96),(R Z7725 u116 116),Z966⟩,⟨(R Z1761 u66 66),Z5894,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2731 53),(R Z6686 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3546,Z7258,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3793,Z7403,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,(R Z5404 u90 90),(R (R Z7839 u64 64) u110 110),Z1158⟩,⟨Z2042,(R Z6218 u110 110),Z2042,Z2042⟩,⟨(R Z2911 u116 116),(R Z6855 u64 64),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4212 u103 103),(R (R Z7488 u64 64) u116 116),(R u4 Z345 4)⟩,⟨Z1363,(R (R Z5592 u32 32) u96 96),Z1363,Z1363⟩,⟨(R (R Z2268 u42 42) u48 48),Z6382,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3073 u64 64),Z6968,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4468 u32 32) u96 96),Z7646,(R u15 Z720 15)⟩,⟨Z1509,(R Z5720 u103 103),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6549,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u112 Z3304 112),Z7191,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u68 Z1002 68),Z5170,Z7751,(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5981,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z6725,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3591,Z7278,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,Z7434,(R u68 Z169 68)⟩,⟨Z1181,(R (R Z5438 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6261,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2934 121),(R Z6881 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z384,(R Z4309 u90 90),Z7523,Z384⟩,⟨Z1386,(R (R Z5620 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2321,Z6426,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4592,(R Z7677 u64 64),(R u65 Z851 65)⟩,⟨(R u15 Z1572 15),(R Z5746 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2620,Z6609,Z2620,Z2620⟩,⟨Z3373,Z7220,Z3373,Z3373⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z5244 u32 32) u96 96),(R Z7781 u64 64),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R Z6021 u116 116),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),(R Z6763 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3649,Z7297,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3873,Z7453,(R u65 Z214 65)⟩,⟨Z1224,Z5502,Z1224,Z1224⟩,⟨Z2193,Z6301,Z2193,Z2193⟩,⟨(R u57 Z2953 57),Z6914,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4380 u103 103),Z7575,(R u15 Z614 15)⟩,⟨Z1418,(R (R Z5643 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2415,(R Z6478 u110 110),Z2415,Z2415⟩,⟨(R Z3205 u110 110),(R Z7018 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z917,Z4724,Z7702,Z917⟩,⟨(R u65 Z1698 65),Z5815,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,(R Z6649 u64 64),Z2673,Z2673⟩,⟨Z3489,Z7241,Z3489,Z3489⟩⟩,⟨⟨Z1099,Z5312,Z7800,Z1099⟩,⟨Z1938,Z6062,Z1938,Z1938⟩,⟨(R u53 Z2818 53),(R Z6792 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3719,Z7344,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,Z7385,(R u65 Z33 65)⟩,⟨Z1129,(R Z5361 u90 90),Z7824,Z1129⟩,⟨Z1984,Z6185,Z1984,Z1984⟩,⟨Z2893,Z6833,Z2893,Z2893⟩⟩,⟨⟨(R u15 Z301 15),(R Z4148 u103 103),(R Z7475 u110 110),(R u15 Z301 15)⟩,⟨Z1301,Z5557,Z1301,Z1301⟩,⟨Z2238,(R Z6346 u64 64),Z2238,Z2238⟩,⟨(R u121 Z3027 121),Z6940,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4452 u32 32) u96 96),(R (R Z7629 u64 64) u110 110),(R u15 Z708 15)⟩,⟨Z1479,Z5685,Z1479,Z1479⟩,⟨(R u112 Z2499 112),(R Z6518 u110 110),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3258,Z7178,Z3258,Z3258⟩⟩,⟨⟨Z970,(R (R Z5125 u32 32) u96 96),(R Z7731 u64 64),Z970⟩,⟨Z1782,Z5934,Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R (R Z6697 u64 64) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3563,Z7262,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3799,Z7412,(R u4 Z147 4)⟩,⟨Z1164,(R Z5409 u90 90),(R Z7843 u110 110),Z1164⟩,⟨(R Z2056 u48 48),(R Z6225 u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2918 57),(R Z6861 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4236,Z7501,(R u4 Z352 4)⟩,⟨Z1368,(R (R Z5596 u32 32) u96 96),Z1368,Z1368⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6394 u116 116),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3078 u64 64),Z6976,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4492,(R Z7656 u110 110),(R u15 Z724 15)⟩,⟨(R u78 Z1536 78),(R Z5724 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,Z6557,Z2576,Z2576⟩,⟨Z3319,Z7195,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z7757 u116 116),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5989,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,Z6748,Z2753,Z2753⟩,⟨Z3596,(R Z7282 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z175,Z3837,Z7439,Z175⟩,⟨Z1195,(R (R Z5442 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6269,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z6902,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,(R (R Z4320 u32 32) u96 96),(R Z7538 u64 64),Z517⟩,⟨Z1390,(R (R Z5624 u32 32) u96 96),Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z6441 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z879,Z4616,(R Z7686 u64 64),Z879⟩,⟨Z1594,(R Z5752 u103 103),Z1594,Z1594⟩,⟨Z2639,(R Z6621 u116 116),Z2639,Z2639⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩,⟨⟨Z1077,(R Z5263 u103 103),(R Z7786 u64 64),Z1077⟩,⟨(R u117 Z1903 117),Z6034,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z6776,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3677,Z7301,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z228,Z3877,Z7458,Z228⟩,⟨(R Z1232 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2204,Z6309,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6920,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4420,Z7582,(R u78 Z635 78)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5647 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u15 Z2419 15),(R Z6489 u64 64),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3209 u110 110),(R Z7023 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z941,(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z7708 u110 110),Z941⟩,⟨Z1724,Z5828,Z1724,Z1724⟩,⟨Z2683,(R Z6658 u110 110),Z2683,Z2683⟩,⟨Z3500,Z7245,Z3500,Z3500⟩⟩,⟨⟨Z1104,(R (R Z5329 u90 90) u103 103),Z7805,Z1104⟩,⟨Z1947,Z6070,Z1947,Z1947⟩,⟨(R u53 Z2822 53),Z6797,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3726,(R Z7351 u116 116),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,Z7389,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R (R Z5371 u90 90) u103 103),(R Z7830 u116 116),Z1135⟩,⟨Z1998,Z6194,Z1998,Z1998⟩,⟨Z2900,(R Z6837 u116 116),Z2900,Z2900⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4172,(R Z7479 u110 110),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1312 u10 10),Z5573,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨(R u121 Z3037 121),(R Z6944 u116 116),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4457 u32 32) u96 96),Z7635,(R u15 Z712 15)⟩,⟨Z1495,Z5695,Z1495,Z1495⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6526 u116 116),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3263,Z7182,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z980 4),Z5136,Z7738,(R u4 Z980 4)⟩,⟨(R Z1813 u103 103),Z5962,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2740 117),(R Z6706 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3574,(R Z7268 u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3805,Z7423,(R u4 Z154 4)⟩,⟨Z1172,(R (R Z5418 u32 32) u96 96),(R (R Z7848 u64 64) u116 116),Z1172⟩,⟨(R u112 Z2071 112),Z6234,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2926 57),Z6871,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4252,Z7506,(R u68 Z366 68)⟩,⟨Z1373,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1373,Z1373⟩,⟨Z2299,Z6405,Z2299,Z2299⟩,⟨Z3097,(R Z6981 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z758,Z4512,(R Z7663 u110 110),Z758⟩,⟨Z1564,(R Z5730 u103 103),Z1564,Z1564⟩,⟨Z2585,(R Z6568 u64 64),Z2585,Z2585⟩,⟨Z3341,Z7199,Z3341,Z3341⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5222 u32 32) u96 96),(R Z7761 u116 116),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5998,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),Z6754,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3633,(R Z7287 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3854,(R Z7443 u64 64),(R u1 Z182 1)⟩,⟨(R Z1207 u32 32),Z5475,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6281,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z2943 121),Z6906,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4340,(R Z7555 u116 116),(R u4 Z551 4)⟩,⟨Z1394,(R (R Z5629 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2356,Z6449,Z2356,Z2356⟩,⟨Z3177,(R Z7005 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z891,Z4676,(R Z7693 u110 110),Z891⟩,⟨(R (R Z1602 u79 79) u96 96),Z5795,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2661 u116 116),Z6630,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3465,Z7232,Z3465,Z3465⟩⟩,⟨⟨Z1087,Z5282,(R Z7790 u64 64),Z1087⟩,⟨(R u117 Z1917 117),Z6042,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z6784,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3686,(R Z7306 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z253 u14 14),Z3881,Z7462,(R Z253 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5517 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z6318,Z2214,Z2214⟩,⟨Z2999,Z6925,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4425 u32 32) u96 96) u103 103),(R Z7596 u64 64),(R u78 Z680 78)⟩,⟨Z1447,(R (R Z5651 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u112 Z2430 112),Z6493,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3234 u64 64),(R Z7027 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z948,(R (R Z5102 u32 32) u96 96),Z7713,Z948⟩,⟨(R Z1738 u42 42),Z5837,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2692,(R Z6670 u64 64),Z2692,Z2692⟩,⟨Z3527,Z7250,Z3527,Z3527⟩⟩,⟨⟨Z1114,(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z7810 u116 116),Z1114⟩,⟨Z1954,Z6082,Z1954,Z1954⟩,⟨(R u117 Z2843 117),(R Z6814 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3732,Z7359,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7368 u116 116),(R u1 Z14 1)⟩,⟨Z1120,(R (R (R Z5349 u32 32) u90 90) u96 96),(R (R Z7817 u64 64) u116 116),Z1120⟩,⟨(R Z1971 u110 110),(R Z6098 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2866,Z6824,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z268 78),Z3886,(R Z7467 u64 64),(R u78 Z268 78)⟩,⟨(R u121 Z1276 121),Z5530,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6330,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R Z6931 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z4437 u32 32) u96 96),(R Z7604 u64 64),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1470,(R Z5660 u103 103),Z1470,Z1470⟩,⟨(R u112 Z2486 112),Z6502,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3244,(R (R Z7033 u64 64) u110 110),Z3244,Z3244⟩⟩,⟨⟨Z958,(R (R (R Z5116 u32 32) u96 96) u103 103),(R Z7721 u116 116),Z958⟩,⟨(R u106 Z1749 106),Z5866,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2726 53),(R Z6681 u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3540,(R Z7255 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R Z7396 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1153,(R Z5389 u90 90),(R Z7836 u64 64),Z1153⟩,⟨Z2033,Z6210,Z2033,Z2033⟩,⟨(R Z2908 u116 116),(R Z6844 u110 110),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4203 u32 32) u96 96),(R (R Z7485 u64 64) u110 110),(R u4 Z339 4)⟩,⟨Z1347,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1347,Z1347⟩,⟨(R (R Z2265 u42 42) u48 48),Z6374,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3052,Z6962,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4464 u32 32) u96 96),Z7643,(R u15 Z717 15)⟩,⟨Z1500,Z5705,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6541,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u112 Z3298 112),Z7188,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u4 Z989 4),(R Z5147 u103 103),(R Z7746 u116 116),(R u4 Z989 4)⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u117 Z2745 117),Z6716,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3586,Z7275,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,Z7431,(R u68 Z160 68)⟩,⟨Z1178,(R (R Z5434 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z6250,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R Z6878 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4280 u90 90),(R Z7518 u110 110),(R u68 Z377 68)⟩,⟨Z1379,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1379,Z1379⟩,⟨Z2318,Z6417,Z2318,Z2318⟩,⟨(R Z3103 u116 116),(R Z6988 u110 110),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4544 u103 103),(R Z7674 u110 110),(R u65 Z843 65)⟩,⟨(R u15 Z1569 15),(R Z5741 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2610 u116 116),Z6601,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3357,Z7212,Z3357,Z3357⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z5241 u32 32) u96 96),(R Z7767 u64 64),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z6010,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z6760 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3642,(R (R Z7292 u64 64) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3862,(R Z7449 u110 110),(R u65 Z208 65)⟩,⟨Z1215,Z5494,Z1215,Z1215⟩,⟨(R (R u106 Z2183 106) u110 110),Z6294,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2948 57),Z6911,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4371 u32 32) u96 96),(R (R Z7566 u64 64) u116 116),(R u4 Z566 4)⟩,⟨Z1409,(R (R Z5640 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2412,Z6465,Z2412,Z2412⟩,⟨(R Z3182 u64 64),Z7013,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z4704,Z7699,(R (R Z914 u66 66) u90 90)⟩,⟨(R u1 Z1663 1),Z5808,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6642,Z2668,Z2668⟩,⟨Z3472,Z7238,Z3472,Z3472⟩⟩,⟨⟨Z1095,Z5303,(R Z7795 u64 64),Z1095⟩,⟨Z1931,Z6057,Z1931,Z1931⟩,⟨(R u53 Z2809 53),(R Z6789 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3694,(R Z7339 u110 110),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,Z7380,(R u65 Z27 65)⟩,⟨Z1126,(R Z5354 u90 90),(R Z7821 u116 116),Z1126⟩,⟨(R Z1976 u110 110),Z6173,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2883 u64 64),Z6830,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4139 u32 32) u96 96),(R Z7472 u116 116),(R u15 Z289 15)⟩,⟨Z1290,(R Z5540 u103 103),Z1290,Z1290⟩,⟨Z2235,Z6340,Z2235,Z2235⟩,⟨(R u57 Z3014 57),Z6937,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4447 u32 32) u96 96),Z7620,(R (R u78 Z702 78) u110 110)⟩,⟨Z1474,Z5681,Z1474,Z1474⟩,⟨(R u112 Z2490 112),Z6510,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3255,Z7173,Z3255,Z3255⟩⟩,⟨⟨Z967,(R (R Z5122 u32 32) u96 96),(R Z7727 u110 110),Z967⟩,⟨Z1765,Z5906,Z1765,Z1765⟩,⟨(R u53 Z2732 53),(R Z6690 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3547,Z7259,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3794,Z7405,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1160,(R Z5405 u90 90),(R Z7840 u116 116),Z1160⟩,⟨Z2046,Z6221,Z2046,Z2046⟩,⟨(R u57 Z2914 57),Z6857,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4220,Z7489,(R u4 Z346 4)⟩,⟨Z1364,(R (R Z5593 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6386 u110 110),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3074 u64 64),(R Z6970 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4472 u103 103),Z7647,(R u15 Z721 15)⟩,⟨Z1518,(R Z5721 u103 103),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6550,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u112 Z3307 112),Z7192,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u68 Z1004 68),Z5179,(R Z7753 u64 64),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5982,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2750 117),(R Z6727 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3593,(R Z7279 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,Z7435,(R u68 Z170 68)⟩,⟨Z1182,(R (R Z5439 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6262,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2935 121),(R Z6882 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4312 u90 90),Z7525,(R u1 Z398 1)⟩,⟨Z1387,(R (R Z5621 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2334,Z6429,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6992,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4604,(R Z7681 u64 64),(R u65 Z854 65)⟩,⟨(R u15 Z1573 15),(R Z5748 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2623,(R Z6614 u110 110),Z2623,Z2623⟩,⟨Z3375,Z7221,Z3375,Z3375⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z5245 u32 32) u96 96),(R Z7783 u110 110),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),(R Z6022 u116 116),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),Z6767,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3651,Z7298,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3874,Z7454,(R u65 Z218 65)⟩,⟨(R Z1229 u96 96),Z5506,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2194,Z6302,Z2194,Z2194⟩,⟨(R u57 Z2955 57),(R Z6915 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4388,(R Z7576 u116 116),(R u15 Z615 15)⟩,⟨(R Z1419 u32 32),(R (R Z5644 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2416 15),Z6481,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3206,Z7019,Z3206,Z3206⟩⟩,⟨⟨Z935,Z4728,(R Z7703 u116 116),Z935⟩,⟨(R u65 Z1700 65),Z5816,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,(R Z6650 u64 64),Z2677,Z2677⟩,⟨Z3491,Z7242,Z3491,Z3491⟩⟩,⟨⟨Z1100,(R (R (R Z5314 u32 32) u90 90) u96 96),(R Z7801 u116 116),Z1100⟩,⟨Z1939,Z6065,Z1939,Z1939⟩,⟨(R u53 Z2819 53),Z6794,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3721,Z7347,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3775,(R Z7386 u116 116),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1130,(R Z5362 u90 90),(R Z7825 u116 116),Z1130⟩,⟨Z1986,Z6189,Z1986,Z1986⟩,⟨Z2894,Z6834,Z2894,Z2894⟩⟩,⟨⟨Z304,Z4156,Z7476,Z304⟩,⟨(R Z1309 u10 10),Z5562,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z6941,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4453 u32 32) u96 96),(R Z7631 u64 64),(R u15 Z709 15)⟩,⟨Z1481,Z5686,Z1481,Z1481⟩,⟨(R u112 Z2500 112),(R Z6520 u110 110),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3259,Z7179,Z3259,Z3259⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5126 u32 32) u96 96),(R (R Z7732 u64 64) u116 116),(R u4 Z973 4)⟩,⟨Z1787,(R Z5946 u116 116),Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R (R Z6698 u64 64) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3566,(R Z7263 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3800,Z7415,(R u4 Z149 4)⟩,⟨Z1165,(R Z5411 u90 90),(R (R Z7844 u110 110) u116 116),Z1165⟩,⟨(R u112 Z2067 112),(R Z6226 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2920 57),(R Z6862 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4240,Z7502,(R u4 Z353 4)⟩,⟨Z1369,(R (R Z5597 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6398 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3085,(R Z6978 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z725 15),Z4496,Z7657,(R u15 Z725 15)⟩,⟨(R u78 Z1546 78),(R Z5727 u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2581,Z6558,Z2581,Z2581⟩,⟨Z3331,Z7196,Z3331,Z3331⟩⟩,⟨⟨(R Z1018 u116 116),(R Z5202 u90 90),(R Z7758 u64 64),(R Z1018 u116 116)⟩,⟨(R u4 Z1836 4),Z5990,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),Z6749,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3613,(R Z7283 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3839,(R Z7440 u110 110),(R u1 Z176 1)⟩,⟨Z1198,(R Z5443 u103 103),Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z6270,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),Z6903,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),Z4324,Z7540,(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨Z1391,(R (R Z5626 u32 32) u96 96),Z1391,Z1391⟩,⟨(R Z2345 u110 110),(R Z6442 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7001,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z882,Z4620,(R (R Z7687 u64 64) u116 116),Z882⟩,⟨Z1597,Z5792,Z1597,Z1597⟩,⟨Z2658,(R Z6622 u116 116),Z2658,Z2658⟩,⟨Z3422,Z7228,Z3422,Z3422⟩⟩,⟨⟨Z1079,(R Z5264 u103 103),(R Z7787 u110 110),Z1079⟩,⟨(R u117 Z1905 117),Z6037,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),Z6779,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3682,(R Z7303 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3878,(R Z7459 u116 116),(R Z249 u14 14)⟩,⟨(R Z1233 u96 96),(R (R Z5513 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2207,Z6310,Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z6921,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,(R (R Z4421 u32 32) u96 96),Z7585,Z645⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5648 u32 32) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u15 Z2420 15),(R Z6490 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩,⟨⟨Z942,(R (R Z5077 u90 90) u103 103),(R Z7710 u116 116),Z942⟩,⟨(R Z1734 u42 42),Z5829,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2684,Z6661,Z2684,Z2684⟩,⟨Z3501,(R Z7246 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z1105,(R Z5334 u90 90),(R Z7806 u116 116),Z1105⟩,⟨Z1948,Z6074,Z1948,Z1948⟩,⟨(R u117 Z2833 117),Z6798,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3727,(R Z7352 u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3782,(R Z7392 u110 110),Z88⟩,⟨Z1137,(R (R Z5372 u90 90) u103 103),(R Z7831 u64 64),Z1137⟩,⟨Z2001,Z6201,Z2001,Z2001⟩,⟨Z2901,(R Z6838 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4175,Z7480,(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1313 u10 10),Z5576,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2250,Z6362,Z2250,Z2250⟩,⟨(R u121 Z3038 121),(R Z6945 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4459 u32 32) u96 96),Z7637,(R u15 Z713 15)⟩,⟨Z1496,Z5696,Z1496,Z1496⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6530 u64 64),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3292,(R Z7184 u110 110),Z3292,Z3292⟩⟩,⟨⟨(R u4 Z982 4),Z5137,(R Z7740 u64 64),(R u4 Z982 4)⟩,⟨(R Z1814 u103 103),Z5965,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2741 117),(R (R Z6710 u64 64) u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3575,Z7269,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3806,Z7425,(R u4 Z155 4)⟩,⟨Z1174,Z5422,(R (R Z7850 u64 64) u110 110),Z1174⟩,⟨(R u112 Z2073 112),Z6238,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2927 57),(R Z6872 u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z7510 u116 116),(R u68 Z367 68)⟩,⟨Z1374,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1374,Z1374⟩,⟨Z2302,Z6406,Z2302,Z2302⟩,⟨(R Z3099 u116 116),Z6982,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4520 u103 103),(R Z7665 u116 116),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u15 Z1565 15),(R Z5731 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2605,Z6574,Z2605,Z2605⟩,⟨Z3351,(R Z7200 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5235 u32 32) u96 96),(R Z7762 u64 64),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z6001,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),Z6755,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3635,(R (R Z7288 u110 110) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3858,Z7444,(R u1 Z186 1)⟩,⟨(R Z1208 u32 32),Z5476,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2176 106),(R Z6285 u116 116),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2944 121),Z6907,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4352,(R Z7556 u64 64),(R u4 Z554 4)⟩,⟨Z1396,(R (R Z5630 u32 32) u96 96),Z1396,Z1396⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6450,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3178,Z7006,Z3178,Z3178⟩⟩,⟨⟨Z897,Z4683,Z7694,Z897⟩,⟨(R (R Z1603 u79 79) u96 96),Z5802,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2662 u116 116),Z6633,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3467,(R Z7234 u110 110),Z3467,Z3467⟩⟩,⟨⟨Z1088,Z5283,(R Z7791 u110 110),Z1088⟩,⟨(R Z1919 u103 103),Z6046,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2805,Z6785,Z2805,Z2805⟩,⟨Z3689,Z7332,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3882,Z7463,(R Z254 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z5518 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z6321,Z2215,Z2215⟩,⟨(R u57 Z3000 57),Z6926,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4428 u32 32) u96 96) u103 103),Z7598,(R u78 Z681 78)⟩,⟨Z1450,(R (R Z5652 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u112 Z2433 112),Z6494,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R Z3235 u64 64),Z7028,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z950,(R Z5104 u103 103),Z7715,Z950⟩,⟨(R u106 Z1740 106),Z5854,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2721 53),(R Z6674 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3531,Z7251,Z3531,Z3531⟩⟩,⟨⟨Z1116,(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z7812 u110 110),Z1116⟩,⟨Z1957,(R Z6086 u110 110),Z1957,Z1957⟩,⟨(R u117 Z2845 117),Z6818,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3733,(R Z7361 u64 64),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z7369 u64 64),(R u1 Z18 1)⟩,⟨Z1123,(R (R (R Z5350 u32 32) u90 90) u96 96),Z7818,Z1123⟩,⟨(R Z1972 u110 110),(R Z6100 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2878,(R Z6825 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z3922 u32 32) u96 96),Z7468,(R u78 Z274 78)⟩,⟨(R u121 Z1279 121),(R Z5534 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R Z6334 u110 110),Z2228,Z2228⟩,⟨(R u57 Z3011 57),Z6934,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z4439 u32 32) u96 96),(R Z7611 u64 64),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1471,(R Z5662 u103 103),Z1471,Z1471⟩,⟨(R u112 Z2487 112),Z6505,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3245,(R Z7034 u116 116),Z3245,Z3245⟩⟩,⟨⟨Z961,(R (R Z5118 u32 32) u96 96),(R Z7722 u64 64),Z961⟩,⟨(R u106 Z1752 106),Z5871,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2728 53),(R Z6682 u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3542,(R Z7256 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R (R Z7397 u64 64) u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R Z5396 u90 90),(R Z7837 u110 110),Z1155⟩,⟨Z2034,Z6213,Z2034,Z2034⟩,⟨Z2909,(R Z6847 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4204 u32 32) u96 96),(R Z7486 u116 116),(R u4 Z340 4)⟩,⟨Z1349,(R (R Z5589 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2266 u42 42),Z6378,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3068,Z6965,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4465 u32 32) u96 96),Z7644,(R u15 Z718 15)⟩,⟨Z1505,Z5707,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6545,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3301,Z7189,Z3301,Z3301⟩⟩,⟨⟨(R u4 Z990 4),Z5161,(R Z7747 u64 64),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5977,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),Z6719,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3587,(R Z7276 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R Z7432 u116 116),(R u68 Z162 68)⟩,⟨Z1179,(R (R Z5435 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2097 57),Z6253,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2932 121),(R (R Z6879 u110 110) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4303 u90 90),(R Z7520 u116 116),(R u68 Z378 68)⟩,⟨Z1381,(R (R Z5617 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2319,Z6418,Z2319,Z2319⟩,⟨(R Z3104 u116 116),Z6989,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4548 u103 103),Z7675,(R u65 Z845 65)⟩,⟨(R u15 Z1570 15),(R Z5742 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2611,Z6602,Z2611,Z2611⟩,⟨Z3359,(R Z7213 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5242 u32 32) u96 96),(R (R Z7768 u64 64) u116 116),(R u117 Z1062 117)⟩,⟨(R Z1865 u116 116),(R Z6014 u110 110),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2763 53),Z6761,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3866,Z7450,(R u65 Z212 65)⟩,⟨Z1218,Z5498,Z1218,Z1218⟩,⟨Z2189,Z6297,Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z6912,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,(R (R Z4372 u32 32) u96 96),Z7567,Z599⟩,⟨Z1410,(R (R Z5641 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2413,Z6470,Z2413,Z2413⟩,⟨Z3183,(R Z7015 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4716,Z7700,(R (R Z915 u66 66) u90 90)⟩,⟨(R u65 Z1689 65),Z5811,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,(R Z6645 u116 116),Z2671,Z2671⟩,⟨Z3473,Z7239,Z3473,Z3473⟩⟩,⟨⟨Z1097,Z5308,(R (R Z7796 u64 64) u116 116),Z1097⟩,⟨Z1935,Z6058,Z1935,Z1935⟩,⟨(R u53 Z2810 53),Z6790,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3696,(R Z7342 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3749,(R Z7382 u64 64),(R u65 Z29 65)⟩,⟨Z1127,(R Z5357 u90 90),(R Z7822 u64 64),Z1127⟩,⟨Z1981,Z6174,Z1981,Z1981⟩,⟨(R Z2884 u64 64),Z6831,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4140 u32 32) u96 96),(R Z7473 u64 64),(R u15 Z290 15)⟩,⟨Z1293,Z5555,Z1293,Z1293⟩,⟨Z2236,(R Z6341 u116 116),Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z6938,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4448 u32 32) u96 96),(R Z7622 u64 64),(R u15 Z706 15)⟩,⟨Z1475,Z5683,Z1475,Z1475⟩,⟨(R u112 Z2497 112),Z6513,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3256,Z7176,Z3256,Z3256⟩⟩,⟨⟨Z968,(R (R Z5123 u32 32) u96 96),(R (R Z7728 u110 110) u116 116),Z968⟩,⟨Z1771,Z5910,Z1771,Z1771⟩,⟨(R u53 Z2734 53),(R (R Z6694 u110 110) u116 116),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3548,Z7260,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3795,(R Z7407 u110 110),(R u4 Z145 4)⟩,⟨Z1161,(R Z5407 u90 90),(R Z7841 u64 64),Z1161⟩,⟨(R Z2052 u48 48),Z6222,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2916 57),Z6858,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4224,(R Z7499 u116 116),(R u4 Z347 4)⟩,⟨Z1365,(R (R Z5594 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u106 Z2271 106),Z6390,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3075 u64 64),Z6971,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4484,(R Z7650 u116 116),(R u15 Z722 15)⟩,⟨(R u78 Z1534 78),(R Z5722 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6553 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3312 u96 96),Z7193,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u68 Z1008 68),Z5183,Z7754,(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5985,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),Z6728,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3594,Z7280,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3833,Z7436,(R u68 Z173 68)⟩,⟨Z1186,(R (R Z5440 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6265,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2936 121),(R (R Z6883 u64 64) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R (R Z4317 u32 32) u96 96),(R Z7530 u64 64),Z493⟩,⟨Z1388,(R (R Z5622 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2336,Z6430,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6997 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z859,Z4608,(R Z7682 u110 110),Z859⟩,⟨Z1590,(R Z5750 u103 103),Z1590,Z1590⟩,⟨Z2634,Z6617,Z2634,Z2634⟩,⟨Z3376,Z7224,Z3376,Z3376⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z5246 u32 32) u96 96),Z7784,(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),(R Z6026 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2783 117),Z6768,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3671,Z7299,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3875,Z7455,(R u65 Z219 65)⟩,⟨(R Z1230 u96 96),(R (R Z5509 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2196,Z6305,Z2196,Z2196⟩,⟨(R u121 Z2973 121),(R Z6916 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4400,(R Z7577 u64 64),(R u78 Z633 78)⟩,⟨Z1429,(R (R Z5645 u32 32) u96 96),Z1429,Z1429⟩,⟨(R u15 Z2417 15),(R Z6485 u116 116),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3207 u110 110),(R Z7020 u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z938,Z4732,(R Z7704 u64 64),Z938⟩,⟨Z1706,Z5823,Z1706,Z1706⟩,⟨Z2678,(R Z6652 u64 64),Z2678,Z2678⟩,⟨Z3495,Z7243,Z3495,Z3495⟩⟩,⟨⟨Z1101,(R Z5326 u90 90),(R Z7802 u64 64),Z1101⟩,⟨Z1942,Z6066,Z1942,Z1942⟩,⟨(R u53 Z2820 53),Z6795,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3722,(R Z7349 u110 110),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R Z7387 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1132,(R (R Z5364 u90 90) u103 103),(R Z7827 u110 110),Z1132⟩,⟨Z1990,Z6190,Z1990,Z1990⟩,⟨Z2895,(R Z6835 u110 110),Z2895,Z2895⟩⟩,⟨⟨Z310,Z4160,(R Z7477 u116 116),Z310⟩,⟨Z1310,Z5563,Z1310,Z1310⟩,⟨Z2240,Z6354,Z2240,Z2240⟩,⟨(R u121 Z3029 121),(R Z6942 u110 110),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4455 u32 32) u96 96),(R (R Z7632 u64 64) u116 116),(R u15 Z710 15)⟩,⟨Z1485,Z5693,Z1485,Z1485⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6521,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3260,Z7180,Z3260,Z3260⟩⟩,⟨⟨(R u4 Z976 4),Z5130,Z7735,(R u4 Z976 4)⟩,⟨Z1788,Z5954,Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z6701 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3568,(R Z7264 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,Z7416,(R u4 Z152 4)⟩,⟨Z1167,(R Z5412 u90 90),(R (R Z7845 u64 64) u110 110),Z1167⟩,⟨Z2068,(R Z6229 u64 64),Z2068,Z2068⟩,⟨(R u57 Z2921 57),(R Z6865 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4244,Z7503,(R u68 Z361 68)⟩,⟨Z1370,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1370,Z1370⟩,⟨(R u106 Z2282 106),Z6401,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3088,Z6979,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z729 15),Z4499,(R Z7659 u64 64),(R u15 Z729 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5728 u103 103),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2582,(R Z6561 u116 116),Z2582,Z2582⟩,⟨Z3337,Z7197,Z3337,Z3337⟩⟩,⟨⟨Z1023,(R Z5207 u90 90),(R Z7759 u110 110),Z1023⟩,⟨(R u4 Z1837 4),Z5994,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),Z6752,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3620,Z7284,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3840,Z7441,(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),Z5451,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2164 106),Z6273,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),Z6904,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),(R Z4328 u103 103),(R Z7544 u116 116),(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨Z1392,(R (R Z5627 u32 32) u96 96),Z1392,Z1392⟩,⟨(R Z2346 u110 110),(R Z6446 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7002,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z887,Z4632,Z7688,Z887⟩,⟨(R (R Z1600 u79 79) u96 96),Z5793,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2659,(R Z6625 u64 64),Z2659,Z2659⟩,⟨Z3424,Z7229,Z3424,Z3424⟩⟩,⟨⟨Z1081,(R Z5265 u103 103),Z7788,Z1081⟩,⟨(R u117 Z1907 117),Z6038,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z6781,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3683,Z7304,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3879,(R Z7460 u64 64),(R Z250 u14 14)⟩,⟨(R Z1234 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2210,Z6314,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6923,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z4423 u32 32) u96 96),(R Z7586 u116 116),(R (R Z651 u73 73) u79 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5649 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u15 Z2421 15),(R Z6491 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3232 u64 64),(R Z7025 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z944,(R (R Z5089 u32 32) u96 96),(R Z7711 u64 64),Z944⟩,⟨Z1735,Z5835,Z1735,Z1735⟩,⟨Z2689,Z6662,Z2689,Z2689⟩,⟨Z3505,(R Z7247 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1107,(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z7807 u64 64),Z1107⟩,⟨Z1949,Z6078,Z1949,Z1949⟩,⟨(R u117 Z2834 117),Z6800,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3729,Z7353,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3783,(R (R Z7393 u110 110) u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1141,(R Z5382 u90 90),(R (R Z7832 u64 64) u116 116),Z1141⟩,⟨Z2003,Z6202,Z2003,Z2003⟩,⟨Z2905,Z6839,Z2905,Z2905⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4179,(R Z7481 u116 116),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1314 u10 10),Z5582,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2252,Z6366,Z2252,Z2252⟩,⟨(R u121 Z3039 121),(R Z6957 u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4460 u32 32) u96 96),Z7640,(R u15 Z714 15)⟩,⟨Z1497,Z5698,Z1497,Z1497⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6533,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨(R u112 Z3293 112),Z7185,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z984 4),(R Z5139 u103 103),Z7742,(R u4 Z984 4)⟩,⟨Z1815,Z5966,Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R (R Z6712 u64 64) u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3577,(R Z7271 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3808,Z7426,(R u4 Z156 4)⟩,⟨Z1175,Z5428,(R (R (R Z7851 u64 64) u110 110) u116 116),Z1175⟩,⟨(R u112 Z2076 112),Z6245,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2928 57),(R Z6873 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z7511 u64 64),(R u68 Z371 68)⟩,⟨Z1375,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1375,Z1375⟩,⟨Z2308,Z6409,Z2308,Z2308⟩,⟨(R Z3100 u116 116),Z6983,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4524 u103 103),(R Z7666 u64 64),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1566,(R Z5738 u103 103),Z1566,Z1566⟩,⟨(R Z2607 u116 116),Z6582,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3352,(R Z7201 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5236 u32 32) u96 96) u103 103),(R Z7763 u110 110),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z6002,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),Z6756,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3637,(R (R Z7289 u64 64) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3859,Z7445,(R u65 Z202 65)⟩,⟨Z1209,Z5478,Z1209,Z1209⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z6286 u116 116),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2945 121),Z6908,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4356,(R Z7557 u110 110),(R u4 Z555 4)⟩,⟨Z1398,(R (R Z5631 u32 32) u96 96),Z1398,Z1398⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6453,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R Z3179 u64 64),(R Z7008 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z903,Z4684,(R Z7695 u116 116),Z903⟩,⟨(R (R Z1604 u79 79) u96 96),Z5804,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2663 u116 116),Z6634,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3469,Z7235,Z3469,Z3469⟩⟩,⟨⟨Z1090,Z5288,(R (R Z7792 u110 110) u116 116),Z1090⟩,⟨Z1924,Z6049,Z1924,Z1924⟩,⟨Z2806,Z6786,Z2806,Z2806⟩,⟨Z3690,Z7334,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3883,(R Z7464 u110 110),(R u78 Z262 78)⟩,⟨(R u57 Z1244 57),(R (R Z5519 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2219,Z6322,Z2219,Z2219⟩,⟨(R u57 Z3001 57),(R Z6928 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z4433 u32 32) u96 96),Z7599,(R u78 (R u74 Z683 74) 78)⟩,⟨Z1452,(R Z5657 u103 103),Z1452,Z1452⟩,⟨Z2439,Z6497,Z2439,Z2439⟩,⟨Z3237,(R Z7030 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z952,Z5107,(R Z7717 u64 64),Z952⟩,⟨(R u106 Z1743 106),Z5855,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2722 53),(R Z6676 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3534,Z7252,Z3534,Z3534⟩⟩,⟨⟨Z1117,(R (R (R Z5346 u32 32) u90 90) u96 96),(R (R Z7813 u110 110) u116 116),Z1117⟩,⟨Z1962,(R Z6088 u110 110),Z1962,Z1962⟩,⟨(R u117 Z2847 117),Z6820,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3735,Z7364,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37719 ok37719)
